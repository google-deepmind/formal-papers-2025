module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurenţiu Leuştean, "Notes on applicative
   matching logic", arXiv:2506.10088 (v3), https://arxiv.org/abs/2506.10088. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Basic
public import Papers.arxiv_2506_10088.Language
public import Papers.arxiv_2506_10088.ContextsAndDerived
public import Papers.arxiv_2506_10088.Semantics

import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.SymmDiff

/-!
# AML Propositional Evaluations and Tautologies

This module formalizes propositional $\mathcal{A}$-evaluations, tautologies, the inclusion of
tautologies into valid patterns, and the canonical tautology examples from Section 3.7 of
Laurenţiu Leuştean, *Notes on applicative matching logic* (`arXiv:2506.10088v3`), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2506_10088.PropEval`, `PropEval.map_patBot`, `PropEval.map_imp_eq_compl_union`,
  `PropEval.map_patTop`, `PropEval.map_patNeg`, `PropEval.map_patOr`, `PropEval.map_patAnd`,
  `PropEval.map_patIff`, `propEval_imp_eq_univ_iff`, `propEval_iff_eq_univ_iff`.
- `Papers.arxiv_2506_10088.Valuation.toPropEval`, `Valuation.toPropEval_val`.
- `Papers.arxiv_2506_10088.Tautology`, `tautology_iff_forall_prop`,
  `tautology_universe_equiv`, `Tautology.valid`.
- All eleven tautologies (`tautology_patIff_self`, `tautology_or_idem`, `tautology_and_idem`,
  `tautology_or_comm`, `tautology_and_comm`, `tautology_imp_or_left`, `tautology_and_imp_left`,
  `tautology_ex_falso`, `tautology_em`, `tautology_export_import`, `tautology_imp_swap`), their
  `Valid` corollaries, propositional helpers (`tautology_imp_self`, `tautology_patIff_mp_imp`,
  `tautology_patIff_mpr_imp`), and non-vacuity checks (`not_tautology_patBot`,
  `not_tautology_svar`, `not_tautology_evar`).

## Source correspondence

- `AML-semantics-tautologies.tex`.
- `AML-semantics-tautologies-examples.tex` (`\label{dnd-vp-vp}`
  through `\label{vp-to-psi-chi=vp-psi-to-chi}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_10088

universe u v w

section PropositionalEvaluations

/-- A propositional $\mathcal{A}$-evaluation $F : \mathrm{Pattern}_\tau \to \mathcal{P}(A)$
sending $\bot$ to $\emptyset$ and $\varphi \to \psi$ to $(F(\varphi) \setminus F(\psi))^c$. -/
@[ext]
structure PropEval {Sig : Type u} (A : AMLStructure.{u, v} Sig) : Type (max u v) where
  /-- Subset of `A.Carrier` assigned to each pattern. -/
  val : Pattern Sig → Set A.Carrier
  /-- Valuation condition at falsum: $F(\bot) = \emptyset$. -/
  map_bot : val patBot = ∅
  /-- Valuation condition at implication:
  $F(\varphi \to \psi) = (F(\varphi) \setminus F(\psi))^c$. -/
  map_imp : ∀ φ ψ : Pattern Sig, val (Pattern.imp φ ψ) = (val φ \ val ψ)ᶜ

namespace PropEval

variable {Sig : Type u} {A : AMLStructure.{u, v} Sig}

/-- Function coercion viewing a `PropEval A` as a map `Pattern Sig → Set A.Carrier`. -/
instance instCoeFunPropEval :
    CoeFun (PropEval A) (fun _ => Pattern Sig → Set A.Carrier) where
  coe F := F.val

/-- Evaluation of `patBot` under a propositional evaluation. -/
@[simp] theorem map_patBot (F : PropEval A) : F.val patBot = ∅ :=
  F.map_bot

/-- Evaluation of implication under a propositional evaluation as a difference complement. -/
theorem map_patImp (F : PropEval A) (φ ψ : Pattern Sig) :
    F.val (Pattern.imp φ ψ) = (F.val φ \ F.val ψ)ᶜ :=
  F.map_imp φ ψ

/-- Evaluation of implication under a propositional evaluation as `(F.val φ)ᶜ ∪ F.val ψ`. -/
@[simp] theorem map_imp_eq_compl_union (F : PropEval A) (φ ψ : Pattern Sig) :
    F.val (Pattern.imp φ ψ) = (F.val φ)ᶜ ∪ F.val ψ := by
  rw [F.map_imp, compl_diff_eq]

/-- Evaluation of `patNeg` under a propositional evaluation. -/
@[simp] theorem map_patNeg (F : PropEval A) (φ : Pattern Sig) :
    F.val (patNeg φ) = (F.val φ)ᶜ := by
  rw [patNeg_def, map_imp_eq_compl_union, map_patBot, Set.union_empty]

/-- Evaluation of `patTop` under a propositional evaluation. -/
@[simp] theorem map_patTop (F : PropEval A) : F.val patTop = Set.univ := by
  rw [patTop_def, map_patNeg, map_patBot, Set.compl_empty]

/-- Evaluation of `patOr` under a propositional evaluation. -/
@[simp] theorem map_patOr (F : PropEval A) (φ ψ : Pattern Sig) :
    F.val (patOr φ ψ) = F.val φ ∪ F.val ψ := by
  rw [patOr_def, map_imp_eq_compl_union, map_patNeg, compl_compl_eq]

/-- Evaluation of `patAnd` under a propositional evaluation. -/
@[simp] theorem map_patAnd (F : PropEval A) (φ ψ : Pattern Sig) :
    F.val (patAnd φ ψ) = F.val φ ∩ F.val ψ := by
  rw [patAnd_def, map_patNeg, map_patOr, map_patNeg, map_patNeg, compl_compl_union_compl]

/-- Evaluation of `patIff` under a propositional evaluation. -/
@[simp] theorem map_patIff (F : PropEval A) (φ ψ : Pattern Sig) :
    F.val (patIff φ ψ) = (symmDiff (F.val φ) (F.val ψ))ᶜ := by
  rw [patIff_def, map_patAnd, map_patImp, map_patImp, inter_compl_diff_eq_compl_symmDiff]

end PropEval

/-- A propositional evaluation maps $\varphi \to \psi$ to $A$ iff
$F(\varphi) \subseteq F(\psi)$. -/
theorem propEval_imp_eq_univ_iff {Sig : Type u} {A : AMLStructure.{u, v} Sig}
    (F : PropEval A) (φ ψ : Pattern Sig) :
    F.val (Pattern.imp φ ψ) = Set.univ ↔ F.val φ ⊆ F.val ψ := by
  rw [F.map_imp, compl_eq_univ_iff, diff_eq_empty_iff]

/-- A propositional evaluation maps $\varphi \leftrightarrow \psi$ to $A$ iff
$F(\varphi) = F(\psi)$. -/
theorem propEval_iff_eq_univ_iff {Sig : Type u} {A : AMLStructure.{u, v} Sig}
    (F : PropEval A) (φ ψ : Pattern Sig) :
    F.val (patIff φ ψ) = Set.univ ↔ F.val φ = F.val ψ := by
  rw [PropEval.map_patIff, compl_eq_univ_iff, symmDiff_eq_empty_iff]

/-- Every $\mathcal{A}$-valuation $e$ induces a propositional $\mathcal{A}$-evaluation via
$\varphi \mapsto \overline{e}(\varphi)$. -/
def Valuation.toPropEval {Sig : Type u} (A : AMLStructure.{u, v} Sig) (e : Valuation A) :
    PropEval A where
  val φ := evalp A e φ
  map_bot := evalp_patBot A e
  map_imp := evalp_imp A e

/-- Unapplied function equality for `Valuation.toPropEval`. -/
theorem Valuation.toPropEval_val_def {Sig : Type u} (A : AMLStructure.{u, v} Sig)
    (e : Valuation A) :
    (Valuation.toPropEval A e).val = evalp A e := by
  rw [Valuation.toPropEval]

/-- Pointwise evaluation of `Valuation.toPropEval` recovers `evalp`. -/
@[simp] theorem Valuation.toPropEval_val {Sig : Type u} (A : AMLStructure.{u, v} Sig)
    (e : Valuation A) (φ : Pattern Sig) :
    (Valuation.toPropEval A e).val φ = evalp A e φ := by
  rw [Valuation.toPropEval]

end PropositionalEvaluations

section Tautologies

variable {Sig : Type u}

/-- A pattern $\varphi$ is a tautology (in universe `v`) if every propositional
$\mathcal{A}$-evaluation sends $\varphi$ to `Set.univ` for every `AMLStructure.{u, v}`. -/
def Tautology (φ : Pattern Sig) : Prop :=
  ∀ (A : AMLStructure.{u, v} Sig) (F : PropEval A), F.val φ = Set.univ

/-- Definitional unfolding of `Tautology`. -/
theorem tautology_def (φ : Pattern Sig) :
    Tautology.{u, v} φ ↔
      ∀ (A : AMLStructure.{u, v} Sig) (F : PropEval A), F.val φ = Set.univ := by
  rw [Tautology]

/-- Characterization of `Tautology`. -/
@[simp] theorem tautology_iff (φ : Pattern Sig) :
    Tautology.{u, v} φ ↔
      ∀ (A : AMLStructure.{u, v} Sig) (F : PropEval A), F.val φ = Set.univ := by
  rw [Tautology]

/-- A pattern is a tautology iff it evaluates to `True` under every classical propositional
truth assignment sending `patBot` to `False` and `Pattern.imp` to `→`. -/
theorem tautology_iff_forall_prop (φ : Pattern Sig) :
    Tautology.{u, v} φ ↔
      ∀ v0 : Pattern Sig → Prop,
        ¬ v0 patBot →
        (∀ ψ χ, v0 (Pattern.imp ψ χ) ↔ (v0 ψ → v0 χ)) →
        v0 φ := by
  constructor
  · intro htaut v0 hbot himp
    let A : AMLStructure.{u, v} Sig :=
      { Carrier := PUnit.{v + 1}
        nonempty := ⟨PUnit.unit⟩
        app := fun _ _ => ∅
        constInterp := fun _ => ∅ }
    let F : PropEval A :=
      { val := fun ψ => { _a : PUnit.{v + 1} | v0 ψ }
        map_bot := by
          ext ⟨⟩
          simp only [Set.mem_empty_iff_false, iff_false]
          exact hbot
        map_imp := fun ψ χ => by
          ext ⟨⟩
          simp only [Set.mem_compl_iff, Set.mem_sdiff, himp ψ χ]
          tauto }
    have hU := htaut A F
    have hmem : PUnit.unit ∈ F.val φ := by
      rw [hU]
      trivial
    exact hmem
  · intro hv0 A F
    ext a
    simp only [Set.mem_univ, iff_true]
    refine hv0 (fun ψ => a ∈ F.val ψ) ?_ ?_
    · rw [PropEval.map_patBot]
      exact Set.notMem_empty a
    · intro ψ χ
      rw [PropEval.map_imp_eq_compl_union]
      simp only [Set.mem_union, Set.mem_compl_iff]
      tauto

/-- Tautologyhood is invariant under changing the structure carrier universe. -/
theorem tautology_universe_equiv (φ : Pattern Sig) :
    Tautology.{u, v} φ ↔ Tautology.{u, w} φ :=
  (tautology_iff_forall_prop.{u, v} φ).trans (tautology_iff_forall_prop.{u, w} φ).symm

/-- Every tautology is valid in the same carrier universe. -/
theorem Tautology.valid {φ : Pattern Sig} (h : Tautology.{u, v} φ) : Valid.{u, v} φ := by
  rw [valid_def]
  intro A
  rw [models_def]
  intro e
  rw [satisfies_iff, ← Valuation.toPropEval_val A e φ]
  exact h A (Valuation.toPropEval A e)

/-- Modus ponens preserves `Tautology`. -/
theorem tautology_mp {φ ψ : Pattern Sig} (himp : Tautology.{u, v} (Pattern.imp φ ψ))
    (hφ : Tautology.{u, v} φ) :
    Tautology.{u, v} ψ := by
  intro A F
  have hsub := (propEval_imp_eq_univ_iff F φ ψ).mp (himp A F)
  rw [hφ A F, Set.univ_subset_iff] at hsub
  exact hsub

/-- $\top$ is a tautology. -/
theorem tautology_patTop : Tautology.{u, v} (patTop : Pattern Sig) := by
  intro A F
  exact PropEval.map_patTop F

end Tautologies

section TautologyExamples

variable {Sig : Type u}

/-- Tautology: $\varphi \leftrightarrow \varphi$. -/
theorem tautology_patIff_self (φ : Pattern Sig) :
    Tautology.{u, v} (patIff φ φ) := by
  intro A F
  exact (propEval_iff_eq_univ_iff F φ φ).mpr rfl

/-- Validity of $\varphi \leftrightarrow \varphi$. -/
theorem valid_patIff_self (φ : Pattern Sig) : Valid.{u, v} (patIff φ φ) :=
  (tautology_patIff_self φ).valid

/-- Tautology: $(\varphi \vee \varphi) \leftrightarrow \varphi$. -/
theorem tautology_or_idem (φ : Pattern Sig) :
    Tautology.{u, v} (patIff (patOr φ φ) φ) := by
  intro A F
  exact (propEval_iff_eq_univ_iff F _ _).mpr (by rw [PropEval.map_patOr, Set.union_self])

/-- Validity of $(\varphi \vee \varphi) \leftrightarrow \varphi$. -/
theorem valid_or_idem (φ : Pattern Sig) : Valid.{u, v} (patIff (patOr φ φ) φ) :=
  (tautology_or_idem φ).valid

/-- Tautology: $\varphi \leftrightarrow (\varphi \wedge \varphi)$. -/
theorem tautology_and_idem (φ : Pattern Sig) :
    Tautology.{u, v} (patIff φ (patAnd φ φ)) := by
  intro A F
  exact (propEval_iff_eq_univ_iff F _ _).mpr (by rw [PropEval.map_patAnd, Set.inter_self])

/-- Validity of $\varphi \leftrightarrow (\varphi \wedge \varphi)$. -/
theorem valid_and_idem (φ : Pattern Sig) : Valid.{u, v} (patIff φ (patAnd φ φ)) :=
  (tautology_and_idem φ).valid

/-- Tautology: $(\varphi \vee \psi) \leftrightarrow (\psi \vee \varphi)$. -/
theorem tautology_or_comm (φ ψ : Pattern Sig) :
    Tautology.{u, v} (patIff (patOr φ ψ) (patOr ψ φ)) := by
  intro A F
  exact (propEval_iff_eq_univ_iff F _ _).mpr
    (by rw [PropEval.map_patOr, PropEval.map_patOr, Set.union_comm])

/-- Validity of $(\varphi \vee \psi) \leftrightarrow (\psi \vee \varphi)$. -/
theorem valid_or_comm (φ ψ : Pattern Sig) :
    Valid.{u, v} (patIff (patOr φ ψ) (patOr ψ φ)) :=
  (tautology_or_comm φ ψ).valid

/-- Tautology: $(\varphi \wedge \psi) \leftrightarrow (\psi \wedge \varphi)$. -/
theorem tautology_and_comm (φ ψ : Pattern Sig) :
    Tautology.{u, v} (patIff (patAnd φ ψ) (patAnd ψ φ)) := by
  intro A F
  exact (propEval_iff_eq_univ_iff F _ _).mpr
    (by rw [PropEval.map_patAnd, PropEval.map_patAnd, Set.inter_comm])

/-- Validity of $(\varphi \wedge \psi) \leftrightarrow (\psi \wedge \varphi)$. -/
theorem valid_and_comm (φ ψ : Pattern Sig) :
    Valid.{u, v} (patIff (patAnd φ ψ) (patAnd ψ φ)) :=
  (tautology_and_comm φ ψ).valid

/-- Tautology: $\varphi \to (\varphi \vee \psi)$. -/
theorem tautology_imp_or_left (φ ψ : Pattern Sig) :
    Tautology.{u, v} (Pattern.imp φ (patOr φ ψ)) := by
  intro A F
  exact (propEval_imp_eq_univ_iff F _ _).mpr
    (by rw [PropEval.map_patOr]; exact Set.subset_union_left)

/-- Validity of $\varphi \to (\varphi \vee \psi)$. -/
theorem valid_imp_or_left (φ ψ : Pattern Sig) :
    Valid.{u, v} (Pattern.imp φ (patOr φ ψ)) :=
  (tautology_imp_or_left φ ψ).valid

/-- Tautology: $(\varphi \wedge \psi) \to \varphi$. -/
theorem tautology_and_imp_left (φ ψ : Pattern Sig) :
    Tautology.{u, v} (Pattern.imp (patAnd φ ψ) φ) := by
  intro A F
  exact (propEval_imp_eq_univ_iff F _ _).mpr
    (by rw [PropEval.map_patAnd]; exact Set.inter_subset_left)

/-- Validity of $(\varphi \wedge \psi) \to \varphi$. -/
theorem valid_and_imp_left (φ ψ : Pattern Sig) :
    Valid.{u, v} (Pattern.imp (patAnd φ ψ) φ) :=
  (tautology_and_imp_left φ ψ).valid

/-- Tautology: $\bot \to \varphi$ (ex falso quodlibet). -/
theorem tautology_ex_falso (φ : Pattern Sig) :
    Tautology.{u, v} (Pattern.imp patBot φ) := by
  intro A F
  rw [F.map_imp, PropEval.map_patBot, Set.empty_sdiff, Set.compl_empty]

/-- Validity of $\bot \to \varphi$. -/
theorem valid_ex_falso (φ : Pattern Sig) : Valid.{u, v} (Pattern.imp patBot φ) :=
  (tautology_ex_falso φ).valid

/-- Tautology: $\varphi \vee \neg \varphi$ (law of excluded middle). -/
theorem tautology_em (φ : Pattern Sig) :
    Tautology.{u, v} (patOr φ (patNeg φ)) := by
  intro A F
  rw [PropEval.map_patOr, PropEval.map_patNeg, union_compl_univ]

/-- Validity of $\varphi \vee \neg \varphi$. -/
theorem valid_em (φ : Pattern Sig) : Valid.{u, v} (patOr φ (patNeg φ)) :=
  (tautology_em φ).valid

/-- Tautology: $(\varphi \to (\psi \to \chi)) \leftrightarrow ((\varphi \wedge \psi) \to \chi)$
(exportation/importation). -/
theorem tautology_export_import (φ ψ χ : Pattern Sig) :
    Tautology.{u, v}
      (patIff (Pattern.imp φ (Pattern.imp ψ χ)) (Pattern.imp (patAnd φ ψ) χ)) := by
  intro A F
  refine (propEval_iff_eq_univ_iff F _ _).mpr ?_
  rw [PropEval.map_imp_eq_compl_union, PropEval.map_imp_eq_compl_union,
    PropEval.map_imp_eq_compl_union, PropEval.map_patAnd, union_assoc_set, compl_inter_eq]

/-- Validity of
$(\varphi \to (\psi \to \chi)) \leftrightarrow ((\varphi \wedge \psi) \to \chi)$. -/
theorem valid_export_import (φ ψ χ : Pattern Sig) :
    Valid.{u, v}
      (patIff (Pattern.imp φ (Pattern.imp ψ χ)) (Pattern.imp (patAnd φ ψ) χ)) :=
  (tautology_export_import φ ψ χ).valid

/-- Tautology: $(\varphi \to (\psi \to \chi)) \leftrightarrow (\psi \to (\varphi \to \chi))$
(premise exchange). -/
theorem tautology_imp_swap (φ ψ χ : Pattern Sig) :
    Tautology.{u, v}
      (patIff (Pattern.imp φ (Pattern.imp ψ χ)) (Pattern.imp ψ (Pattern.imp φ χ))) := by
  intro A F
  refine (propEval_iff_eq_univ_iff F _ _).mpr ?_
  calc
    F.val (Pattern.imp φ (Pattern.imp ψ χ))
      = F.val (Pattern.imp (patAnd φ ψ) χ) := by
        exact (propEval_iff_eq_univ_iff F _ _).mp
          (tautology_export_import φ ψ χ A F)
    _ = (F.val (patAnd φ ψ))ᶜ ∪ F.val χ := PropEval.map_imp_eq_compl_union F _ _
    _ = (F.val (patAnd ψ φ))ᶜ ∪ F.val χ := by
        rw [PropEval.map_patAnd, PropEval.map_patAnd, Set.inter_comm]
    _ = F.val (Pattern.imp (patAnd ψ φ) χ) := (PropEval.map_imp_eq_compl_union F _ _).symm
    _ = F.val (Pattern.imp ψ (Pattern.imp φ χ)) :=
        ((propEval_iff_eq_univ_iff F _ _).mp (tautology_export_import ψ φ χ A F)).symm

/-- Validity of
$(\varphi \to (\psi \to \chi)) \leftrightarrow (\psi \to (\varphi \to \chi))$. -/
theorem valid_imp_swap (φ ψ χ : Pattern Sig) :
    Valid.{u, v}
      (patIff (Pattern.imp φ (Pattern.imp ψ χ)) (Pattern.imp ψ (Pattern.imp φ χ))) :=
  (tautology_imp_swap φ ψ χ).valid

/-- Tautology helper: $\varphi \to \varphi$. -/
theorem tautology_imp_self (φ : Pattern Sig) :
    Tautology.{u, v} (Pattern.imp φ φ) := by
  intro A F
  exact (propEval_imp_eq_univ_iff F φ φ).mpr Set.Subset.rfl

/-- Validity of $\varphi \to \varphi$. -/
theorem valid_imp_self (φ : Pattern Sig) : Valid.{u, v} (Pattern.imp φ φ) :=
  (tautology_imp_self φ).valid

/-- Tautology helper: $(\varphi \leftrightarrow \psi) \to (\varphi \to \psi)$. -/
theorem tautology_patIff_mp_imp (φ ψ : Pattern Sig) :
    Tautology.{u, v} (Pattern.imp (patIff φ ψ) (Pattern.imp φ ψ)) := by
  rw [patIff_def]
  exact tautology_and_imp_left (Pattern.imp φ ψ) (Pattern.imp ψ φ)

/-- Tautology helper: $(\varphi \leftrightarrow \psi) \to (\psi \to \varphi)$. -/
theorem tautology_patIff_mpr_imp (φ ψ : Pattern Sig) :
    Tautology.{u, v} (Pattern.imp (patIff φ ψ) (Pattern.imp ψ φ)) := by
  intro A F
  exact (propEval_imp_eq_univ_iff F _ _).mpr
    (by rw [patIff_def, PropEval.map_patAnd]; exact Set.inter_subset_right)

/-- Non-vacuity check: `patBot` is not a tautology. -/
theorem not_tautology_patBot : ¬ Tautology.{u, v} (patBot : Pattern Sig) :=
  fun h => not_valid_patBot h.valid

/-- Non-vacuity check: set variables are not tautologies. -/
theorem not_tautology_svar (X : SVar) : ¬ Tautology.{u, v} (Pattern.svar X : Pattern Sig) := by
  intro h
  let A : AMLStructure.{u, v} Sig :=
    { Carrier := PUnit.{v + 1}
      nonempty := ⟨PUnit.unit⟩
      app := fun _ _ => ∅
      constInterp := fun _ => ∅ }
  let e : Valuation A := ⟨fun _ => PUnit.unit, fun _ => ∅⟩
  have hval := h A (Valuation.toPropEval A e)
  rw [Valuation.toPropEval_val, evalp_svar] at hval
  have hmem : PUnit.unit ∈ e.svarVal X := by
    rw [hval]
    trivial
  exact hmem

/-- Non-vacuity check: element variables are not tautologies. -/
theorem not_tautology_evar (x : EVar) : ¬ Tautology.{u, v} (Pattern.evar x : Pattern Sig) :=
  fun h => not_valid_evar x h.valid

end TautologyExamples

end Papers.arxiv_2506_10088
