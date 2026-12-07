module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Luis Castiglioni, Rodolfo C.
   Ertola-Biraben, "Rough sets semantics for the three-valued extension of first-order Priest's
   da Costa logic", arXiv:2505.09302v2, https://arxiv.org/abs/2505.09302. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Ordinal.Basic
public import Mathlib.SetTheory.Cardinal.Regular
public import «Papers».arxiv_2505_09302.DeductionBase
import «Papers».arxiv_2505_09302.Deduction
import «Papers».arxiv_2505_09302.Soundness
import «Papers».arxiv_2505_09302.HenkinTransport

/-!
# Regular Cardinal Enumeration and Henkin Step Lemmas for $\mathbf{ID}_3$

This module provides the cardinality/enumeration infrastructure (`Stage`, `HVar`, `enumFormula`)
and single-step Henkin–Hasenjaeger consistency lemmas (`IsPairConsistent`,
`two_node_refutation_separation`, `isPairConsistent_step_right`, `isPairConsistent_step_ex_lem`,
`isPairConsistent_step_dualNeg_all_lem`, `isPairConsistent_step_all_lem`) used to construct the
canonical two-node Kripke model in `Papers.arxiv_2505_09302.Completeness`.

## Main declarations

- `Papers.arxiv_2505_09302.Stage`, `Papers.arxiv_2505_09302.HVar`,
  `Papers.arxiv_2505_09302.enumFormula`, `Papers.arxiv_2505_09302.lemSet`,
  `Papers.arxiv_2505_09302.IsPairConsistent`,
  `Papers.arxiv_2505_09302.isPairConsistent_step_ex_lem`,
  `Papers.arxiv_2505_09302.isPairConsistent_step_dualNeg_all_lem`,
  `Papers.arxiv_2505_09302.isPairConsistent_step_all_lem`.

## Source correspondence

- `Rough_sets_semantics_for_a_three-valued_logic.tex`
  (`arXiv:2505.09302v2`, Section 5, Corollary, line 995).
-/

public section

namespace Papers.arxiv_2505_09302

universe u v

/-! ### Regular Cardinal, Henkin Witness Type, and Formula Enumeration -/

section HenkinEnum

open Cardinal Ordinal

/-- Universe-lifted signature atom `(n, R)` for `R ∈ Rel n`. -/
abbrev SigAtom (Rel : ℕ+ → Type u) : Type (max u v) :=
  ULift.{v} (Σ n : ℕ+, Rel n)

/-- Disjoint union of original variables and signature atoms. -/
abbrev BaseAtom (Rel : ℕ+ → Type u) (Var : Type v) : Type (max u v) :=
  ULift.{u} Var ⊕ SigAtom.{u, v} Rel

/-- Infinite cardinal bounding the base language size. -/
@[expose] noncomputable def baseCard (Rel : ℕ+ → Type u) (Var : Type v) : Cardinal.{max u v} :=
  max ℵ₀ #(BaseAtom.{u, v} Rel Var)

/-- Regular successor cardinal `succ (baseCard Rel Var)` indexing Henkin witness stages. -/
@[expose] noncomputable def regCard (Rel : ℕ+ → Type u) (Var : Type v) : Cardinal.{max u v} :=
  Order.succ (baseCard.{u, v} Rel Var)

/-- Well-ordered transfinite stage type of cardinality `regCard Rel Var`. -/
abbrev Stage (Rel : ℕ+ → Type u) (Var : Type v) : Type (max u v) :=
  (regCard.{u, v} Rel Var).ord.ToType

/-- Extended Henkin variable type `ULift Var ⊕ Stage Rel Var`. -/
abbrev HVar (Rel : ℕ+ → Type u) (Var : Type v) : Type (max u v) :=
  ULift.{u} Var ⊕ Stage.{u, v} Rel Var

lemma aleph0_le_baseCard (Rel : ℕ+ → Type u) (Var : Type v) :
    ℵ₀ ≤ baseCard.{u, v} Rel Var :=
  le_max_left _ _

lemma baseCard_lt_regCard (Rel : ℕ+ → Type u) (Var : Type v) :
    baseCard.{u, v} Rel Var < regCard.{u, v} Rel Var :=
  Order.lt_succ _

lemma aleph0_lt_regCard (Rel : ℕ+ → Type u) (Var : Type v) :
    ℵ₀ < regCard.{u, v} Rel Var :=
  lt_of_le_of_lt (aleph0_le_baseCard Rel Var) (baseCard_lt_regCard Rel Var)

lemma regCard_isRegular (Rel : ℕ+ → Type u) (Var : Type v) :
    (regCard.{u, v} Rel Var).IsRegular :=
  Cardinal.isRegular_succ (aleph0_le_baseCard Rel Var)

lemma mk_stage (Rel : ℕ+ → Type u) (Var : Type v) :
    #(Stage.{u, v} Rel Var) = regCard.{u, v} Rel Var :=
  (Cardinal.mk_toType _).trans (Cardinal.card_ord _)

lemma mk_hvar (Rel : ℕ+ → Type u) (Var : Type v) :
    #(HVar.{u, v} Rel Var) = regCard.{u, v} Rel Var := by
  refine le_antisymm ?_ ?_
  · simp only [mk_sum, Cardinal.lift_id, mk_stage]
    have h1 : #(ULift.{u} Var) < regCard.{u, v} Rel Var :=
      lt_of_le_of_lt ((Cardinal.mk_le_of_injective Sum.inl_injective).trans (le_max_right _ _))
        (baseCard_lt_regCard Rel Var)
    exact add_le_of_le (le_of_lt (aleph0_lt_regCard Rel Var)) (le_of_lt h1) le_rfl
  · rw [← mk_stage Rel Var]
    exact Cardinal.mk_le_of_injective Sum.inr_injective

instance instInfiniteHVar (Rel : ℕ+ → Type u) (Var : Type v) :
    Infinite (HVar.{u, v} Rel Var) :=
  Cardinal.infinite_iff.mpr (by rw [mk_hvar]; exact le_of_lt (aleph0_lt_regCard Rel Var))

private abbrev Tok (Rel : ℕ+ → Type u) (Var : Type v) : Type (max u v) :=
  SigAtom.{u, v} Rel ⊕ HVar.{u, v} Rel Var ⊕ Fin 8

private def encodeFormula {Rel : ℕ+ → Type u} {Var : Type v} :
    Formula Rel (HVar.{u, v} Rel Var) → List (Tok.{u, v} Rel Var)
  | .bot => [.inr (.inr 0)]
  | .rel n r args =>
      [.inr (.inr 1), .inl (ULift.up ⟨n, r⟩)] ++
        (List.finRange n).map fun i ↦ .inr (.inl (args i))
  | .and α β => [.inr (.inr 2)] ++ encodeFormula α ++ encodeFormula β
  | .or α β => [.inr (.inr 3)] ++ encodeFormula α ++ encodeFormula β
  | .neg α => [.inr (.inr 4)] ++ encodeFormula α
  | .dualNeg α => [.inr (.inr 5)] ++ encodeFormula α
  | .all x α => [.inr (.inr 6), .inr (.inl x)] ++ encodeFormula α
  | .ex x α => [.inr (.inr 7), .inr (.inl x)] ++ encodeFormula α

private def takeVars {Rel : ℕ+ → Type u} {Var : Type v} :
    (k : ℕ) → List (Tok.{u, v} Rel Var) →
      Option ((Fin k → HVar.{u, v} Rel Var) × List (Tok.{u, v} Rel Var))
  | 0, ts => some (Fin.elim0, ts)
  | k + 1, .inr (.inl x) :: ts =>
      match takeVars k ts with
      | some (f, rest) => some (Fin.cons x f, rest)
      | none => none
  | _ + 1, _ => none

private lemma takeVars_finRange_append {Rel : ℕ+ → Type u} {Var : Type v} :
    ∀ (k : ℕ) (f : Fin k → HVar.{u, v} Rel Var) (rest : List (Tok.{u, v} Rel Var)),
      takeVars k ((List.finRange k).map (fun i ↦ .inr (.inl (f i))) ++ rest) = some (f, rest)
  | 0, f, rest => by
      simp only [takeVars, List.finRange_zero, List.map_nil, List.nil_append, Option.some.injEq,
        Prod.mk.injEq, and_true]
      funext i; exact Fin.elim0 i
  | k + 1, f, rest => by
      simp only [List.finRange_succ, List.map_cons, List.map_map, Function.comp_def,
        List.cons_append, takeVars]
      rw [takeVars_finRange_append k (fun i ↦ f i.succ) rest]
      simp only [Option.some.injEq, Prod.mk.injEq, and_true]
      funext i
      refine Fin.cases ?_ ?_ i <;> simp

private def decodeAux {Rel : ℕ+ → Type u} {Var : Type v} :
    ℕ → List (Tok.{u, v} Rel Var) →
      Option (Formula Rel (HVar.{u, v} Rel Var) × List (Tok.{u, v} Rel Var))
  | 0, _ => none
  | _, [] => none
  | fuel + 1, t :: ts =>
      match t with
      | .inl _ => none
      | .inr (.inl _) => none
      | .inr (.inr 0) => some (.bot, ts)
      | .inr (.inr 1) =>
          match ts with
          | .inl ⟨⟨n, r⟩⟩ :: ts' =>
              match takeVars n.val ts' with
              | some (args, rest) => some (.rel n r args, rest)
              | none => none
          | _ => none
      | .inr (.inr 2) =>
          match decodeAux fuel ts with
          | some (α, ts₁) =>
              match decodeAux fuel ts₁ with
              | some (β, ts₂) => some (.and α β, ts₂)
              | none => none
          | none => none
      | .inr (.inr 3) =>
          match decodeAux fuel ts with
          | some (α, ts₁) =>
              match decodeAux fuel ts₁ with
              | some (β, ts₂) => some (.or α β, ts₂)
              | none => none
          | none => none
      | .inr (.inr 4) =>
          match decodeAux fuel ts with
          | some (α, ts₁) => some (.neg α, ts₁)
          | none => none
      | .inr (.inr 5) =>
          match decodeAux fuel ts with
          | some (α, ts₁) => some (.dualNeg α, ts₁)
          | none => none
      | .inr (.inr 6) =>
          match ts with
          | .inr (.inl x) :: ts' =>
              match decodeAux fuel ts' with
              | some (α, ts₁) => some (.all x α, ts₁)
              | none => none
          | _ => none
      | .inr (.inr 7) =>
          match ts with
          | .inr (.inl x) :: ts' =>
              match decodeAux fuel ts' with
              | some (α, ts₁) => some (.ex x α, ts₁)
              | none => none
          | _ => none

private lemma decodeAux_encode_append {Rel : ℕ+ → Type u} {Var : Type v}
    (φ : Formula Rel (HVar.{u, v} Rel Var)) :
    ∀ (rest : List (Tok.{u, v} Rel Var)) (fuel : ℕ),
      (encodeFormula φ).length ≤ fuel →
      decodeAux fuel (encodeFormula φ ++ rest) = some (φ, rest) := by
  induction φ with
  | bot =>
    intro rest fuel hfuel
    cases fuel with
    | zero => simp [encodeFormula] at hfuel
    | succ fuel => simp [encodeFormula, decodeAux]
  | rel n r args =>
    intro rest fuel hfuel
    cases fuel with
    | zero => simp [encodeFormula] at hfuel
    | succ fuel =>
      simp only [encodeFormula, List.cons_append, List.nil_append, decodeAux]
      rw [takeVars_finRange_append n.val args rest]
  | and α β ih₁ ih₂ =>
    intro rest fuel hfuel
    cases fuel with
    | zero => simp [encodeFormula] at hfuel
    | succ fuel =>
      simp only [encodeFormula, List.length_append, List.length_singleton] at hfuel
      simp only [encodeFormula, List.cons_append, List.nil_append, List.append_assoc, decodeAux]
      rw [ih₁ (encodeFormula β ++ rest) fuel (by omega)]
      dsimp only
      rw [ih₂ rest fuel (by omega)]
  | or α β ih₁ ih₂ =>
    intro rest fuel hfuel
    cases fuel with
    | zero => simp [encodeFormula] at hfuel
    | succ fuel =>
      simp only [encodeFormula, List.length_append, List.length_singleton] at hfuel
      simp only [encodeFormula, List.cons_append, List.nil_append, List.append_assoc, decodeAux]
      rw [ih₁ (encodeFormula β ++ rest) fuel (by omega)]
      dsimp only
      rw [ih₂ rest fuel (by omega)]
  | neg α ih =>
    intro rest fuel hfuel
    cases fuel with
    | zero => simp [encodeFormula] at hfuel
    | succ fuel =>
      simp only [encodeFormula, List.length_append, List.length_singleton] at hfuel
      simp only [encodeFormula, List.cons_append, List.nil_append, decodeAux]
      rw [ih rest fuel (by omega)]
  | dualNeg α ih =>
    intro rest fuel hfuel
    cases fuel with
    | zero => simp [encodeFormula] at hfuel
    | succ fuel =>
      simp only [encodeFormula, List.length_append, List.length_singleton] at hfuel
      simp only [encodeFormula, List.cons_append, List.nil_append, decodeAux]
      rw [ih rest fuel (by omega)]
  | all x α ih =>
    intro rest fuel hfuel
    cases fuel with
    | zero => simp [encodeFormula] at hfuel
    | succ fuel =>
      simp only [encodeFormula, List.length_append, List.length_cons, List.length_nil] at hfuel
      simp only [encodeFormula, List.cons_append, List.nil_append, decodeAux]
      rw [ih rest fuel (by omega)]
  | ex x α ih =>
    intro rest fuel hfuel
    cases fuel with
    | zero => simp [encodeFormula] at hfuel
    | succ fuel =>
      simp only [encodeFormula, List.length_append, List.length_cons, List.length_nil] at hfuel
      simp only [encodeFormula, List.cons_append, List.nil_append, decodeAux]
      rw [ih rest fuel (by omega)]

private lemma encodeFormula_injective {Rel : ℕ+ → Type u} {Var : Type v} :
    Function.Injective (encodeFormula (Rel := Rel) (Var := Var)) := by
  intro φ₁ φ₂ h
  have h1 := decodeAux_encode_append φ₁ [] (encodeFormula φ₁).length le_rfl
  have h2 := decodeAux_encode_append φ₂ [] (encodeFormula φ₁).length (h ▸ le_rfl)
  rw [List.append_nil] at h1 h2
  rw [h] at h1 h2
  exact (Prod.mk.inj (Option.some.inj (h1.symm.trans h2))).1

/-- Existence of a bijection between `Stage Rel Var` and `Formula Rel (HVar Rel Var)`. -/
theorem nonempty_stage_equiv_formula (Rel : ℕ+ → Type u) (Var : Type v) :
    Nonempty (Stage.{u, v} Rel Var ≃ Formula Rel (HVar.{u, v} Rel Var)) := by
  have htok : #(Tok.{u, v} Rel Var) = regCard.{u, v} Rel Var := by
    refine le_antisymm ?_ ?_
    · simp only [mk_sum, Cardinal.lift_id, mk_stage]
      have hsig : #(SigAtom.{u, v} Rel) < regCard.{u, v} Rel Var :=
        lt_of_le_of_lt ((Cardinal.mk_le_of_injective Sum.inr_injective).trans (le_max_right _ _))
          (baseCard_lt_regCard Rel Var)
      have h1 : #(ULift.{u} Var) < regCard.{u, v} Rel Var :=
        lt_of_le_of_lt ((Cardinal.mk_le_of_injective Sum.inl_injective).trans (le_max_right _ _))
          (baseCard_lt_regCard Rel Var)
      have hfin : Cardinal.lift.{max u v} #(Fin 8) < regCard.{u, v} Rel Var :=
        lt_trans (Cardinal.lift_lt_aleph0.mpr (Cardinal.lt_aleph0_of_finite (Fin 8)))
          (aleph0_lt_regCard Rel Var)
      have hsum1 : #(ULift.{u} Var) + regCard.{u, v} Rel Var ≤ regCard.{u, v} Rel Var :=
        add_le_of_le (le_of_lt (aleph0_lt_regCard Rel Var)) (le_of_lt h1) le_rfl
      have hsum2 : Cardinal.lift.{0, max u v} (#(ULift.{u} Var) + regCard.{u, v} Rel Var) +
          Cardinal.lift.{max u v, 0} #(Fin 8) ≤ regCard.{u, v} Rel Var := by
        rw [Cardinal.lift_uzero]
        exact add_le_of_le (le_of_lt (aleph0_lt_regCard Rel Var)) hsum1 (le_of_lt hfin)
      exact add_le_of_le (le_of_lt (aleph0_lt_regCard Rel Var)) (le_of_lt hsig) hsum2
    · rw [← mk_hvar Rel Var]
      have h1 : #(HVar.{u, v} Rel Var) ≤ #(HVar.{u, v} Rel Var ⊕ Fin 8) :=
        Cardinal.mk_le_of_injective Sum.inl_injective
      have h2 : #(HVar.{u, v} Rel Var ⊕ Fin 8) ≤ #(Tok.{u, v} Rel Var) :=
        Cardinal.mk_le_of_injective Sum.inr_injective
      exact h1.trans h2
  have hinftok : Infinite (Tok.{u, v} Rel Var) :=
    Cardinal.infinite_iff.mpr (by rw [htok]; exact le_of_lt (aleph0_lt_regCard Rel Var))
  have hform : #(Formula Rel (HVar.{u, v} Rel Var)) = regCard.{u, v} Rel Var := by
    refine le_antisymm ?_ ?_
    · exact (Cardinal.mk_le_of_injective encodeFormula_injective).trans
        (by rw [Cardinal.mk_list_eq_mk, htok])
    · rw [← mk_stage Rel Var]
      refine Cardinal.mk_le_of_injective (f := fun s ↦ Formula.all (.inr s) .bot) ?_
      intro s₁ s₂ h
      exact Sum.inr.inj (Formula.all.inj h).1
  exact Cardinal.eq.mp ((mk_stage Rel Var).trans hform.symm)

/-- Bijection enumerating all `HVar`-formulas along the regular well-ordered type `Stage`. -/
@[expose] noncomputable def enumFormula (Rel : ℕ+ → Type u) (Var : Type v) :
    Stage.{u, v} Rel Var ≃ Formula Rel (HVar.{u, v} Rel Var) :=
  Classical.choice (nonempty_stage_equiv_formula Rel Var)

end HenkinEnum

/-! ### Propositional & Quantifier Separation Lemmas in $\mathbf{ID}_3$ -/

section SeparationLemmas

variable {Rel : ℕ+ → Type u} {Var : Type*} [DecidableEq Var] [Infinite Var]

/-- Finite right-associated disjunction of a list of formulas (`[] ↦ ⊥`). -/
@[expose] def bigOr : List (Formula Rel Var) → Formula Rel Var
  | [] => .bot
  | [ψ] => ψ
  | ψ :: rest => .or ψ (bigOr rest)

/-- Finite right-associated conjunction of a list of formulas (`[] ↦ ⊤`). -/
@[expose] def bigAnd : List (Formula Rel Var) → Formula Rel Var
  | [] => Formula.top
  | [ψ] => ψ
  | ψ :: rest => .and ψ (bigAnd rest)

/-- Inductive closure of excluded middle `ψ ∨ ¬ψ` under universal quantification, valid at
node `1/2` of every constant-domain two-node Kripke model. -/
inductive LemAxiom (Rel : ℕ+ → Type u) (Var : Type*) : Formula Rel Var → Prop
  | em (ψ : Formula Rel Var) : LemAxiom Rel Var (.or ψ (.neg ψ))
  | all (x : Var) {φ : Formula Rel Var} : LemAxiom Rel Var φ → LemAxiom Rel Var (.all x φ)

/-- Set of universally closed excluded-middle instances valid at node `1/2`. -/
@[expose] def lemSet (Rel : ℕ+ → Type u) (Var : Type*) : Set (Formula Rel Var) :=
  {φ | LemAxiom Rel Var φ}

lemma lemSet.em {Rel : ℕ+ → Type u} {Var : Type*} (ψ : Formula Rel Var) :
    Formula.or ψ (.neg ψ) ∈ lemSet Rel Var :=
  LemAxiom.em ψ

private lemma lemAxiom_mapVars {Rel : ℕ+ → Type u} {Var : Type*} (σ : Var → Var)
    {φ : Formula Rel Var} (h : LemAxiom Rel Var φ) :
    LemAxiom Rel Var (φ.mapVars σ) := by
  induction h with
  | em ψ => exact LemAxiom.em (ψ.mapVars σ)
  | all x _ ih => exact LemAxiom.all (σ x) ih

private lemma lemAxiom_subst (x y : Var) :
    ∀ (n : ℕ) (φ : Formula Rel Var), φ.size ≤ n →
      LemAxiom Rel Var φ → LemAxiom Rel Var (φ.subst x y)
  | 0, φ, hsz, _ => by
      have := Formula.size_pos φ
      omega
  | n + 1, φ, hsz, h => by
      cases h with
      | em ψ =>
        rw [Formula.subst_or, Formula.subst_neg]
        exact LemAxiom.em (ψ.subst x y)
      | @all z θ hθ =>
        simp only [Formula.subst]
        split_ifs with h1 h2
        · exact LemAxiom.all z hθ
        · refine LemAxiom.all (freshVar ({x, y} ∪ θ.allVars)) ?_
          exact lemAxiom_subst x y n _
            (by rw [Formula.size_mapVars]; simp only [Formula.size] at hsz; omega)
            (lemAxiom_mapVars _ hθ)
        · exact LemAxiom.all z
            (lemAxiom_subst x y n θ (by simp only [Formula.size] at hsz; omega) hθ)

omit [Infinite Var] in
private lemma foldr_allVars_mem (L : List (Formula Rel Var)) {φ : Formula Rel Var} (hφ : φ ∈ L) :
    φ.allVars ⊆ L.foldr (fun χ acc ↦ χ.allVars ∪ acc) ∅ := by
  induction L with
  | nil => simp at hφ
  | cons χ L₀ ih =>
    rcases List.mem_cons.mp hφ with rfl | hφ'
    · exact Finset.subset_union_left
    · exact (ih hφ').trans Finset.subset_union_right

omit [Infinite Var] in
private lemma foldr_allVars_append_right (L₁ L₂ : List (Formula Rel Var)) {v : Var}
    (hv : v ∈ L₂.foldr (fun φ acc ↦ φ.allVars ∪ acc) ∅) :
    v ∈ (L₁ ++ L₂).foldr (fun φ acc ↦ φ.allVars ∪ acc) ∅ := by
  induction L₁ with
  | nil => exact hv
  | cons _ rest ih => exact Finset.mem_union_right _ ih

omit [Infinite Var] in
private lemma allVars_mapVars_subset (σ : Var → Var) (φ : Formula Rel Var) :
    (φ.mapVars σ).allVars ⊆ φ.allVars.image σ := by
  induction φ with
  | bot => simp
  | rel n r args =>
    intro v hv
    simp only [Formula.mapVars_rel, Formula.allVars_rel, Finset.mem_image, Finset.mem_univ,
      true_and] at hv ⊢
    rcases hv with ⟨i, rfl⟩
    exact ⟨args i, ⟨i, rfl⟩, rfl⟩
  | and α β ih₁ ih₂ =>
    simp only [Formula.mapVars_and, Formula.allVars_and, Finset.image_union]
    exact Finset.union_subset_union ih₁ ih₂
  | or α β ih₁ ih₂ =>
    simp only [Formula.mapVars_or, Formula.allVars_or, Finset.image_union]
    exact Finset.union_subset_union ih₁ ih₂
  | neg α ih => simpa using ih
  | dualNeg α ih => simpa using ih
  | all x α ih =>
    simp only [Formula.mapVars_all, Formula.allVars_all, Finset.image_insert]
    exact Finset.insert_subset_insert _ ih
  | ex x α ih =>
    simp only [Formula.mapVars_ex, Formula.allVars_ex, Finset.image_insert]
    exact Finset.insert_subset_insert _ ih

private lemma derives_top {Γ : Set (Formula Rel Var)} : Derives Γ Formula.top :=
  Derives.negIntro (Derives.hyp (Set.mem_insert _ _))

private lemma finDerives_neg_neg_lem (ψ : Formula Rel Var) :
    FinDerives ([] : List (Formula Rel Var)) (.neg (.neg (.or ψ (.neg ψ)))) := by
  refine .negIntro ?_
  have hψ : FinDerives [.neg (.or ψ (.neg ψ))] (.neg ψ) :=
    .negIntro (.negElim (.orIntroLeft (.hyp List.mem_cons_self))
      (.hyp (List.mem_cons_of_mem _ List.mem_cons_self)))
  exact .negElim (.orIntroRight hψ) (.hyp List.mem_cons_self)

private lemma finDerives_neg_neg_lemAxiom :
    ∀ (n : ℕ) (φ : Formula Rel Var), φ.size ≤ n →
      LemAxiom Rel Var φ → FinDerives ([] : List (Formula Rel Var)) (.neg (.neg φ))
  | 0, φ, hsz, _ => by
      have := Formula.size_pos φ
      omega
  | n + 1, φ, hsz, h => by
      cases h with
      | em ψ => exact finDerives_neg_neg_lem ψ
      | @all x θ hθ =>
        refine .doubleNegShift (.allIntro ∅ fun y _ ↦ ?_)
        rw [Formula.subst_neg, Formula.subst_neg]
        exact finDerives_neg_neg_lemAxiom n (θ.subst x y)
          (by rw [Formula.size_subst]; simp only [Formula.size] at hsz; omega)
          (lemAxiom_subst x y n θ (by simp only [Formula.size] at hsz; omega) hθ)

private lemma derives_neg_neg_lemAxiom {Γ : Set (Formula Rel Var)} {φ : Formula Rel Var}
    (h : LemAxiom Rel Var φ) : Derives Γ (.neg (.neg φ)) :=
  ⟨[], ⟨(fun _ hmem ↦ nomatch hmem), finDerives_neg_neg_lemAxiom φ.size φ le_rfl h⟩⟩

private lemma derives_neg_neg_and {Γ : Set (Formula Rel Var)} {α β : Formula Rel Var}
    (hα : Derives Γ (.neg (.neg α))) (hβ : Derives Γ (.neg (.neg β))) :
    Derives Γ (.neg (.neg (.and α β))) := by
  refine .negIntro ?_
  have h1 : Derives (insert (.neg (.and α β)) Γ) (.neg α) := by
    refine .negIntro ?_
    have h2 : Derives (insert α (insert (.neg (.and α β)) Γ)) (.neg β) :=
      .negIntro (.negElim
        (.andIntro (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
          (.hyp (Set.mem_insert _ _)))
        (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
    exact .negElim h2 (hβ.weaken fun _ h ↦
      Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ h))
  exact .negElim h1 (hα.weaken fun _ h ↦ Set.mem_insert_of_mem _ h)

private lemma derives_neg_neg_bigAnd_lem {Γ : Set (Formula Rel Var)} :
    ∀ {L : List (Formula Rel Var)}, (∀ φ ∈ L, φ ∈ lemSet Rel Var) →
      Derives Γ (.neg (.neg (bigAnd L)))
  | [], _ =>
      .negIntro (.negElim (derives_top.weaken (Set.subset_insert _ _))
        (.hyp (Set.mem_insert _ _)))
  | [φ], hL => derives_neg_neg_lemAxiom (hL φ List.mem_cons_self)
  | φ :: ψ :: rest, hL =>
      derives_neg_neg_and (derives_neg_neg_lemAxiom (hL φ List.mem_cons_self))
        (derives_neg_neg_bigAnd_lem (L := ψ :: rest) fun θ hθ ↦ hL θ (List.mem_cons_of_mem _ hθ))

private lemma derives_bigAnd_of_mem {Γ : Set (Formula Rel Var)} :
    ∀ {L : List (Formula Rel Var)}, (∀ φ ∈ L, Derives Γ φ) → Derives Γ (bigAnd L)
  | [], _ => derives_top
  | [φ], hL => hL φ List.mem_cons_self
  | φ :: ψ :: rest, hL =>
      .andIntro (hL φ List.mem_cons_self)
        (derives_bigAnd_of_mem (L := ψ :: rest) fun θ hθ ↦ hL θ (List.mem_cons_of_mem _ hθ))

private lemma derives_of_mem_bigAnd {Γ : Set (Formula Rel Var)} :
    ∀ {L : List (Formula Rel Var)}, Derives Γ (bigAnd L) → ∀ φ ∈ L, Derives Γ φ
  | [], _, _, hφ => nomatch hφ
  | [φ], hd, _, hφ => (List.mem_singleton.mp hφ) ▸ hd
  | φ :: ψ :: rest, hd, θ, hθ => by
      rcases List.mem_cons.mp hθ with rfl | hθ'
      · exact .andElimLeft hd
      · exact derives_of_mem_bigAnd (.andElimRight hd) θ hθ'

private lemma finDerives_subst_context
    (M : List (Formula Rel Var)) {C : List (Formula Rel Var)} {γ : Formula Rel Var} :
    (∀ ψ ∈ M, FinDerives C ψ) → FinDerives (M ++ C) γ → FinDerives C γ := by
  induction M with
  | nil =>
    intro _ hm
    simpa using hm
  | cons ψ M₀ ih =>
    intro hM hm
    refine ih (fun θ hθ ↦ hM θ (List.mem_cons_of_mem _ hθ)) ?_
    exact ((hM ψ List.mem_cons_self).weaken fun _ h ↦ List.mem_append_right _ h).cut hm

private lemma exists_list_finDerives_forall {Γ : Set (Formula Rel Var)} :
    ∀ {M : List (Formula Rel Var)}, (∀ ψ ∈ M, Derives Γ ψ) →
      ∃ C : List (Formula Rel Var), (∀ χ ∈ C, χ ∈ Γ) ∧ ∀ ψ ∈ M, FinDerives C ψ
  | [], _ => ⟨[], ⟨(fun _ h ↦ nomatch h), (fun _ h ↦ nomatch h)⟩⟩
  | ψ :: M₀, hM => by
    rcases hM ψ List.mem_cons_self with ⟨C₁, hC₁, hd₁⟩
    rcases exists_list_finDerives_forall (fun θ hθ ↦ hM θ (List.mem_cons_of_mem _ hθ)) with
      ⟨C₂, hC₂, hd₂⟩
    refine ⟨C₁ ++ C₂, ⟨fun χ hχ ↦ ?_, fun θ hθ ↦ ?_⟩⟩
    · rcases List.mem_append.mp hχ with h1 | h2
      · exact hC₁ χ h1
      · exact hC₂ χ h2
    · rcases List.mem_cons.mp hθ with rfl | hθ'
      · exact hd₁.weaken fun _ h ↦ List.mem_append_left _ h
      · exact (hd₂ θ hθ').weaken fun _ h ↦ List.mem_append_right _ h

private lemma derives_of_finDerives_forall {Γ : Set (Formula Rel Var)}
    {M : List (Formula Rel Var)} (hM : ∀ ψ ∈ M, Derives Γ ψ)
    {γ : Formula Rel Var} (hm : FinDerives M γ) : Derives Γ γ := by
  rcases exists_list_finDerives_forall hM with ⟨C, hC, hC_all⟩
  exact ⟨C, hC, finDerives_subst_context M hC_all (hm.weaken fun _ h ↦ List.mem_append_left _ h)⟩

private lemma derives_bot_of_union_lem {Φ : Set (Formula Rel Var)}
    (h : Derives (Φ ∪ lemSet Rel Var) .bot) : Derives Φ .bot := by
  classical
  rcases h with ⟨Δ, hΔ, hd⟩
  let L := Δ.filter (fun φ ↦ decide (φ ∉ Φ))
  have hL_lem : ∀ φ ∈ L, φ ∈ lemSet Rel Var := by
    intro φ hφ
    rw [List.mem_filter, decide_eq_true_eq] at hφ
    exact (hΔ φ hφ.1).resolve_left hφ.2
  have hΔ_to_and : Derives (insert (bigAnd L) Φ) .bot := by
    have hmem : ∀ φ ∈ Δ, Derives (insert (bigAnd L) Φ) φ := by
      intro φ hφ
      by_cases hφΦ : φ ∈ Φ
      · exact .hyp (Set.mem_insert_of_mem _ hφΦ)
      · have hφL : φ ∈ L := List.mem_filter.mpr ⟨hφ, decide_eq_true hφΦ⟩
        exact derives_of_mem_bigAnd (.hyp (Set.mem_insert _ _)) φ hφL
    exact derives_of_finDerives_forall hmem hd
  exact .negElim (.negIntro (α := bigAnd L) hΔ_to_and) (derives_neg_neg_bigAnd_lem hL_lem)

private lemma finDerives_lemAxiom_of_reg {Δ : List (Formula Rel Var)} {γ : Formula Rel Var}
    (hγ : FinDerives Δ γ) (hDγ : FinDerives Δ (.dualNeg γ)) :
    ∀ (n : ℕ) (φ : Formula Rel Var), φ.size ≤ n →
      LemAxiom Rel Var φ → FinDerives Δ φ
  | 0, φ, hsz, _ => by
      have := Formula.size_pos φ
      omega
  | n + 1, φ, hsz, hφ => by
      cases hφ with
      | em ψ => exact .reg hγ hDγ
      | @all x θ hθ =>
        refine .allIntro ∅ fun y _ ↦ ?_
        exact finDerives_lemAxiom_of_reg hγ hDγ n (θ.subst x y)
          (by rw [Formula.size_subst]; simp only [Formula.size] at hsz; omega)
          (lemAxiom_subst x y n θ (by simp only [Formula.size] at hsz; omega) hθ)

private lemma derives_bigAnd_lem_of_reg {Γ : Set (Formula Rel Var)} {γ : Formula Rel Var}
    (hγ : Derives Γ γ) (hDγ : Derives Γ (.dualNeg γ))
    {L : List (Formula Rel Var)} (hL : ∀ φ ∈ L, φ ∈ lemSet Rel Var) :
    Derives Γ (bigAnd L) := by
  rcases hγ with ⟨Δ₁, hΔ₁, hd₁⟩
  rcases hDγ with ⟨Δ₂, hΔ₂, hd₂⟩
  have hd₁' : FinDerives (Δ₁ ++ Δ₂) γ := hd₁.weaken fun _ h ↦ List.mem_append_left _ h
  have hd₂' : FinDerives (Δ₁ ++ Δ₂) (.dualNeg γ) := hd₂.weaken fun _ h ↦ List.mem_append_right _ h
  refine derives_bigAnd_of_mem fun φ hφ ↦ ⟨Δ₁ ++ Δ₂, fun χ hχ ↦ ?_,
    finDerives_lemAxiom_of_reg hd₁' hd₂' φ.size φ le_rfl (hL φ hφ)⟩
  rcases List.mem_append.mp hχ with h1 | h2
  · exact hΔ₁ χ h1
  · exact hΔ₂ χ h2

/-- Two-node refutation separation: if `Γ₀ ⊬ α₀`, either `Γ₀ ∪ lemSet` fails to derive `α₀`
(giving a `1/2`-world refutation) or `{¬Dγ | γ ∈ Γ₀} ∪ {Dα₀} ∪ lemSet` is consistent
(giving a `1`-world refutation). -/
theorem two_node_refutation_separation {Γ₀ : Set (Formula Rel Var)}
    {α₀ : Formula Rel Var} (hnot : ¬ Derives Γ₀ α₀) :
    ¬ Derives (Γ₀ ∪ lemSet Rel Var) α₀ ∨
    ¬ Derives (({φ | ∃ γ ∈ Γ₀, φ = .neg (.dualNeg γ)} ∪ {.dualNeg α₀}) ∪ lemSet Rel Var) .bot := by
  classical
  by_cases hhalf : ¬ Derives (Γ₀ ∪ lemSet Rel Var) α₀
  · exact Or.inl hhalf
  · push Not at hhalf
    right
    intro hone
    apply hnot
    have hone' := derives_bot_of_union_lem hone
    rcases hhalf with ⟨Δ₁, hΔ₁, hd₁⟩
    rcases hone' with ⟨Δ₂, hΔ₂, hd₂⟩
    let L_lem := Δ₁.filter (fun φ ↦ decide (φ ∉ Γ₀))
    have hL_lem : ∀ φ ∈ L_lem, φ ∈ lemSet Rel Var := by
      intro φ hφ
      rw [List.mem_filter, decide_eq_true_eq] at hφ
      exact (hΔ₁ φ hφ.1).resolve_left hφ.2
    have h_and_to_α : Derives (insert (bigAnd L_lem) Γ₀) α₀ := by
      have hΔ₁_sub : ∀ φ ∈ Δ₁, Derives (insert (bigAnd L_lem) Γ₀) φ := by
        intro φ hφ
        by_cases hφΓ : φ ∈ Γ₀
        · exact .hyp (Set.mem_insert_of_mem _ hφΓ)
        · exact derives_of_mem_bigAnd (.hyp (Set.mem_insert _ _)) φ
            (List.mem_filter.mpr ⟨hφ, decide_eq_true hφΓ⟩)
      exact derives_of_finDerives_forall hΔ₁_sub hd₁
    have hγ_ex : ∀ ψ ∈ Δ₂, ψ = .dualNeg α₀ ∨ ∃ γ ∈ Γ₀, ψ = .neg (.dualNeg γ) := by
      intro ψ hψ
      rcases hΔ₂ ψ hψ with ⟨γ, hγ, rfl⟩ | hα
      · exact Or.inr ⟨γ, hγ, rfl⟩
      · exact Or.inl (Set.mem_singleton_iff.mp hα)
    refine .orElim Derives.dualNegIntro (.hyp (Set.mem_insert _ _)) ?_
    have hbranch : ∀ (M C : List (Formula Rel Var)) (Γ' : Set (Formula Rel Var)),
        (∀ ψ ∈ M, ψ = .dualNeg α₀ ∨ ∃ γ ∈ Γ₀, ψ = .neg (.dualNeg γ)) →
        (∀ γ ∈ Γ₀, γ ∈ Γ') →
        .dualNeg α₀ ∈ Γ' →
        (∀ χ ∈ C, Derives Γ' χ) →
        FinDerives (M ++ C) .bot →
        Derives Γ' α₀ := by
      intro M
      induction M with
      | nil =>
        intro C Γ' _ _ _ hC hd
        exact .easq (derives_of_finDerives_forall hC hd)
      | cons ψ M₀ ih =>
        intro C Γ' hM hΓ₀ hDα hC hd
        have hM₀ : ∀ θ ∈ M₀, θ = .dualNeg α₀ ∨ ∃ γ ∈ Γ₀, θ = .neg (.dualNeg γ) :=
          fun θ hθ ↦ hM θ (List.mem_cons_of_mem _ hθ)
        have hd' : FinDerives (M₀ ++ (ψ :: C)) .bot :=
          hd.weaken fun φ hφ ↦ by
            rcases List.mem_append.mp hφ with h1 | h2
            · rcases List.mem_cons.mp h1 with rfl | h1'
              · exact List.mem_append_right _ List.mem_cons_self
              · exact List.mem_append_left _ h1'
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
        rcases hM ψ List.mem_cons_self with rfl | ⟨γ, hγ, rfl⟩
        · refine ih (.dualNeg α₀ :: C) Γ' hM₀ hΓ₀ hDα (fun χ hχ ↦ ?_) hd'
          rcases List.mem_cons.mp hχ with rfl | hχ'
          · exact .hyp hDα
          · exact hC χ hχ'
        · refine Derives.orElim (Derives.dualNegIntro (α := .dualNeg γ)) ?_ ?_
          · have hθ_reg : Derives (insert (.dualNeg γ) Γ') (bigAnd L_lem) :=
              derives_bigAnd_lem_of_reg
                (.hyp (Set.mem_insert_of_mem _ (hΓ₀ γ hγ)))
                (.hyp (Set.mem_insert _ _)) hL_lem
            exact hθ_reg.cut (h_and_to_α.weaken fun φ hφ ↦ by
              rcases Set.mem_insert_iff.mp hφ with rfl | hφ'
              · exact Set.mem_insert _ _
              · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hΓ₀ φ hφ')))
          · have hnegD : Derives (insert (.dualNeg (.dualNeg γ)) Γ') (.neg (.dualNeg γ)) :=
              derives_rule_cS' (.hyp (Set.mem_insert _ _))
            refine ih (.neg (.dualNeg γ) :: C) (insert (.dualNeg (.dualNeg γ)) Γ')
              hM₀ (fun δ hδ ↦ Set.mem_insert_of_mem _ (hΓ₀ δ hδ))
              (Set.mem_insert_of_mem _ hDα) (fun χ hχ ↦ ?_) hd'
            rcases List.mem_cons.mp hχ with rfl | hχ'
            · exact hnegD
            · exact (hC χ hχ').weaken (Set.subset_insert _ _)
    exact hbranch Δ₂ [] (insert (.dualNeg α₀) Γ₀) hγ_ex
      (fun γ hγ ↦ Set.mem_insert_of_mem _ hγ)
      (Set.mem_insert _ _)
      (fun _ h ↦ nomatch h)
      (by simpa using hd₂)

theorem derives_dualNeg_and_iff {Γ : Set (Formula Rel Var)} (α β : Formula Rel Var) :
    Derives Γ (.dualNeg (.and α β)) ↔ Derives Γ (.or (.dualNeg α) (.dualNeg β)) := by
  constructor
  · intro h
    have h0 : Derives (∅ : Set (Formula Rel Var))
        (.or (.and α β) (.or (.dualNeg α) (.dualNeg β))) := by
      refine .orElim (Derives.dualNegIntro (α := α)) ?_
        (.orIntroRight (.orIntroLeft (.hyp (Set.mem_insert _ _))))
      refine .orElim (Derives.dualNegIntro (α := β)) ?_
        (.orIntroRight (.orIntroRight (.hyp (Set.mem_insert _ _))))
      exact .orIntroLeft (.andIntro
        (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        (.hyp (Set.mem_insert _ _)))
    exact h.dualNegElim h0
  · intro h
    have hside₁ : Derives (∅ : Set (Formula Rel Var)) (.or α (.dualNeg (.and α β))) :=
      .orElim (Derives.dualNegIntro (α := .and α β))
        (.orIntroLeft (.andElimLeft (.hyp (Set.mem_insert _ _))))
        (.orIntroRight (.hyp (Set.mem_insert _ _)))
    have hside₂ : Derives (∅ : Set (Formula Rel Var)) (.or β (.dualNeg (.and α β))) :=
      .orElim (Derives.dualNegIntro (α := .and α β))
        (.orIntroLeft (.andElimRight (.hyp (Set.mem_insert _ _))))
        (.orIntroRight (.hyp (Set.mem_insert _ _)))
    refine .orElim h ?_ ?_
    · exact (Derives.hyp (Set.mem_insert _ _)).dualNegElim hside₁
    · exact (Derives.hyp (Set.mem_insert _ _)).dualNegElim hside₂

theorem derives_dualNeg_all_ex {Γ : Set (Formula Rel Var)} (x : Var) (ψ : Formula Rel Var)
    (h : Derives Γ (.dualNeg (.all x ψ))) :
    Derives Γ (.ex x (.dualNeg ψ)) := by
  have hx : x ∉ (Formula.ex x (.dualNeg ψ)).freeVars := by simp
  have h0 : FinDerives [] (.or (.all x ψ) (.ex x (.dualNeg ψ))) := by
    have hall : FinDerives [] (.all x (.or (.ex x (.dualNeg ψ)) ψ)) := by
      refine .allIntro ∅ fun y _ ↦ ?_
      rw [Formula.subst_or, Formula.subst_eq_self_of_notMem_freeVars y hx]
      refine .orElim (.dualNegIntro (α := ψ.subst x y))
        (.orIntroRight (.hyp List.mem_cons_self))
        (.orIntroLeft (.exIntro (α := .dualNeg ψ) (y := y)
          (by simpa [Formula.subst_dualNeg] using
            (.hyp List.mem_cons_self : FinDerives [(ψ.subst x y).dualNeg] (ψ.subst x y).dualNeg))))
    exact .orElim (.constDomain hx hall)
      (.orIntroRight (.hyp List.mem_cons_self))
      (.orIntroLeft (.hyp List.mem_cons_self))
  rcases h with ⟨Δ, hΔ, hd⟩
  exact ⟨Δ, hΔ, .dualNegElim hd h0⟩

end SeparationLemmas

/-! ### Single-Step Henkin–Hasenjaeger Consistency Preservation -/

section HenkinStep

variable {Rel : ℕ+ → Type u} {Var : Type*} [DecidableEq Var] [Infinite Var]

/-- Pairwise disjunctive consistency `(L, R)`: no finite disjunction of elements of `R` is
derivable from `L`. -/
@[expose] def IsPairConsistent (L R : Set (Formula Rel Var)) : Prop :=
  ∀ D : List (Formula Rel Var), (∀ ψ ∈ D, ψ ∈ R) → ¬ Derives L (bigOr D)

lemma isPairConsistent_singleton_iff {L : Set (Formula Rel Var)} {α : Formula Rel Var} :
    IsPairConsistent L {α} ↔ ¬ Derives L α := by
  refine ⟨fun h hd ↦ h [α] (fun _ hφ ↦ (List.mem_singleton.mp hφ) ▸ Set.mem_singleton _) hd, ?_⟩
  intro hnot D hD hd
  apply hnot
  induction D generalizing L with
  | nil => exact .easq hd
  | cons ψ rest ih =>
    rcases Set.mem_singleton_iff.mp (hD ψ List.mem_cons_self) with rfl
    cases rest with
    | nil => exact hd
    | cons χ rest' =>
      exact Derives.orElim (γ := ψ) hd (.hyp (Set.mem_insert _ _))
        (ih (fun hd' ↦ hnot (Derives.orElim (γ := ψ) hd (.hyp (Set.mem_insert _ _)) hd'))
          (fun θ hθ ↦ hD θ (List.mem_cons_of_mem _ hθ)) (.hyp (Set.mem_insert _ _)))

lemma isPairConsistent_empty_iff {L : Set (Formula Rel Var)} :
    IsPairConsistent L ∅ ↔ ¬ Derives L .bot := by
  refine ⟨fun h hd ↦ h [] (fun _ hφ ↦ nomatch hφ) hd, ?_⟩
  intro hnot D hD hd
  cases D with
  | nil => exact hnot hd
  | cons ψ _ => exact False.elim (hD ψ List.mem_cons_self)

private lemma derives_bigOr_of_mem {Γ : Set (Formula Rel Var)} :
    ∀ {D : List (Formula Rel Var)} {ψ : Formula Rel Var},
      ψ ∈ D → Derives Γ ψ → Derives Γ (bigOr D)
  | [], _, hψ, _ => nomatch hψ
  | [_], _, hψ, hd => (List.mem_singleton.mp hψ) ▸ hd
  | φ :: χ :: rest, ψ, hψ, hd => by
      rcases List.mem_cons.mp hψ with rfl | hψ'
      · exact .orIntroLeft hd
      · exact .orIntroRight (derives_bigOr_of_mem hψ' hd)

private lemma derives_bigOr_left_append {Γ : Set (Formula Rel Var)} :
    ∀ {D₁ D₂ : List (Formula Rel Var)},
      Derives Γ (bigOr D₁) → Derives Γ (bigOr (D₁ ++ D₂))
  | [], _, hd₁ => .easq hd₁
  | [φ], [], hd₁ => by simpa using hd₁
  | [φ], _ :: _, hd₁ => .orIntroLeft hd₁
  | φ :: χ :: rest, D₂, hd₁ => by
      simp only [List.cons_append, bigOr]
      exact Derives.orElim (γ := bigOr (φ :: (χ :: rest) ++ D₂)) hd₁
        (.orIntroLeft (.hyp (Set.mem_insert _ _)))
        (.orIntroRight (derives_bigOr_left_append (D₁ := χ :: rest) (.hyp (Set.mem_insert _ _))))

private lemma derives_bigOr_right_append {Γ : Set (Formula Rel Var)} :
    ∀ {D₁ D₂ : List (Formula Rel Var)},
      Derives Γ (bigOr D₂) → Derives Γ (bigOr (D₁ ++ D₂))
  | [], _, hd₂ => hd₂
  | [_], [], hd₂ => .easq hd₂
  | [_], _ :: _, hd₂ => .orIntroRight hd₂
  | _ :: χ :: rest, D₂, hd₂ => by
      simp only [List.cons_append, bigOr]
      exact Derives.orIntroRight (derives_bigOr_right_append (D₁ := χ :: rest) hd₂)

private lemma derives_or_bigOr_of_insert {Γ : Set (Formula Rel Var)}
    {φ : Formula Rel Var} {R : Set (Formula Rel Var)} :
    ∀ {D : List (Formula Rel Var)},
      (∀ ψ ∈ D, ψ ∈ insert φ R) →
      Derives Γ (bigOr D) →
      ∃ D' : List (Formula Rel Var), (∀ ψ ∈ D', ψ ∈ R) ∧ Derives Γ (.or φ (bigOr D'))
  | [], _, hd => ⟨[], ⟨(fun _ h ↦ nomatch h), Derives.orIntroRight hd⟩⟩
  | [ψ], hD, hd => by
      rcases Set.mem_insert_iff.mp (hD ψ List.mem_cons_self) with rfl | hψR
      · exact ⟨[], ⟨(fun _ h ↦ nomatch h), Derives.orIntroLeft hd⟩⟩
      · exact ⟨[ψ], ⟨(fun θ hθ ↦ (List.mem_singleton.mp hθ) ▸ hψR), Derives.orIntroRight hd⟩⟩
  | ψ :: χ :: rest, hD, hd => by
      rcases derives_or_bigOr_of_insert (φ := φ) (R := R)
        (fun θ hθ ↦ hD θ (List.mem_cons_of_mem _ hθ)) (.hyp (Set.mem_insert _ _)) with
        ⟨D', hD', hor'⟩
      rcases Set.mem_insert_iff.mp (hD ψ List.mem_cons_self) with rfl | hψR
      · refine ⟨D', ⟨hD', Derives.orElim (γ := .or ψ (bigOr D')) hd
          (.orIntroLeft (.hyp (Set.mem_insert _ _))) hor'⟩⟩
      · refine ⟨ψ :: D', ⟨(fun θ hθ ↦ ?_), Derives.orElim (γ := .or φ (bigOr (ψ :: D'))) hd
          (.orIntroRight (derives_bigOr_of_mem (D := ψ :: D') List.mem_cons_self
            (.hyp (Set.mem_insert _ _))))
          (Derives.orElim (γ := .or φ (bigOr (ψ :: D'))) hor'
            (.orIntroLeft (.hyp (Set.mem_insert _ _)))
            (.orIntroRight (derives_bigOr_right_append (D₁ := [ψ])
              (.hyp (Set.mem_insert _ _)))))⟩⟩
        rcases List.mem_cons.mp hθ with rfl | hθ'
        · exact hψR
        · exact hD' θ hθ'

lemma isPairConsistent_step_right {L R : Set (Formula Rel Var)} {φ : Formula Rel Var}
    (hcons : IsPairConsistent L R) (hnot : ¬ IsPairConsistent (insert φ L) R) :
    IsPairConsistent L (insert φ R) := by
  intro D hD hd
  rcases derives_or_bigOr_of_insert hD hd with ⟨D₂, hD₂, hor⟩
  unfold IsPairConsistent at hnot
  push Not at hnot
  rcases hnot with ⟨D₁, hD₁, hd₁⟩
  apply hcons (D₁ ++ D₂)
  · intro ψ hψ
    rcases List.mem_append.mp hψ with hψ | hψ
    · exact hD₁ ψ hψ
    · exact hD₂ ψ hψ
  · exact Derives.orElim (γ := bigOr (D₁ ++ D₂)) hor
      (derives_bigOr_left_append hd₁)
      (derives_bigOr_right_append (D₁ := D₁) (.hyp (Set.mem_insert _ _)))

omit [Infinite Var] in
private lemma notMem_bigOr_allVars {D : List (Formula Rel Var)} {w : Var}
    (hw : ∀ ψ ∈ D, w ∉ ψ.allVars) : w ∉ (bigOr D).allVars := by
  induction D with
  | nil => simp [bigOr]
  | cons ψ rest ih =>
    cases rest with
    | nil => simpa [bigOr] using hw ψ List.mem_cons_self
    | cons χ rest' =>
      simp only [bigOr, Formula.allVars_or, Finset.mem_union, not_or]
      exact ⟨hw ψ List.mem_cons_self, ih fun θ hθ ↦ hw θ (List.mem_cons_of_mem _ hθ)⟩

private lemma mapVars_swap_subst_eq (ψ : Formula Rel Var) (x w y : Var)
    (hw : w ∉ insert x ψ.allVars) (hy : y ∉ insert x ψ.allVars) :
    (ψ.subst x w).mapVars (Equiv.swap w y) = ψ.subst x y := by
  have hxw : x ≠ w := fun h ↦ hw (by simp [h])
  have hxy : x ≠ y := fun h ↦ hy (by simp [h])
  have hwψ : w ∉ ψ.allVars := fun h ↦ hw (by simp [h])
  have hyψ : y ∉ ψ.allVars := fun h ↦ hy (by simp [h])
  have hψ_id : ψ.mapVars (Equiv.swap w y) = ψ := by
    refine (Formula.mapVars_congr_allVars fun v hv ↦ ?_).trans (Formula.mapVars_id ψ)
    exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hwψ (h ▸ hv)) (fun h ↦ hyψ (h ▸ hv))
  induction ψ using Formula.subst.induct (Rel := Rel) x w with
  | case1 => simp
  | case2 n r args =>
    simp only [Formula.subst_rel, Formula.mapVars_rel]
    congr 1; funext i
    by_cases hix : args i = x
    · simp [hix, Equiv.swap_apply_left]
    · have hiw : args i ≠ w := fun h ↦ hwψ (by simp [← h])
      have hiy : args i ≠ y := fun h ↦ hyψ (by simp [← h])
      simp [hix, Equiv.swap_apply_of_ne_of_ne hiw hiy]
  | case3 α β h₁ h₂ =>
    simp only [Formula.allVars_and, Finset.mem_insert, Finset.mem_union, not_or] at hw hy
    simp [h₁ (by simp [hw]) (by simp [hy]) (by simp [hw]) (by simp [hy])
      (by refine (Formula.mapVars_congr_allVars fun v hv ↦ ?_).trans (Formula.mapVars_id _);
          exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hw.2.1 (h ▸ hv)) (fun h ↦ hy.2.1 (h ▸ hv))),
      h₂ (by simp [hw]) (by simp [hy]) (by simp [hw]) (by simp [hy])
      (by refine (Formula.mapVars_congr_allVars fun v hv ↦ ?_).trans (Formula.mapVars_id _);
          exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hw.2.2 (h ▸ hv)) (fun h ↦ hy.2.2 (h ▸ hv)))]
  | case4 α β h₁ h₂ =>
    simp only [Formula.allVars_or, Finset.mem_insert, Finset.mem_union, not_or] at hw hy
    simp [h₁ (by simp [hw]) (by simp [hy]) (by simp [hw]) (by simp [hy])
      (by refine (Formula.mapVars_congr_allVars fun v hv ↦ ?_).trans (Formula.mapVars_id _);
          exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hw.2.1 (h ▸ hv)) (fun h ↦ hy.2.1 (h ▸ hv))),
      h₂ (by simp [hw]) (by simp [hy]) (by simp [hw]) (by simp [hy])
      (by refine (Formula.mapVars_congr_allVars fun v hv ↦ ?_).trans (Formula.mapVars_id _);
          exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hw.2.2 (h ▸ hv)) (fun h ↦ hy.2.2 (h ▸ hv)))]
  | case5 α h =>
    simp only [Formula.allVars_neg] at hw hy
    simp [h hw hy hwψ hyψ (by simpa using hψ_id)]
  | case6 α h =>
    simp only [Formula.allVars_dualNeg] at hw hy
    simp [h hw hy hwψ hyψ (by simpa using hψ_id)]
  | case7 α =>
    simp only [Formula.allVars_all, Finset.mem_insert, not_or] at hw hy
    have hα_id : α.mapVars (Equiv.swap w y) = α := by
      refine (Formula.mapVars_congr_allVars fun v hv ↦ ?_).trans (Formula.mapVars_id α)
      exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hw.2.2 (h ▸ hv)) (fun h ↦ hy.2.2 (h ▸ hv))
    simp [Formula.subst, Equiv.swap_apply_of_ne_of_ne hxw hxy, hα_id]
  | case8 z α _ hxw_eq _ _ =>
    exfalso; exact hw (by simp [hxw_eq.1])
  | case9 z α hzx hzw_ne h =>
    simp only [Formula.allVars_all, Finset.mem_insert, not_or] at hw hy
    have hzy_ne : ¬(z = y ∧ x ∈ α.freeVars) := fun hm ↦ hy.2.1 hm.1.symm
    have hα_id : α.mapVars (Equiv.swap w y) = α := by
      refine (Formula.mapVars_congr_allVars fun v hv ↦ ?_).trans (Formula.mapVars_id α)
      exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hw.2.2 (h ▸ hv)) (fun h ↦ hy.2.2 (h ▸ hv))
    simp only [Formula.subst, ite_eq_right hzx, ite_eq_right hzw_ne, ite_eq_right hzy_ne,
      Formula.mapVars_all, Equiv.swap_apply_of_ne_of_ne (Ne.symm hw.2.1) (Ne.symm hy.2.1)]
    exact congrArg (Formula.all z)
      (h (by simp [hw.1, hw.2.2]) (by simp [hy.1, hy.2.2]) hw.2.2 hy.2.2 hα_id)
  | case10 α =>
    simp only [Formula.allVars_ex, Finset.mem_insert, not_or] at hw hy
    have hα_id : α.mapVars (Equiv.swap w y) = α := by
      refine (Formula.mapVars_congr_allVars fun v hv ↦ ?_).trans (Formula.mapVars_id α)
      exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hw.2.2 (h ▸ hv)) (fun h ↦ hy.2.2 (h ▸ hv))
    simp [Formula.subst, Equiv.swap_apply_of_ne_of_ne hxw hxy, hα_id]
  | case11 z α _ hxw_eq _ _ =>
    exfalso; exact hw (by simp [hxw_eq.1])
  | case12 z α hzx hzw_ne h =>
    simp only [Formula.allVars_ex, Finset.mem_insert, not_or] at hw hy
    have hzy_ne : ¬(z = y ∧ x ∈ α.freeVars) := fun hm ↦ hy.2.1 hm.1.symm
    have hα_id : α.mapVars (Equiv.swap w y) = α := by
      refine (Formula.mapVars_congr_allVars fun v hv ↦ ?_).trans (Formula.mapVars_id α)
      exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hw.2.2 (h ▸ hv)) (fun h ↦ hy.2.2 (h ▸ hv))
    simp only [Formula.subst, ite_eq_right hzx, ite_eq_right hzw_ne, ite_eq_right hzy_ne,
      Formula.mapVars_ex, Equiv.swap_apply_of_ne_of_ne (Ne.symm hw.2.1) (Ne.symm hy.2.1)]
    exact congrArg (Formula.ex z)
      (h (by simp [hw.1, hw.2.2]) (by simp [hy.1, hy.2.2]) hw.2.2 hy.2.2 hα_id)

private noncomputable def lemClosureList (Δ_lem : List (Formula Rel Var)) (w y₀ : Var) :
    List (Formula Rel Var) :=
  (Δ_lem.map (·.mapVars (Equiv.swap w y₀))).map (Formula.all y₀)

omit [Infinite Var] in
private lemma lemClosureList_mem_lemSet {Δ_lem : List (Formula Rel Var)}
    (hΔ_lem : ∀ φ ∈ Δ_lem, φ ∈ lemSet Rel Var) (w y₀ : Var) :
    ∀ θ ∈ lemClosureList Δ_lem w y₀, θ ∈ lemSet Rel Var := by
  intro θ hθ
  rcases List.mem_map.mp hθ with ⟨ψ, hψ, rfl⟩
  rcases List.mem_map.mp hψ with ⟨φ, hφ, rfl⟩
  exact LemAxiom.all y₀ (lemAxiom_mapVars (Equiv.swap w y₀) (hΔ_lem φ hφ))

omit [Infinite Var] in
private lemma lemClosureList_map_swap {Δ_lem : List (Formula Rel Var)} {w y₀ z : Var}
    (hy₀w : y₀ ≠ w)
    (hy₀ : y₀ ∉ Δ_lem.foldr (fun φ acc ↦ φ.allVars ∪ acc) ∅)
    (hz₀ : z ≠ y₀)
    (hz : z ∉ Δ_lem.foldr (fun φ acc ↦ φ.allVars ∪ acc) ∅) :
    (lemClosureList Δ_lem w y₀).map (·.mapVars (Equiv.swap w z)) =
      lemClosureList Δ_lem w y₀ := by
  simp only [lemClosureList, List.map_map]
  refine List.map_congr_left fun φ hφ ↦ ?_
  have hy₀φ : y₀ ∉ φ.allVars := fun h ↦ hy₀ (foldr_allVars_mem Δ_lem hφ h)
  have hzφ : z ∉ φ.allVars := fun h ↦ hz (foldr_allVars_mem Δ_lem hφ h)
  simp only [Function.comp_def, Formula.mapVars_all,
    Equiv.swap_apply_of_ne_of_ne hy₀w (Ne.symm hz₀)]
  congr 1
  refine (Formula.mapVars_congr_allVars fun v hv ↦ ?_).trans (Formula.mapVars_id _)
  rcases Finset.mem_image.mp (allVars_mapVars_subset (Equiv.swap w y₀) φ hv) with ⟨u, hu, rfl⟩
  have huy₀ : u ≠ y₀ := fun h ↦ hy₀φ (h ▸ hu)
  have huz : u ≠ z := fun h ↦ hzφ (h ▸ hu)
  by_cases huw : u = w
  · subst huw; simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hy₀w (Ne.symm hz₀)]
  · simp [Equiv.swap_apply_of_ne_of_ne huw huy₀, Equiv.swap_apply_of_ne_of_ne huw huz]

private lemma lemClosureList_finDerives_lem {Δ_lem : List (Formula Rel Var)} {w y₀ z : Var}
    (hy₀w : y₀ ≠ w)
    (hy₀ : y₀ ∉ Δ_lem.foldr (fun φ acc ↦ φ.allVars ∪ acc) ∅)
    (hz₀ : z ≠ y₀)
    (hz : z ∉ Δ_lem.foldr (fun φ acc ↦ φ.allVars ∪ acc) ∅)
    {φ : Formula Rel Var} (hφ : φ ∈ Δ_lem) :
    FinDerives (lemClosureList Δ_lem w y₀) (φ.mapVars (Equiv.swap w z)) := by
  have hy₀φ : y₀ ∉ φ.allVars := fun h ↦ hy₀ (foldr_allVars_mem Δ_lem hφ h)
  have hzφ : z ∉ φ.allVars := fun h ↦ hz (foldr_allVars_mem Δ_lem hφ h)
  let θ := φ.mapVars (Equiv.swap w y₀)
  have hmem : Formula.all y₀ θ ∈ lemClosureList Δ_lem w y₀ :=
    List.mem_map.mpr ⟨θ, List.mem_map.mpr ⟨φ, hφ, rfl⟩, rfl⟩
  have hzθ : z ∉ insert y₀ θ.allVars := by
    simp only [Finset.mem_insert, not_or]
    refine ⟨hz₀, fun hm ↦ ?_⟩
    rcases Finset.mem_image.mp (allVars_mapVars_subset (Equiv.swap w y₀) φ hm) with ⟨u, hu, hu_eq⟩
    have huy₀ : u ≠ y₀ := fun h ↦ hy₀φ (h ▸ hu)
    have huz : u ≠ z := fun h ↦ hzφ (h ▸ hu)
    by_cases huw : u = w
    · subst huw; rw [Equiv.swap_apply_left] at hu_eq; exact hz₀ hu_eq.symm
    · rw [Equiv.swap_apply_of_ne_of_ne huw huy₀] at hu_eq; exact huz hu_eq
  have h1 : FinDerives (lemClosureList Δ_lem w y₀) (θ.subst y₀ z) :=
    .allElim (.hyp hmem)
  have h2 := (finDerives_mapVars_swap_iff_subst θ.size θ le_rfl y₀ z hzθ).2
  have h3 : θ.mapVars (Equiv.swap y₀ z) = φ.mapVars (Equiv.swap w z) := by
    dsimp [θ]
    rw [Formula.mapVars_comp]
    refine Formula.mapVars_congr_allVars fun u hu ↦ ?_
    have huy₀ : u ≠ y₀ := fun h ↦ hy₀φ (h ▸ hu)
    have huz : u ≠ z := fun h ↦ hzφ (h ▸ hu)
    by_cases huw : u = w
    · subst huw; simp [Equiv.swap_apply_left]
    · simp [Equiv.swap_apply_of_ne_of_ne huw huy₀, Equiv.swap_apply_of_ne_of_ne huy₀ huz,
        Equiv.swap_apply_of_ne_of_ne huw huz]
  rw [h3] at h2
  exact h1.cut (h2.weaken fun χ hχ ↦ (List.mem_singleton.mp hχ) ▸ List.mem_cons_self)

private lemma finDerives_cut_list :
    ∀ (Δ₁ : List (Formula Rel Var)) {Δ₂ : List (Formula Rel Var)} {γ : Formula Rel Var},
      (∀ φ ∈ Δ₁, FinDerives Δ₂ φ) → FinDerives (Δ₁ ++ Δ₂) γ → FinDerives Δ₂ γ
  | [], _, _, _, hd => hd
  | φ :: rest, Δ₂, _, hall, hd =>
    have hφ_rest : FinDerives (rest ++ Δ₂) φ :=
      (hall φ List.mem_cons_self).weaken fun _ h ↦ List.mem_append_right _ h
    finDerives_cut_list rest (fun θ hθ ↦ hall θ (List.mem_cons_of_mem _ hθ)) (hφ_rest.cut hd)

private lemma finDerives_bigOr_cons_of_or {Δ : List (Formula Rel Var)} {φ : Formula Rel Var}
    {D' : List (Formula Rel Var)} (h : FinDerives Δ (.or φ (bigOr D'))) :
    FinDerives Δ (bigOr (φ :: D')) := by
  cases D' with
  | nil => exact .orElim h (.hyp List.mem_cons_self) (.easq (.hyp List.mem_cons_self))
  | cons _ _ => exact h

lemma isPairConsistent_step_ex_lem {L R : Set (Formula Rel Var)} {x w : Var}
    {ψ : Formula Rel Var}
    (hcons : IsPairConsistent ((insert (.ex x ψ) L) ∪ lemSet Rel Var) R)
    (hwL : ∀ φ ∈ L, w ∉ φ.allVars) (hwR : ∀ φ ∈ R, w ∉ φ.allVars)
    (hwψ : w ∉ insert x ψ.allVars) :
    IsPairConsistent ((insert (ψ.subst x w) (insert (.ex x ψ) L)) ∪ lemSet Rel Var) R := by
  classical
  intro D hD hd
  have hwD : w ∉ (bigOr D).allVars := notMem_bigOr_allVars fun φ hφ ↦ hwR φ (hD φ hφ)
  rcases hd with ⟨Δ, hΔ, hd⟩
  let Δ_lem := Δ.filter (fun φ ↦ decide (φ ∉ insert (ψ.subst x w) (insert (.ex x ψ) L)))
  let Δ' := (Δ.filter (fun φ ↦ decide (φ ∈ insert (ψ.subst x w) (insert (.ex x ψ) L)))).filter
    (fun φ ↦ decide (φ ≠ ψ.subst x w))
  have hΔ_lem : ∀ φ ∈ Δ_lem, φ ∈ lemSet Rel Var := by
    intro φ hφ
    rw [List.mem_filter, decide_eq_true_eq] at hφ
    exact (hΔ φ hφ.1).resolve_left hφ.2
  have hΔ'_sub : ∀ φ ∈ Δ', φ ∈ insert (.ex x ψ) L := by
    intro φ hφ
    rw [List.mem_filter, decide_eq_true_eq, List.mem_filter, decide_eq_true_eq] at hφ
    exact (Set.mem_insert_iff.mp hφ.1.2).resolve_left hφ.2
  have hwΔ' : ∀ φ ∈ Δ', w ∉ φ.allVars := by
    intro φ hφ
    rcases Set.mem_insert_iff.mp (hΔ'_sub φ hφ) with rfl | hφL
    · simpa using hwψ
    · exact hwL φ hφL
  have hd' : FinDerives (ψ.subst x w :: (Δ' ++ Δ_lem)) (bigOr D) := by
    refine hd.weaken fun φ hφ ↦ ?_
    by_cases hφin : φ ∈ insert (ψ.subst x w) (insert (.ex x ψ) L)
    · by_cases hφw : φ = ψ.subst x w
      · subst hφw; exact List.mem_cons_self
      · refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
        rw [List.mem_filter, decide_eq_true_eq, List.mem_filter, decide_eq_true_eq]
        exact ⟨⟨hφ, hφin⟩, hφw⟩
    · refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
      rw [List.mem_filter, decide_eq_true_eq]
      exact ⟨hφ, hφin⟩
  let S₀ : Finset Var :=
    {w, x} ∪ ψ.allVars ∪ (bigOr D).allVars ∪
      (Δ' ++ Δ_lem).foldr (fun φ acc ↦ φ.allVars ∪ acc) ∅
  let y₀ : Var := freshVar S₀
  have hy₀ : y₀ ∉ S₀ := freshVar_notMem _
  have hy₀w : y₀ ≠ w := fun h ↦ hy₀ (by simp [S₀, h])
  have hy₀_lem : y₀ ∉ Δ_lem.foldr (fun φ acc ↦ φ.allVars ∪ acc) ∅ := fun h ↦ hy₀ (by
    simp only [S₀, Finset.mem_union]
    exact Or.inr (foldr_allVars_append_right Δ' Δ_lem h))
  let U := lemClosureList Δ_lem w y₀
  let S : Finset Var := insert y₀ S₀
  have hex : FinDerives (.ex x ψ :: (Δ' ++ U)) (bigOr D) := by
    refine .exElim S (.hyp List.mem_cons_self) fun z hz ↦ ?_
    have hzy₀ : z ≠ y₀ := fun h ↦ hz (by simp [S, h])
    have hzS₀ : z ∉ S₀ := fun h ↦ hz (by simp [S, h])
    have hzw : z ≠ w := fun h ↦ hzS₀ (by simp [S₀, h])
    have hzψ : z ∉ insert x ψ.allVars := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun h ↦ hzS₀ (by simp [S₀, h]), fun h ↦ hzS₀ (by simp [S₀, h])⟩
    have hz_lem : z ∉ Δ_lem.foldr (fun φ acc ↦ φ.allVars ∪ acc) ∅ := fun h ↦ hzS₀ (by
      simp only [S₀, Finset.mem_union]
      exact Or.inr (foldr_allVars_append_right Δ' Δ_lem h))
    have hΔ'_swap : Δ'.map (·.mapVars (Equiv.swap w z)) = Δ' := by
      refine (List.map_congr_left fun φ hφ ↦ ?_).trans (List.map_id Δ')
      refine (Formula.mapVars_congr_allVars fun v hv ↦ ?_).trans (Formula.mapVars_id φ)
      exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hwΔ' φ hφ (h ▸ hv))
        (fun h ↦ hzS₀ (by
          simp only [S₀, Finset.mem_union]
          exact Or.inr (h ▸ foldr_allVars_mem (Δ' ++ Δ_lem)
            (List.mem_append_left _ hφ) hv)))
    have hD_swap : (bigOr D).mapVars (Equiv.swap w z) = bigOr D := by
      refine (Formula.mapVars_congr_allVars fun v hv ↦ ?_).trans (Formula.mapVars_id _)
      exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hwD (h ▸ hv))
        (fun h ↦ hzS₀ (by simp [S₀, h ▸ hv]))
    have hmap := hd'.mapVarsEquiv (Equiv.swap w z)
    simp only [List.map_cons, List.map_append, hΔ'_swap, hD_swap] at hmap
    rw [mapVars_swap_subst_eq ψ x w z hwψ hzψ] at hmap
    have hshift : FinDerives (Δ_lem.map (·.mapVars (Equiv.swap w z)) ++
        (ψ.subst x z :: (.ex x ψ :: (Δ' ++ U)))) (bigOr D) :=
      hmap.weaken fun φ hφ ↦ by
        rcases List.mem_cons.mp hφ with rfl | hφ'
        · exact List.mem_append_right _ List.mem_cons_self
        · rcases List.mem_append.mp hφ' with h1 | h2
          · exact List.mem_append_right _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ h1)))
          · exact List.mem_append_left _ h2
    refine finDerives_cut_list (Δ_lem.map (·.mapVars (Equiv.swap w z))) (fun θ hθ ↦ ?_) hshift
    rcases List.mem_map.mp hθ with ⟨φ, hφ, rfl⟩
    exact (lemClosureList_finDerives_lem hy₀w hy₀_lem hzy₀ hz_lem hφ).weaken fun χ hχ ↦
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hχ))
  refine hcons D hD ⟨.ex x ψ :: (Δ' ++ U), fun φ hφ ↦ ?_, hex⟩
  rcases List.mem_cons.mp hφ with rfl | hφ'
  · exact Or.inl (Set.mem_insert _ _)
  · rcases List.mem_append.mp hφ' with h1 | h2
    · exact Or.inl (hΔ'_sub φ h1)
    · exact Or.inr (lemClosureList_mem_lemSet hΔ_lem w y₀ φ h2)

lemma isPairConsistent_step_dualNeg_all_lem {L R : Set (Formula Rel Var)} {x w : Var}
    {ψ : Formula Rel Var}
    (hcons : IsPairConsistent ((insert (.dualNeg (.all x ψ)) L) ∪ lemSet Rel Var) R)
    (hwL : ∀ φ ∈ L, w ∉ φ.allVars) (hwR : ∀ φ ∈ R, w ∉ φ.allVars)
    (hwψ : w ∉ insert x ψ.allVars) :
    IsPairConsistent
      ((insert (.dualNeg (ψ.subst x w)) (insert (.dualNeg (.all x ψ)) L)) ∪ lemSet Rel Var) R := by
  intro D hD hd
  have hcons_ex :
      IsPairConsistent ((insert (.ex x (.dualNeg ψ)) (insert (.dualNeg (.all x ψ)) L)) ∪
        lemSet Rel Var) R := by
    intro D' hD' hd'
    apply hcons D' hD'
    have hd'' : Derives (insert (.ex x (.dualNeg ψ))
        ((insert (.dualNeg (.all x ψ)) L) ∪ lemSet Rel Var)) (bigOr D') := by
      rwa [← Set.insert_union]
    exact (derives_dualNeg_all_ex x ψ (.hyp (Or.inl (Set.mem_insert _ _)))).cut hd''
  have hwL' : ∀ φ ∈ insert (.dualNeg (.all x ψ)) L, w ∉ φ.allVars := by
    intro φ hφ
    rcases Set.mem_insert_iff.mp hφ with rfl | hφL
    · simpa using hwψ
    · exact hwL φ hφL
  have hstep := isPairConsistent_step_ex_lem (x := x) (w := w) (ψ := .dualNeg ψ)
    hcons_ex hwL' hwR (by simpa using hwψ)
  rw [Formula.subst_dualNeg] at hstep
  apply hstep D hD
  exact hd.weaken fun φ hφ ↦ by
    rcases hφ with h1 | h2
    · rcases Set.mem_insert_iff.mp h1 with rfl | h1'
      · exact Or.inl (Set.mem_insert _ _)
      · exact Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ h1'))
    · exact Or.inr h2

lemma isPairConsistent_step_all_lem {L R : Set (Formula Rel Var)} {x w : Var}
    {ψ : Formula Rel Var}
    (hcons : IsPairConsistent (L ∪ lemSet Rel Var) (insert (.all x ψ) R))
    (hwL : ∀ φ ∈ L, w ∉ φ.allVars) (hwR : ∀ φ ∈ R, w ∉ φ.allVars)
    (hwψ : w ∉ insert x ψ.allVars) :
    IsPairConsistent (L ∪ lemSet Rel Var) (insert (ψ.subst x w) (insert (.all x ψ) R)) := by
  classical
  intro D hD hd
  rcases derives_or_bigOr_of_insert (φ := ψ.subst x w) (R := insert (.all x ψ) R)
    hD hd with ⟨D', hD', ⟨Δ, hΔ, hfin⟩⟩
  have hwD' : w ∉ (bigOr D').allVars := notMem_bigOr_allVars fun φ hφ ↦ by
    rcases Set.mem_insert_iff.mp (hD' φ hφ) with rfl | hφR
    · simpa using hwψ
    · exact hwR φ hφR
  let Δ_L := Δ.filter (fun φ ↦ decide (φ ∈ L))
  let Δ_lem := Δ.filter (fun φ ↦ decide (φ ∉ L))
  have hwΔ : ∀ φ ∈ Δ_L, w ∉ φ.allVars := fun φ hφ ↦ by
    rw [List.mem_filter, decide_eq_true_eq] at hφ
    exact hwL φ hφ.2
  have hΔ_lem : ∀ φ ∈ Δ_lem, φ ∈ lemSet Rel Var := fun φ hφ ↦ by
    rw [List.mem_filter, decide_eq_true_eq] at hφ
    exact (hΔ φ hφ.1).resolve_left hφ.2
  have hfin' : FinDerives (Δ_L ++ Δ_lem) (.or (ψ.subst x w) (bigOr D')) := by
    refine hfin.weaken fun φ hφ ↦ ?_
    by_cases hφL : φ ∈ L
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hφ, decide_eq_true hφL⟩)
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hφ, decide_eq_true hφL⟩)
  let z : Var := freshVar ({w, x} ∪ ψ.allVars ∪ (bigOr D').allVars)
  have hz : z ∉ ({w, x} ∪ ψ.allVars ∪ (bigOr D').allVars) := freshVar_notMem _
  have hzx : z ≠ x := fun h ↦ hz (by simp [h])
  have hzψ : z ∉ ψ.allVars := fun h ↦ hz (by simp [h])
  have hzD' : z ∉ (bigOr D').freeVars := fun h ↦ hz (by
    simp [Formula.freeVars_subset_allVars _ h])
  let S₀ : Finset Var :=
    {w, x, z} ∪ ψ.allVars ∪ (bigOr D').allVars ∪
      (Δ_L ++ Δ_lem).foldr (fun φ acc ↦ φ.allVars ∪ acc) ∅
  let y₀ : Var := freshVar S₀
  have hy₀ : y₀ ∉ S₀ := freshVar_notMem _
  have hy₀w : y₀ ≠ w := fun h ↦ hy₀ (by simp [S₀, h])
  have hy₀_lem : y₀ ∉ Δ_lem.foldr (fun φ acc ↦ φ.allVars ∪ acc) ∅ := fun h ↦ hy₀ (by
    simp only [S₀, Finset.mem_union]
    exact Or.inr (foldr_allVars_append_right Δ_L Δ_lem h))
  let U := lemClosureList Δ_lem w y₀
  let S : Finset Var := insert y₀ S₀
  have hall_z : FinDerives (Δ_L ++ U)
      (.all z (.or (bigOr D') (ψ.mapVars (Equiv.swap x z)))) := by
    refine .allIntro S fun y hy ↦ ?_
    have hyy₀ : y ≠ y₀ := fun h ↦ hy (by simp [S, h])
    have hyS₀ : y ∉ S₀ := fun h ↦ hy (by simp [S, h])
    have hyw : y ≠ w := fun h ↦ hyS₀ (by simp [S₀, h])
    have hyz : y ≠ z := fun h ↦ hyS₀ (by simp [S₀, h])
    have hyx : y ≠ x := fun h ↦ hyS₀ (by simp [S₀, h])
    have hyψ_mem : y ∉ ψ.allVars := fun h ↦ hyS₀ (by simp [S₀, h])
    have hyψ : y ∉ insert x ψ.allVars := by simp [hyx, hyψ_mem]
    have hy_lem : y ∉ Δ_lem.foldr (fun φ acc ↦ φ.allVars ∪ acc) ∅ := fun h ↦ hyS₀ (by
      simp only [S₀, Finset.mem_union]
      exact Or.inr (foldr_allVars_append_right Δ_L Δ_lem h))
    have hΔ_swap : Δ_L.map (·.mapVars (Equiv.swap w y)) = Δ_L := by
      refine (List.map_congr_left fun φ hφ ↦ ?_).trans (List.map_id Δ_L)
      refine (Formula.mapVars_congr_allVars fun v hv ↦ ?_).trans (Formula.mapVars_id φ)
      exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hwΔ φ hφ (h ▸ hv))
        (fun h ↦ hyS₀ (by
          simp only [S₀, Finset.mem_union]
          exact Or.inr (h ▸ foldr_allVars_mem (Δ_L ++ Δ_lem)
            (List.mem_append_left _ hφ) hv)))
    have hD'_swap : (bigOr D').mapVars (Equiv.swap w y) = bigOr D' := by
      refine (Formula.mapVars_congr_allVars fun v hv ↦ ?_).trans (Formula.mapVars_id _)
      exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hwD' (h ▸ hv))
        (fun h ↦ hyS₀ (by simp [S₀, h ▸ hv]))
    have hmap := hfin'.mapVarsEquiv (Equiv.swap w y)
    simp only [List.map_append, Formula.mapVars_or, hΔ_swap, hD'_swap] at hmap
    rw [mapVars_swap_subst_eq ψ x w y hwψ hyψ] at hmap
    have hsub_xy : FinDerives (Δ_L ++ U) (.or (bigOr D') (ψ.subst x y)) := by
      have hshift : FinDerives (Δ_lem.map (·.mapVars (Equiv.swap w y)) ++ (Δ_L ++ U))
          (.or (bigOr D') (ψ.subst x y)) :=
        .orElim (hmap.weaken fun φ hφ ↦ by
          rcases List.mem_append.mp hφ with h1 | h2
          · exact List.mem_append_right _ (List.mem_append_left _ h1)
          · exact List.mem_append_left _ h2)
          (.orIntroRight (.hyp List.mem_cons_self))
          (.orIntroLeft (.hyp List.mem_cons_self))
      refine finDerives_cut_list (Δ_lem.map (·.mapVars (Equiv.swap w y))) (fun θ hθ ↦ ?_) hshift
      rcases List.mem_map.mp hθ with ⟨φ, hφ, rfl⟩
      exact (lemClosureList_finDerives_lem hy₀w hy₀_lem hyy₀ hy_lem hφ).weaken fun χ hχ ↦
        List.mem_append_right _ hχ
    have hy_not_swap : y ∉ insert z (ψ.mapVars (Equiv.swap x z)).allVars := by
      simp only [Finset.mem_insert, not_or]
      refine ⟨hyz, fun hm ↦ ?_⟩
      rcases Finset.mem_image.mp (allVars_mapVars_subset (Equiv.swap x z) ψ hm) with ⟨u, hu, rfl⟩
      have huz : u ≠ z := fun h ↦ hzψ (h ▸ hu)
      by_cases hux : u = x
      · subst hux; simp at hyz
      · rw [Equiv.swap_apply_of_ne_of_ne hux huz] at hyψ_mem; exact hyψ_mem hu
    have hbridge2 := (finDerives_mapVars_swap_iff_subst
      (ψ.mapVars (Equiv.swap x z)).size (ψ.mapVars (Equiv.swap x z)) le_rfl z y
      hy_not_swap).1
    have hcomp : (ψ.mapVars (Equiv.swap x z)).mapVars (Equiv.swap z y) =
        ψ.mapVars (Equiv.swap x y) := by
      rw [Formula.mapVars_comp]
      refine Formula.mapVars_congr_allVars fun v hv ↦ ?_
      have hvz : v ≠ z := fun h ↦ hzψ (h ▸ hv)
      have hvy : v ≠ y := fun h ↦ hyψ_mem (h ▸ hv)
      by_cases hvx : v = x
      · subst hvx; simp [Equiv.swap_apply_left]
      · simp [Equiv.swap_apply_of_ne_of_ne hvx hvz, Equiv.swap_apply_of_ne_of_ne hvz hvy,
          Equiv.swap_apply_of_ne_of_ne hvx hvy]
    rw [hcomp] at hbridge2
    have hbridge3 := (finDerives_mapVars_swap_iff_subst ψ.size ψ le_rfl x y hyψ).2
    have hzy_of_xy : FinDerives [ψ.subst x y] ((ψ.mapVars (Equiv.swap x z)).subst z y) :=
      hbridge3.cut (hbridge2.weaken fun φ hφ ↦ (List.mem_singleton.mp hφ) ▸ List.mem_cons_self)
    have hsubst_or : (Formula.or (bigOr D') (ψ.mapVars (Equiv.swap x z))).subst z y =
        .or (bigOr D') ((ψ.mapVars (Equiv.swap x z)).subst z y) := by
      simp only [Formula.subst_or, Formula.subst_eq_self_of_notMem_freeVars y hzD']
    rw [hsubst_or]
    exact .orElim hsub_xy
      (.orIntroLeft (.hyp List.mem_cons_self))
      (.orIntroRight (hzy_of_xy.weaken fun φ hφ ↦ (List.mem_singleton.mp hφ) ▸ List.mem_cons_self))
  have hcd := FinDerives.constDomain hzD' hall_z
  have hswap_back := finDerives_all_swap (Δ := Δ_L ++ U) z x (ψ.mapVars (Equiv.swap x z)) (by
    intro hm
    rcases Finset.mem_image.mp (allVars_mapVars_subset (Equiv.swap x z) ψ hm) with ⟨u, hu, hsw⟩
    by_cases hux : u = x
    · subst hux; simp only [Equiv.swap_apply_left] at hsw; exact hzx hsw
    · have huz : u ≠ z := fun h ↦ hzψ (h ▸ hu)
      rw [Equiv.swap_apply_of_ne_of_ne hux huz] at hsw
      exact hux hsw)
  have hback_eq : (ψ.mapVars (Equiv.swap x z)).mapVars (Equiv.swap z x) = ψ := by
    rw [Formula.mapVars_comp, Equiv.swap_comm]
    have hid : (⇑(Equiv.swap x z) ∘ ⇑(Equiv.swap x z)) = id :=
      funext fun v ↦ Equiv.swap_apply_self _ _ _
    rw [hid, Formula.mapVars_id]
  rw [hback_eq] at hswap_back
  have hfinal : FinDerives (Δ_L ++ U) (.or (.all x ψ) (bigOr D')) :=
    .orElim hcd
      (.orIntroRight (.hyp List.mem_cons_self))
      (.orIntroLeft hswap_back)
  refine hcons (.all x ψ :: D') (fun φ hφ ↦ ?_) ⟨Δ_L ++ U, fun φ hφ ↦ ?_,
    finDerives_bigOr_cons_of_or hfinal⟩
  · rcases List.mem_cons.mp hφ with rfl | hφ'
    · exact Set.mem_insert _ _
    · exact hD' φ hφ'
  · rcases List.mem_append.mp hφ with h1 | h2
    · rw [List.mem_filter, decide_eq_true_eq] at h1
      exact Or.inl h1.2
    · exact Or.inr (lemClosureList_mem_lemSet hΔ_lem w y₀ φ h2)

end HenkinStep

end Papers.arxiv_2505_09302
