module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guram Bezhanishvili and Mashiath Khan, "Finite axiomatization of GL x S5 and Grz x S5",
arXiv:2512.09381 (v4), https://arxiv.org/abs/2512.09381v4. Original paper copyright (c) 2025
Guram Bezhanishvili and Mashiath Khan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2512_09381.Syntax
public import Papers.arxiv_2512_09381.Frames

import Mathlib.Order.Zorn

/-!
# Canonical Models, Maximal Points, and Strong Maximality (`arXiv:2512.09381`)

Canonical-model infrastructure for monadic modal logics and products with $\mathbf{S5}$: local
deduction (`LocalDerives`), the Deduction Theorem, syntactic compactness, maximal consistent sets
(`MaxConsistent`), Lindenbaum's extension lemma, the canonical 2-frame `canonicalFrame`, Existence
Lemmas for $\Box$, $\Diamond$, $\forall$, and $\exists$, Sahlqvist canonicity for $\mathrm{T}$,
$4$, $\mathrm{com}^l$, and $\mathrm{com}^r$, definable subsets (`IsDefinable`), maximal and
strongly maximal points (`maxSet`, `smaxSet`), the Fine–Esakia principle, clean clusters for
$\mathbf{M}^+\mathbf{Grz}$, and the selective-filtration witness lemmas for $\mathbf{MGrz}$,
$\mathbf{MGrzB}$, $\mathbf{M}^+\mathbf{GrzB}$, $\mathbf{MGL}$, and $\mathbf{MGLB}$.

## Main declarations

- `LocalDerives`, `localDerives_insert_iff`,
  `localDerives_iff_exists_finset`, `localDerives_iff_conjList`.
- `Consistent`, `MaxConsistent`,
  `exists_maxConsistent_superset`, `exists_maxConsistent_not_mem`.
- `canonicalR`, `canonicalE`, `equivalence_canonicalE`,
  `canonicalFrame`, `canonicalVal`,
  `box_mem_iff_forall_canonicalR`, `dia_mem_iff_exists_canonicalR`,
  `all_mem_iff_forall_canonicalE`, `ex_mem_iff_exists_canonicalE`,
  `canonicalFrame_leftComm`, `canonicalFrame_rightComm`.
- `canonicalTruthSet`, `canonicalEImage`, `IsDefinable`,
  `maxSet`, `canonicalQ`, `smaxSet`,
  `irreflMaxSet`, `irreflSmaxSet`.
- `exists_canonicalR_mem_maxSet`, `not_exit_and_reenter_maxSet`,
  `exists_canonicalQ_mem_smaxSet`,
  `canonicalE_of_canonicalQ_antisymm_of_mem_smaxSet`,
  `eq_of_canonicalE_of_canonicalR_of_smaxSet`, `exists_horzWitness`,
  `vertTarget`, `exists_vertWitness`,
  `exists_lCommWitness`, `rCommTarget`,
  `exists_rCommWitness`.
- `exists_self_or_canonicalQ_mem_irreflSmaxSet`,
  `exists_horzWitness_gl`, `vertTargetGL`,
  `exists_vertWitness_gl`, `exists_lCommWitness_gl`,
  `rCommTargetGL`, `exists_rCommWitness_gl`.

## Source correspondence

Corresponds to `Product_Logics/Product_Logics.tex`:

- Section 4 (`\label{sec4}`, lines 820–935, 1002–1032, 1117–1119, 1180, 1243–1261): definable
  subsets (`IsDefinable`), maximal and strongly maximal points (`maxSet`, `smaxSet`), Theorem
  4.3(1) (`\label{smax}`, `exists_canonicalQ_mem_smaxSet`), Theorem 4.3(2) (`\label{passive_Q}`,
  `canonicalE_of_canonicalQ_antisymm_of_mem_smaxSet`), Lemma 4.4 (`\label{horz}`,
  `exists_horzWitness`), Lemma 4.5 (`\label{vert}`, `exists_vertWitness`), Lemma 4.9
  (`\label{l-comm}`, `exists_lCommWitness`), and Lemma 4.13 (`\label{r-comm}`,
  `exists_rCommWitness`).
- Section 5 (`\label{fmp}`, line 2102): clean-cluster property for strongly maximal points in
  $\mathbf{M}^+\mathbf{GrzB}$ (`eq_of_canonicalE_of_canonicalR_of_smaxSet`) and irreflexive
  strong maxima infrastructure for $\mathbf{MGLB}$ (`irreflMaxSet`, `irreflSmaxSet`,
  `exists_self_or_canonicalQ_mem_irreflSmaxSet`, `exists_horzWitness_gl`,
  `exists_vertWitness_gl`, `exists_lCommWitness_gl`, `exists_rCommWitness_gl`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_09381

/-! ### Local Deduction, Propositional Helpers, and Compactness -/

section LocalDeduction

/-- Local Hilbert derivability `LocalDerives A Γ φ` from global axioms `A` and hypotheses `Γ`. -/
inductive LocalDerives (A : Set (Formula ℕ)) (Γ : Set (Formula ℕ)) : Formula ℕ → Prop
  | thm {φ : Formula ℕ} (h : Derives A φ) : LocalDerives A Γ φ
  | hyp {φ : Formula ℕ} (h : φ ∈ Γ) : LocalDerives A Γ φ
  | mp {φ ψ : Formula ℕ} : LocalDerives A Γ (φ.imp ψ) → LocalDerives A Γ φ → LocalDerives A Γ ψ

namespace LocalDerives

/-- Monotonicity of `LocalDerives` in both the global axiom set and the local hypothesis set. -/
theorem mono {A B Γ Δ : Set (Formula ℕ)} (hAB : A ⊆ B) (hΓΔ : Γ ⊆ Δ) {φ : Formula ℕ}
    (hd : LocalDerives A Γ φ) : LocalDerives B Δ φ := by
  induction hd with
  | thm h => exact .thm (h.mono hAB)
  | hyp h => exact .hyp (hΓΔ h)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Deduction Theorem (forward): `LocalDerives A (insert φ Γ) ψ → LocalDerives A Γ (φ.imp ψ)`. -/
theorem deduction {A Γ : Set (Formula ℕ)} {φ ψ : Formula ℕ}
    (hd : LocalDerives A (insert φ Γ) ψ) : LocalDerives A Γ (φ.imp ψ) := by
  induction hd with
  | thm h => exact .mp (.thm (.k _ φ)) (.thm h)
  | @hyp χ h =>
    rcases Set.mem_insert_iff.mp h with rfl | hΓ
    · exact .thm (Derives.id χ)
    · exact .mp (.thm (.k _ φ)) (.hyp hΓ)
  | mp _ _ ih₁ ih₂ => exact .mp (.mp (.thm (.s φ _ _)) ih₁) ih₂

/-- Undeduction (converse): `LocalDerives A Γ (φ.imp ψ) → LocalDerives A (insert φ Γ) ψ`. -/
theorem undeduction {A Γ : Set (Formula ℕ)} {φ ψ : Formula ℕ}
    (hd : LocalDerives A Γ (φ.imp ψ)) : LocalDerives A (insert φ Γ) ψ :=
  .mp (hd.mono Set.Subset.rfl (Set.subset_insert φ Γ)) (.hyp (Set.mem_insert φ Γ))

/-- Conjunction introduction in `LocalDerives`. -/
theorem and_intro {A Γ : Set (Formula ℕ)} {φ ψ : Formula ℕ} (hφ : LocalDerives A Γ φ)
    (hψ : LocalDerives A Γ ψ) : LocalDerives A Γ (φ.and ψ) := by
  rw [Formula.and_def, Formula.neg_def, Formula.neg_def]
  exact deduction (.mp (.mp (.hyp (Set.mem_insert _ _))
    (hφ.mono Set.Subset.rfl (Set.subset_insert _ _)))
    (hψ.mono Set.Subset.rfl (Set.subset_insert _ _)))

end LocalDerives

/-- Deduction Theorem for `LocalDerives`: `insert φ Γ ⊢ ψ ↔ Γ ⊢ φ → ψ`. -/
theorem localDerives_insert_iff {A Γ : Set (Formula ℕ)} {φ ψ : Formula ℕ} :
    LocalDerives A (insert φ Γ) ψ ↔ LocalDerives A Γ (φ.imp ψ) :=
  ⟨LocalDerives.deduction, LocalDerives.undeduction⟩

/-- Local derivability from the empty hypothesis set coincides with `Derives`. -/
theorem localDerives_empty_iff {A : Set (Formula ℕ)} {φ : Formula ℕ} :
    LocalDerives A ∅ φ ↔ Derives A φ := by
  refine ⟨fun h ↦ ?_, LocalDerives.thm⟩
  induction h with
  | thm d => exact d
  | hyp h => exact False.elim h
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

end LocalDeduction

/-! ### Propositional and Modal Helper Rules in `Derives` -/

section DerivesHelpers
namespace Derives
variable {A : Set (Formula ℕ)}

private lemma of_ld {φ : Formula ℕ} (h : LocalDerives A ∅ φ) : Derives A φ :=
  localDerives_empty_iff.mp h

/-- Left conjunction projection `⊢ (φ ∧ ψ) → φ`. -/
theorem and_left_imp (φ ψ : Formula ℕ) : Derives A ((φ.and ψ).imp φ) := by
  have h : Derives A (φ.neg.imp (φ.imp ψ.neg)) := by
    rw [Formula.neg_def, Formula.neg_def]
    exact .mp (.s φ .bot (ψ.imp .bot)) (.mp (.k _ _) (.k .bot ψ))
  rw [Formula.and_def]; exact imp_trans (contrapose h) (.dne φ)
/-- Right conjunction projection `⊢ (φ ∧ ψ) → ψ`. -/
theorem and_right_imp (φ ψ : Formula ℕ) : Derives A ((φ.and ψ).imp ψ) := by
  rw [Formula.and_def]; exact imp_trans (contrapose (.k ψ.neg φ)) (.dne ψ)
/-- Conjunction currying `⊢ φ → ψ → (φ ∧ ψ)`. -/
theorem and_curry (φ ψ : Formula ℕ) : Derives A (φ.imp (ψ.imp (φ.and ψ))) :=
  of_ld (LocalDerives.deduction (LocalDerives.deduction
    (LocalDerives.and_intro (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      (.hyp (Set.mem_insert _ _)))))
/-- Conjunction introduction inside an implication. -/
theorem imp_and {χ φ ψ : Formula ℕ} (h₁ : Derives A (χ.imp φ)) (h₂ : Derives A (χ.imp ψ)) :
    Derives A (χ.imp (φ.and ψ)) :=
  of_ld (LocalDerives.deduction (LocalDerives.and_intro
    (.mp (.thm h₁) (.hyp (Set.mem_insert _ _))) (.mp (.thm h₂) (.hyp (Set.mem_insert _ _)))))
/-- Uncurrying from `φ → ψ → χ` to `(φ ∧ ψ) → χ`. -/
theorem and_imp_of_curry {φ ψ χ : Formula ℕ} (h : Derives A (φ.imp (ψ.imp χ))) :
    Derives A ((φ.and ψ).imp χ) :=
  of_ld (LocalDerives.deduction (.mp (.mp (.thm h)
    (.mp (.thm (and_left_imp φ ψ)) (.hyp (Set.mem_insert _ _))))
    (.mp (.thm (and_right_imp φ ψ)) (.hyp (Set.mem_insert _ _)))))
/-- Double-negation introduction `⊢ φ → ¬¬φ`. -/
theorem neg_neg_imp (φ : Formula ℕ) : Derives A (φ.imp φ.neg.neg) :=
  of_ld (LocalDerives.deduction (LocalDerives.deduction
    (.mp (by rw [Formula.neg_def]; exact .hyp (Set.mem_insert _ _))
      (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))))
/-- Negated conjunction implication `⊢ ¬(φ ∧ θ) → (θ → ¬φ)`. -/
theorem neg_and_imp_imp_neg (φ θ : Formula ℕ) : Derives A ((φ.and θ).neg.imp (θ.imp φ.neg)) :=
  of_ld (LocalDerives.deduction (LocalDerives.deduction (LocalDerives.deduction
    (.mp (by rw [Formula.neg_def]
             exact .hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
      (LocalDerives.and_intro (.hyp (Set.mem_insert _ _))
        (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))))))
/-- Ex falso from negation `⊢ ¬φ → φ → ψ`. -/
theorem neg_imp_imp (φ ψ : Formula ℕ) : Derives A (φ.neg.imp (φ.imp ψ)) :=
  of_ld (LocalDerives.deduction (LocalDerives.deduction
    (.mp (.thm (efq ψ)) (.mp
      (by rw [Formula.neg_def]; exact .hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      (.hyp (Set.mem_insert _ _))))))
/-- Implication from a negated conjunction `⊢ ¬(φ ∧ ψ) → φ → ¬ψ`. -/
theorem neg_and_imp_left (φ ψ : Formula ℕ) : Derives A ((φ.and ψ).neg.imp (φ.imp ψ.neg)) :=
  of_ld (LocalDerives.deduction (LocalDerives.deduction (LocalDerives.deduction
    (.mp (by rw [Formula.neg_def]
             exact .hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
      (LocalDerives.and_intro (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        (.hyp (Set.mem_insert _ _)))))))
/-- Every member of `l` is implied by `Formula.conjList l`. -/
theorem conjList_imp_mem {l : List (Formula ℕ)} {φ : Formula ℕ} (h : φ ∈ l) :
    Derives A ((Formula.conjList l).imp φ) := by
  induction l with
  | nil => cases h
  | cons ψ tl ih =>
    rw [Formula.conjList_cons]
    rcases List.mem_cons.mp h with rfl | htl
    · exact and_left_imp φ (Formula.conjList tl)
    · exact imp_trans (and_right_imp ψ (Formula.conjList tl)) (ih htl)
/-- If `χ` implies every member of `l`, then `χ` implies `Formula.conjList l`. -/
theorem imp_conjList {χ : Formula ℕ} {l : List (Formula ℕ)}
    (h : ∀ φ ∈ l, Derives A (χ.imp φ)) : Derives A (χ.imp (Formula.conjList l)) := by
  induction l with
  | nil => rw [Formula.conjList_nil]; exact .mp (.k _ _) top
  | cons φ tl ih =>
    rw [Formula.conjList_cons]
    exact imp_and (h φ List.mem_cons_self) (ih fun ψ hψ ↦ h ψ (List.mem_cons_of_mem φ hψ))
/-- Distribution of `Formula.box` over `Formula.conjList`: `⊢ (⋀ l.map box) → □(⋀ l)`. -/
theorem box_conjList (l : List (Formula ℕ)) :
    Derives A ((Formula.conjList (l.map Formula.box)).imp (Formula.box (Formula.conjList l))) := by
  induction l with
  | nil => rw [List.map_nil, Formula.conjList_nil]; exact .mp (.k _ _) box_top
  | cons φ tl ih =>
    rw [List.map_cons, Formula.conjList_cons, Formula.conjList_cons]
    exact imp_trans (imp_and (and_left_imp _ _) (imp_trans (and_right_imp _ _) ih))
      (box_and_iff φ (Formula.conjList tl)).iff_mpr
/-- Distribution of `Formula.all` over `Formula.conjList`: `⊢ (⋀ l.map all) → ∀(⋀ l)`. -/
theorem all_conjList (l : List (Formula ℕ)) :
    Derives A ((Formula.conjList (l.map Formula.all)).imp (Formula.all (Formula.conjList l))) := by
  induction l with
  | nil => rw [List.map_nil, Formula.conjList_nil]; exact .mp (.k _ _) all_top
  | cons φ tl ih =>
    rw [List.map_cons, Formula.conjList_cons, Formula.conjList_cons]
    exact imp_trans (imp_and (and_left_imp _ _) (imp_trans (and_right_imp _ _) ih))
      (all_and_iff φ (Formula.conjList tl)).iff_mpr
/-- Distribution of `Formula.dia` over `Formula.conjList`: `⊢ ◇(⋀ l) → ⋀ l.map dia`. -/
theorem dia_conjList (l : List (Formula ℕ)) :
    Derives A ((Formula.conjList l).dia.imp (Formula.conjList (l.map Formula.dia))) := by
  refine imp_conjList fun χ hχ ↦ ?_
  obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hχ; exact dia_mono (conjList_imp_mem hφ)

/-- Substituted `axT`: `⊢ □φ → φ`. -/
theorem box_imp_of_axT (hT : Derives A (axT 0)) (φ : Formula ℕ) : Derives A (φ.box.imp φ) := by
  simpa [axT_def] using Derives.subst (fun _ ↦ φ) hT
/-- Dual `axT`: `⊢ φ → ◇φ`. -/
theorem imp_dia_of_axT (hT : Derives A (axT 0)) (φ : Formula ℕ) : Derives A (φ.imp φ.dia) := by
  rw [Formula.dia_def]; exact imp_trans (neg_neg_imp φ) (contrapose (box_imp_of_axT hT φ.neg))
/-- Substituted `ax4`: `⊢ □φ → □□φ`. -/
theorem box_imp_box_box_of_ax4 (h4 : Derives A (ax4 0)) (φ : Formula ℕ) :
    Derives A (φ.box.imp φ.box.box) := by simpa [ax4_def] using Derives.subst (fun _ ↦ φ) h4
/-- Dual `ax4`: `⊢ ◇◇φ → ◇φ`. -/
theorem dia_dia_imp_dia_of_ax4 (h4 : Derives A (ax4 0)) (φ : Formula ℕ) :
    Derives A (φ.dia.dia.imp φ.dia) := by
  rw [Formula.dia_def, Formula.dia_def]
  exact contrapose (imp_trans (box_imp_box_box_of_ax4 h4 φ.neg) (box_mono (neg_neg_imp _)))
/-- Substituted `axS5T`: `⊢ ∀φ → φ`. -/
theorem all_imp_of_axS5T (hT : Derives A (axS5T 0)) (φ : Formula ℕ) : Derives A (φ.all.imp φ) := by
  simpa [axS5T_def] using Derives.subst (fun _ ↦ φ) hT
/-- Dual `axS5T`: `⊢ φ → ∃φ`. -/
theorem imp_ex_of_axS5T (hT : Derives A (axS5T 0)) (φ : Formula ℕ) : Derives A (φ.imp φ.ex) := by
  rw [Formula.ex_def]; exact imp_trans (neg_neg_imp φ) (contrapose (all_imp_of_axS5T hT φ.neg))
/-- Substituted `axS54`: `⊢ ∀φ → ∀∀φ`. -/
theorem all_imp_all_all_of_axS54 (h4 : Derives A (axS54 0)) (φ : Formula ℕ) :
    Derives A (φ.all.imp φ.all.all) := by simpa [axS54_def] using Derives.subst (fun _ ↦ φ) h4
/-- Dual `axS54`: `⊢ ∃∃φ → ∃φ`. -/
theorem ex_ex_imp_ex_of_axS54 (h4 : Derives A (axS54 0)) (φ : Formula ℕ) :
    Derives A (φ.ex.ex.imp φ.ex) := by
  rw [Formula.ex_def, Formula.ex_def]
  exact contrapose (imp_trans (all_imp_all_all_of_axS54 h4 φ.neg) (all_mono (neg_neg_imp _)))
/-- Substituted `axS55`: `⊢ ∃φ → ∀∃φ`. -/
theorem ex_imp_all_ex_of_axS55 (h5 : Derives A (axS55 0)) (φ : Formula ℕ) :
    Derives A (φ.ex.imp φ.ex.all) := by simpa [axS55_def] using Derives.subst (fun _ ↦ φ) h5
/-- Dual `axS55`: `⊢ ∃∀φ → ∀φ`. -/
theorem ex_all_imp_all_of_axS55 (h5 : Derives A (axS55 0)) (φ : Formula ℕ) :
    Derives A (φ.all.ex.imp φ.all) := by
  have h1 : Derives A (φ.all.neg.imp φ.neg.ex) := by
    rw [Formula.ex_def]; exact contrapose (all_mono (.dne φ))
  have h2 : Derives A (φ.neg.ex.all.imp φ.all.neg.all) :=
    all_mono (by rw [Formula.ex_def]; exact contrapose (all_mono (neg_neg_imp φ)))
  rw [Formula.ex_def]
  exact imp_trans (contrapose (imp_trans h1 (imp_trans (ex_imp_all_ex_of_axS55 h5 φ.neg) h2)))
    (.dne φ.all)
/-- Substituted `comL`: `⊢ ∃◇φ → ◇∃φ`. -/
theorem ex_dia_imp_dia_ex_of_comL (hL : Derives A (comL 0)) (φ : Formula ℕ) :
    Derives A (φ.dia.ex.imp φ.ex.dia) := by simpa [comL_def] using Derives.subst (fun _ ↦ φ) hL
/-- Contraposed `comR`: `⊢ ∀□φ → □∀φ`. -/
theorem all_box_imp_box_all_of_comR (hR : Derives A (comR 0)) (φ : Formula ℕ) :
    Derives A (φ.box.all.imp φ.all.box) := by
  have hsub : Derives A (φ.neg.ex.dia.imp φ.neg.dia.ex) := by
    simpa [comR_def] using Derives.subst (fun _ ↦ φ.neg) hR
  have hL : Derives A (φ.box.all.imp φ.neg.dia.ex.neg) := by
    rw [Formula.ex_def, Formula.dia_def]
    exact imp_trans (all_mono (imp_trans (box_mono (neg_neg_imp φ)) (neg_neg_imp _)))
      (neg_neg_imp _)
  have hR' : Derives A (φ.neg.ex.dia.neg.imp φ.all.box) := by
    rw [Formula.dia_def, Formula.ex_def]
    exact imp_trans (.dne _) (box_mono (imp_trans (.dne _) (all_mono (.dne φ))))
  exact imp_trans hL (imp_trans (contrapose hsub) hR')
/-- Derives `axT 0` from `axGrz 0`. -/
theorem axT_of_axGrz (h : Derives A (axGrz 0)) : Derives A (axT 0) :=
  of_ax_derives (fun _ hψ ↦ (Set.mem_singleton_iff.mp hψ) ▸ h)
    (derives_toMonadicBox_of_unimodalDerives (by simp [GrzAxioms_def]) unimodalDerives_uAxT_of_grz)
/-- Derives `ax4 0` from `axGrz 0`. -/
theorem ax4_of_axGrz (h : Derives A (axGrz 0)) : Derives A (ax4 0) :=
  of_ax_derives (fun _ hψ ↦ (Set.mem_singleton_iff.mp hψ) ▸ h)
    (derives_toMonadicBox_of_unimodalDerives (by simp [GrzAxioms_def]) unimodalDerives_uAx4_of_grz)
/-- Derives `ax4 0` from `axGL 0`. -/
theorem ax4_of_axGL (h : Derives A (axGL 0)) : Derives A (ax4 0) :=
  of_ax_derives (fun _ hψ ↦ (Set.mem_singleton_iff.mp hψ) ▸ h)
    (derives_toMonadicBox_of_unimodalDerives (by simp [GLAxioms_def]) unimodalDerives_uAx4_of_gl)
/-- Fine–Esakia syntactic key in `Grz`: `⊢ φ → ◇(φ ∧ □(¬φ → □¬φ))`. -/
theorem grz_dia_and_passive (hGrz : Derives A (axGrz 0)) (φ : Formula ℕ) :
    Derives A (φ.imp (φ.and (φ.neg.imp φ.neg.box).box).dia) := by
  let θ : Formula ℕ := (φ.neg.imp φ.neg.box).box
  have hsub : Derives A ((θ.imp φ.neg).box.imp φ.neg) := by
    simpa [axGrz_def, θ] using Derives.subst (fun _ ↦ φ.neg) hGrz
  rw [Formula.dia_def]
  exact imp_trans (neg_neg_imp φ)
    (contrapose (imp_trans (box_mono (neg_and_imp_imp_neg φ θ)) hsub))
/-- Löb syntactic key in `GL`: `⊢ ◇φ → ◇(φ ∧ □¬φ)`. -/
theorem gl_dia_imp_dia_and_box_neg (hGL : Derives A (axGL 0)) (φ : Formula ℕ) :
    Derives A (φ.dia.imp (φ.and φ.neg.box).dia) := by
  have hsub : Derives A ((φ.neg.box.imp φ.neg).box.imp φ.neg.box) := by
    simpa [axGL_def] using Derives.subst (fun _ ↦ φ.neg) hGL
  rw [Formula.dia_def, Formula.dia_def]
  exact contrapose (imp_trans (box_mono (neg_and_imp_imp_neg φ φ.neg.box)) hsub)

end Derives
end DerivesHelpers

/-! ### Compactness, Consistency, and Lindenbaum's Lemma -/

section ConsistencyAndLindenbaum

/-- Deriving `Formula.conjList l` from `Γ` when every formula of `l` belongs to `Γ`. -/
theorem LocalDerives.conjList_of_forall_mem {A Γ : Set (Formula ℕ)} {l : List (Formula ℕ)}
    (hl : ∀ φ ∈ l, φ ∈ Γ) : LocalDerives A Γ (Formula.conjList l) := by
  induction l with
  | nil => rw [Formula.conjList_nil]; exact .thm Derives.top
  | cons φ tl ih =>
    rw [Formula.conjList_cons]
    exact LocalDerives.and_intro (.hyp (hl φ List.mem_cons_self))
      (ih fun ψ hψ ↦ hl ψ (List.mem_cons_of_mem φ hψ))

private lemma localDerives_exists_finset {A Γ : Set (Formula ℕ)} {φ : Formula ℕ}
    (hd : LocalDerives A Γ φ) :
    ∃ Δ : Finset (Formula ℕ),
      (Δ : Set (Formula ℕ)) ⊆ Γ ∧ LocalDerives A (Δ : Set (Formula ℕ)) φ := by
  induction hd with
  | thm h => exact ⟨∅, by simp, .thm h⟩
  | @hyp ψ h => exact ⟨{ψ}, by simpa using h, .hyp (by simp)⟩
  | mp _ _ ih₁ ih₂ =>
    obtain ⟨Δ₁, h₁, d₁⟩ := ih₁; obtain ⟨Δ₂, h₂, d₂⟩ := ih₂
    refine ⟨Δ₁ ∪ Δ₂, fun χ hχ ↦ ?_,
      .mp (d₁.mono Set.Subset.rfl (Finset.coe_subset.mpr Finset.subset_union_left))
        (d₂.mono Set.Subset.rfl (Finset.coe_subset.mpr Finset.subset_union_right))⟩
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hχ) with h1 | h2
    · exact h₁ h1
    · exact h₂ h2

/-- Compactness of `LocalDerives`: `Γ ⊢ φ` iff some finite subset `Δ ⊆ Γ` derives `φ`. -/
theorem localDerives_iff_exists_finset {A Γ : Set (Formula ℕ)} {φ : Formula ℕ} :
    LocalDerives A Γ φ ↔
      ∃ Δ : Finset (Formula ℕ), (Δ : Set (Formula ℕ)) ⊆ Γ ∧
        LocalDerives A (Δ : Set (Formula ℕ)) φ :=
  ⟨localDerives_exists_finset, fun ⟨_, hΔ, d⟩ ↦ d.mono Set.Subset.rfl hΔ⟩

private lemma derives_conjList_imp_of_localDerives {A : Set (Formula ℕ)} :
    ∀ {l : List (Formula ℕ)} {φ : Formula ℕ},
      LocalDerives A {ψ | ψ ∈ l} φ → Derives A ((Formula.conjList l).imp φ)
  | [], φ, h => by
    have hemp : ({ψ : Formula ℕ | ψ ∈ ([] : List (Formula ℕ))} : Set (Formula ℕ)) = ∅ := by
      ext; simp
    rw [hemp, localDerives_empty_iff] at h
    rw [Formula.conjList_nil]; exact .mp (.k φ Formula.top) h
  | ψ :: tl, φ, h => by
    have hins : ({χ : Formula ℕ | χ ∈ ψ :: tl} : Set (Formula ℕ)) = insert ψ {χ | χ ∈ tl} := by
      ext χ; simp [Set.mem_insert_iff]
    rw [hins, localDerives_insert_iff] at h
    rw [Formula.conjList_cons]
    exact Derives.imp_trans
      (Derives.imp_and (Derives.and_right_imp _ _) (Derives.and_left_imp _ _))
      (Derives.and_imp_of_curry (derives_conjList_imp_of_localDerives h))

/-- Conjunction characterization of `LocalDerives`: `Γ ⊢ φ` iff there exists a list `l` of
members of `Γ` such that `Derives A ((Formula.conjList l).imp φ)`. -/
theorem localDerives_iff_conjList {A Γ : Set (Formula ℕ)} {φ : Formula ℕ} :
    LocalDerives A Γ φ ↔
      ∃ l : List (Formula ℕ), (∀ ψ ∈ l, ψ ∈ Γ) ∧ Derives A ((Formula.conjList l).imp φ) := by
  refine ⟨fun h ↦ ?_, fun ⟨l, hl, hd⟩ ↦ .mp (.thm hd) (LocalDerives.conjList_of_forall_mem hl)⟩
  obtain ⟨Δ, hΔ, d⟩ := localDerives_exists_finset h
  have hset : (Δ : Set (Formula ℕ)) = {ψ | ψ ∈ Δ.toList} := by ext; simp
  rw [hset] at d
  exact ⟨Δ.toList, fun ψ hψ ↦ hΔ (Finset.mem_toList.mp hψ), derives_conjList_imp_of_localDerives d⟩

/-- A formula set `Γ` is consistent with respect to `A` if `⊥` is not locally derivable. -/
def Consistent (A : Set (Formula ℕ)) (Γ : Set (Formula ℕ)) : Prop := ¬ LocalDerives A Γ .bot
lemma consistent_def (A Γ : Set (Formula ℕ)) : Consistent A Γ = ¬ LocalDerives A Γ .bot := rfl
theorem consistent_iff {A Γ : Set (Formula ℕ)} : Consistent A Γ ↔ ¬ LocalDerives A Γ .bot := Iff.rfl
/-- Consistency is downward closed under subset inclusion. -/
theorem Consistent.mono {A Γ Δ : Set (Formula ℕ)} (h : Γ ⊆ Δ) (hΔ : Consistent A Δ) :
    Consistent A Γ := fun hd ↦ hΔ (hd.mono Set.Subset.rfl h)
/-- `insert φ Γ` is consistent iff `¬φ` is not locally derivable from `Γ`. -/
theorem consistent_insert_iff {A Γ : Set (Formula ℕ)} {φ : Formula ℕ} :
    Consistent A (insert φ Γ) ↔ ¬ LocalDerives A Γ φ.neg := by
  rw [consistent_iff, localDerives_insert_iff, Formula.neg_def]
/-- `insert φ.neg Γ` is consistent iff `φ` is not locally derivable from `Γ`. -/
theorem consistent_insert_neg_iff {A Γ : Set (Formula ℕ)} {φ : Formula ℕ} :
    Consistent A (insert φ.neg Γ) ↔ ¬ LocalDerives A Γ φ := by
  rw [consistent_insert_iff]
  exact not_congr ⟨fun h ↦ .mp (.thm (.dne φ)) h, fun h ↦ .mp (.thm (Derives.neg_neg_imp φ)) h⟩
/-- A maximal consistent set of formulas with respect to an axiom set `A`. -/
@[ext]
structure MaxConsistent (A : Set (Formula ℕ)) : Type where
  /-- Underlying set of formulas. -/
  carrier : Set (Formula ℕ)
  /-- Consistency of `carrier` relative to `A`. -/
  consistent : Consistent A carrier
  /-- Maximality: any consistent superset equals `carrier`. -/
  maximal : ∀ Γ : Set (Formula ℕ), carrier ⊆ Γ → Consistent A Γ → Γ = carrier
private lemma exists_mem_chain_of_finset_subset_sUnion {β : Type*} {c : Set (Set β)}
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) (Δ : Finset β)
    (hΔ : (Δ : Set β) ⊆ ⋃₀ c) : ∃ U ∈ c, (Δ : Set β) ⊆ U := by
  classical
  induction Δ using Finset.induction_on with
  | empty => obtain ⟨U, hU⟩ := hne; exact ⟨U, hU, by simp⟩
  | @insert a s _ ih =>
    have hsub : (s : Set β) ⊆ ⋃₀ c :=
      fun x hx ↦ hΔ (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx))
    obtain ⟨U₁, hU₁, haU₁⟩ := Set.mem_sUnion.mp
      (hΔ (Finset.mem_coe.mpr (Finset.mem_insert_self a s)))
    obtain ⟨U₂, hU₂, hsU₂⟩ := ih hsub
    rcases hc.directedOn U₁ hU₁ U₂ hU₂ with ⟨W, hW, h1, h2⟩
    refine ⟨W, hW, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxs
    · exact h1 haU₁
    · exact h2 (hsU₂ hxs)
/-- Lindenbaum's Extension Lemma: every `A`-consistent set `Γ` extends to a maximal `A`-consistent
set `x : MaxConsistent A`. -/
theorem exists_maxConsistent_superset {A Γ : Set (Formula ℕ)} (h : Consistent A Γ) :
    ∃ x : MaxConsistent A, Γ ⊆ x.carrier := by
  let S : Set (Set (Formula ℕ)) := {Δ | Γ ⊆ Δ ∧ Consistent A Δ}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch hne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨U, hU⟩ := hne; exact (hc hU).1.trans (Set.subset_sUnion_of_mem hU)
    · intro hbot
      obtain ⟨Δ, hΔ, d⟩ := localDerives_exists_finset hbot
      obtain ⟨U, hU, hΔU⟩ := exists_mem_chain_of_finset_subset_sUnion hch hne Δ hΔ
      exact (hc hU).2 (d.mono Set.Subset.rfl hΔU)
  obtain ⟨M, hΓM, hmax⟩ := zorn_subset_nonempty S hchain Γ ⟨Set.Subset.rfl, h⟩
  exact ⟨⟨M, hmax.prop.2, fun Δ hMΔ hΔ ↦
    Set.Subset.antisymm (hmax.le_of_ge ⟨hmax.prop.1.trans hMΔ, hΔ⟩ hMΔ) hMΔ⟩, hΓM⟩
namespace MaxConsistent
variable {A : Set (Formula ℕ)}
/-- Every maximal consistent set is closed under `LocalDerives`. -/
theorem mem_of_localDerives (x : MaxConsistent A) {φ : Formula ℕ}
    (h : LocalDerives A x.carrier φ) : φ ∈ x.carrier := by
  have hcons : Consistent A (insert φ x.carrier) := by
    rw [consistent_insert_iff]; intro hneg
    exact x.consistent (.mp (by rw [Formula.neg_def] at hneg; exact hneg) h)
  rw [← x.maximal (insert φ x.carrier) (Set.subset_insert φ x.carrier) hcons]
  exact Set.mem_insert φ x.carrier
/-- Every maximal consistent set contains every theorem of `Derives A`. -/
theorem mem_of_derives (x : MaxConsistent A) {φ : Formula ℕ} (h : Derives A φ) :
    φ ∈ x.carrier := x.mem_of_localDerives (.thm h)
/-- Falsum `⊥` never belongs to a maximal consistent set. -/
theorem bot_notMem (x : MaxConsistent A) : Formula.bot ∉ x.carrier := fun h ↦ x.consistent (.hyp h)

@[simp] theorem bot_mem_iff (x : MaxConsistent A) : Formula.bot ∈ x.carrier ↔ False :=
  ⟨x.bot_notMem, False.elim⟩
@[simp] theorem top_mem (x : MaxConsistent A) : Formula.top ∈ x.carrier :=
  x.mem_of_derives Derives.top
@[simp] theorem neg_mem_iff (x : MaxConsistent A) (φ : Formula ℕ) :
    φ.neg ∈ x.carrier ↔ φ ∉ x.carrier := by
  refine ⟨fun hneg hφ ↦ x.consistent (.mp (by rw [Formula.neg_def] at hneg; exact .hyp hneg)
      (.hyp hφ)), fun hnot ↦ x.mem_of_localDerives ?_⟩
  by_contra hnotneg
  exact hnot (x.maximal (insert φ x.carrier) (Set.subset_insert φ x.carrier)
    (consistent_insert_iff.mpr hnotneg) ▸ Set.mem_insert φ x.carrier)
@[simp] theorem imp_mem_iff (x : MaxConsistent A) (φ ψ : Formula ℕ) :
    (φ.imp ψ) ∈ x.carrier ↔ (φ ∈ x.carrier → ψ ∈ x.carrier) := by
  refine ⟨fun himp hφ ↦ x.mem_of_localDerives (.mp (.hyp himp) (.hyp hφ)), fun h ↦ ?_⟩
  by_cases hφ : φ ∈ x.carrier
  · exact x.mem_of_localDerives (.mp (.thm (.k ψ φ)) (.hyp (h hφ)))
  · exact x.mem_of_localDerives
      (.mp (.thm (Derives.neg_imp_imp φ ψ)) (.hyp ((x.neg_mem_iff φ).mpr hφ)))
@[simp] theorem and_mem_iff (x : MaxConsistent A) (φ ψ : Formula ℕ) :
    (φ.and ψ) ∈ x.carrier ↔ φ ∈ x.carrier ∧ ψ ∈ x.carrier := by
  rw [Formula.and_def]; simp only [neg_mem_iff, imp_mem_iff]; tauto
@[simp] theorem or_mem_iff (x : MaxConsistent A) (φ ψ : Formula ℕ) :
    (φ.or ψ) ∈ x.carrier ↔ φ ∈ x.carrier ∨ ψ ∈ x.carrier := by
  rw [Formula.or_def]; simp only [imp_mem_iff, neg_mem_iff]; tauto
@[simp] theorem iff_mem_iff (x : MaxConsistent A) (φ ψ : Formula ℕ) :
    (φ.iff ψ) ∈ x.carrier ↔ (φ ∈ x.carrier ↔ ψ ∈ x.carrier) := by
  rw [Formula.iff_def, and_mem_iff, imp_mem_iff, imp_mem_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun h ↦ ⟨h.mp, h.mpr⟩⟩
theorem conjList_mem_iff (x : MaxConsistent A) (l : List (Formula ℕ)) :
    Formula.conjList l ∈ x.carrier ↔ ∀ φ ∈ l, φ ∈ x.carrier := by
  induction l with | nil => simp | cons φ tl ih => simp [ih]
theorem disjList_mem_iff (x : MaxConsistent A) (l : List (Formula ℕ)) :
    Formula.disjList l ∈ x.carrier ↔ ∃ φ ∈ l, φ ∈ x.carrier := by
  induction l with | nil => simp | cons φ tl ih => simp [ih]
theorem dia_mem_iff_neg_box_neg (x : MaxConsistent A) (φ : Formula ℕ) :
    φ.dia ∈ x.carrier ↔ φ.neg.box ∉ x.carrier := by rw [Formula.dia_def, neg_mem_iff]
theorem ex_mem_iff_neg_all_neg (x : MaxConsistent A) (φ : Formula ℕ) :
    φ.ex ∈ x.carrier ↔ φ.neg.all ∉ x.carrier := by rw [Formula.ex_def, neg_mem_iff]

/-- Two distinct maximal consistent sets are separated by a formula in the first and not the
second. -/
theorem exists_mem_not_mem_of_ne {x y : MaxConsistent A} (h : x ≠ y) :
    ∃ φ : Formula ℕ, φ ∈ x.carrier ∧ φ ∉ y.carrier := by
  by_contra hno; push Not at hno; apply h; ext φ
  refine ⟨fun hx ↦ hno φ hx, fun hy ↦ ?_⟩; by_contra hx
  exact ((y.neg_mem_iff φ).mp (hno φ.neg ((x.neg_mem_iff φ).mpr hx))) hy

end MaxConsistent

/-- Refutation witness: any non-derivable formula `φ` is falsified in some maximal consistent
set `x : MaxConsistent A`. -/
theorem exists_maxConsistent_not_mem {A : Set (Formula ℕ)} {φ : Formula ℕ} (h : ¬ Derives A φ) :
    ∃ x : MaxConsistent A, φ ∉ x.carrier := by
  have hcons : Consistent A {φ.neg} := by
    have heq : ({φ.neg} : Set (Formula ℕ)) = insert φ.neg ∅ := by ext; simp
    rw [heq, consistent_insert_neg_iff, localDerives_empty_iff]; exact h
  obtain ⟨x, hx⟩ := exists_maxConsistent_superset hcons
  exact ⟨x, (x.neg_mem_iff φ).mp (hx (Set.mem_singleton φ.neg))⟩

end ConsistencyAndLindenbaum

/-! ### Canonical 2-Frame, Existence Lemmas, and Sahlqvist Canonicity -/

section CanonicalFrame

/-- Canonical modal accessibility relation `R_A` on `MaxConsistent A`. -/
def canonicalR (A : Set (Formula ℕ)) (x y : MaxConsistent A) : Prop :=
  ∀ φ : Formula ℕ, φ.box ∈ x.carrier → φ ∈ y.carrier
lemma canonicalR_def (A : Set (Formula ℕ)) (x y : MaxConsistent A) :
    canonicalR A x y = ∀ φ : Formula ℕ, φ.box ∈ x.carrier → φ ∈ y.carrier := rfl
theorem canonicalR_iff {A : Set (Formula ℕ)} {x y : MaxConsistent A} :
    canonicalR A x y ↔ ∀ φ : Formula ℕ, φ.box ∈ x.carrier → φ ∈ y.carrier := Iff.rfl
/-- Dual characterization of `canonicalR` via `Formula.dia`. -/
theorem canonicalR_iff_dia {A : Set (Formula ℕ)} {x y : MaxConsistent A} :
    canonicalR A x y ↔ ∀ φ : Formula ℕ, φ ∈ y.carrier → φ.dia ∈ x.carrier := by
  refine ⟨fun hR φ hy ↦ (x.dia_mem_iff_neg_box_neg φ).mpr fun hbox ↦
      ((y.neg_mem_iff φ).mp (hR φ.neg hbox)) hy, fun hD φ hbox ↦ ?_⟩
  by_contra hy
  have hdia := hD φ.neg ((y.neg_mem_iff φ).mpr hy); rw [Formula.dia_def, x.neg_mem_iff] at hdia
  exact hdia (x.mem_of_localDerives (.mp (.thm (Derives.box_mono (Derives.neg_neg_imp φ)))
    (.hyp hbox)))
/-- Canonical equivalence accessibility relation `E_A` on `MaxConsistent A`. -/
def canonicalE (A : Set (Formula ℕ)) (x y : MaxConsistent A) : Prop :=
  ∀ φ : Formula ℕ, φ.all ∈ x.carrier → φ ∈ y.carrier
lemma canonicalE_def (A : Set (Formula ℕ)) (x y : MaxConsistent A) :
    canonicalE A x y = ∀ φ : Formula ℕ, φ.all ∈ x.carrier → φ ∈ y.carrier := rfl
theorem canonicalE_iff {A : Set (Formula ℕ)} {x y : MaxConsistent A} :
    canonicalE A x y ↔ ∀ φ : Formula ℕ, φ.all ∈ x.carrier → φ ∈ y.carrier := Iff.rfl
/-- Dual characterization of `canonicalE` via `Formula.ex`. -/
theorem canonicalE_iff_ex {A : Set (Formula ℕ)} {x y : MaxConsistent A} :
    canonicalE A x y ↔ ∀ φ : Formula ℕ, φ ∈ y.carrier → φ.ex ∈ x.carrier := by
  refine ⟨fun hE φ hy ↦ (x.ex_mem_iff_neg_all_neg φ).mpr fun hall ↦
      ((y.neg_mem_iff φ).mp (hE φ.neg hall)) hy, fun hEx φ hall ↦ ?_⟩
  by_contra hy
  have hex := hEx φ.neg ((y.neg_mem_iff φ).mpr hy); rw [Formula.ex_def, x.neg_mem_iff] at hex
  exact hex (x.mem_of_localDerives (.mp (.thm (Derives.all_mono (Derives.neg_neg_imp φ)))
    (.hyp hall)))
/-- Reflexivity of `canonicalE A` whenever `Derives A (axS5T 0)`. -/
theorem canonicalE_refl {A : Set (Formula ℕ)} (hT : Derives A (axS5T 0))
    (x : MaxConsistent A) : canonicalE A x x :=
  fun φ hφ ↦ x.mem_of_localDerives (.mp (.thm (Derives.all_imp_of_axS5T hT φ)) (.hyp hφ))
/-- Transitivity of `canonicalE A` whenever `Derives A (axS54 0)`. -/
theorem canonicalE_trans {A : Set (Formula ℕ)} (h4 : Derives A (axS54 0))
    {x y z : MaxConsistent A} (hxy : canonicalE A x y) (hyz : canonicalE A y z) :
    canonicalE A x z := fun φ hφ ↦
  hyz φ (hxy φ.all (x.mem_of_localDerives
    (.mp (.thm (Derives.all_imp_all_all_of_axS54 h4 φ)) (.hyp hφ))))
/-- Symmetry of `canonicalE A` whenever `Derives A (axS5T 0)` and `Derives A (axS55 0)`. -/
theorem canonicalE_symm {A : Set (Formula ℕ)} (hT : Derives A (axS5T 0)) (h5 : Derives A (axS55 0))
    {x y : MaxConsistent A} (hxy : canonicalE A x y) : canonicalE A y x := by
  intro φ hφ; by_contra hx
  have hex := x.mem_of_localDerives (.mp (.thm (Derives.imp_ex_of_axS5T hT φ.neg))
    (.hyp ((x.neg_mem_iff φ).mpr hx)))
  have hall := x.mem_of_localDerives (.mp (.thm (Derives.ex_imp_all_ex_of_axS55 h5 φ.neg))
    (.hyp hex))
  exact ((y.ex_mem_iff_neg_all_neg φ.neg).mp (hxy φ.neg.ex hall))
    (y.mem_of_localDerives (.mp (.thm (Derives.all_mono (Derives.neg_neg_imp φ))) (.hyp hφ)))
/-- Whenever `S5AllAxioms ⊆ A`, `canonicalE A` is an equivalence relation. -/
theorem equivalence_canonicalE {A : Set (Formula ℕ)} (hS5 : S5AllAxioms ⊆ A) :
    Equivalence (canonicalE A) := by
  have hT : Derives A (axS5T 0) := .ax (hS5 (by simp [S5AllAxioms_def]))
  have h4 : Derives A (axS54 0) := .ax (hS5 (by simp [S5AllAxioms_def]))
  have h5 : Derives A (axS55 0) := .ax (hS5 (by simp [S5AllAxioms_def]))
  exact ⟨canonicalE_refl hT, fun h ↦ canonicalE_symm hT h5 h, fun h1 h2 ↦ canonicalE_trans h4 h1 h2⟩
/-- Canonical 2-frame `(MaxConsistent A, canonicalR A, canonicalE A)` for `A ⊇ S5AllAxioms`. -/
def canonicalFrame (A : Set (Formula ℕ)) (hS5 : S5AllAxioms ⊆ A) : TwoFrame.{0} where
  World := MaxConsistent A; R := canonicalR A; E := canonicalE A
  equiv_E := equivalence_canonicalE hS5
lemma canonicalFrame_def (A : Set (Formula ℕ)) (hS5 : S5AllAxioms ⊆ A) :
    canonicalFrame A hS5 =
      { World := MaxConsistent A, R := canonicalR A, E := canonicalE A,
        equiv_E := equivalence_canonicalE hS5 } := rfl
theorem canonicalFrame_world (A : Set (Formula ℕ)) (hS5 : S5AllAxioms ⊆ A) :
    (canonicalFrame A hS5).World = MaxConsistent A := rfl
@[simp] theorem canonicalFrame_R (A : Set (Formula ℕ)) (hS5 : S5AllAxioms ⊆ A)
    (x y : MaxConsistent A) : (canonicalFrame A hS5).R x y ↔ canonicalR A x y := Iff.rfl
@[simp] theorem canonicalFrame_E (A : Set (Formula ℕ)) (hS5 : S5AllAxioms ⊆ A)
    (x y : MaxConsistent A) : (canonicalFrame A hS5).E x y ↔ canonicalE A x y := Iff.rfl
/-- Canonical valuation sending propositional variable `p` to `{x | Formula.var p ∈ x.carrier}`. -/
def canonicalVal (A : Set (Formula ℕ)) (p : ℕ) : Set (MaxConsistent A) :=
  {x | Formula.var p ∈ x.carrier}
lemma canonicalVal_def (A : Set (Formula ℕ)) (p : ℕ) :
    canonicalVal A p = {x | Formula.var p ∈ x.carrier} := rfl
@[simp] theorem mem_canonicalVal_iff {A : Set (Formula ℕ)} {p : ℕ} {x : MaxConsistent A} :
    x ∈ canonicalVal A p ↔ Formula.var p ∈ x.carrier := Iff.rfl

/-- Box Existence Lemma: `□φ ∈ x` iff `φ ∈ y` for all `R_A`-successors `y` of `x`. -/
theorem box_mem_iff_forall_canonicalR {A : Set (Formula ℕ)} (x : MaxConsistent A)
    (φ : Formula ℕ) :
    φ.box ∈ x.carrier ↔ ∀ y : MaxConsistent A, canonicalR A x y → φ ∈ y.carrier := by
  refine ⟨fun hbox y hxy ↦ hxy φ hbox, fun hall ↦ ?_⟩; by_contra hnot
  have hcons : Consistent A (insert φ.neg {ψ | ψ.box ∈ x.carrier}) := by
    rw [consistent_insert_neg_iff, localDerives_iff_conjList]; rintro ⟨l, hl, hd⟩
    have hboxl : Formula.conjList (l.map Formula.box) ∈ x.carrier :=
      (x.conjList_mem_iff _).mpr fun χ hχ ↦ by
        obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hχ; exact hl ψ hψ
    exact hnot (x.mem_of_localDerives (.mp (.thm (Derives.imp_trans (Derives.box_conjList l)
      (Derives.box_mono hd))) (.hyp hboxl)))
  obtain ⟨y, hy⟩ := exists_maxConsistent_superset hcons
  exact ((y.neg_mem_iff φ).mp (hy (Set.mem_insert _ _)))
    (hall y fun ψ hψ ↦ hy (Set.mem_insert_of_mem _ hψ))
/-- Diamond Existence Lemma: `◇φ ∈ x` iff `∃ y, R_A x y ∧ φ ∈ y`. -/
theorem dia_mem_iff_exists_canonicalR {A : Set (Formula ℕ)} (x : MaxConsistent A)
    (φ : Formula ℕ) :
    φ.dia ∈ x.carrier ↔ ∃ y : MaxConsistent A, canonicalR A x y ∧ φ ∈ y.carrier := by
  rw [x.dia_mem_iff_neg_box_neg, box_mem_iff_forall_canonicalR]
  push Not; simp only [MaxConsistent.neg_mem_iff, not_not]
/-- Universal Existence Lemma: `∀φ ∈ x` iff `φ ∈ y` for all `E_A`-successors `y` of `x`. -/
theorem all_mem_iff_forall_canonicalE {A : Set (Formula ℕ)} (x : MaxConsistent A)
    (φ : Formula ℕ) :
    φ.all ∈ x.carrier ↔ ∀ y : MaxConsistent A, canonicalE A x y → φ ∈ y.carrier := by
  refine ⟨fun hall y hxy ↦ hxy φ hall, fun hfor ↦ ?_⟩; by_contra hnot
  have hcons : Consistent A (insert φ.neg {ψ | ψ.all ∈ x.carrier}) := by
    rw [consistent_insert_neg_iff, localDerives_iff_conjList]; rintro ⟨l, hl, hd⟩
    have halll : Formula.conjList (l.map Formula.all) ∈ x.carrier :=
      (x.conjList_mem_iff _).mpr fun χ hχ ↦ by
        obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hχ; exact hl ψ hψ
    exact hnot (x.mem_of_localDerives (.mp (.thm (Derives.imp_trans (Derives.all_conjList l)
      (Derives.all_mono hd))) (.hyp halll)))
  obtain ⟨y, hy⟩ := exists_maxConsistent_superset hcons
  exact ((y.neg_mem_iff φ).mp (hy (Set.mem_insert _ _)))
    (hfor y fun ψ hψ ↦ hy (Set.mem_insert_of_mem _ hψ))
/-- Existential Existence Lemma: `∃φ ∈ x` iff `∃ y, E_A x y ∧ φ ∈ y`. -/
theorem ex_mem_iff_exists_canonicalE {A : Set (Formula ℕ)} (x : MaxConsistent A)
    (φ : Formula ℕ) :
    φ.ex ∈ x.carrier ↔ ∃ y : MaxConsistent A, canonicalE A x y ∧ φ ∈ y.carrier := by
  rw [x.ex_mem_iff_neg_all_neg, all_mem_iff_forall_canonicalE]
  push Not; simp only [MaxConsistent.neg_mem_iff, not_not]
/-- Canonicity of $\mathrm{T}$: if `Derives A (axT 0)`, then `canonicalR A` is reflexive. -/
theorem canonicalR_refl {A : Set (Formula ℕ)} (hT : Derives A (axT 0))
    (x : MaxConsistent A) : canonicalR A x x :=
  fun φ hφ ↦ x.mem_of_localDerives (.mp (.thm (Derives.box_imp_of_axT hT φ)) (.hyp hφ))
/-- Canonicity of $4$: if `Derives A (ax4 0)`, then `canonicalR A` is transitive. -/
theorem canonicalR_trans {A : Set (Formula ℕ)} (h4 : Derives A (ax4 0))
    {x y z : MaxConsistent A} (hxy : canonicalR A x y) (hyz : canonicalR A y z) :
    canonicalR A x z := fun φ hφ ↦
  hyz φ (hxy φ.box (x.mem_of_localDerives
    (.mp (.thm (Derives.box_imp_box_box_of_ax4 h4 φ)) (.hyp hφ))))
/-- Canonicity of $\mathrm{T}$ on `canonicalFrame A hS5`. -/
theorem canonicalFrame_isRefl {A : Set (Formula ℕ)} (hS5 : S5AllAxioms ⊆ A)
    (hT : Derives A (axT 0)) : (canonicalFrame A hS5).toKripkeFrame.IsRefl := canonicalR_refl hT
/-- Canonicity of $4$ on `canonicalFrame A hS5`. -/
theorem canonicalFrame_isTrans {A : Set (Formula ℕ)} (hS5 : S5AllAxioms ⊆ A)
    (h4 : Derives A (ax4 0)) : (canonicalFrame A hS5).toKripkeFrame.IsTrans :=
  fun _ _ _ hxy hyz ↦ canonicalR_trans h4 hxy hyz

/-- Canonicity of $\mathrm{com}^l$: if `S5AllAxioms ⊆ A` and `Derives A (comL 0)`, then
`canonicalFrame A hS5` satisfies left commutativity. -/
theorem canonicalFrame_leftComm {A : Set (Formula ℕ)} (hS5 : S5AllAxioms ⊆ A)
    (hL : Derives A (comL 0)) : (canonicalFrame A hS5).LeftComm := by
  classical
  intro x y z hxy hyz
  have hcons : Consistent A ({φ | φ.box ∈ x.carrier} ∪ {ψ | ψ.all ∈ z.carrier}) := by
    rw [consistent_iff, localDerives_iff_conjList]; rintro ⟨l, hl, hd⟩
    let l₁ := l.filter (fun χ ↦ decide (χ.box ∈ x.carrier))
    let l₂ := l.filter (fun χ ↦ decide (χ.all ∈ z.carrier))
    let Φ := Formula.conjList l₁; let Ψ := Formula.conjList l₂
    have himp_l : Derives A ((Φ.and Ψ).imp (Formula.conjList l)) := by
      refine Derives.imp_conjList fun χ hχ ↦ ?_
      rcases hl χ hχ with hx | hz
      · change χ.box ∈ x.carrier at hx
        exact Derives.imp_trans (Derives.and_left_imp Φ Ψ)
          (Derives.conjList_imp_mem (List.mem_filter.mpr ⟨hχ, by simp [hx]⟩))
      · change χ.all ∈ z.carrier at hz
        exact Derives.imp_trans (Derives.and_right_imp Φ Ψ)
          (Derives.conjList_imp_mem (List.mem_filter.mpr ⟨hχ, by simp [hz]⟩))
    have hnot : Derives A (Ψ.imp Φ.neg) :=
      Derives.mp (Derives.neg_and_imp_imp_neg Φ Ψ) (Derives.imp_trans himp_l hd)
    have hΦbox : Φ.box ∈ x.carrier := x.mem_of_localDerives (.mp (.thm (Derives.box_conjList l₁))
      (.hyp ((x.conjList_mem_iff _).mpr fun χ hχ ↦ by
        obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hχ; simpa [l₁] using (List.mem_filter.mp hφ).2)))
    have hΨall : Ψ.all ∈ z.carrier := z.mem_of_localDerives (.mp (.thm (Derives.all_conjList l₂))
      (.hyp ((z.conjList_mem_iff _).mpr fun χ hχ ↦ by
        obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hχ; simpa [l₂] using (List.mem_filter.mp hψ).2)))
    have hdia_ex_x := x.mem_of_localDerives (.mp (.thm (Derives.ex_dia_imp_dia_ex_of_comL hL Ψ.all))
      (.hyp ((canonicalE_iff_ex.mp hxy) Ψ.all.dia ((canonicalR_iff_dia.mp hyz) Ψ.all hΨall))))
    have hS5T : Derives A (axS5T 0) := .ax (hS5 (by simp [S5AllAxioms_def]))
    have hS55 : Derives A (axS55 0) := .ax (hS5 (by simp [S5AllAxioms_def]))
    have hΦnegdia := x.mem_of_localDerives (.mp (.thm (Derives.dia_mono
      (Derives.imp_trans (Derives.ex_all_imp_all_of_axS55 hS55 Ψ)
        (Derives.imp_trans (Derives.all_imp_of_axS5T hS5T Ψ) hnot)))) (.hyp hdia_ex_x))
    rw [Formula.dia_def, x.neg_mem_iff] at hΦnegdia
    exact hΦnegdia (x.mem_of_localDerives
      (.mp (.thm (Derives.box_mono (Derives.neg_neg_imp Φ))) (.hyp hΦbox)))
  obtain ⟨w, hw⟩ := exists_maxConsistent_superset hcons
  exact ⟨w, fun φ hφ ↦ hw (Or.inl hφ),
    (equivalence_canonicalE hS5).symm fun ψ hψ ↦ hw (Or.inr hψ)⟩
/-- Canonicity of $\mathrm{com}^r$: if `S5AllAxioms ⊆ A` and `Derives A (comR 0)`, then
`canonicalFrame A hS5` satisfies right commutativity. -/
theorem canonicalFrame_rightComm {A : Set (Formula ℕ)} (hS5 : S5AllAxioms ⊆ A)
    (hR : Derives A (comR 0)) : (canonicalFrame A hS5).RightComm := by
  classical
  intro x y z hxy hyz
  have hcons : Consistent A ({φ | φ.all ∈ x.carrier} ∪
      {χ | ∃ ψ : Formula ℕ, χ = ψ.dia ∧ ψ ∈ z.carrier}) := by
    rw [consistent_iff, localDerives_iff_conjList]; rintro ⟨l, hl, hd⟩
    let l₁ := l.filter (fun χ ↦ decide (χ.all ∈ x.carrier))
    let l₂ := l.filterMap
      (fun χ ↦ if h : ∃ ψ : Formula ℕ, χ = ψ.dia ∧ ψ ∈ z.carrier then some h.choose else none)
    let Φ := Formula.conjList l₁; let Ψ := Formula.conjList l₂
    have hl₂_mem : ∀ ψ ∈ l₂, ψ ∈ z.carrier := fun ψ hψ ↦ by
      obtain ⟨χ, -, hχ⟩ := List.mem_filterMap.mp hψ
      split_ifs at hχ with hex; simpa [← Option.some.inj hχ] using hex.choose_spec.2
    have himp_l : Derives A ((Φ.and (Formula.conjList (l₂.map Formula.dia))).imp
        (Formula.conjList l)) := by
      refine Derives.imp_conjList fun χ hχ ↦ ?_
      by_cases hx : χ.all ∈ x.carrier
      · exact Derives.imp_trans (Derives.and_left_imp _ _)
          (Derives.conjList_imp_mem (List.mem_filter.mpr ⟨hχ, by simp [hx]⟩))
      · have hex : ∃ ψ : Formula ℕ, χ = ψ.dia ∧ ψ ∈ z.carrier :=
          (hl χ hχ).elim (fun hx' ↦ False.elim (hx hx')) id
        exact Derives.imp_trans (Derives.and_right_imp _ _) (Derives.conjList_imp_mem
          (List.mem_map.mpr ⟨hex.choose, List.mem_filterMap.mpr ⟨χ, hχ, by simp [hex]⟩,
            hex.choose_spec.1.symm⟩))
    have hcomp := Derives.imp_trans (Derives.imp_and (Derives.and_left_imp _ _)
      (Derives.imp_trans (Derives.and_right_imp _ _) (Derives.dia_conjList l₂))) himp_l
    have hΦ_box := Derives.imp_trans
      (Derives.mp (Derives.neg_and_imp_left Φ Ψ.dia) (Derives.imp_trans hcomp hd))
      (by rw [Formula.dia_def]; exact .dne Ψ.neg.box)
    have hΦall : Φ.all ∈ x.carrier := x.mem_of_localDerives (.mp (.thm (Derives.all_conjList l₁))
      (.hyp ((x.conjList_mem_iff _).mpr fun χ hχ ↦ by
        obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hχ; simpa [l₁] using (List.mem_filter.mp hφ).2)))
    have hbox_x := x.mem_of_localDerives (.mp (.thm (Derives.imp_trans (Derives.all_mono hΦ_box)
      (Derives.all_box_imp_box_all_of_comR hR Ψ.neg))) (.hyp hΦall))
    exact (z.neg_mem_iff Ψ).mp (hyz Ψ.neg (hxy Ψ.neg.all hbox_x))
      ((z.conjList_mem_iff l₂).mpr hl₂_mem)
  obtain ⟨w, hw⟩ := exists_maxConsistent_superset hcons
  exact ⟨w, fun φ hφ ↦ hw (Or.inl hφ),
    canonicalR_iff_dia.mpr fun ψ hψ ↦ hw (Or.inr ⟨ψ, rfl, hψ⟩)⟩

/-- Helper extracting `S5AllAxioms ⊆ A` from `MKAxioms ⊆ A`. -/
theorem s5AllAxioms_subset_of_mk {A : Set (Formula ℕ)} (hMK : MKAxioms ⊆ A) : S5AllAxioms ⊆ A :=
  Set.Subset.trans (by rw [MKAxioms_def]; exact Set.subset_union_left) hMK
/-- Helper extracting `Derives A (comL 0)` from `MKAxioms ⊆ A`. -/
theorem derives_comL_of_mk {A : Set (Formula ℕ)} (hMK : MKAxioms ⊆ A) : Derives A (comL 0) :=
  .ax (hMK (by rw [MKAxioms_def]; simp))
/-- Helper extracting `MKAxioms ⊆ A` from `MKBAxioms ⊆ A`. -/
theorem mkAxioms_subset_of_mkb {A : Set (Formula ℕ)} (hMKB : MKBAxioms ⊆ A) : MKAxioms ⊆ A :=
  Set.Subset.trans (by rw [MKBAxioms_def]; exact Set.subset_union_left) hMKB
/-- Helper extracting `Derives A (comR 0)` from `MKBAxioms ⊆ A`. -/
theorem derives_comR_of_mkb {A : Set (Formula ℕ)} (hMKB : MKBAxioms ⊆ A) : Derives A (comR 0) :=
  .ax (hMKB (by rw [MKBAxioms_def]; simp))

/-- Whenever `MGrzAxioms ⊆ A`, `canonicalFrame` is an `MS4`-frame. -/
theorem canonicalFrame_isMS4Frame_of_mgrz {A : Set (Formula ℕ)} (h : MGrzAxioms ⊆ A) :
    (canonicalFrame A (s5AllAxioms_subset_of_mk (Set.Subset.trans
      (by rw [MGrzAxioms_def]; exact Set.subset_union_right) h))).IsMS4Frame := by
  have hMK : MKAxioms ⊆ A :=
    Set.Subset.trans (by rw [MGrzAxioms_def]; exact Set.subset_union_right) h
  have hGrz : Derives A (axGrz 0) := .ax (h (by rw [MGrzAxioms_def]; simp))
  exact ⟨canonicalFrame_leftComm (s5AllAxioms_subset_of_mk hMK) (derives_comL_of_mk hMK),
    canonicalFrame_isRefl _ (Derives.axT_of_axGrz hGrz),
    canonicalFrame_isTrans _ (Derives.ax4_of_axGrz hGrz)⟩

/-- Whenever `MGrzBAxioms ⊆ A`, `canonicalFrame` is an `MS4B`-frame. -/
theorem canonicalFrame_isMS4BFrame_of_mgrzb {A : Set (Formula ℕ)} (h : MGrzBAxioms ⊆ A) :
    (canonicalFrame A (s5AllAxioms_subset_of_mk (mkAxioms_subset_of_mkb
      (Set.Subset.trans (by rw [MGrzBAxioms_def]; exact Set.subset_union_right)
        h)))).IsMS4BFrame := by
  have hMKB : MKBAxioms ⊆ A :=
    Set.Subset.trans (by rw [MGrzBAxioms_def]; exact Set.subset_union_right) h
  have hMK := mkAxioms_subset_of_mkb hMKB
  have hGrz : Derives A (axGrz 0) := .ax (h (by rw [MGrzBAxioms_def]; simp))
  exact ⟨⟨canonicalFrame_leftComm (s5AllAxioms_subset_of_mk hMK) (derives_comL_of_mk hMK),
      canonicalFrame_rightComm (s5AllAxioms_subset_of_mk hMK) (derives_comR_of_mkb hMKB)⟩,
    canonicalFrame_isRefl _ (Derives.axT_of_axGrz hGrz),
    canonicalFrame_isTrans _ (Derives.ax4_of_axGrz hGrz)⟩

end CanonicalFrame

/-! ### Definable Subsets, Maximal Points, and Strongly Maximal Points -/

section DefinableAndMaximality

/-- Canonical truth set `v_A(φ) = {x : MaxConsistent A | φ ∈ x.carrier}`. -/
def canonicalTruthSet (A : Set (Formula ℕ)) (φ : Formula ℕ) : Set (MaxConsistent A) :=
  {x | φ ∈ x.carrier}
lemma canonicalTruthSet_def (A : Set (Formula ℕ)) (φ : Formula ℕ) :
    canonicalTruthSet A φ = {x | φ ∈ x.carrier} := rfl
@[simp] theorem mem_canonicalTruthSet_iff {A : Set (Formula ℕ)} {φ : Formula ℕ}
    {x : MaxConsistent A} : x ∈ canonicalTruthSet A φ ↔ φ ∈ x.carrier := Iff.rfl
@[simp] theorem canonicalTruthSet_bot (A : Set (Formula ℕ)) :
    canonicalTruthSet A .bot = ∅ := by ext x; simp
@[simp] theorem canonicalTruthSet_top (A : Set (Formula ℕ)) :
    canonicalTruthSet A Formula.top = Set.univ := by ext x; simp
@[simp] theorem canonicalTruthSet_neg (A : Set (Formula ℕ)) (φ : Formula ℕ) :
    canonicalTruthSet A φ.neg = (canonicalTruthSet A φ)ᶜ := by ext x; simp
@[simp] theorem canonicalTruthSet_and (A : Set (Formula ℕ)) (φ ψ : Formula ℕ) :
    canonicalTruthSet A (φ.and ψ) = canonicalTruthSet A φ ∩ canonicalTruthSet A ψ := by ext x; simp
@[simp] theorem canonicalTruthSet_or (A : Set (Formula ℕ)) (φ ψ : Formula ℕ) :
    canonicalTruthSet A (φ.or ψ) = canonicalTruthSet A φ ∪ canonicalTruthSet A ψ := by ext x; simp
@[simp] theorem canonicalTruthSet_imp (A : Set (Formula ℕ)) (φ ψ : Formula ℕ) :
    canonicalTruthSet A (φ.imp ψ) = (canonicalTruthSet A φ)ᶜ ∪ canonicalTruthSet A ψ := by
  ext x; simp [imp_iff_not_or]
/-- `E`-saturation `E[U] = {y | ∃ x ∈ U, canonicalE A x y}` of `U : Set (MaxConsistent A)`. -/
def canonicalEImage (A : Set (Formula ℕ)) (U : Set (MaxConsistent A)) :
    Set (MaxConsistent A) := {y | ∃ x ∈ U, canonicalE A x y}
lemma canonicalEImage_def (A : Set (Formula ℕ)) (U : Set (MaxConsistent A)) :
    canonicalEImage A U = {y | ∃ x ∈ U, canonicalE A x y} := rfl
@[simp] theorem mem_canonicalEImage_iff {A : Set (Formula ℕ)} {U : Set (MaxConsistent A)}
    {y : MaxConsistent A} : y ∈ canonicalEImage A U ↔ ∃ x ∈ U, canonicalE A x y := Iff.rfl
/-- Whenever `S5AllAxioms ⊆ A`, `E[v_A(φ)] = v_A(∃φ)`. -/
theorem canonicalEImage_canonicalTruthSet {A : Set (Formula ℕ)} (hS5 : S5AllAxioms ⊆ A)
    (φ : Formula ℕ) :
    canonicalEImage A (canonicalTruthSet A φ) = canonicalTruthSet A φ.ex := by
  ext y; have hE := equivalence_canonicalE hS5
  simp only [mem_canonicalEImage_iff, mem_canonicalTruthSet_iff, ex_mem_iff_exists_canonicalE]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hE.symm hxy, hx⟩, fun ⟨x, hyx, hx⟩ ↦ ⟨x, hx, hE.symm hyx⟩⟩
/-- When `Derives A (axS5T 0)`, every subset is contained in its `E`-saturation. -/
theorem subset_canonicalEImage {A : Set (Formula ℕ)} (hT : Derives A (axS5T 0))
    (U : Set (MaxConsistent A)) : U ⊆ canonicalEImage A U :=
  fun x hx ↦ ⟨x, hx, canonicalE_refl hT x⟩
/-- A subset `U : Set (MaxConsistent A)` is definable if `U = canonicalTruthSet A φ`. -/
def IsDefinable (A : Set (Formula ℕ)) (U : Set (MaxConsistent A)) : Prop :=
  ∃ φ : Formula ℕ, U = canonicalTruthSet A φ
lemma isDefinable_def (A : Set (Formula ℕ)) (U : Set (MaxConsistent A)) :
    IsDefinable A U = ∃ φ : Formula ℕ, U = canonicalTruthSet A φ := rfl
theorem isDefinable_iff {A : Set (Formula ℕ)} {U : Set (MaxConsistent A)} :
    IsDefinable A U ↔ ∃ φ : Formula ℕ, U = canonicalTruthSet A φ := Iff.rfl
theorem isDefinable_canonicalTruthSet (A : Set (Formula ℕ)) (φ : Formula ℕ) :
    IsDefinable A (canonicalTruthSet A φ) := ⟨φ, rfl⟩
theorem isDefinable_empty (A : Set (Formula ℕ)) : IsDefinable A ∅ :=
  ⟨.bot, (canonicalTruthSet_bot A).symm⟩
theorem isDefinable_univ (A : Set (Formula ℕ)) : IsDefinable A Set.univ :=
  ⟨Formula.top, (canonicalTruthSet_top A).symm⟩
theorem IsDefinable.compl {A : Set (Formula ℕ)} {U : Set (MaxConsistent A)}
    (h : IsDefinable A U) : IsDefinable A Uᶜ := by
  obtain ⟨φ, rfl⟩ := h; exact ⟨φ.neg, (canonicalTruthSet_neg A φ).symm⟩
theorem IsDefinable.inter {A : Set (Formula ℕ)} {U V : Set (MaxConsistent A)}
    (hU : IsDefinable A U) (hV : IsDefinable A V) : IsDefinable A (U ∩ V) := by
  obtain ⟨φ, rfl⟩ := hU; obtain ⟨ψ, rfl⟩ := hV
  exact ⟨φ.and ψ, (canonicalTruthSet_and A φ ψ).symm⟩
theorem IsDefinable.union {A : Set (Formula ℕ)} {U V : Set (MaxConsistent A)}
    (hU : IsDefinable A U) (hV : IsDefinable A V) : IsDefinable A (U ∪ V) := by
  obtain ⟨φ, rfl⟩ := hU; obtain ⟨ψ, rfl⟩ := hV
  exact ⟨φ.or ψ, (canonicalTruthSet_or A φ ψ).symm⟩
theorem IsDefinable.canonicalEImage {A : Set (Formula ℕ)} (hS5 : S5AllAxioms ⊆ A)
    {U : Set (MaxConsistent A)} (h : IsDefinable A U) : IsDefinable A (canonicalEImage A U) := by
  obtain ⟨φ, rfl⟩ := h; exact ⟨φ.ex, canonicalEImage_canonicalTruthSet hS5 φ⟩
private lemma isDefinable_list_forall (A : Set (Formula ℕ)) (l : List (Formula ℕ)) :
    IsDefinable A {x : MaxConsistent A | ∀ ψ ∈ l, ψ ∈ x.carrier} :=
  ⟨Formula.conjList l, by ext x; simp [MaxConsistent.conjList_mem_iff]⟩
/-- Set `max U` of `R`-maximal points of `U : Set (MaxConsistent A)`. -/
def maxSet (A : Set (Formula ℕ)) (U : Set (MaxConsistent A)) : Set (MaxConsistent A) :=
  {x ∈ U | ∀ y ∈ U, canonicalR A x y → x = y}
lemma maxSet_def (A : Set (Formula ℕ)) (U : Set (MaxConsistent A)) :
    maxSet A U = {x ∈ U | ∀ y ∈ U, canonicalR A x y → x = y} := rfl
@[simp] theorem mem_maxSet_iff {A : Set (Formula ℕ)} {U : Set (MaxConsistent A)}
    {x : MaxConsistent A} :
    x ∈ maxSet A U ↔ x ∈ U ∧ ∀ y ∈ U, canonicalR A x y → x = y := Iff.rfl
theorem maxSet_subset (A : Set (Formula ℕ)) (U : Set (MaxConsistent A)) :
    maxSet A U ⊆ U := fun _ hx ↦ hx.1
theorem mem_maxSet_of_subset {A : Set (Formula ℕ)} {U V : Set (MaxConsistent A)}
    {x : MaxConsistent A} (hxV : x ∈ maxSet A V) (hxU : x ∈ U) (hUV : U ⊆ V) :
    x ∈ maxSet A U := ⟨hxU, fun y hy hxy ↦ hxV.2 y (hUV hy) hxy⟩
/-- Derived composition relation `Q = R ∘ E` on `MaxConsistent A`. -/
def canonicalQ (A : Set (Formula ℕ)) (x y : MaxConsistent A) : Prop :=
  ∃ z : MaxConsistent A, canonicalR A x z ∧ canonicalE A z y
lemma canonicalQ_def (A : Set (Formula ℕ)) (x y : MaxConsistent A) :
    canonicalQ A x y = ∃ z : MaxConsistent A, canonicalR A x z ∧ canonicalE A z y := rfl
theorem canonicalQ_iff {A : Set (Formula ℕ)} {x y : MaxConsistent A} :
    canonicalQ A x y ↔ ∃ z : MaxConsistent A, canonicalR A x z ∧ canonicalE A z y := Iff.rfl
theorem canonicalQ_iff_frame_Q {A : Set (Formula ℕ)} (hS5 : S5AllAxioms ⊆ A)
    {x y : MaxConsistent A} : canonicalQ A x y ↔ (canonicalFrame A hS5).Q x y := Iff.rfl
theorem canonicalQ_of_R {A : Set (Formula ℕ)} (hS5 : S5AllAxioms ⊆ A)
    {x y : MaxConsistent A} (h : canonicalR A x y) : canonicalQ A x y :=
  TwoFrame.Q_of_R (F := canonicalFrame A hS5) h
theorem canonicalQ_comp_E {A : Set (Formula ℕ)} (hS5 : S5AllAxioms ⊆ A)
    {x y z : MaxConsistent A} (hxy : canonicalQ A x y) (hyz : canonicalE A y z) :
    canonicalQ A x z := TwoFrame.Q_comp_E (F := canonicalFrame A hS5) hxy hyz
theorem E_comp_canonicalQ {A : Set (Formula ℕ)} (hS5 : S5AllAxioms ⊆ A) (hL : Derives A (comL 0))
    {x y z : MaxConsistent A} (hxy : canonicalE A x y) (hyz : canonicalQ A y z) :
    canonicalQ A x z := TwoFrame.E_comp_Q (canonicalFrame_leftComm hS5 hL) hxy hyz
theorem canonicalQ_trans {A : Set (Formula ℕ)} (hS5 : S5AllAxioms ⊆ A) (hL : Derives A (comL 0))
    (h4 : Derives A (ax4 0)) {x y z : MaxConsistent A} (hxy : canonicalQ A x y)
    (hyz : canonicalQ A y z) : canonicalQ A x z :=
  TwoFrame.Q_trans (canonicalFrame_leftComm hS5 hL) (canonicalFrame_isTrans hS5 h4) hxy hyz
/-- Set `smax U` of strongly maximal points of `U : Set (MaxConsistent A)`. -/
def smaxSet (A : Set (Formula ℕ)) (U : Set (MaxConsistent A)) : Set (MaxConsistent A) :=
  {x ∈ maxSet A U | ∀ y ∈ U, canonicalQ A x y → canonicalE A x y}
lemma smaxSet_def (A : Set (Formula ℕ)) (U : Set (MaxConsistent A)) :
    smaxSet A U = {x ∈ maxSet A U | ∀ y ∈ U, canonicalQ A x y → canonicalE A x y} := rfl
@[simp] theorem mem_smaxSet_iff {A : Set (Formula ℕ)} {U : Set (MaxConsistent A)}
    {x : MaxConsistent A} :
    x ∈ smaxSet A U ↔ x ∈ maxSet A U ∧ ∀ y ∈ U, canonicalQ A x y → canonicalE A x y := Iff.rfl
theorem smaxSet_subset_maxSet (A : Set (Formula ℕ)) (U : Set (MaxConsistent A)) :
    smaxSet A U ⊆ maxSet A U := fun _ hx ↦ hx.1
theorem smaxSet_subset (A : Set (Formula ℕ)) (U : Set (MaxConsistent A)) :
    smaxSet A U ⊆ U := (maxSet_subset A U).trans' (smaxSet_subset_maxSet A U)
/-- On any `E`-saturated set `V`, `smaxSet A V = maxSet A V`. -/
theorem smaxSet_eq_maxSet_of_eSaturated {A : Set (Formula ℕ)} (hS5 : S5AllAxioms ⊆ A)
    {V : Set (MaxConsistent A)} (hV : ∀ x y, x ∈ V → canonicalE A x y → y ∈ V) :
    smaxSet A V = maxSet A V := by
  refine Set.Subset.antisymm (smaxSet_subset_maxSet A V) fun x hx ↦
    ⟨hx, fun y hy ⟨z, hxz, hzy⟩ ↦ ?_⟩
  have hzV : z ∈ V := hV y z hy ((equivalence_canonicalE hS5).symm hzy)
  exact (hx.2 z hzV hxz) ▸ hzy
/-- For any set `U`, `smaxSet A (canonicalEImage A U) = maxSet A (canonicalEImage A U)`. -/
theorem smaxSet_canonicalEImage_eq_maxSet {A : Set (Formula ℕ)} (hS5 : S5AllAxioms ⊆ A)
    (U : Set (MaxConsistent A)) :
    smaxSet A (canonicalEImage A U) = maxSet A (canonicalEImage A U) :=
  smaxSet_eq_maxSet_of_eSaturated hS5 fun _ _ ⟨u, hu, hux⟩ hxy ↦
    ⟨u, hu, (equivalence_canonicalE hS5).trans hux hxy⟩
/-- Set of irreflexive `R`-maximal points of `U` (`R[x] ∩ U = ∅`). -/
def irreflMaxSet (A : Set (Formula ℕ)) (U : Set (MaxConsistent A)) : Set (MaxConsistent A) :=
  {x ∈ U | ∀ y ∈ U, ¬ canonicalR A x y}
lemma irreflMaxSet_def (A : Set (Formula ℕ)) (U : Set (MaxConsistent A)) :
    irreflMaxSet A U = {x ∈ U | ∀ y ∈ U, ¬ canonicalR A x y} := rfl
@[simp] theorem mem_irreflMaxSet_iff {A : Set (Formula ℕ)} {U : Set (MaxConsistent A)}
    {x : MaxConsistent A} :
    x ∈ irreflMaxSet A U ↔ x ∈ U ∧ ∀ y ∈ U, ¬ canonicalR A x y := Iff.rfl
/-- Set of irreflexive strongly maximal points of `U` (`Q[x] ∩ U = ∅` and `R[x] ∩ U = ∅`). -/
def irreflSmaxSet (A : Set (Formula ℕ)) (U : Set (MaxConsistent A)) : Set (MaxConsistent A) :=
  {x ∈ irreflMaxSet A U | ∀ y ∈ U, ¬ canonicalQ A x y}
lemma irreflSmaxSet_def (A : Set (Formula ℕ)) (U : Set (MaxConsistent A)) :
    irreflSmaxSet A U = {x ∈ irreflMaxSet A U | ∀ y ∈ U, ¬ canonicalQ A x y} := rfl
@[simp] theorem mem_irreflSmaxSet_iff {A : Set (Formula ℕ)} {U : Set (MaxConsistent A)}
    {x : MaxConsistent A} :
    x ∈ irreflSmaxSet A U ↔ x ∈ irreflMaxSet A U ∧ ∀ y ∈ U, ¬ canonicalQ A x y := Iff.rfl
theorem irreflSmaxSet_subset_irreflMaxSet (A : Set (Formula ℕ)) (U : Set (MaxConsistent A)) :
    irreflSmaxSet A U ⊆ irreflMaxSet A U := fun _ hx ↦ hx.1
theorem irreflSmaxSet_subset (A : Set (Formula ℕ)) (U : Set (MaxConsistent A)) :
    irreflSmaxSet A U ⊆ U := fun _ hx ↦ hx.1.1

end DefinableAndMaximality

/-! ### Fine–Esakia Principle and Selective Filtration Lemmas (`MGrz` / `MGrzB`) -/

section MGrzSelectiveFiltration

private lemma exists_upper_mem_chain_box {A : Set (Formula ℕ)} (h4 : Derives A (ax4 0))
    {P : Set (MaxConsistent A)} {c : Set {y : MaxConsistent A // y ∈ P}}
    (hc : IsChain (fun a b : {y // y ∈ P} ↦ canonicalR A a.1 b.1) c) (hne : c.Nonempty) :
    ∀ l : List (Formula ℕ), (∀ ψ ∈ l, ∃ y ∈ c, ψ.box ∈ y.1.carrier) →
      ∃ u ∈ c, ∀ ψ ∈ l, ψ.box ∈ u.1.carrier
  | [], _ => let ⟨u, hu⟩ := hne; ⟨u, hu, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | ψ :: tl, h => by
    obtain ⟨u₁, hu₁, hψu₁⟩ := h ψ List.mem_cons_self
    obtain ⟨u₂, hu₂, htlu₂⟩ := exists_upper_mem_chain_box h4 hc hne tl
      fun χ hχ ↦ h χ (List.mem_cons_of_mem ψ hχ)
    by_cases heq : u₁ = u₂
    · subst heq
      exact ⟨u₁, hu₁, fun χ hχ ↦ (List.mem_cons.mp hχ).elim (fun e ↦ e ▸ hψu₁) (htlu₂ χ)⟩
    · rcases hc hu₁ hu₂ heq with h12 | h21
      · refine ⟨u₂, hu₂, fun χ hχ ↦ (List.mem_cons.mp hχ).elim (fun e ↦ e ▸ ?_) (htlu₂ χ)⟩
        exact h12 ψ.box (u₁.1.mem_of_localDerives
          (.mp (.thm (Derives.box_imp_box_box_of_ax4 h4 ψ)) (.hyp hψu₁)))
      · refine ⟨u₁, hu₁, fun χ hχ ↦ (List.mem_cons.mp hχ).elim (fun e ↦ e ▸ hψu₁) fun htl ↦ ?_⟩
        exact h21 χ.box (u₂.1.mem_of_localDerives
          (.mp (.thm (Derives.box_imp_box_box_of_ax4 h4 χ)) (.hyp (htlu₂ χ htl))))

/-- Fine–Esakia Principle: in the canonical model of any logic extending `Grz`, every point
`x ∈ U` of a definable subset `U` sees a maximal point `m ∈ maxSet A U` via `canonicalR A`. -/
theorem exists_canonicalR_mem_maxSet {A : Set (Formula ℕ)} (hGrz : Derives A (axGrz 0))
    {U : Set (MaxConsistent A)} (hU : IsDefinable A U) {x : MaxConsistent A} (hx : x ∈ U) :
    ∃ m ∈ maxSet A U, canonicalR A x m := by
  obtain ⟨φ, rfl⟩ := hU
  have hT := Derives.axT_of_axGrz hGrz; have h4 := Derives.ax4_of_axGrz hGrz
  let P : Set (MaxConsistent A) := {y | canonicalR A x y ∧ φ ∈ y.carrier}
  let r : {y // y ∈ P} → {y // y ∈ P} → Prop := fun a b ↦ canonicalR A a.1 b.1
  have hchains : ∀ c : Set {y // y ∈ P}, IsChain r c → c.Nonempty → ∃ ub, ∀ a ∈ c, r a ub := by
    intro c hc hne
    have hcons : Consistent A (insert φ {ψ | ∃ y ∈ c, ψ.box ∈ y.1.carrier}) := by
      rw [consistent_insert_iff, localDerives_iff_conjList]; rintro ⟨l, hl, hd⟩
      obtain ⟨u, -, hu⟩ := exists_upper_mem_chain_box h4 hc hne l hl
      have hl_u : ∀ ψ ∈ l, ψ ∈ u.1.carrier := fun ψ hψ ↦
        u.1.mem_of_localDerives (.mp (.thm (Derives.box_imp_of_axT hT ψ)) (.hyp (hu ψ hψ)))
      have hnegφ := u.1.mem_of_localDerives
        (.mp (.thm hd) (.hyp ((u.1.conjList_mem_iff l).mpr hl_u)))
      exact ((u.1.neg_mem_iff φ).mp hnegφ) u.2.2
    obtain ⟨ub, hub⟩ := exists_maxConsistent_superset hcons; obtain ⟨y₀, hy₀⟩ := hne
    exact ⟨⟨ub, canonicalR_trans h4 y₀.2.1 fun ψ hψ ↦ hub (Or.inr ⟨y₀, hy₀, hψ⟩),
      hub (Or.inl rfl)⟩, fun a ha ψ hψ ↦ hub (Or.inr ⟨a, ha, hψ⟩)⟩
  obtain ⟨m, hm⟩ := @exists_maximal_of_nonempty_chains_bounded {y // y ∈ P} r
    ⟨⟨x, canonicalR_refl hT x, hx⟩⟩ hchains fun {a b c} hab hbc ↦ canonicalR_trans h4 hab hbc
  refine ⟨m.1, ⟨m.2.2, fun y hy hmy ↦ ?_⟩, m.2.1⟩
  have hym := hm ⟨y, canonicalR_trans h4 m.2.1 hmy, hy⟩ hmy
  by_contra hne; obtain ⟨α, hαm, hαy⟩ := MaxConsistent.exists_mem_not_mem_of_ne hne
  let ψ : Formula ℕ := φ.and α
  have hdia := m.1.mem_of_localDerives (.mp (.thm (Derives.grz_dia_and_passive hGrz ψ))
    (.hyp ((m.1.and_mem_iff φ α).mpr ⟨m.2.2, hαm⟩)))
  obtain ⟨w, hmw, hwand⟩ := (dia_mem_iff_exists_canonicalR m.1 _).mp hdia
  obtain ⟨hψw, hpassw⟩ := (w.and_mem_iff _ _).mp hwand
  have hwm := hm ⟨w, canonicalR_trans h4 m.2.1 hmw, (w.and_mem_iff φ α).mp hψw |>.1⟩ hmw
  have hboxnegy := (y.imp_mem_iff _ _).mp ((canonicalR_trans h4 hwm hmy) _ hpassw)
    ((y.neg_mem_iff ψ).mpr fun h ↦ hαy ((y.and_mem_iff φ α).mp h).2)
  exact ((w.neg_mem_iff ψ).mp ((canonicalR_trans h4 hym hmw) ψ.neg hboxnegy)) hψw

/-- No exit-and-reenter property for maximal points of definable sets in `Grz`:
if `x ∈ maxSet A U`, `x R y`, `y R z`, and `z ∈ U`, then `y ∈ U` (and `x = y`, `x = z`). -/
theorem not_exit_and_reenter_maxSet {A : Set (Formula ℕ)} (hGrz : Derives A (axGrz 0))
    {U : Set (MaxConsistent A)} (hU : IsDefinable A U) {x y z : MaxConsistent A}
    (hx : x ∈ maxSet A U) (hxy : canonicalR A x y) (hyz : canonicalR A y z) (hz : z ∈ U) :
    y ∈ U := by
  obtain ⟨φ, rfl⟩ := hU
  have hdia := x.mem_of_localDerives (.mp (.thm (Derives.grz_dia_and_passive hGrz φ)) (.hyp hx.1))
  obtain ⟨w, hxw, hwand⟩ := (dia_mem_iff_exists_canonicalR x _).mp hdia
  obtain ⟨hφw, hpassw⟩ := (w.and_mem_iff _ _).mp hwand
  have hxw_eq : x = w := hx.2 w hφw hxw; subst hxw_eq
  by_contra hyU
  exact ((z.neg_mem_iff φ).mp (hyz φ.neg ((y.imp_mem_iff _ _).mp (hxy _ hpassw)
    ((y.neg_mem_iff φ).mpr hyU)))) hz

/-- Existence of strongly maximal points in `MGrz`: for any definable subset `U` and `x ∈ U`,
there exists `m ∈ smaxSet A U` such that `canonicalQ A x m`. -/
theorem exists_canonicalQ_mem_smaxSet {A : Set (Formula ℕ)} (hS5 : S5AllAxioms ⊆ A)
    (hL : Derives A (comL 0)) (hGrz : Derives A (axGrz 0)) {U : Set (MaxConsistent A)}
    (hU : IsDefinable A U) {x : MaxConsistent A} (hx : x ∈ U) :
    ∃ m ∈ smaxSet A U, canonicalQ A x m := by
  have hS5T : Derives A (axS5T 0) := .ax (hS5 (by simp [S5AllAxioms_def]))
  have hE := equivalence_canonicalE hS5
  obtain ⟨z, hzMax, hxz⟩ := exists_canonicalR_mem_maxSet hGrz (hU.canonicalEImage hS5)
    (subset_canonicalEImage hS5T U hx)
  obtain ⟨w, hwU, hwz⟩ := hzMax.1
  obtain ⟨m, hmMax, hwm⟩ := exists_canonicalR_mem_maxSet hGrz hU hwU
  obtain ⟨z', hzz', hz'm⟩ := canonicalFrame_leftComm hS5 hL z w m (hE.symm hwz) hwm
  have hzm : canonicalE A z m := (hzMax.2 z' ⟨m, hmMax.1, hE.symm hz'm⟩ hzz') ▸ hz'm
  refine ⟨m, ⟨hmMax, fun y hy hmy ↦ ?_⟩, z, hxz, hzm⟩
  obtain ⟨t, hzt, hty⟩ := E_comp_canonicalQ hS5 hL hzm hmy
  exact hE.trans (hE.symm hzm) ((hzMax.2 t ⟨y, hy, hE.symm hty⟩ hzt) ▸ hty)
/-- Antisymmetry of `canonicalQ` up to `canonicalE` at strongly maximal points: if
`x ∈ smaxSet A U` (`U` definable), `x Q y`, and `y Q x`, then `x E y`. -/
theorem canonicalE_of_canonicalQ_antisymm_of_mem_smaxSet {A : Set (Formula ℕ)}
    (hS5 : S5AllAxioms ⊆ A) (hL : Derives A (comL 0)) (hGrz : Derives A (axGrz 0))
    {U : Set (MaxConsistent A)} (hU : IsDefinable A U) {x y : MaxConsistent A}
    (hx : x ∈ smaxSet A U) (hxy : canonicalQ A x y) (hyx : canonicalQ A y x) :
    canonicalE A x y := by
  obtain ⟨φ, rfl⟩ := hU; have hE := equivalence_canonicalE hS5; by_contra hnE
  obtain ⟨a, hxa, hay⟩ := hxy; obtain ⟨b, hyb, hbx⟩ := hyx
  obtain ⟨c, hac, hcb⟩ := canonicalFrame_leftComm hS5 hL a y b hay hyb
  have hcx : canonicalE A c x := hE.trans hcb hbx
  have ha_not_ex : φ.ex ∉ a.carrier := fun ha_ex ↦ by
    obtain ⟨u, hau, huφ⟩ := (ex_mem_iff_exists_canonicalE a φ).mp ha_ex
    exact hnE (hE.trans (hx.2 u huφ ⟨a, hxa, hau⟩) (hE.trans (hE.symm hau) hay))
  have hdia := x.mem_of_localDerives (.mp (.thm (Derives.grz_dia_and_passive hGrz φ.ex))
    (.hyp ((canonicalE_iff_ex.mp (hE.refl x)) φ hx.1.1)))
  obtain ⟨w, hxw, hwand⟩ := (dia_mem_iff_exists_canonicalR x _).mp hdia
  obtain ⟨hw_ex, hwpass⟩ := (w.and_mem_iff _ _).mp hwand
  obtain ⟨u, hwu, huφ⟩ := (ex_mem_iff_exists_canonicalE w φ).mp hw_ex
  have hwx := hE.trans hwu (hE.symm (hx.2 u huφ ⟨w, hxw, hwu⟩))
  obtain ⟨a', hwa', ha'a⟩ := canonicalFrame_leftComm hS5 hL w x a hwx hxa
  have ha'_not_ex : φ.ex ∉ a'.carrier := fun ha'_ex ↦ by
    obtain ⟨u', ha'u', hu'φ⟩ := (ex_mem_iff_exists_canonicalE a' φ).mp ha'_ex
    exact ha_not_ex ((canonicalE_iff_ex.mp (hE.trans (hE.symm ha'a) ha'u')) φ hu'φ)
  have ha'_box := (a'.imp_mem_iff _ _).mp (hwa' _ hwpass) ((a'.neg_mem_iff φ.ex).mpr ha'_not_ex)
  obtain ⟨c', ha'c', hc'c⟩ := canonicalFrame_leftComm hS5 hL a' a c ha'a hac
  exact ((c'.neg_mem_iff φ.ex).mp (ha'c' φ.ex.neg ha'_box))
    ((canonicalE_iff_ex.mp (hE.trans hc'c hcx)) φ hx.1.1)
/-- Clean-cluster property for strongly maximal points under the Casari formula: if
`casariFormula 0` is derivable alongside `MGrz`, any `z ∈ smaxSet A U` (`U` definable) admits no
distinct `x` with `x E z` and `x R z`. -/
theorem eq_of_canonicalE_of_canonicalR_of_smaxSet {A : Set (Formula ℕ)} (hS5 : S5AllAxioms ⊆ A)
    (hL : Derives A (comL 0)) (hGrz : Derives A (axGrz 0)) (hCas : Derives A (casariFormula 0))
    {U : Set (MaxConsistent A)} (hU : IsDefinable A U) {x z : MaxConsistent A}
    (hz : z ∈ smaxSet A U) (hxzE : canonicalE A x z) (hxzR : canonicalR A x z) : x = z := by
  obtain ⟨φ, rfl⟩ := hU; have hE := equivalence_canonicalE hS5
  have hT := Derives.axT_of_axGrz hGrz; have h4 := Derives.ax4_of_axGrz hGrz
  have hS5T : Derives A (axS5T 0) := .ax (hS5 (by simp [S5AllAxioms_def]))
  by_contra hne
  obtain ⟨ψ, hψz, hψx⟩ := MaxConsistent.exists_mem_not_mem_of_ne fun h ↦ hne h.symm
  let p : Formula ℕ := (φ.ex.and (ψ.neg.and (φ.ex.and ψ).dia)).neg
  have hz_ex : φ.ex ∈ z.carrier := (canonicalE_iff_ex.mp (hE.refl z)) φ hz.1.1
  have hpx_not : p ∉ x.carrier := by
    simp only [p, MaxConsistent.neg_mem_iff, not_not, MaxConsistent.and_mem_iff]
    exact ⟨(canonicalE_iff_ex.mp hxzE) φ hz.1.1, hψx,
      (dia_mem_iff_exists_canonicalR x _).mpr ⟨z, hxzR, (z.and_mem_iff _ _).mpr ⟨hz_ex, hψz⟩⟩⟩
  have hpallbox_not : p.all.box ∉ x.carrier :=
    fun h ↦ hpx_not (canonicalE_refl hS5T x p (canonicalR_refl hT x p.all h))
  have hcas_p :
      Derives A (((((p.box.imp p.all.box).box).imp p.all.box).all.box).imp p.all.box) := by
    simpa [casariFormula_def] using Derives.subst (fun _ ↦ p) hCas
  have hpre_not : (((p.box.imp p.all.box).box).imp p.all.box).all.box ∉ x.carrier :=
    fun h ↦ hpallbox_not (x.mem_of_localDerives (.mp (.thm hcas_p) (.hyp h)))
  rw [box_mem_iff_forall_canonicalR] at hpre_not; push Not at hpre_not
  obtain ⟨v, hxv, hv_all_not⟩ := hpre_not
  rw [all_mem_iff_forall_canonicalE] at hv_all_not; push Not at hv_all_not
  obtain ⟨w, hvw, hw_imp_not⟩ := hv_all_not
  rw [w.imp_mem_iff, not_imp] at hw_imp_not; obtain ⟨hw_box, hw_not_allbox⟩ := hw_imp_not
  rw [box_mem_iff_forall_canonicalR] at hw_not_allbox; push Not at hw_not_allbox
  obtain ⟨a, hwa, ha_all_not⟩ := hw_not_allbox
  rw [all_mem_iff_forall_canonicalE] at ha_all_not; push Not at ha_all_not
  obtain ⟨b, hab, hpb_not⟩ := ha_all_not
  have hpb_ex : φ.ex ∈ b.carrier := by
    simp only [p, MaxConsistent.neg_mem_iff, not_not, MaxConsistent.and_mem_iff] at hpb_not
    exact hpb_not.1
  have ha_ex : φ.ex ∈ a.carrier := by
    have hS54 : Derives A (axS54 0) := .ax (hS5 (by simp [S5AllAxioms_def]))
    exact a.mem_of_localDerives (.mp (.thm (Derives.ex_ex_imp_ex_of_axS54 hS54 φ))
      (.hyp ((canonicalE_iff_ex.mp hab) φ.ex hpb_ex)))
  obtain ⟨m, hmMax, ham⟩ := exists_canonicalR_mem_maxSet hGrz
    (isDefinable_canonicalTruthSet A φ.ex) ha_ex
  have hwm := canonicalR_trans h4 hwa ham
  have hm_boxp : p.box ∈ m.carrier := by
    rw [box_mem_iff_forall_canonicalR]; intro t hmt; by_contra hpt_not
    simp only [p, MaxConsistent.neg_mem_iff, not_not, MaxConsistent.and_mem_iff] at hpt_not
    obtain ⟨ht_ex, hψt_not, ht_dia⟩ := hpt_not
    have hmt_eq : m = t := hmMax.2 t ht_ex hmt; subst hmt_eq
    obtain ⟨s, hms, hs_and⟩ := (dia_mem_iff_exists_canonicalR m _).mp ht_dia
    obtain ⟨hs_ex, hψs⟩ := (s.and_mem_iff _ _).mp hs_and
    exact hψt_not ((hmMax.2 s hs_ex hms) ▸ hψs)
  have hm_all := canonicalR_refl hT m p.all ((m.imp_mem_iff _ _).mp (hwm _ hw_box) hm_boxp)
  have hzm_Q := E_comp_canonicalQ hS5 hL (hE.symm hxzE)
    (canonicalQ_trans hS5 hL h4 ⟨v, hxv, hvw⟩ (canonicalQ_of_R hS5 hwm))
  obtain ⟨u, hmu, huφ⟩ := (ex_mem_iff_exists_canonicalE m φ).mp hmMax.1
  exact hpx_not ((hE.trans hmu (hE.trans (hE.symm (hz.2 u huφ (canonicalQ_comp_E hS5 hzm_Q hmu)))
    (hE.symm hxzE))) p hm_all)
/-- Horizontal $\exists$-witness selection in `MGrz`: if `z ∈ smaxSet A U` (`U` definable) and
`ψ.ex ∈ z.carrier`, there is `y ∈ smaxSet A (canonicalEImage A U ∩ canonicalTruthSet A ψ)` with
`canonicalE A y z`. -/
theorem exists_horzWitness {A : Set (Formula ℕ)} (hS5 : S5AllAxioms ⊆ A)
    (hL : Derives A (comL 0)) (hGrz : Derives A (axGrz 0)) {U : Set (MaxConsistent A)}
    (hU : IsDefinable A U) {z : MaxConsistent A} (hz : z ∈ smaxSet A U) {ψ : Formula ℕ}
    (hψex : ψ.ex ∈ z.carrier) :
    ∃ y ∈ smaxSet A (canonicalEImage A U ∩ canonicalTruthSet A ψ), canonicalE A y z := by
  have hE := equivalence_canonicalE hS5
  obtain ⟨w, hzw, hψw⟩ := (ex_mem_iff_exists_canonicalE z ψ).mp hψex
  obtain ⟨y, hy_smax, hwy⟩ := exists_canonicalQ_mem_smaxSet hS5 hL hGrz
    ((hU.canonicalEImage hS5).inter (isDefinable_canonicalTruthSet A ψ)) ⟨⟨z, hz.1.1, hzw⟩, hψw⟩
  obtain ⟨u, huU, huy⟩ := hy_smax.1.1.1
  have hzu := hz.2 u huU (canonicalQ_comp_E hS5 (E_comp_canonicalQ hS5 hL hzw hwy) (hE.symm huy))
  exact ⟨y, hy_smax, hE.trans (hE.symm huy) (hE.symm hzu)⟩
/-- Target definable subset for $\Diamond$-witness selection in `MGrz`. -/
def vertTarget (A : Set (Formula ℕ)) (S : Finset (Formula ℕ)) (y : MaxConsistent A)
    (ψ : Formula ℕ) : Set (MaxConsistent A) :=
  {t | ψ.dia ∈ t.carrier ∧ ∀ α : Formula ℕ, α.dia ∈ S → α.dia ∉ y.carrier → α.dia ∉ t.carrier}
lemma vertTarget_def (A : Set (Formula ℕ)) (S : Finset (Formula ℕ)) (y : MaxConsistent A)
    (ψ : Formula ℕ) : vertTarget A S y ψ = {t | ψ.dia ∈ t.carrier ∧
      ∀ α : Formula ℕ, α.dia ∈ S → α.dia ∉ y.carrier → α.dia ∉ t.carrier} := rfl
@[simp] theorem mem_vertTarget_iff {A : Set (Formula ℕ)} {S : Finset (Formula ℕ)}
    {y t : MaxConsistent A} {ψ : Formula ℕ} : t ∈ vertTarget A S y ψ ↔ ψ.dia ∈ t.carrier ∧
      ∀ α : Formula ℕ, α.dia ∈ S → α.dia ∉ y.carrier → α.dia ∉ t.carrier := Iff.rfl
/-- `vertTarget A S y ψ` is definable. -/
theorem isDefinable_vertTarget (A : Set (Formula ℕ)) (S : Finset (Formula ℕ))
    (y : MaxConsistent A) (ψ : Formula ℕ) : IsDefinable A (vertTarget A S y ψ) := by
  classical
  let l := S.toList.filterMap
    (fun β ↦ if ∃ α : Formula ℕ, β = α.dia ∧ β ∉ y.carrier then some β.neg else none)
  have heq : vertTarget A S y ψ =
      canonicalTruthSet A ψ.dia ∩ {t : MaxConsistent A | ∀ χ ∈ l, χ ∈ t.carrier} := by
    ext t
    simp only [mem_vertTarget_iff, Set.mem_inter_iff, mem_canonicalTruthSet_iff,
      Set.mem_ofPred_eq, l, List.mem_filterMap]
    refine ⟨fun ⟨hψ, hall⟩ ↦ ⟨hψ, fun χ ⟨β, hβS, hβ⟩ ↦ ?_⟩,
      fun ⟨hψ, hall⟩ ↦ ⟨hψ, fun α hαS hαy ↦ ?_⟩⟩
    · split_ifs at hβ with hex
      · obtain ⟨α, rfl, hαy⟩ := hex
        rw [← Option.some.inj hβ, t.neg_mem_iff]; exact hall α (Finset.mem_toList.mp hβS) hαy
    · exact (t.neg_mem_iff α.dia).mp (hall α.dia.neg
        ⟨α.dia, Finset.mem_toList.mpr hαS, by simp [hαy]⟩)
  rw [heq]; exact (isDefinable_canonicalTruthSet A ψ.dia).inter (isDefinable_list_forall A l)
/-- Vertical and horizontal $\Diamond$-witness selection in `MGrz`. -/
theorem exists_vertWitness {A : Set (Formula ℕ)} (hS5 : S5AllAxioms ⊆ A)
    (hL : Derives A (comL 0)) (hGrz : Derives A (axGrz 0)) (S : Finset (Formula ℕ))
    (y : MaxConsistent A) (ψ : Formula ℕ) (hψS : ψ.dia ∈ S) (hψdia : ψ.dia ∈ y.carrier)
    (hψnot : ψ ∉ y.carrier) :
    ∃ z : MaxConsistent A,
      canonicalQ A y z ∧ z ≠ y ∧ z ∈ smaxSet A (vertTarget A S y ψ) ∧
        z ∈ maxSet A (canonicalTruthSet A ψ) ∧
        (∀ α : Formula ℕ, α.dia ∈ S → α.dia ∉ y.carrier → α ∉ z.carrier) ∧
        (canonicalE A y z → ∃ u, u ∈ smaxSet A (vertTarget A S y ψ) ∧
          u ∈ maxSet A (canonicalTruthSet A ψ) ∧ canonicalR A y u ∧ canonicalE A u y) ∧
        (∀ t, canonicalQ A z t → ¬ canonicalE A z t →
          ¬ ∀ γ ∈ S, γ ∈ t.carrier ↔ γ ∈ y.carrier) := by
  have hE := equivalence_canonicalE hS5
  have hT := Derives.axT_of_axGrz hGrz; have h4 := Derives.ax4_of_axGrz hGrz
  have hy_in : y ∈ vertTarget A S y ψ := ⟨hψdia, fun _ _ h h' ↦ h h'⟩
  obtain ⟨z₁, hz₁_smax, hyz₁⟩ :=
    exists_canonicalQ_mem_smaxSet hS5 hL hGrz (isDefinable_vertTarget A S y ψ) hy_in
  have lift_max : ∀ u ∈ smaxSet A (vertTarget A S y ψ),
      ∃ w ∈ maxSet A (canonicalTruthSet A ψ), canonicalR A u w ∧ w = u := by
    intro u hu
    obtain ⟨w₀, huw₀, hψw₀⟩ := (dia_mem_iff_exists_canonicalR u ψ).mp hu.1.1.1
    obtain ⟨w, hwMax, hw₀w⟩ := exists_canonicalR_mem_maxSet hGrz
      (isDefinable_canonicalTruthSet A ψ) hψw₀
    have huw := canonicalR_trans h4 huw₀ hw₀w
    have hw_in : w ∈ vertTarget A S y ψ := by
      refine ⟨w.mem_of_localDerives (.mp (.thm (Derives.imp_dia_of_axT hT ψ)) (.hyp hwMax.1)),
        fun α hαS hαy hαw ↦ ?_⟩
      have hbox : α.neg.box ∈ u.carrier := by
        by_contra hnot; exact hu.1.1.2 α hαS hαy ((u.dia_mem_iff_neg_box_neg α).mpr hnot)
      exact ((w.dia_mem_iff_neg_box_neg α).mp hαw) (huw _ (u.mem_of_localDerives
        (.mp (.thm (Derives.box_imp_box_box_of_ax4 h4 α.neg)) (.hyp hbox))))
    exact ⟨w, hwMax, huw, (hu.1.2 w hw_in huw).symm⟩
  obtain ⟨z, hzMaxψ, -, rfl⟩ := lift_max z₁ hz₁_smax
  refine ⟨z, hyz₁, fun heq ↦ hψnot (heq ▸ hzMaxψ.1), hz₁_smax, hzMaxψ, ?_, ?_, ?_⟩
  · exact fun α hαS hαy hαz ↦ hz₁_smax.1.1.2 α hαS hαy
      (z.mem_of_localDerives (.mp (.thm (Derives.imp_dia_of_axT hT α)) (.hyp hαz)))
  · intro hyzE
    obtain ⟨u, huMaxA, hyu⟩ :=
      exists_canonicalR_mem_maxSet hGrz (isDefinable_vertTarget A S y ψ) hy_in
    have hzu_E := hz₁_smax.2 u huMaxA.1
      (E_comp_canonicalQ hS5 hL (hE.symm hyzE) (canonicalQ_of_R hS5 hyu))
    have hu_smax : u ∈ smaxSet A (vertTarget A S y ψ) := ⟨huMaxA, fun t ht hut ↦
      hE.trans (hE.symm hzu_E) (hz₁_smax.2 t ht (E_comp_canonicalQ hS5 hL hzu_E hut))⟩
    obtain ⟨u', hu'Maxψ, -, heq⟩ := lift_max u hu_smax
    exact ⟨u, hu_smax, heq ▸ hu'Maxψ, hyu, hE.trans (hE.symm hzu_E) (hE.symm hyzE)⟩
  · exact fun t hzt hnE hsim ↦ hnE (hz₁_smax.2 t ⟨(hsim ψ.dia hψS).mpr hψdia,
      fun α hαS hαy hαt ↦ hαy ((hsim α.dia hαS).mp hαt)⟩ hzt)
/-- Left commutativity witness selection in `MGrz` / `MGrzB`. -/
theorem exists_lCommWitness {A : Set (Formula ℕ)} (hS5 : S5AllAxioms ⊆ A)
    (hL : Derives A (comL 0)) (hGrz : Derives A (axGrz 0)) {U : Set (MaxConsistent A)}
    (hU : IsDefinable A U) {t w : MaxConsistent A} (htw : canonicalQ A t w)
    (hw : w ∈ smaxSet A U) :
    ∃ s ∈ smaxSet A (canonicalEImage A U), canonicalR A t s ∧ canonicalE A s w := by
  have hE := equivalence_canonicalE hS5
  obtain ⟨a, hta, haw⟩ := htw
  obtain ⟨s, hsMax, has⟩ := exists_canonicalR_mem_maxSet hGrz (hU.canonicalEImage hS5)
    ⟨w, hw.1.1, hE.symm haw⟩
  obtain ⟨u, huU, hus⟩ := hsMax.1
  have hwu := hw.2 u huU (canonicalQ_comp_E hS5 (E_comp_canonicalQ hS5 hL (hE.symm haw)
    (canonicalQ_of_R hS5 has)) (hE.symm hus))
  exact ⟨s, (smaxSet_canonicalEImage_eq_maxSet hS5 U).symm ▸ hsMax,
    canonicalR_trans (Derives.ax4_of_axGrz hGrz) hta has, hE.trans (hE.symm hus) (hE.symm hwu)⟩
/-- Target definable subset for right commutativity witness selection in `MGrzB`. -/
def rCommTarget (A : Set (Formula ℕ)) (S : Finset (Formula ℕ))
    (u : MaxConsistent A) : Set (MaxConsistent A) :=
  {x | ∀ ψ : Formula ℕ, ψ.dia ∈ S → ψ.dia ∈ u.carrier → ψ.dia ∈ x.carrier}
lemma rCommTarget_def (A : Set (Formula ℕ)) (S : Finset (Formula ℕ)) (u : MaxConsistent A) :
    rCommTarget A S u =
      {x | ∀ ψ : Formula ℕ, ψ.dia ∈ S → ψ.dia ∈ u.carrier → ψ.dia ∈ x.carrier} := rfl
@[simp] theorem mem_rCommTarget_iff {A : Set (Formula ℕ)} {S : Finset (Formula ℕ)}
    {u x : MaxConsistent A} : x ∈ rCommTarget A S u ↔
      ∀ ψ : Formula ℕ, ψ.dia ∈ S → ψ.dia ∈ u.carrier → ψ.dia ∈ x.carrier := Iff.rfl
/-- `rCommTarget A S u` is definable. -/
theorem isDefinable_rCommTarget (A : Set (Formula ℕ)) (S : Finset (Formula ℕ))
    (u : MaxConsistent A) : IsDefinable A (rCommTarget A S u) := by
  classical
  let l := S.toList.filter (fun β ↦ decide (∃ ψ : Formula ℕ, β = ψ.dia ∧ ψ.dia ∈ u.carrier))
  have heq : rCommTarget A S u = {x : MaxConsistent A | ∀ χ ∈ l, χ ∈ x.carrier} := by
    ext x
    simp only [mem_rCommTarget_iff, Set.mem_ofPred_eq, l, List.mem_filter, Finset.mem_toList,
      decide_eq_true_eq]
    refine ⟨fun h χ ⟨hχS, ψ, hEq, hψu⟩ ↦ ?_, fun h ψ hψS hψu ↦ h ψ.dia ⟨hψS, ψ, rfl, hψu⟩⟩
    subst hEq; exact h ψ hχS hψu
  rw [heq]; exact isDefinable_list_forall A l
/-- Right commutativity witness selection in `MGrzB`. -/
theorem exists_rCommWitness {A : Set (Formula ℕ)} (hS5 : S5AllAxioms ⊆ A)
    (hL : Derives A (comL 0)) (hR : Derives A (comR 0)) (hGrz : Derives A (axGrz 0))
    (S : Finset (Formula ℕ)) {U : Set (MaxConsistent A)} (hU : IsDefinable A U)
    {t u : MaxConsistent A} (ht : t ∈ smaxSet A U) (htu : canonicalQ A t u) :
    ∃ s ∈ smaxSet A (canonicalEImage A U ∩ rCommTarget A S u),
      canonicalQ A s u ∧ canonicalE A s t := by
  have hE := equivalence_canonicalE hS5; have h4 := Derives.ax4_of_axGrz hGrz
  have ⟨a, hta, hau⟩ := htu
  obtain ⟨b, htb, hbu⟩ := canonicalFrame_rightComm hS5 hR t a u hta hau
  have hb_V : b ∈ rCommTarget A S u := fun ψ _ hψu ↦
    b.mem_of_localDerives (.mp (.thm (Derives.dia_dia_imp_dia_of_ax4 h4 ψ))
      (.hyp ((canonicalR_iff_dia.mp hbu) ψ.dia hψu)))
  obtain ⟨s, hs_smax, hbs⟩ := exists_canonicalQ_mem_smaxSet hS5 hL hGrz
    ((hU.canonicalEImage hS5).inter (isDefinable_rCommTarget A S u)) ⟨⟨t, ht.1.1, htb⟩, hb_V⟩
  obtain ⟨c, hcU, hcs⟩ := hs_smax.1.1.1
  have htc := ht.2 c hcU (canonicalQ_comp_E hS5 (E_comp_canonicalQ hS5 hL htb hbs) (hE.symm hcs))
  have hst := hE.trans (hE.symm hcs) (hE.symm htc)
  exact ⟨s, hs_smax, E_comp_canonicalQ hS5 hL hst htu, hst⟩

end MGrzSelectiveFiltration

/-! ### Irreflexive Strong Maxima and Witness Lemmas for `MGL` and `MGLB` -/

section MGLSelectiveFiltration

/-- Existence of irreflexive maxima in `MGL`: for any definable `U` and `x ∈ U`, either `x` is
already in `irreflMaxSet A U` or `canonicalR A x m` for some `m ∈ irreflMaxSet A U`. -/
theorem exists_self_or_canonicalR_mem_irreflMaxSet {A : Set (Formula ℕ)}
    (hGL : Derives A (axGL 0)) {U : Set (MaxConsistent A)} (hU : IsDefinable A U)
    {x : MaxConsistent A} (hx : x ∈ U) :
    x ∈ irreflMaxSet A U ∨ ∃ m ∈ irreflMaxSet A U, canonicalR A x m := by
  obtain ⟨φ, rfl⟩ := hU
  by_cases hbox : φ.neg.box ∈ x.carrier
  · exact Or.inl ⟨hx, fun y hy hxy ↦ ((y.neg_mem_iff φ).mp (hxy φ.neg hbox)) hy⟩
  · have hloeb := x.mem_of_localDerives (.mp (.thm (Derives.gl_dia_imp_dia_and_box_neg hGL φ))
      (.hyp ((x.dia_mem_iff_neg_box_neg φ).mpr hbox)))
    obtain ⟨m, hxm, hmand⟩ := (dia_mem_iff_exists_canonicalR x _).mp hloeb
    obtain ⟨hφm, hboxm⟩ := (m.and_mem_iff _ _).mp hmand
    exact Or.inr ⟨m, ⟨hφm, fun y hy hmy ↦ ((y.neg_mem_iff φ).mp (hmy φ.neg hboxm)) hy⟩, hxm⟩

/-- Existence of irreflexive strong maxima in `MGL`: for any definable `U` and `x ∈ U`, either
`x ∈ irreflSmaxSet A U` or `canonicalQ A x m` for some `m ∈ irreflSmaxSet A U`. -/
theorem exists_self_or_canonicalQ_mem_irreflSmaxSet {A : Set (Formula ℕ)} (hS5 : S5AllAxioms ⊆ A)
    (hL : Derives A (comL 0)) (hGL : Derives A (axGL 0)) {U : Set (MaxConsistent A)}
    (hU : IsDefinable A U) {x : MaxConsistent A} (hx : x ∈ U) :
    x ∈ irreflSmaxSet A U ∨ ∃ m ∈ irreflSmaxSet A U, canonicalQ A x m := by
  obtain ⟨φ, rfl⟩ := hU; have hE := equivalence_canonicalE hS5
  have hS54 : Derives A (axS54 0) := .ax (hS5 (by simp [S5AllAxioms_def]))
  have from_box : ∀ w ∈ canonicalTruthSet A φ, φ.ex.neg.box ∈ w.carrier →
      w ∈ irreflSmaxSet A (canonicalTruthSet A φ) := fun w hw hbox ↦
    ⟨⟨hw, fun y hy hwy ↦ ((y.neg_mem_iff φ.ex).mp (hwy φ.ex.neg hbox))
        ((canonicalE_iff_ex.mp (hE.refl y)) φ hy)⟩,
      fun y hy ⟨z, hwz, hzy⟩ ↦ ((z.neg_mem_iff φ.ex).mp (hwz φ.ex.neg hbox))
        ((canonicalE_iff_ex.mp hzy) φ hy)⟩
  by_cases hbox : φ.ex.neg.box ∈ x.carrier
  · exact Or.inl (from_box x hx hbox)
  · have hloeb := x.mem_of_localDerives (.mp (.thm (Derives.gl_dia_imp_dia_and_box_neg hGL φ.ex))
      (.hyp ((x.dia_mem_iff_neg_box_neg φ.ex).mpr hbox)))
    obtain ⟨z, hxz, hzand⟩ := (dia_mem_iff_exists_canonicalR x _).mp hloeb
    obtain ⟨hzex, hzbox⟩ := (z.and_mem_iff _ _).mp hzand
    obtain ⟨m, hzm, hmφ⟩ := (ex_mem_iff_exists_canonicalE z φ).mp hzex
    have hmbox : φ.ex.neg.box ∈ m.carrier := by
      by_contra hmnot
      have hz_dia := z.mem_of_localDerives (.mp (.thm (Derives.dia_mono
        (Derives.ex_ex_imp_ex_of_axS54 hS54 φ))) (.hyp (z.mem_of_localDerives
          (.mp (.thm (Derives.ex_dia_imp_dia_ex_of_comL hL φ.ex))
            (.hyp ((canonicalE_iff_ex.mp hzm) _ ((m.dia_mem_iff_neg_box_neg φ.ex).mpr hmnot)))))))
      exact ((z.dia_mem_iff_neg_box_neg φ.ex).mp hz_dia) hzbox
    exact Or.inr ⟨m, from_box m hmφ hmbox, z, hxz, hzm⟩
/-- No `Q`-cycles on `irreflSmaxSet`: if `x ∈ irreflSmaxSet A U`, `x Q y`, and `y Q x`, then
`False`. -/
theorem not_canonicalQ_antisymm_of_mem_irreflSmaxSet {A : Set (Formula ℕ)}
    (hS5 : S5AllAxioms ⊆ A) (hL : Derives A (comL 0)) (h4 : Derives A (ax4 0))
    {U : Set (MaxConsistent A)} {x y : MaxConsistent A} (hx : x ∈ irreflSmaxSet A U)
    (hxy : canonicalQ A x y) (hyx : canonicalQ A y x) : False :=
  hx.2 x hx.1.1 (canonicalQ_trans hS5 hL h4 hxy hyx)
/-- Clean clusters for `irreflSmaxSet`: if `x ∈ irreflSmaxSet A U` and `y E x`, then `¬ (y R x)`. -/
theorem not_canonicalR_of_canonicalE_of_mem_irreflSmaxSet {A : Set (Formula ℕ)}
    (hS5 : S5AllAxioms ⊆ A) (hL : Derives A (comL 0)) {U : Set (MaxConsistent A)}
    {x y : MaxConsistent A} (hx : x ∈ irreflSmaxSet A U) (hyxE : canonicalE A y x)
    (hyxR : canonicalR A y x) : False :=
  hx.2 x hx.1.1 (E_comp_canonicalQ hS5 hL ((equivalence_canonicalE hS5).symm hyxE)
    (canonicalQ_of_R hS5 hyxR))
/-- Horizontal $\exists$-witness selection for `irreflSmaxSet` in `MGL`. -/
theorem exists_horzWitness_gl {A : Set (Formula ℕ)} (hS5 : S5AllAxioms ⊆ A)
    (hL : Derives A (comL 0)) {U : Set (MaxConsistent A)} {z : MaxConsistent A}
    (hz : z ∈ irreflSmaxSet A U) {ψ : Formula ℕ} (hψex : ψ.ex ∈ z.carrier) :
    ∃ y ∈ irreflSmaxSet A (canonicalEImage A U ∩ canonicalTruthSet A ψ), canonicalE A y z := by
  have hE := equivalence_canonicalE hS5
  obtain ⟨y, hzy, hψy⟩ := (ex_mem_iff_exists_canonicalE z ψ).mp hψex
  refine ⟨y, ⟨⟨⟨⟨z, hz.1.1, hzy⟩, hψy⟩, fun t ht hyt ↦ ?_⟩, fun t ht hyt ↦ ?_⟩, hE.symm hzy⟩
  · obtain ⟨u, huU, hut⟩ := ht.1
    exact hz.2 u huU (E_comp_canonicalQ hS5 hL hzy ⟨t, hyt, hE.symm hut⟩)
  · obtain ⟨u, huU, hut⟩ := ht.1
    exact hz.2 u huU (E_comp_canonicalQ hS5 hL hzy (canonicalQ_comp_E hS5 hyt (hE.symm hut)))
/-- Target definable subset for $\Diamond$-witness selection in `MGL`. -/
def vertTargetGL (A : Set (Formula ℕ)) (S : Finset (Formula ℕ)) (y : MaxConsistent A)
    (ψ : Formula ℕ) : Set (MaxConsistent A) :=
  {t | ψ ∈ t.carrier ∧
    ∀ α : Formula ℕ, α.dia ∈ S → α.dia ∉ y.carrier → α ∉ t.carrier ∧ α.dia ∉ t.carrier}
lemma vertTargetGL_def (A : Set (Formula ℕ)) (S : Finset (Formula ℕ)) (y : MaxConsistent A)
    (ψ : Formula ℕ) : vertTargetGL A S y ψ = {t | ψ ∈ t.carrier ∧
      ∀ α : Formula ℕ, α.dia ∈ S → α.dia ∉ y.carrier → α ∉ t.carrier ∧ α.dia ∉ t.carrier} := rfl
@[simp] theorem mem_vertTargetGL_iff {A : Set (Formula ℕ)} {S : Finset (Formula ℕ)}
    {y t : MaxConsistent A} {ψ : Formula ℕ} : t ∈ vertTargetGL A S y ψ ↔ ψ ∈ t.carrier ∧
      ∀ α : Formula ℕ, α.dia ∈ S → α.dia ∉ y.carrier → α ∉ t.carrier ∧ α.dia ∉ t.carrier := Iff.rfl
/-- `vertTargetGL A S y ψ` is definable. -/
theorem isDefinable_vertTargetGL (A : Set (Formula ℕ)) (S : Finset (Formula ℕ))
    (y : MaxConsistent A) (ψ : Formula ℕ) : IsDefinable A (vertTargetGL A S y ψ) := by
  classical
  let l := S.toList.filterMap (fun β ↦
    if h : ∃ α : Formula ℕ, β = α.dia ∧ β ∉ y.carrier then some (h.choose.neg.and β.neg) else none)
  have heq : vertTargetGL A S y ψ =
      canonicalTruthSet A ψ ∩ {t : MaxConsistent A | ∀ χ ∈ l, χ ∈ t.carrier} := by
    ext t
    simp only [mem_vertTargetGL_iff, Set.mem_inter_iff, mem_canonicalTruthSet_iff,
      Set.mem_ofPred_eq, l, List.mem_filterMap]
    refine ⟨fun ⟨hψ, hall⟩ ↦ ⟨hψ, fun χ ⟨β, hβS, hβ⟩ ↦ ?_⟩,
      fun ⟨hψ, hall⟩ ↦ ⟨hψ, fun α hαS hαy ↦ ?_⟩⟩
    · split_ifs at hβ with hex
      · obtain ⟨hβ_eq, hβy⟩ := hex.choose_spec
        have hch := hall hex.choose (hβ_eq ▸ Finset.mem_toList.mp hβS) (hβ_eq ▸ hβy)
        rw [← Option.some.inj hβ, t.and_mem_iff, t.neg_mem_iff, t.neg_mem_iff]
        exact ⟨hch.1, hβ_eq ▸ hch.2⟩
    · have hex : ∃ α' : Formula ℕ, α.dia = α'.dia ∧ α.dia ∉ y.carrier := ⟨α, rfl, hαy⟩
      have hα_eq : hex.choose = α := Formula.dia_inj.mp hex.choose_spec.1.symm
      have hmem := hall (hex.choose.neg.and α.dia.neg)
        ⟨α.dia, Finset.mem_toList.mpr hαS, by simp [hαy]⟩
      rw [hα_eq, t.and_mem_iff, t.neg_mem_iff, t.neg_mem_iff] at hmem; exact hmem
  rw [heq]; exact (isDefinable_canonicalTruthSet A ψ).inter (isDefinable_list_forall A l)
/-- Vertical $\Diamond$-witness selection for `irreflSmaxSet` in `MGL`. -/
theorem exists_vertWitness_gl {A : Set (Formula ℕ)} (hS5 : S5AllAxioms ⊆ A)
    (hL : Derives A (comL 0)) (hGL : Derives A (axGL 0)) (S : Finset (Formula ℕ))
    (y : MaxConsistent A) (ψ : Formula ℕ) (hψS : ψ.dia ∈ S) (hψdia : ψ.dia ∈ y.carrier) :
    ∃ z : MaxConsistent A,
      canonicalQ A y z ∧ z ≠ y ∧ ¬ canonicalE A y z ∧
        z ∈ irreflSmaxSet A (vertTargetGL A S y ψ) ∧
        z ∈ irreflMaxSet A (canonicalTruthSet A ψ) ∧
        (∀ α : Formula ℕ, α.dia ∈ S → α.dia ∉ y.carrier → α ∉ z.carrier ∧ α.dia ∉ z.carrier) ∧
        (∀ t, canonicalQ A z t → ¬ canonicalE A z t →
          ¬ ∀ γ ∈ S, γ ∈ t.carrier ↔ γ ∈ y.carrier) := by
  have hE := equivalence_canonicalE hS5; have h4 := Derives.ax4_of_axGL hGL
  have mk_vert : ∀ u w : MaxConsistent A, canonicalR A u w → ψ ∈ w.carrier →
      (∀ α : Formula ℕ, α.dia ∈ S → α.dia ∉ y.carrier → α.dia ∉ u.carrier) →
      w ∈ vertTargetGL A S y ψ := fun u w huw hψw hall ↦ ⟨hψw, fun α hαS hαy ↦ by
    have hbox : α.neg.box ∈ u.carrier := by
      by_contra hnot; exact hall α hαS hαy ((u.dia_mem_iff_neg_box_neg α).mpr hnot)
    have hbox2 := u.mem_of_localDerives (.mp (.thm (Derives.box_imp_box_box_of_ax4 h4 α.neg))
      (.hyp hbox))
    exact ⟨(w.neg_mem_iff α).mp (huw α.neg hbox),
      fun hdia ↦ ((w.dia_mem_iff_neg_box_neg α).mp hdia) (huw _ hbox2)⟩⟩
  obtain ⟨w, hyw, hψw⟩ := (dia_mem_iff_exists_canonicalR y ψ).mp hψdia
  obtain ⟨z, hz_smax, hyz⟩ :
      ∃ z ∈ irreflSmaxSet A (vertTargetGL A S y ψ), canonicalQ A y z := by
    rcases exists_self_or_canonicalQ_mem_irreflSmaxSet hS5 hL hGL
        (isDefinable_vertTargetGL A S y ψ) (mk_vert y w hyw hψw fun _ _ h ↦ h) with
      hw_smax | ⟨z, hz_smax, hwz⟩
    · exact ⟨w, hw_smax, canonicalQ_of_R hS5 hyw⟩
    · exact ⟨z, hz_smax, canonicalQ_trans hS5 hL h4 (canonicalQ_of_R hS5 hyw) hwz⟩
  have hneE : ¬ canonicalE A y z := fun hyzE ↦
    hz_smax.2 z hz_smax.1.1 (E_comp_canonicalQ hS5 hL (hE.symm hyzE) hyz)
  refine ⟨z, hyz, fun heq ↦ hneE (heq ▸ hE.refl y), hneE, hz_smax,
    ⟨hz_smax.1.1.1, fun t ht hzt ↦ ?_⟩, hz_smax.1.1.2, fun t hzt _ hsim ↦ ?_⟩
  · exact hz_smax.1.2 t (mk_vert z t hzt ht fun α hαS hαy ↦ (hz_smax.1.1.2 α hαS hαy).2) hzt
  · obtain ⟨t', htt', hψt'⟩ := (dia_mem_iff_exists_canonicalR t ψ).mp ((hsim ψ.dia hψS).mpr hψdia)
    exact hz_smax.2 t' (mk_vert t t' htt' hψt' fun α hαS hαy hαt ↦ hαy ((hsim α.dia hαS).mp hαt))
      (canonicalQ_trans hS5 hL h4 hzt (canonicalQ_of_R hS5 htt'))
/-- Left commutativity witness selection for `irreflSmaxSet` in `MGL`. -/
theorem exists_lCommWitness_gl {A : Set (Formula ℕ)} (hS5 : S5AllAxioms ⊆ A)
    (hL : Derives A (comL 0)) {U : Set (MaxConsistent A)} {t w : MaxConsistent A}
    (htw : canonicalQ A t w) (hw : w ∈ irreflSmaxSet A U) :
    ∃ s ∈ irreflSmaxSet A (canonicalEImage A U), canonicalR A t s ∧ canonicalE A s w := by
  have hE := equivalence_canonicalE hS5; obtain ⟨s, hts, hsw⟩ := htw
  refine ⟨s, ⟨⟨⟨w, hw.1.1, hE.symm hsw⟩, fun a ha hsa ↦ ?_⟩, fun a ha hsa ↦ ?_⟩, hts, hsw⟩
  · obtain ⟨u, huU, hua⟩ := ha
    exact hw.2 u huU (E_comp_canonicalQ hS5 hL (hE.symm hsw) ⟨a, hsa, hE.symm hua⟩)
  · obtain ⟨u, huU, hua⟩ := ha
    exact hw.2 u huU
      (E_comp_canonicalQ hS5 hL (hE.symm hsw) (canonicalQ_comp_E hS5 hsa (hE.symm hua)))
/-- Target definable subset for right commutativity witness selection in `MGLB`. -/
def rCommTargetGL (A : Set (Formula ℕ)) (S : Finset (Formula ℕ))
    (u : MaxConsistent A) : Set (MaxConsistent A) :=
  {x | ∀ ψ : Formula ℕ, ψ.dia ∈ S → (ψ.dia ∈ u.carrier ∨ ψ ∈ u.carrier) → ψ.dia ∈ x.carrier}
lemma rCommTargetGL_def (A : Set (Formula ℕ)) (S : Finset (Formula ℕ)) (u : MaxConsistent A) :
    rCommTargetGL A S u = {x | ∀ ψ : Formula ℕ,
      ψ.dia ∈ S → (ψ.dia ∈ u.carrier ∨ ψ ∈ u.carrier) → ψ.dia ∈ x.carrier} := rfl
@[simp] theorem mem_rCommTargetGL_iff {A : Set (Formula ℕ)} {S : Finset (Formula ℕ)}
    {u x : MaxConsistent A} : x ∈ rCommTargetGL A S u ↔ ∀ ψ : Formula ℕ,
      ψ.dia ∈ S → (ψ.dia ∈ u.carrier ∨ ψ ∈ u.carrier) → ψ.dia ∈ x.carrier := Iff.rfl
/-- `rCommTargetGL A S u` is definable. -/
theorem isDefinable_rCommTargetGL (A : Set (Formula ℕ)) (S : Finset (Formula ℕ))
    (u : MaxConsistent A) : IsDefinable A (rCommTargetGL A S u) := by
  classical
  let l := S.toList.filter
    (fun β ↦ decide (∃ ψ : Formula ℕ, β = ψ.dia ∧ (ψ.dia ∈ u.carrier ∨ ψ ∈ u.carrier)))
  have heq : rCommTargetGL A S u = {x : MaxConsistent A | ∀ χ ∈ l, χ ∈ x.carrier} := by
    ext x
    simp only [mem_rCommTargetGL_iff, Set.mem_ofPred_eq, l, List.mem_filter, Finset.mem_toList,
      decide_eq_true_eq]
    refine ⟨fun h χ ⟨hχS, ψ, hEq, hψu⟩ ↦ ?_, fun h ψ hψS hψu ↦ h ψ.dia ⟨hψS, ψ, rfl, hψu⟩⟩
    subst hEq; exact h ψ hχS hψu
  rw [heq]; exact isDefinable_list_forall A l
/-- Right commutativity witness selection for `irreflSmaxSet` in `MGLB`. -/
theorem exists_rCommWitness_gl {A : Set (Formula ℕ)} (hS5 : S5AllAxioms ⊆ A)
    (hL : Derives A (comL 0)) (hR : Derives A (comR 0)) (hGL : Derives A (axGL 0))
    (S : Finset (Formula ℕ)) {U : Set (MaxConsistent A)} {t u : MaxConsistent A}
    (ht : t ∈ irreflSmaxSet A U) (htu : canonicalQ A t u) :
    ∃ s ∈ irreflSmaxSet A (canonicalEImage A U ∩ rCommTargetGL A S u),
      canonicalR A s u ∧ canonicalE A s t := by
  have hE := equivalence_canonicalE hS5; have h4 := Derives.ax4_of_axGL hGL
  obtain ⟨a, hta, hau⟩ := htu
  obtain ⟨s, hts, hsu⟩ := canonicalFrame_rightComm hS5 hR t a u hta hau
  have hs_V : s ∈ rCommTargetGL A S u := fun ψ _ hψu ↦ hψu.elim
    (fun hψdia ↦ s.mem_of_localDerives (.mp (.thm (Derives.dia_dia_imp_dia_of_ax4 h4 ψ))
      (.hyp ((canonicalR_iff_dia.mp hsu) ψ.dia hψdia))))
    (fun hψ ↦ (canonicalR_iff_dia.mp hsu) ψ hψ)
  refine ⟨s, ⟨⟨⟨⟨t, ht.1.1, hts⟩, hs_V⟩, fun y hy hsy ↦ ?_⟩, fun y hy hsy ↦ ?_⟩, hsu, hE.symm hts⟩
  · obtain ⟨c, hcU, hcy⟩ := hy.1
    exact ht.2 c hcU (E_comp_canonicalQ hS5 hL hts ⟨y, hsy, hE.symm hcy⟩)
  · obtain ⟨c, hcU, hcy⟩ := hy.1
    exact ht.2 c hcU (E_comp_canonicalQ hS5 hL hts (canonicalQ_comp_E hS5 hsy (hE.symm hcy)))

end MGLSelectiveFiltration

end Papers.arxiv_2512_09381
