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

public import «Papers».arxiv_2505_09302.Syntax
public import «Papers».arxiv_2505_09302.Deduction
public import «Papers».arxiv_2505_09302.ModalDeduction

/-!
# Equivalence Translations between `ID₃` and `I□₃` (Section 2.2)

This module formalizes Subsection 2.2 of Castiglioni and Ertola-Biraben (`arXiv:2505.09302v2`),
establishing syntactic equivalence between the dual-negation calculus $\mathbf{ID_3}$ and the
modal calculus $\mathbf{I\Box_3}$ via the mutual translations $()^t$ (`Formula.toModal`,
replacing $D$ by $\neg\Box$) and $()^s$ (`ModalFormula.toFormula`, replacing $\Box$ by $\neg D$):

- **Lemma 3 (`lemma_equi_i`, `lemma_equi_ii`)**: Round-trip interderivability
  $\alpha \dashv\vdash_D (\alpha^t)^s$ and $\beta \dashv\vdash_\Box (\beta^s)^t$.
- **Lemma 4 (`lemma_HTRANS_i`, `lemma_HTRANS_ii`)**: Translation of consequence
  $\Gamma \vdash_D \alpha \implies \Gamma^t \vdash_\Box \alpha^t$ and
  $\Gamma \vdash_\Box \alpha \implies \Gamma^s \vdash_D \alpha^s$.
- **Theorem 1 (`Section 2.2`, `thm_translation_equiv_i`, `thm_translation_equiv_ii`)**: Full
  equivalence $\Gamma \vdash_D \alpha \iff \Gamma^t \vdash_\Box \alpha^t$ and
  $\Gamma \vdash_\Box \alpha \iff \Gamma^s \vdash_D \alpha^s$.
-/

public section

namespace Papers.arxiv_2505_09302

universe u v

section TranslationEquivalence
variable {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var] [Infinite Var]

/-- Lemma 3(i) (Section 2.2, line 569): `α ⊣⊢_D (α^t)^s` for every
$\mathbf{ID}_3$-formula `α`. -/
theorem lemma_equi_i (α : Formula Rel Var) :
    Derives {α} α.toModal.toFormula ∧ Derives {α.toModal.toFormula} α := by
  induction α with
  | bot => exact ⟨Derives.hyp (Set.mem_singleton _), Derives.hyp (Set.mem_singleton _)⟩
  | rel _ _ _ => exact ⟨Derives.hyp (Set.mem_singleton _), Derives.hyp (Set.mem_singleton _)⟩
  | and _ _ ih₁ ih₂ =>
    exact prop_SD_iii ih₁ (.and .here (.refl _)) |>.elim fun h₁ h₂ ↦
      ⟨(prop_SD_iii ih₂ (.and (.refl _) .here)).2.cut
        (h₂.weaken (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))),
       h₁.cut ((prop_SD_iii ih₂ (.and (.refl _) .here)).1.weaken
        (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))⟩
  | or _ _ ih₁ ih₂ =>
    exact prop_SD_iii ih₁ (.or .here (.refl _)) |>.elim fun h₁ h₂ ↦
      ⟨(prop_SD_iii ih₂ (.or (.refl _) .here)).2.cut
        (h₂.weaken (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))),
       h₁.cut ((prop_SD_iii ih₂ (.or (.refl _) .here)).1.weaken
        (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))⟩
  | neg _ ih => exact (prop_SD_iii ih (.neg .here)).symm
  | @dualNeg φ ih =>
    simp only [Formula.toModal_dualNeg, ModalFormula.toFormula_neg, ModalFormula.toFormula_box]
    have hstep1 : Derives {φ.dualNeg} (φ.toModal.toFormula.dualNeg) :=
      (prop_SD_ii ih).1
    have hstep2 : Derives {φ.toModal.toFormula.dualNeg} (φ.toModal.toFormula.dualNeg.neg.neg) :=
      lemma_DND.mpr (Derives.hyp (Set.mem_singleton _))
    have hback1 : Derives {φ.toModal.toFormula.dualNeg.neg.neg} (φ.toModal.toFormula.dualNeg) :=
      lemma_DND.mp (Derives.hyp (Set.mem_singleton _))
    have hback2 : Derives {φ.toModal.toFormula.dualNeg} φ.dualNeg :=
      (prop_SD_ii ih).2
    refine ⟨hstep1.cut (hstep2.weaken (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))),
      hback1.cut (hback2.weaken (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))⟩
  | all x _ ih => exact (prop_SD_iii ih (.all x .here)).symm
  | ex x _ ih => exact (prop_SD_iii ih (.ex x .here)).symm

/-- Lemma 3(ii) (Section 2.2, line 571): `β ⊣⊢_□ (β^s)^t` for every
$\mathbf{I\Box_3}$-formula `β`. -/
theorem lemma_equi_ii (β : ModalFormula Rel Var) :
    ModalDerives {β} β.toFormula.toModal ∧ ModalDerives {β.toFormula.toModal} β := by
  induction β with
  | bot =>
    exact ⟨ModalDerives.hyp (Set.mem_singleton _), ModalDerives.hyp (Set.mem_singleton _)⟩
  | rel _ _ _ =>
    exact ⟨ModalDerives.hyp (Set.mem_singleton _), ModalDerives.hyp (Set.mem_singleton _)⟩
  | and _ _ ih₁ ih₂ =>
    exact prop_SB_iv ih₁ (.and .here (.refl _)) |>.elim fun h₁ h₂ ↦
      ⟨(prop_SB_iv ih₂ (.and (.refl _) .here)).2.cut
        (h₂.weaken (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))),
       h₁.cut ((prop_SB_iv ih₂ (.and (.refl _) .here)).1.weaken
        (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))⟩
  | or _ _ ih₁ ih₂ =>
    exact prop_SB_iv ih₁ (.or .here (.refl _)) |>.elim fun h₁ h₂ ↦
      ⟨(prop_SB_iv ih₂ (.or (.refl _) .here)).2.cut
        (h₂.weaken (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))),
       h₁.cut ((prop_SB_iv ih₂ (.or (.refl _) .here)).1.weaken
        (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))⟩
  | neg _ ih => exact (prop_SB_iv ih (.neg .here)).symm
  | @box ψ ih =>
    simp only [ModalFormula.toFormula_box, Formula.toModal_neg, Formula.toModal_dualNeg]
    have hstep1 : ModalDerives {ψ.box} (ψ.toFormula.toModal.box) :=
      (prop_SB_iii ih).1
    have hstep2 : ModalDerives {ψ.toFormula.toModal.box} (ψ.toFormula.toModal.box.neg.neg) :=
      lemma_BLB_boxDN.mpr (ModalDerives.hyp (Set.mem_singleton _))
    have hback1 : ModalDerives {ψ.toFormula.toModal.box.neg.neg} (ψ.toFormula.toModal.box) :=
      lemma_BLB_boxDN.mp (ModalDerives.hyp (Set.mem_singleton _))
    have hback2 : ModalDerives {ψ.toFormula.toModal.box} ψ.box :=
      (prop_SB_iii ih).2
    refine ⟨hstep1.cut (hstep2.weaken (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))),
      hback1.cut (hback2.weaken (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))⟩
  | all x _ ih => exact (prop_SB_iv ih (.all x .here)).symm
  | ex x _ ih => exact (prop_SB_iv ih (.ex x .here)).symm

private theorem finDerives_toModal {Δ : List (Formula Rel Var)} {α : Formula Rel Var}
    (h : FinDerives Δ α) :
    ModalFinDerives (Δ.map Formula.toModal) α.toModal := by
  induction h with
  | hyp hm => exact .hyp (List.mem_map_of_mem hm)
  | andIntro _ _ ih₁ ih₂ => exact .andIntro ih₁ ih₂
  | andElimLeft _ ih => exact .andElimLeft ih
  | andElimRight _ ih => exact .andElimRight ih
  | orIntroLeft _ ih => exact .orIntroLeft ih
  | orIntroRight _ ih => exact .orIntroRight ih
  | orElim _ _ _ ih₁ ih₂ ih₃ => exact .orElim ih₁ ih₂ ih₃
  | negIntro _ ih => exact .negIntro ih
  | negElim _ _ ih₁ ih₂ => exact .negElim ih₁ ih₂
  | easq _ ih => exact .easq ih
  | dualNegIntro => exact .negBoxIntro
  | dualNegElim _ _ ih ih₀ =>
    refine .negBoxElim ih ?_
    simpa only [List.map_nil, Formula.toModal_or] using ih₀
  | @stone Δ₀ α₀ =>
    have hs : ModalDerives (∅ : Set (ModalFormula Rel Var))
        (.or (.neg α₀.toModal) (.neg (.neg α₀.toModal))) :=
      lemma_BLB_S
    exact (modalDerives_empty_iff.mp hs).weaken (by simp)
  | coStone _ _ ih₁ ih₂ =>
    exact .negElim (.boxCS ih₂) ih₁
  | reg _ _ ih₁ ih₂ =>
    exact .boxReg ih₁ ih₂
  | allIntro S _ ih =>
    refine .allIntro S fun y hy ↦ ?_
    simpa only [Formula.toModal_subst] using ih y hy
  | allElim _ ih =>
    simpa only [Formula.toModal_subst] using ModalFinDerives.allElim ih
  | exIntro _ ih =>
    apply ModalFinDerives.exIntro
    simpa only [Formula.toModal_subst] using ih
  | exElim S _ _ ih₁ ih₂ =>
    refine .exElim S ih₁ fun y hy ↦ ?_
    simpa only [Formula.toModal_subst, List.map_cons] using ih₂ y hy

/-- Lemma 4(i) (Section 2.2, line 582): `Γ ⊢_D α ⟹ Γ^t ⊢_□ α^t`. -/
theorem lemma_HTRANS_i {Γ : Set (Formula Rel Var)} {α : Formula Rel Var}
    (h : Derives Γ α) : ModalDerives (Formula.toModal '' Γ) α.toModal := by
  rcases h with ⟨Δ, hΔ, hd⟩
  refine ⟨Δ.map Formula.toModal, ?_, finDerives_toModal hd⟩
  intro ψ hψ
  rcases List.mem_map.mp hψ with ⟨φ, hφ, rfl⟩
  exact ⟨φ, hΔ φ hφ, rfl⟩

private theorem modalFinDerives_toFormula {Δ : List (ModalFormula Rel Var)}
    {α : ModalFormula Rel Var} (h : ModalFinDerives Δ α) :
    FinDerives (Δ.map ModalFormula.toFormula) α.toFormula := by
  induction h with
  | hyp hm => exact .hyp (List.mem_map_of_mem hm)
  | andIntro _ _ ih₁ ih₂ => exact .andIntro ih₁ ih₂
  | andElimLeft _ ih => exact .andElimLeft ih
  | andElimRight _ ih => exact .andElimRight ih
  | orIntroLeft _ ih => exact .orIntroLeft ih
  | orIntroRight _ ih => exact .orIntroRight ih
  | orElim _ _ _ ih₁ ih₂ ih₃ => exact .orElim ih₁ ih₂ ih₃
  | negIntro _ ih => exact .negIntro ih
  | negElim _ _ ih₁ ih₂ => exact .negElim ih₁ ih₂
  | easq _ ih => exact .easq ih
  | @negBoxIntro Δ₀ α₀ =>
    have hd : Derives (∅ : Set (Formula Rel Var))
        (.or α₀.toFormula (.neg (.neg (.dualNeg α₀.toFormula)))) := by
      refine .orElim Derives.dualNegIntro (.orIntroLeft (.hyp (Set.mem_insert _ _))) ?_
      exact .orIntroRight (lemma_DND.mpr (.hyp (Set.mem_insert _ _)))
    exact (derives_empty_iff.mp hd).weaken (by simp)
  | @negBoxElim Δ₀ α₀ β₀ _ _ ih ih₀ =>
    have hd₁ : Derives {ψ | ψ ∈ Δ₀.map ModalFormula.toFormula}
        (.neg (.neg (.dualNeg α₀.toFormula))) :=
      ⟨Δ₀.map ModalFormula.toFormula, fun _ hφ ↦ hφ, ih⟩
    have hd₂ : Derives {ψ | ψ ∈ Δ₀.map ModalFormula.toFormula}
        (.dualNeg α₀.toFormula) :=
      lemma_DND.mp hd₁
    have h₀' : FinDerives [] (.or α₀.toFormula β₀.toFormula) := by
      simpa only [List.map_nil, ModalFormula.toFormula_or] using ih₀
    rcases hd₂ with ⟨Δ', hΔ', hd₂'⟩
    exact (hd₂'.dualNegElim h₀').weaken hΔ'
  | @boxS Δ₀ α₀ _ ih =>
    refine .negIntro ?_
    have hs : Derives {ψ | ψ ∈ (.dualNeg (.neg α₀.toFormula) :: Δ₀.map ModalFormula.toFormula)}
        (.neg (.neg α₀.toFormula)) :=
      derives_rule_S' (.hyp List.mem_cons_self)
    rcases hs with ⟨Δ', hΔ', hs'⟩
    have hs'' : FinDerives (.dualNeg (.neg α₀.toFormula) :: Δ₀.map ModalFormula.toFormula)
        (.neg (.neg α₀.toFormula)) :=
      hs'.weaken hΔ'
    exact .negElim (ih.weaken fun _ h ↦ List.mem_cons_of_mem _ h) hs''
  | @boxCS Δ₀ α₀ _ ih =>
    have hd₁ : Derives {ψ | ψ ∈ Δ₀.map ModalFormula.toFormula}
        (.neg (.neg (.dualNeg (.neg (.neg (.dualNeg α₀.toFormula)))))) :=
      ⟨Δ₀.map ModalFormula.toFormula, fun _ hφ ↦ hφ, ih⟩
    have hd₂ : Derives {ψ | ψ ∈ Δ₀.map ModalFormula.toFormula}
        (.dualNeg (.neg (.neg (.dualNeg α₀.toFormula)))) :=
      lemma_DND.mp hd₁
    have hstep : Derives {.dualNeg α₀.toFormula} (.neg (.neg (.dualNeg α₀.toFormula))) :=
      lemma_DND.mpr (Derives.hyp (Set.mem_singleton _))
    have hd₃ : Derives {ψ | ψ ∈ Δ₀.map ModalFormula.toFormula}
        (.dualNeg (.dualNeg α₀.toFormula)) :=
      hd₂.cut ((prop_SD_i hstep).weaken (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
    have hd₄ : Derives {ψ | ψ ∈ Δ₀.map ModalFormula.toFormula}
        (.neg (.dualNeg α₀.toFormula)) :=
      derives_rule_cS' hd₃
    rcases hd₄ with ⟨Δ', hΔ', hd₄'⟩
    exact hd₄'.weaken hΔ'
  | @boxReg Δ₀ α₀ β₀ _ _ ih₁ ih₂ =>
    have hd₁ : Derives {ψ | ψ ∈ Δ₀.map ModalFormula.toFormula}
        (.neg (.neg (.dualNeg α₀.toFormula))) :=
      ⟨Δ₀.map ModalFormula.toFormula, fun _ hφ ↦ hφ, ih₂⟩
    have hd₂ : Derives {ψ | ψ ∈ Δ₀.map ModalFormula.toFormula}
        (.dualNeg α₀.toFormula) :=
      lemma_DND.mp hd₁
    rcases hd₂ with ⟨Δ', hΔ', hd₂'⟩
    exact .reg ih₁ (hd₂'.weaken hΔ')
  | allIntro S _ ih =>
    refine .allIntro S fun y hy ↦ ?_
    simpa only [ModalFormula.toFormula_subst] using ih y hy
  | allElim _ ih =>
    simpa only [ModalFormula.toFormula_subst] using FinDerives.allElim ih
  | exIntro _ ih =>
    apply FinDerives.exIntro
    simpa only [ModalFormula.toFormula_subst] using ih
  | exElim S _ _ ih₁ ih₂ =>
    refine .exElim S ih₁ fun y hy ↦ ?_
    simpa only [ModalFormula.toFormula_subst, List.map_cons] using ih₂ y hy

/-- Lemma 4(ii) (Section 2.2, line 584): `Γ ⊢_□ α ⟹ Γ^s ⊢_D α^s`. -/
theorem lemma_HTRANS_ii {Γ : Set (ModalFormula Rel Var)} {α : ModalFormula Rel Var}
    (h : ModalDerives Γ α) : Derives (ModalFormula.toFormula '' Γ) α.toFormula := by
  rcases h with ⟨Δ, hΔ, hd⟩
  refine ⟨Δ.map ModalFormula.toFormula, ?_, modalFinDerives_toFormula hd⟩
  intro ψ hψ
  rcases List.mem_map.mp hψ with ⟨φ, hφ, rfl⟩
  exact ⟨φ, hΔ φ hφ, rfl⟩

/-- Theorem (`Section 2.2`, line 636): `Γ ⊢_D α ↔ Γ^t ⊢_□ α^t` for all `Γ ∪ {α} ⊆ 𝔉_D`. -/
theorem thm_translation_equiv_i {Γ : Set (Formula Rel Var)} {α : Formula Rel Var} :
    Derives Γ α ↔ ModalDerives (Formula.toModal '' Γ) α.toModal := by
  refine ⟨lemma_HTRANS_i, fun h ↦ ?_⟩
  have hs : Derives (ModalFormula.toFormula '' (Formula.toModal '' Γ)) α.toModal.toFormula :=
    lemma_HTRANS_ii h
  have hctx : Derives Γ α.toModal.toFormula := by
    rcases hs with ⟨Δ, hΔ, hd⟩
    have hstep : ∀ ψ ∈ Δ, Derives Γ ψ := by
      intro ψ hψ
      rcases hΔ ψ hψ with ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
      exact (lemma_equi_i φ).1.weaken (Set.singleton_subset_iff.mpr hφ)
    clear hΔ
    suffices hfold : ∀ (Δ₀ : List (Formula Rel Var)) (Γ' : Set (Formula Rel Var)),
        (∀ ψ ∈ Δ₀, Derives Γ' ψ) →
        (∀ φ ∈ Δ, φ ∈ Δ₀ ∨ φ ∈ Γ') → Derives Γ' α.toModal.toFormula from
      hfold Δ Γ hstep fun _ hφ ↦ Or.inl hφ
    intro Δ₀
    induction Δ₀ with
    | nil =>
      intro Γ' _ hsub
      exact ⟨Δ, ⟨fun φ hφ ↦ (hsub φ hφ).resolve_left (by simp), hd⟩⟩
    | cons ψ Δ' ih =>
      intro Γ' hst hsub
      refine (hst ψ List.mem_cons_self).cut (ih (insert ψ Γ') ?_ ?_)
      · intro φ hφ
        exact (hst φ (List.mem_cons_of_mem _ hφ)).weaken (Set.subset_insert _ _)
      · intro φ hφ
        rcases hsub φ hφ with hm | hm
        · rcases List.mem_cons.mp hm with rfl | hm'
          · exact Or.inr (Set.mem_insert _ _)
          · exact Or.inl hm'
        · exact Or.inr (Set.mem_insert_of_mem _ hm)
  exact hctx.cut ((lemma_equi_i α).2.weaken (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))

/-- Theorem (`Section 2.2`, line 638): `Γ ⊢_□ α ↔ Γ^s ⊢_D α^s` for all `Γ ∪ {α} ⊆ 𝔉_□`. -/
theorem thm_translation_equiv_ii {Γ : Set (ModalFormula Rel Var)} {α : ModalFormula Rel Var} :
    ModalDerives Γ α ↔ Derives (ModalFormula.toFormula '' Γ) α.toFormula := by
  refine ⟨lemma_HTRANS_ii, fun h ↦ ?_⟩
  have ht : ModalDerives (Formula.toModal '' (ModalFormula.toFormula '' Γ)) α.toFormula.toModal :=
    lemma_HTRANS_i h
  have hctx : ModalDerives Γ α.toFormula.toModal := by
    rcases ht with ⟨Δ, hΔ, hd⟩
    have hstep : ∀ ψ ∈ Δ, ModalDerives Γ ψ := by
      intro ψ hψ
      rcases hΔ ψ hψ with ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
      exact (lemma_equi_ii φ).1.weaken (Set.singleton_subset_iff.mpr hφ)
    clear hΔ
    suffices hfold : ∀ (Δ₀ : List (ModalFormula Rel Var)) (Γ' : Set (ModalFormula Rel Var)),
        (∀ ψ ∈ Δ₀, ModalDerives Γ' ψ) →
        (∀ φ ∈ Δ, φ ∈ Δ₀ ∨ φ ∈ Γ') → ModalDerives Γ' α.toFormula.toModal from
      hfold Δ Γ hstep fun _ hφ ↦ Or.inl hφ
    intro Δ₀
    induction Δ₀ with
    | nil =>
      intro Γ' _ hsub
      exact ⟨Δ, ⟨fun φ hφ ↦ (hsub φ hφ).resolve_left (by simp), hd⟩⟩
    | cons ψ Δ' ih =>
      intro Γ' hst hsub
      refine (hst ψ List.mem_cons_self).cut (ih (insert ψ Γ') ?_ ?_)
      · intro φ hφ
        exact (hst φ (List.mem_cons_of_mem _ hφ)).weaken (Set.subset_insert _ _)
      · intro φ hφ
        rcases hsub φ hφ with hm | hm
        · rcases List.mem_cons.mp hm with rfl | hm'
          · exact Or.inr (Set.mem_insert _ _)
          · exact Or.inl hm'
        · exact Or.inr (Set.mem_insert_of_mem _ hm)
  exact hctx.cut ((lemma_equi_ii α).2.weaken (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))

end TranslationEquivalence

end Papers.arxiv_2505_09302
