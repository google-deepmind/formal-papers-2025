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

public import Papers.arxiv_2505_09302.DeductionBase

/-!
# Gentzen Natural Deduction for $\mathbf{ID}_3$ and Modality Calculus (Section 2)

Re-exports the core deduction calculus from `DeductionBase` and develops:

1. **General modality string reduction (`modality_chain_string`, Section 2, line 305)**:
   Arbitrary mixed strings `M : List Modality` of intuitionistic negation `¬` and dual negation
   $D$ over $\neg\alpha$ and $D\alpha$ reduce modulo parity of `M.length`.
2. **Constructively derived constant-domain and `[MCTN]` rules (`FinDerives.dualNegOr`,
   `FinDerives.constDomain`, `FinDerives.doubleNegShift`, `FinDerives.dualNegShift`)**:
   All four are proved directly from Section 2's Gentzen natural deduction rules with zero extra
   primitive constructors in `FinDerives`.
3. **Alpha-equivalence and bijective variable transport (`FinDerives.mapVarsEquiv`,
   `prop_SD_iii`)**:
   Congruence (`Proposition 1(iii)`) and fresh witness renaming for completeness proofs.

## Main declarations

- `Papers.arxiv_2505_09302.FinDerives`, `Papers.arxiv_2505_09302.Derives` (via `DeductionBase`)
- `Papers.arxiv_2505_09302.modality_chain_string`
- `Papers.arxiv_2505_09302.FinDerives.dualNegOr`, `Papers.arxiv_2505_09302.FinDerives.constDomain`,
  `Papers.arxiv_2505_09302.FinDerives.doubleNegShift`,
  `Papers.arxiv_2505_09302.FinDerives.dualNegShift`
- `Papers.arxiv_2505_09302.prop_SD_iii`, `Papers.arxiv_2505_09302.FinDerives.mapVarsEquiv`
-/

public section

namespace Papers.arxiv_2505_09302

universe u v

section ID3Derived
variable {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var] [Infinite Var]

private theorem FinDerives.weakenSingleton {Δ : List (Formula Rel Var)} {ψ φ : Formula Rel Var}
    (hψ : ψ ∈ Δ) (h : FinDerives [ψ] φ) : FinDerives Δ φ :=
  h.weaken fun _ hx ↦ (List.mem_singleton.mp hx) ▸ hψ

private lemma derives_equiv_neg_cong {φ ψ : Formula Rel Var}
    (h : Derives {φ} ψ ∧ Derives {ψ} φ) :
    Derives {Formula.neg φ} (.neg ψ) ∧ Derives {Formula.neg ψ} (.neg φ) := by
  refine ⟨.negIntro (.negElim
      ((Derives.hyp (Set.mem_insert ψ {.neg φ})).cut
        (h.2.weaken (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))))
      (.hyp (Set.mem_insert_of_mem _ (Set.mem_singleton _)))),
    .negIntro (.negElim
      ((Derives.hyp (Set.mem_insert φ {.neg ψ})).cut
        (h.1.weaken (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))))
      (.hyp (Set.mem_insert_of_mem _ (Set.mem_singleton _))))⟩

private lemma derives_equiv_trans {φ ψ χ : Formula Rel Var}
    (h₁ : Derives {φ} ψ ∧ Derives {ψ} φ) (h₂ : Derives {ψ} χ ∧ Derives {χ} ψ) :
    Derives {φ} χ ∧ Derives {χ} φ :=
  ⟨h₁.1.cut (h₂.1.weaken (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))),
   h₂.2.cut (h₁.2.weaken (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))⟩

private lemma derives_triple_neg_equiv (φ : Formula Rel Var) :
    Derives {Formula.neg (.neg (.neg φ))} (.neg φ) ∧
    Derives {Formula.neg φ} (.neg (.neg (.neg φ))) :=
  ⟨.negIntro (.negElim (.negIntro (.negElim
      (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      (.hyp (Set.mem_insert _ _))))
      (.hyp (Set.mem_insert_of_mem _ (Set.mem_singleton _)))),
   .negIntro (.negElim (.hyp (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      (.hyp (Set.mem_insert _ _)))⟩

private lemma derives_triple_dualNeg_equiv (φ : Formula Rel Var) :
    Derives {Formula.dualNeg (.dualNeg (.dualNeg φ))} (.dualNeg φ) ∧
    Derives {Formula.dualNeg φ} (.dualNeg (.dualNeg (.dualNeg φ))) := by
  refine ⟨?_, ?_⟩
  · have h1 := (derives_neg_dualNeg_iff (Γ := {.dualNeg (.dualNeg (.dualNeg φ))})
      (α := .dualNeg φ)).mpr (.hyp (Set.mem_singleton _))
    have h2 : Derives {.dualNeg (.dualNeg (.dualNeg φ))} (.neg (.neg (.dualNeg φ))) :=
      .negIntro (.negElim (derives_neg_dualNeg_iff.mp (.hyp (Set.mem_insert _ _)))
        (h1.weaken (Set.subset_insert _ _)))
    exact lemma_DND.mp h2
  · have h2 : Derives {.dualNeg φ} (.neg (.dualNeg (.dualNeg φ))) :=
      .negIntro (.negElim
        (.hyp (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        (derives_rule_cS' (.hyp (Set.mem_insert _ _))))
    exact derives_neg_dualNeg_iff.mp h2

private theorem modality_chain_string_equiv (M : List Modality) (α : Formula Rel Var) :
    (M.length % 2 = 0 →
      (Derives {Formula.applyModalities M (.neg α)} (.neg α) ∧
        Derives {Formula.neg α} (Formula.applyModalities M (.neg α))) ∧
      (Derives {Formula.applyModalities M (.dualNeg α)} (.dualNeg α) ∧
        Derives {Formula.dualNeg α} (Formula.applyModalities M (.dualNeg α)))) ∧
    (M.length % 2 = 1 →
      (Derives {Formula.applyModalities M (.neg α)} (.neg (.neg α)) ∧
        Derives {Formula.neg (.neg α)} (Formula.applyModalities M (.neg α))) ∧
      (Derives {Formula.applyModalities M (.dualNeg α)} (.dualNeg (.dualNeg α)) ∧
        Derives {Formula.dualNeg (.dualNeg α)} (Formula.applyModalities M (.dualNeg α)))) := by
  induction M with
  | nil =>
    refine ⟨fun _ ↦ ⟨⟨.hyp (Set.mem_singleton _), .hyp (Set.mem_singleton _)⟩,
      ⟨.hyp (Set.mem_singleton _), .hyp (Set.mem_singleton _)⟩⟩, fun h ↦ by simp at h⟩
  | cons m M ih =>
    cases m with
    | neg =>
      refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
      · have hM : M.length % 2 = 1 := by simp at hev; omega
        rcases ih.2 hM with ⟨ihN, ihD⟩
        have hN := derives_equiv_trans (derives_equiv_neg_cong ihN) (derives_triple_neg_equiv α)
        have hD1 := derives_equiv_trans (derives_equiv_neg_cong ihD)
          ⟨derives_neg_dualNeg_iff.mp (.hyp (Set.mem_singleton _)),
           derives_neg_dualNeg_iff.mpr (.hyp (Set.mem_singleton _))⟩
        have hD2 : Derives {Formula.dualNeg (.dualNeg (.dualNeg α))} (.dualNeg α) ∧
            Derives {Formula.dualNeg α} (.dualNeg (.dualNeg (.dualNeg α))) :=
          derives_triple_dualNeg_equiv α
        exact ⟨hN, derives_equiv_trans hD1 hD2⟩
      · have hM : M.length % 2 = 0 := by simp at hodd; omega
        rcases ih.1 hM with ⟨ihN, ihD⟩
        have hN := derives_equiv_neg_cong ihN
        have hD := derives_equiv_trans (derives_equiv_neg_cong ihD)
          ⟨derives_neg_dualNeg_iff.mp (.hyp (Set.mem_singleton _)),
           derives_neg_dualNeg_iff.mpr (.hyp (Set.mem_singleton _))⟩
        exact ⟨hN, hD⟩
    | dualNeg =>
      refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
      · have hM : M.length % 2 = 1 := by simp at hev; omega
        rcases ih.2 hM with ⟨ihN, ihD⟩
        have hN1 := derives_equiv_trans (prop_SD_ii ihN)
          ⟨derives_dualNeg_neg_iff.mp (.hyp (Set.mem_singleton _)),
           derives_dualNeg_neg_iff.mpr (.hyp (Set.mem_singleton _))⟩
        have hN := derives_equiv_trans hN1 (derives_triple_neg_equiv α)
        have hD := derives_equiv_trans (prop_SD_ii ihD) (derives_triple_dualNeg_equiv α)
        exact ⟨hN, hD⟩
      · have hM : M.length % 2 = 0 := by simp at hodd; omega
        rcases ih.1 hM with ⟨ihN, ihD⟩
        have hN := derives_equiv_trans (prop_SD_ii ihN)
          ⟨derives_dualNeg_neg_iff.mp (.hyp (Set.mem_singleton _)),
           derives_dualNeg_neg_iff.mpr (.hyp (Set.mem_singleton _))⟩
        have hD := prop_SD_ii ihD
        exact ⟨hN, hD⟩

/-- General even/odd modality string reduction (`Section 2`, line 305) for arbitrary mixed
strings `M : List Modality` of `¬` and `D`. -/
theorem modality_chain_string {Γ : Set (Formula Rel Var)} {α : Formula Rel Var}
    (M : List Modality) :
    (M.length % 2 = 0 →
      (Derives Γ (Formula.applyModalities M (.neg α)) ↔ Derives Γ (.neg α)) ∧
      (Derives Γ (Formula.applyModalities M (.dualNeg α)) ↔ Derives Γ (.dualNeg α))) ∧
    (M.length % 2 = 1 →
      (Derives Γ (Formula.applyModalities M (.neg α)) ↔ Derives Γ (.neg (.neg α))) ∧
      (Derives Γ (Formula.applyModalities M (.dualNeg α)) ↔
        Derives Γ (.dualNeg (.dualNeg α)))) := by
  have cut1 {φ ψ : Formula Rel Var} (h : Derives {φ} ψ ∧ Derives {ψ} φ) :
      Derives Γ φ ↔ Derives Γ ψ :=
    ⟨fun hφ ↦ hφ.cut (h.1.weaken (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))),
     fun hψ ↦ hψ.cut (h.2.weaken (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))⟩
  refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
  · rcases (modality_chain_string_equiv M α).1 hev with ⟨hN, hD⟩
    exact ⟨cut1 hN, cut1 hD⟩
  · rcases (modality_chain_string_equiv M α).2 hodd with ⟨hN, hD⟩
    exact ⟨cut1 hN, cut1 hD⟩

private lemma finDerives_lemma_DND_mp {Δ : List (Formula Rel Var)} {α : Formula Rel Var}
    (h : FinDerives Δ (.neg (.neg (.dualNeg α)))) : FinDerives Δ (.dualNeg α) := by
  have hd : Derives {φ | φ ∈ Δ} (.neg (.neg (.dualNeg α))) := ⟨Δ, fun _ hφ ↦ hφ, h⟩
  rcases lemma_DND.mp hd with ⟨Δ', hΔ', hd'⟩
  exact hd'.weaken hΔ'

private lemma finDerives_neg_dualNeg_mp {Δ : List (Formula Rel Var)} {α : Formula Rel Var}
    (h : FinDerives Δ (.neg (.dualNeg α))) : FinDerives Δ (.dualNeg (.dualNeg α)) := by
  refine .orElim .dualNegIntro ?_ (.hyp List.mem_cons_self)
  exact .easq (.negElim (.hyp List.mem_cons_self)
    (h.weaken fun _ hφ ↦ List.mem_cons_of_mem _ hφ))

private lemma finDerives_of_dualNeg_dualNeg {Δ : List (Formula Rel Var)} {α : Formula Rel Var}
    (h : FinDerives Δ (.dualNeg (.dualNeg α))) : FinDerives Δ α :=
  .dualNegElim h (.orElim .dualNegIntro
    (.orIntroRight (.hyp List.mem_cons_self))
    (.orIntroLeft (.hyp List.mem_cons_self)))

/-- Derived dual-negation disjunction rule `Dα, Dβ ⊢ D(α ∨ β)` from Section 2 rules. -/
theorem FinDerives.dualNegOr {Δ : List (Formula Rel Var)} {α β : Formula Rel Var}
    (h₁ : FinDerives Δ (.dualNeg α)) (h₂ : FinDerives Δ (.dualNeg β)) :
    FinDerives Δ (.dualNeg (.or α β)) := by
  have h_di : FinDerives ([] : List (Formula Rel Var))
      (.or α (.or β (.dualNeg (.or α β)))) :=
    .orElim (.dualNegIntro (α := .or α β))
      (.orElim (.hyp List.mem_cons_self)
        (.orIntroLeft (.hyp List.mem_cons_self))
        (.orIntroRight (.orIntroLeft (.hyp List.mem_cons_self))))
      (.orIntroRight (.orIntroRight (.hyp List.mem_cons_self)))
  have h_empty : FinDerives ([] : List (Formula Rel Var))
      (.or β (.or (.neg (.dualNeg α)) (.dualNeg (.or α β)))) := by
    refine .orElim (.stone (α := .dualNeg α))
      (.orIntroRight (.orIntroLeft (.hyp List.mem_cons_self))) ?_
    have hdα : FinDerives [.neg (.neg (.dualNeg α))] (.dualNeg α) :=
      finDerives_lemma_DND_mp (.hyp List.mem_cons_self)
    refine .orElim (.dualNegElim hdα h_di)
      (.orIntroLeft (.hyp List.mem_cons_self))
      (.orIntroRight (.orIntroRight (.hyp List.mem_cons_self)))
  refine .orElim (.dualNegElim h₂ h_empty) ?_ (.hyp List.mem_cons_self)
  exact .easq (.negElim (h₁.weaken fun _ hφ ↦ List.mem_cons_of_mem _ hφ)
    (.hyp List.mem_cons_self))

theorem Derives.dualNegOr {Γ : Set (Formula Rel Var)} {α β : Formula Rel Var}
    (h₁ : Derives Γ (.dualNeg α)) (h₂ : Derives Γ (.dualNeg β)) :
    Derives Γ (.dualNeg (.or α β)) := by
  rcases h₁ with ⟨Δ₁, hΔ₁, hd₁⟩
  rcases h₂ with ⟨Δ₂, hΔ₂, hd₂⟩
  refine ⟨Δ₁ ++ Δ₂, fun φ hφ ↦ (List.mem_append.mp hφ).elim (hΔ₁ φ) (hΔ₂ φ),
    .dualNegOr (hd₁.weaken fun _ h ↦ List.mem_append_left _ h)
      (hd₂.weaken fun _ h ↦ List.mem_append_right _ h)⟩

/-- Constant-domain schema `∀ x (α ∨ Q) ⊢ α ∨ ∀ x Q` when `x ∉ α.freeVars` (`Section 3.2`,
line 680), derived directly from Section 2 rules. -/
theorem FinDerives.constDomain {Δ : List (Formula Rel Var)} {x : Var} {α Q : Formula Rel Var}
    (hx : x ∉ α.freeVars) (h : FinDerives Δ (.all x (.or α Q))) :
    FinDerives Δ (.or α (.all x Q)) := by
  let β : Formula Rel Var := .all x (.or α Q)
  have hsplit : FinDerives Δ
      (.or α (.or (.neg α) (.and (.neg (.dualNeg β)) (.dualNeg α)))) := by
    refine .orElim (.dualNegIntro (α := α))
      (.orIntroLeft (.hyp List.mem_cons_self)) ?_
    refine .orElim (.stone (α := α))
      (.orIntroRight (.orIntroLeft (.hyp List.mem_cons_self))) ?_
    refine .orElim (.stone (α := .dualNeg β))
      (.orIntroRight (.orIntroRight (.andIntro (.hyp List.mem_cons_self)
        (.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))) ?_
    have hDβ : FinDerives (.neg (.neg (.dualNeg β)) :: .neg (.neg α) :: .dualNeg α :: Δ)
        (.dualNeg β) :=
      finDerives_lemma_DND_mp (.hyp List.mem_cons_self)
    have hβ : FinDerives (.neg (.neg (.dualNeg β)) :: .neg (.neg α) :: .dualNeg α :: Δ) β :=
      h.weaken fun _ hφ ↦ List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hφ))
    exact .orElim (.reg hβ hDβ)
      (.orIntroLeft (.hyp List.mem_cons_self))
      (.orIntroRight (.orIntroLeft (.hyp List.mem_cons_self)))
  refine .orElim hsplit (.orIntroLeft (.hyp List.mem_cons_self)) ?_
  refine .orElim (.hyp List.mem_cons_self) ?_ ?_
  · refine .orIntroRight (.allIntro ∅ fun y _ ↦ ?_)
    have hall : FinDerives (.neg α :: (.or (.neg α) (.and (.neg (.dualNeg β)) (.dualNeg α))) :: Δ)
        (.or α (Q.subst x y)) := by
      have heq : (Formula.or α Q).subst x y = .or α (Q.subst x y) := by
        rw [Formula.subst_or, Formula.subst_eq_self_of_notMem_freeVars y hx]
      rw [← heq]
      exact .allElim (h.weaken fun _ hφ ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hφ))
    refine .orElim hall ?_ (.hyp List.mem_cons_self)
    exact .easq (.negElim (.hyp List.mem_cons_self)
      (.hyp (List.mem_cons_of_mem _ List.mem_cons_self)))
  · refine .orIntroRight (.allIntro ∅ fun y _ ↦ ?_)
    let Δy := (.and (.neg (.dualNeg β)) (.dualNeg α)) ::
      (.or (.neg α) (.and (.neg (.dualNeg β)) (.dualNeg α))) :: Δ
    have hnotDβ : FinDerives Δy (.neg (.dualNeg β)) :=
      .andElimLeft (.hyp List.mem_cons_self)
    have hDα : FinDerives Δy (.dualNeg α) :=
      .andElimRight (.hyp List.mem_cons_self)
    have hsub_β : Derives {β} (.or α (Q.subst x y)) := by
      have heq : (Formula.or α Q).subst x y = .or α (Q.subst x y) := by
        rw [Formula.subst_or, Formula.subst_eq_self_of_notMem_freeVars y hx]
      rw [← heq]
      exact Derives.allElim (.hyp (Set.mem_singleton _))
    have hD_contra : FinDerives (.dualNeg (.or α (Q.subst x y)) :: Δy) (.dualNeg β) := by
      have hsd := prop_SD_i hsub_β
      rcases hsd with ⟨Δ', hΔ', hd'⟩
      exact hd'.weaken fun φ hφ ↦ by
        rcases Set.mem_singleton_iff.mp (hΔ' φ hφ) with rfl
        exact List.mem_cons_self
    have hnotD_or : FinDerives Δy (.neg (.dualNeg (.or α (Q.subst x y)))) :=
      .negIntro (.negElim hD_contra (hnotDβ.weaken fun _ hφ ↦ List.mem_cons_of_mem _ hφ))
    have hnotD_Q : FinDerives Δy (.neg (.dualNeg (Q.subst x y))) :=
      .negIntro (.negElim
        (.dualNegOr (hDα.weaken fun _ hφ ↦ List.mem_cons_of_mem _ hφ) (.hyp List.mem_cons_self))
        (hnotD_or.weaken fun _ hφ ↦ List.mem_cons_of_mem _ hφ))
    exact finDerives_of_dualNeg_dualNeg (finDerives_neg_dualNeg_mp hnotD_Q)

theorem Derives.constDomain {Γ : Set (Formula Rel Var)} {x : Var} {α Q : Formula Rel Var}
    (hx : x ∉ α.freeVars) (h : Derives Γ (.all x (.or α Q))) : Derives Γ (.or α (.all x Q)) := by
  rcases h with ⟨Δ, hΔ, hd⟩; exact ⟨Δ, ⟨hΔ, .constDomain hx hd⟩⟩

/-- Constant-domain double-negation shift `∀ x ¬¬α ⊢ ¬¬∀ x α` (`MCTN`, Theorem 1), derived from
Section 2 rules. -/
theorem FinDerives.doubleNegShift {Δ : List (Formula Rel Var)} {x : Var} {α : Formula Rel Var}
    (h : FinDerives Δ (.all x (.neg (.neg α)))) : FinDerives Δ (.neg (.neg (.all x α))) := by
  have h_lem : FinDerives ([] : List (Formula Rel Var))
      (.or (.ex x (.dualNeg α)) (.all x (.neg (.dualNeg α)))) := by
    have hx : x ∉ (Formula.ex x (.dualNeg α)).freeVars := by simp
    have hall : FinDerives ([] : List (Formula Rel Var))
        (.all x (.or (.ex x (.dualNeg α)) (.neg (.dualNeg α)))) := by
      refine .allIntro ∅ fun y _ ↦ ?_
      rw [Formula.subst_or, Formula.subst_eq_self_of_notMem_freeVars y hx,
        Formula.subst_neg, Formula.subst_dualNeg]
      refine .orElim (.stone (α := .dualNeg (α.subst x y)))
        (.orIntroRight (.hyp List.mem_cons_self)) ?_
      have hd : FinDerives [.neg (.neg (.dualNeg (α.subst x y)))] (.dualNeg (α.subst x y)) :=
        finDerives_lemma_DND_mp (.hyp List.mem_cons_self)
      refine .orIntroLeft (.exIntro (α := .dualNeg α) (y := y) ?_)
      simpa only [Formula.subst_dualNeg] using hd
    exact FinDerives.constDomain hx hall
  refine .negIntro ?_
  refine .orElim (h_lem.weaken fun _ hφ ↦ False.elim (List.not_mem_nil hφ)) ?_ ?_
  · refine .exElim ∅ (.hyp List.mem_cons_self) fun y _ ↦ ?_
    let dnα : Formula Rel Var := .dualNeg α
    have hy_subst : dnα.subst x y = .dualNeg (α.subst x y) :=
      Formula.subst_dualNeg _ _ _
    have hD : FinDerives (dnα.subst x y :: .ex x dnα :: .neg (.all x α) :: Δ)
        (.dualNeg (α.subst x y)) := by
      rw [← hy_subst]
      exact .hyp List.mem_cons_self
    have hnot_α : FinDerives (dnα.subst x y :: .ex x dnα ::
        .neg (.all x α) :: Δ) (.neg (α.subst x y)) := by
      refine .negIntro ?_
      have hall_α : FinDerives (α.subst x y :: dnα.subst x y ::
          .ex x dnα :: .neg (.all x α) :: Δ) (.all x α) := by
        refine .allIntro ∅ fun z _ ↦ ?_
        have hreg : FinDerives (α.subst x y :: dnα.subst x y ::
            .ex x dnα :: .neg (.all x α) :: Δ)
            (.or (α.subst x z) (.neg (α.subst x z))) :=
          .reg (.hyp List.mem_cons_self) (hD.weaken fun _ hφ ↦ List.mem_cons_of_mem _ hφ)
        refine .orElim hreg (.hyp List.mem_cons_self) ?_
        have hnn : FinDerives (.neg (α.subst x z) :: α.subst x y :: dnα.subst x y ::
            .ex x dnα :: .neg (.all x α) :: Δ) (.neg (.neg (α.subst x z))) := by
          have heq : (Formula.neg (.neg α)).subst x z = .neg (.neg (α.subst x z)) := by simp
          rw [← heq]
          exact .allElim (h.weaken fun _ hφ ↦
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hφ)))))
        exact .easq (.negElim (.hyp List.mem_cons_self) hnn)
      exact .negElim hall_α (.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))))
    have hnn_y : FinDerives (dnα.subst x y :: .ex x dnα ::
        .neg (.all x α) :: Δ) (.neg (.neg (α.subst x y))) := by
      have heq : (Formula.neg (.neg α)).subst x y = .neg (.neg (α.subst x y)) := by simp
      rw [← heq]
      exact .allElim (h.weaken fun _ hφ ↦ List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hφ)))
    exact .negElim hnot_α hnn_y
  · have hall_α : FinDerives (.all x (.neg (.dualNeg α)) :: .neg (.all x α) :: Δ) (.all x α) := by
      refine .allIntro ∅ fun z _ ↦ ?_
      have hnotD : FinDerives (.all x (.neg (.dualNeg α)) :: .neg (.all x α) :: Δ)
          (.neg (.dualNeg (α.subst x z))) := by
        have heq : (Formula.neg (.dualNeg α)).subst x z = .neg (.dualNeg (α.subst x z)) := by simp
        rw [← heq]
        exact .allElim (.hyp List.mem_cons_self)
      exact finDerives_of_dualNeg_dualNeg (finDerives_neg_dualNeg_mp hnotD)
    exact .negElim hall_α (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))

theorem Derives.doubleNegShift {Γ : Set (Formula Rel Var)} {x : Var} {α : Formula Rel Var}
    (h : Derives Γ (.all x (.neg (.neg α)))) : Derives Γ (.neg (.neg (.all x α))) := by
  rcases h with ⟨Δ, hΔ, hd⟩; exact ⟨Δ, ⟨hΔ, .doubleNegShift hd⟩⟩

/-- Constant-domain dual-negation shift `∀ x Dα ⊢ D(∃ x α)` (`MCTN`, Section 5), derived
directly from Section 2 rules. -/
theorem FinDerives.dualNegShift {Δ : List (Formula Rel Var)} {x : Var} {α : Formula Rel Var}
    (h : FinDerives Δ (.all x (.dualNeg α))) : FinDerives Δ (.dualNeg (.ex x α)) := by
  let c : Formula Rel Var := .all x (.dualNeg α)
  let d : Formula Rel Var := .neg (.dualNeg (.ex x α))
  let e : Formula Rel Var := .and c d
  have hc_tnd : FinDerives ([] : List (Formula Rel Var)) (.or c (.neg c)) := by
    refine .orElim (.stone (α := c)) (.orIntroRight (.hyp List.mem_cons_self)) ?_
    refine .orIntroLeft (.allIntro ∅ fun y _ ↦ ?_)
    rw [Formula.subst_dualNeg]
    refine .orElim (.stone (α := .dualNeg (α.subst x y))) ?_ ?_
    · have hnotc : FinDerives [.neg (.dualNeg (α.subst x y)), .neg (.neg c)] (.neg c) := by
        refine .negIntro (.negElim ?_ (.hyp (List.mem_cons_of_mem _ List.mem_cons_self)))
        have hall : FinDerives [c, .neg (.dualNeg (α.subst x y)), .neg (.neg c)]
            ((Formula.dualNeg α).subst x y) :=
          FinDerives.allElim (y := y) (.hyp List.mem_cons_self)
        simpa only [Formula.subst_dualNeg] using hall
      exact .easq (.negElim hnotc (.hyp (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact finDerives_lemma_DND_mp (.hyp List.mem_cons_self)
  have he_tnd : FinDerives ([] : List (Formula Rel Var)) (.or e (.neg e)) := by
    refine .orElim hc_tnd ?_ ?_
    · refine .orElim (.stone (α := .dualNeg (.ex x α))) ?_ ?_
      · exact .orIntroLeft (.andIntro
          (.hyp (List.mem_cons_of_mem _ List.mem_cons_self)) (.hyp List.mem_cons_self))
      · exact .orIntroRight (.negIntro (.negElim
          (.andElimRight (.hyp List.mem_cons_self))
          (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))))
    · exact .orIntroRight (.negIntro (.negElim
        (.andElimLeft (.hyp List.mem_cons_self))
        (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))))
  have hex_e : FinDerives [e] (.ex x α) := by
    refine .orElim .dualNegIntro (.hyp List.mem_cons_self) ?_
    exact .easq (.negElim (.hyp List.mem_cons_self)
      (.andElimRight (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))))
  have hnot_z : ∀ z : Var, FinDerives [e] (.neg (α.subst x z)) := by
    intro z
    have hreg_z : FinDerives [e] (.or (α.subst x z) (.neg (α.subst x z))) := by
      refine .exElim ∅ hex_e fun y _ ↦ ?_
      have hDy : FinDerives (α.subst x y :: [e]) (.dualNeg (α.subst x y)) := by
        have hall := FinDerives.allElim (y := y)
          (.andElimLeft (.hyp (List.mem_cons_of_mem _ List.mem_cons_self) :
            FinDerives (α.subst x y :: [e]) e))
        simpa only [Formula.subst_dualNeg] using hall
      exact .reg (.hyp List.mem_cons_self) hDy
    have h_empty_z : FinDerives ([] : List (Formula Rel Var))
        (.or (α.subst x z) (.or (.neg (α.subst x z)) (.neg e))) := by
      refine .orElim he_tnd ?_ (.orIntroRight (.orIntroRight (.hyp List.mem_cons_self)))
      exact .orElim (hreg_z.weakenSingleton List.mem_cons_self)
        (.orIntroLeft (.hyp List.mem_cons_self))
        (.orIntroRight (.orIntroLeft (.hyp List.mem_cons_self)))
    have hDz : FinDerives [e] (.dualNeg (α.subst x z)) := by
      have hall := FinDerives.allElim (y := z)
        (.andElimLeft (.hyp List.mem_cons_self : FinDerives [e] e))
      simpa only [Formula.subst_dualNeg] using hall
    refine .orElim (.dualNegElim hDz h_empty_z) (.hyp List.mem_cons_self) ?_
    exact .easq (.negElim (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
      (.hyp List.mem_cons_self))
  have he_bot : FinDerives [e] .bot :=
    .exElim ∅ hex_e fun z _ ↦ .negElim (.hyp List.mem_cons_self)
      ((hnot_z z).weaken fun _ hm ↦ List.mem_cons_of_mem _ hm)
  have hnn : FinDerives Δ (.neg (.neg (.dualNeg (.ex x α)))) := by
    refine .negIntro ?_
    have he : FinDerives (d :: Δ) e :=
      .andIntro (h.weaken fun _ hφ ↦ List.mem_cons_of_mem _ hφ) (.hyp List.mem_cons_self)
    exact he.cut (he_bot.weakenSingleton List.mem_cons_self)
  exact finDerives_lemma_DND_mp hnn

theorem Derives.dualNegShift {Γ : Set (Formula Rel Var)} {x : Var} {α : Formula Rel Var}
    (h : Derives Γ (.all x (.dualNeg α))) : Derives Γ (.dualNeg (.ex x α)) := by
  rcases h with ⟨Δ, hΔ, hd⟩; exact ⟨Δ, ⟨hΔ, .dualNegShift hd⟩⟩

end ID3Derived

/-! ### Alpha-equivalence, bijective variable renaming, and Proposition 1(iii) -/

section ID3Congruence
variable {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var] [Infinite Var]

/-- Depth-indexed capture-avoiding α-equivalence on `Formula Rel Var`. -/
private inductive AlphaEqN : ℕ → Formula Rel Var → Formula Rel Var → Prop
  | refl (φ : Formula Rel Var) : AlphaEqN 0 φ φ
  | trans {n m : ℕ} {φ ψ χ : Formula Rel Var} :
      AlphaEqN n φ ψ → AlphaEqN m ψ χ → AlphaEqN (max n m + 1) φ χ
  | and {n m : ℕ} {α₁ α₂ β₁ β₂ : Formula Rel Var} :
      AlphaEqN n α₁ α₂ → AlphaEqN m β₁ β₂ → AlphaEqN (max n m + 1) (.and α₁ β₁) (.and α₂ β₂)
  | or {n m : ℕ} {α₁ α₂ β₁ β₂ : Formula Rel Var} :
      AlphaEqN n α₁ α₂ → AlphaEqN m β₁ β₂ → AlphaEqN (max n m + 1) (.or α₁ β₁) (.or α₂ β₂)
  | neg {n : ℕ} {α β : Formula Rel Var} : AlphaEqN n α β → AlphaEqN (n + 1) (.neg α) (.neg β)
  | dualNeg {n : ℕ} {α β : Formula Rel Var} :
      AlphaEqN n α β → AlphaEqN (n + 1) (.dualNeg α) (.dualNeg β)
  | allCong {n : ℕ} {x : Var} {α β : Formula Rel Var} :
      AlphaEqN n α β → AlphaEqN (n + 1) (.all x α) (.all x β)
  | exCong {n : ℕ} {x : Var} {α β : Formula Rel Var} :
      AlphaEqN n α β → AlphaEqN (n + 1) (.ex x α) (.ex x β)
  | allRename {x y : Var} {α : Formula Rel Var} (hy : y ∉ α.allVars) :
      AlphaEqN 0 (.all x α) (.all y (α.mapVars (Equiv.swap x y)))
  | exRename {x y : Var} {α : Formula Rel Var} (hy : y ∉ α.allVars) :
      AlphaEqN 0 (.ex x α) (.ex y (α.mapVars (Equiv.swap x y)))

/-- Capture-avoiding α-equivalence on `Formula Rel Var` used to transport derivations across
variable permutations and fresh witness instantiations. -/
private inductive AlphaEq : Formula Rel Var → Formula Rel Var → Prop
  | mk (n : ℕ) {φ ψ : Formula Rel Var} (proof : AlphaEqN n φ ψ) : AlphaEq φ ψ

omit [Infinite Var] in
private theorem AlphaEqN.size_eq {n : ℕ} {φ ψ : Formula Rel Var} (h : AlphaEqN n φ ψ) :
    φ.size = ψ.size := by
  induction h with
  | refl => rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | neg _ ih => simp [ih]
  | dualNeg _ ih => simp [ih]
  | allCong _ ih => simp [ih]
  | exCong _ ih => simp [ih]
  | allRename => simp
  | exRename => simp

section
omit [Infinite Var]
private theorem AlphaEq.refl (φ : Formula Rel Var) : AlphaEq φ φ := ⟨0, .refl φ⟩
private theorem AlphaEq.trans {φ ψ χ : Formula Rel Var} : AlphaEq φ ψ → AlphaEq ψ χ → AlphaEq φ χ
  | ⟨_, hn⟩, ⟨_, hm⟩ => ⟨_, .trans hn hm⟩
private theorem AlphaEq.and {α₁ α₂ β₁ β₂ : Formula Rel Var} :
    AlphaEq α₁ α₂ → AlphaEq β₁ β₂ → AlphaEq (.and α₁ β₁) (.and α₂ β₂)
  | ⟨_, hn⟩, ⟨_, hm⟩ => ⟨_, .and hn hm⟩
private theorem AlphaEq.or {α₁ α₂ β₁ β₂ : Formula Rel Var} :
    AlphaEq α₁ α₂ → AlphaEq β₁ β₂ → AlphaEq (.or α₁ β₁) (.or α₂ β₂)
  | ⟨_, hn⟩, ⟨_, hm⟩ => ⟨_, .or hn hm⟩
private theorem AlphaEq.neg {α β : Formula Rel Var} : AlphaEq α β → AlphaEq (.neg α) (.neg β)
  | ⟨_, hn⟩ => ⟨_, .neg hn⟩
private theorem AlphaEq.dualNeg {α β : Formula Rel Var} :
    AlphaEq α β → AlphaEq (.dualNeg α) (.dualNeg β)
  | ⟨_, hn⟩ => ⟨_, .dualNeg hn⟩
private theorem AlphaEq.allCong {x : Var} {α β : Formula Rel Var} :
    AlphaEq α β → AlphaEq (.all x α) (.all x β)
  | ⟨_, hn⟩ => ⟨_, .allCong hn⟩
private theorem AlphaEq.exCong {x : Var} {α β : Formula Rel Var} :
    AlphaEq α β → AlphaEq (.ex x α) (.ex x β)
  | ⟨_, hn⟩ => ⟨_, .exCong hn⟩
private theorem AlphaEq.allRename {x y : Var} {α : Formula Rel Var} (hy : y ∉ α.allVars) :
    AlphaEq (.all x α) (.all y (α.mapVars (Equiv.swap x y))) := ⟨0, .allRename hy⟩
private theorem AlphaEq.exRename {x y : Var} {α : Formula Rel Var} (hy : y ∉ α.allVars) :
    AlphaEq (.ex x α) (.ex y (α.mapVars (Equiv.swap x y))) := ⟨0, .exRename hy⟩
end

omit [Infinite Var] in
private theorem mem_allVars_mapVars_equiv_iff {σ : Var ≃ Var} {φ : Formula Rel Var} {v : Var} :
    v ∈ (φ.mapVars σ).allVars ↔ σ.symm v ∈ φ.allVars := by
  induction φ with
  | bot => simp
  | rel _ _ args =>
    simp only [Formula.mapVars_rel, Formula.allVars_rel, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, by simp⟩
    · rintro ⟨i, hi⟩; exact ⟨i, by simp [hi]⟩
  | and _ _ h₁ h₂ => simp [h₁, h₂]
  | or _ _ h₁ h₂ => simp [h₁, h₂]
  | neg _ h => simpa using h
  | dualNeg _ h => simpa using h
  | all z _ h =>
    simp only [Formula.mapVars_all, Formula.allVars_all, Finset.mem_insert, h]
    constructor
    · rintro (rfl | hm)
      · exact Or.inl (σ.symm_apply_apply z)
      · exact Or.inr hm
    · rintro (hm | hm)
      · exact Or.inl (by rw [← hm, σ.apply_symm_apply])
      · exact Or.inr hm
  | ex z _ h =>
    simp only [Formula.mapVars_ex, Formula.allVars_ex, Finset.mem_insert, h]
    constructor
    · rintro (rfl | hm)
      · exact Or.inl (σ.symm_apply_apply z)
      · exact Or.inr hm
    · rintro (hm | hm)
      · exact Or.inl (by rw [← hm, σ.apply_symm_apply])
      · exact Or.inr hm

omit [Infinite Var] in
private theorem mem_freeVars_mapVars_equiv_iff {σ : Var ≃ Var} {φ : Formula Rel Var} {v : Var} :
    v ∈ (φ.mapVars σ).freeVars ↔ σ.symm v ∈ φ.freeVars := by
  induction φ with
  | bot => simp
  | rel _ _ args =>
    simp only [Formula.mapVars_rel, Formula.freeVars_rel, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, by simp⟩
    · rintro ⟨i, hi⟩; exact ⟨i, by simp [hi]⟩
  | and _ _ h₁ h₂ => simp [h₁, h₂]
  | or _ _ h₁ h₂ => simp [h₁, h₂]
  | neg _ h => simpa using h
  | dualNeg _ h => simpa using h
  | all z _ h =>
    simp only [Formula.mapVars_all, Formula.freeVars_all, Finset.mem_erase, ne_eq, h]
    constructor
    · rintro ⟨hvz, hm⟩
      exact ⟨fun h' ↦ hvz (by rw [← h', σ.apply_symm_apply]), hm⟩
    · rintro ⟨hvz, hm⟩
      exact ⟨fun h' ↦ hvz (by subst h'; exact σ.symm_apply_apply z), hm⟩
  | ex z _ h =>
    simp only [Formula.mapVars_ex, Formula.freeVars_ex, Finset.mem_erase, ne_eq, h]
    constructor
    · rintro ⟨hvz, hm⟩
      exact ⟨fun h' ↦ hvz (by rw [← h', σ.apply_symm_apply]), hm⟩
    · rintro ⟨hvz, hm⟩
      exact ⟨fun h' ↦ hvz (by subst h'; exact σ.symm_apply_apply z), hm⟩

omit [Infinite Var] in
private theorem AlphaEq.symm {φ ψ : Formula Rel Var} (h : AlphaEq φ ψ) : AlphaEq ψ φ := by
  rcases h with ⟨n, hn⟩
  induction hn with
  | refl _ => exact .refl _
  | trans _ _ ih₁ ih₂ => exact .trans ih₂ ih₁
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact .or ih₁ ih₂
  | neg _ ih => exact .neg ih
  | dualNeg _ ih => exact .dualNeg ih
  | allCong _ ih => exact .allCong ih
  | exCong _ ih => exact .exCong ih
  | @allRename x y α hy =>
    by_cases hxy : x = y
    · subst hxy
      simp only [Equiv.swap_self, Equiv.coe_refl, Formula.mapVars_id]
      exact AlphaEq.refl _
    · have hx : x ∉ (α.mapVars (Equiv.swap x y)).allVars := by
        rw [mem_allVars_mapVars_equiv_iff]; simpa using hy
      have hback : (α.mapVars (Equiv.swap x y)).mapVars (Equiv.swap y x) = α := by
        rw [Formula.mapVars_comp, Equiv.swap_comm]
        have hid : (⇑(Equiv.swap x y) ∘ ⇑(Equiv.swap x y)) = id := by
          funext v
          simp only [Function.comp_def, Equiv.swap_apply_def]
          split_ifs <;> simp_all
        rw [hid]; exact Formula.mapVars_id _
      conv_rhs => rw [← hback]
      exact .allRename hx
  | @exRename x y α hy =>
    by_cases hxy : x = y
    · subst hxy
      simp only [Equiv.swap_self, Equiv.coe_refl, Formula.mapVars_id]
      exact AlphaEq.refl _
    · have hx : x ∉ (α.mapVars (Equiv.swap x y)).allVars := by
        rw [mem_allVars_mapVars_equiv_iff]; simpa using hy
      have hback : (α.mapVars (Equiv.swap x y)).mapVars (Equiv.swap y x) = α := by
        rw [Formula.mapVars_comp, Equiv.swap_comm]
        have hid : (⇑(Equiv.swap x y) ∘ ⇑(Equiv.swap x y)) = id := by
          funext v
          simp only [Function.comp_def, Equiv.swap_apply_def]
          split_ifs <;> simp_all
        rw [hid]; exact Formula.mapVars_id _
      conv_rhs => rw [← hback]
      exact .exRename hx

private theorem mapVars_swap_alpha_subst (x : Var) {y : Var} {φ : Formula Rel Var}
    (hy : y ∉ φ.allVars) :
    AlphaEq (φ.mapVars (Equiv.swap x y)) (φ.subst x y) := by
  induction φ with
  | bot => simp only [Formula.mapVars_bot, Formula.subst_bot]; exact AlphaEq.refl _
  | rel n r args =>
    simp only [Formula.allVars_rel, Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hy
    simp only [Formula.mapVars_rel, Formula.subst_rel]
    suffices h : (fun i ↦ Equiv.swap x y (args i)) =
        (fun i ↦ if args i = x then y else args i) by
      rw [h]; exact .refl _
    funext i
    by_cases hix : args i = x
    · simp [hix]
    · simp [Equiv.swap_apply_of_ne_of_ne hix (hy i), hix]
  | and α β h₁ h₂ =>
    simp only [Formula.allVars_and, Finset.mem_union, not_or] at hy
    simp only [Formula.mapVars_and, Formula.subst_and]
    exact .and (h₁ hy.1) (h₂ hy.2)
  | or α β h₁ h₂ =>
    simp only [Formula.allVars_or, Finset.mem_union, not_or] at hy
    simp only [Formula.mapVars_or, Formula.subst_or]
    exact .or (h₁ hy.1) (h₂ hy.2)
  | neg α h => simp only [Formula.mapVars_neg, Formula.subst_neg]; exact .neg (h hy)
  | dualNeg α h =>
    simp only [Formula.mapVars_dualNeg, Formula.subst_dualNeg]; exact .dualNeg (h hy)
  | all z α h =>
    simp only [Formula.allVars_all, Finset.mem_insert, not_or] at hy
    rw [Formula.mapVars_all, Formula.subst_all]
    split_ifs with hzx hzy
    · subst hzx
      rw [Equiv.swap_apply_left]
      exact (AlphaEq.allRename hy.2).symm
    · exact absurd hzy.1 (Ne.symm hy.1)
    · rw [Equiv.swap_apply_of_ne_of_ne hzx (Ne.symm hy.1)]
      exact .allCong (h hy.2)
  | ex z α h =>
    simp only [Formula.allVars_ex, Finset.mem_insert, not_or] at hy
    rw [Formula.mapVars_ex, Formula.subst_ex]
    split_ifs with hzx hzy
    · subst hzx
      rw [Equiv.swap_apply_left]
      exact (AlphaEq.exRename hy.2).symm
    · exact absurd hzy.1 (Ne.symm hy.1)
    · rw [Equiv.swap_apply_of_ne_of_ne hzx (Ne.symm hy.1)]
      exact .exCong (h hy.2)

private theorem subst_swap_alpha_subst (x : Var) {y z : Var} {φ : Formula Rel Var}
    (hy : y ∉ φ.allVars) (hz : z ∉ ({x, y} : Finset Var) ∪ φ.allVars) :
    AlphaEq ((φ.mapVars (Equiv.swap x y)).subst y z) (φ.subst x z) := by
  have hz_all : z ∉ φ.allVars := fun h ↦ hz (Finset.mem_union_right _ h)
  have hz_swap : z ∉ (φ.mapVars (Equiv.swap x y)).allVars := by
    rw [mem_allVars_mapVars_equiv_iff]
    have hzx : z ≠ x := fun h ↦ hz (by simp [h])
    have hzy : z ≠ y := fun h ↦ hz (by simp [h])
    simpa [Equiv.swap_apply_of_ne_of_ne hzx hzy] using hz_all
  have h1 : AlphaEq ((φ.mapVars (Equiv.swap x y)).subst y z)
      ((φ.mapVars (Equiv.swap x y)).mapVars (Equiv.swap y z)) :=
    (mapVars_swap_alpha_subst y hz_swap).symm
  have h2 : (φ.mapVars (Equiv.swap x y)).mapVars (Equiv.swap y z) =
      φ.mapVars (Equiv.swap x z) := by
    rw [Formula.mapVars_comp]
    apply Formula.mapVars_congr_allVars
    intro v hv
    have hvy : v ≠ y := fun h ↦ hy (h ▸ hv)
    have hvz : v ≠ z := fun h ↦ hz_all (h ▸ hv)
    by_cases hvx : v = x
    · subst hvx; simp
    · simp [Equiv.swap_apply_of_ne_of_ne hvx hvy,
        Equiv.swap_apply_of_ne_of_ne hvy hvz, Equiv.swap_apply_of_ne_of_ne hvx hvz]
  exact .trans h1 (h2 ▸ mapVars_swap_alpha_subst x hz_all)

omit [Infinite Var] in
private theorem AlphaEq.mapVars_equiv (σ : Var ≃ Var) {φ ψ : Formula Rel Var} (h : AlphaEq φ ψ) :
    AlphaEq (φ.mapVars σ) (ψ.mapVars σ) := by
  rcases h with ⟨n, hn⟩
  induction hn with
  | refl _ => exact .refl _
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact .or ih₁ ih₂
  | neg _ ih => exact .neg ih
  | dualNeg _ ih => exact .dualNeg ih
  | allCong _ ih => exact .allCong ih
  | exCong _ ih => exact .exCong ih
  | @allRename x y α hy =>
    have hy' : σ y ∉ (α.mapVars σ).allVars := by
      rwa [mem_allVars_mapVars_equiv_iff, Equiv.symm_apply_apply]
    have hcomp : (α.mapVars (Equiv.swap x y)).mapVars σ =
        (α.mapVars σ).mapVars (Equiv.swap (σ x) (σ y)) := by
      rw [Formula.mapVars_comp, Formula.mapVars_comp]
      congr 1; funext v
      simp only [Function.comp_def, Equiv.swap_apply_def]
      split_ifs <;> simp_all
    rw [Formula.mapVars_all, Formula.mapVars_all, hcomp]
    exact .allRename hy'
  | @exRename x y α hy =>
    have hy' : σ y ∉ (α.mapVars σ).allVars := by
      rwa [mem_allVars_mapVars_equiv_iff, Equiv.symm_apply_apply]
    have hcomp : (α.mapVars (Equiv.swap x y)).mapVars σ =
        (α.mapVars σ).mapVars (Equiv.swap (σ x) (σ y)) := by
      rw [Formula.mapVars_comp, Formula.mapVars_comp]
      congr 1; funext v
      simp only [Function.comp_def, Equiv.swap_apply_def]
      split_ifs <;> simp_all
    rw [Formula.mapVars_ex, Formula.mapVars_ex, hcomp]
    exact .exRename hy'

private theorem AlphaEqN.finDerives_both {n : ℕ} {φ ψ : Formula Rel Var} (h : AlphaEqN n φ ψ) :
    FinDerives [φ] ψ ∧ FinDerives [ψ] φ := by
  cases h with
  | refl _ =>
    exact ⟨.hyp List.mem_cons_self, .hyp List.mem_cons_self⟩
  | trans h₁ h₂ =>
    have hsz := (AlphaEqN.size_eq h₁).symm
    have ih₁ := h₁.finDerives_both
    have ih₂ := h₂.finDerives_both
    refine ⟨ih₁.1.cut (ih₂.1.weakenSingleton List.mem_cons_self),
      ih₂.2.cut (ih₁.2.weakenSingleton List.mem_cons_self)⟩
  | and h₁ h₂ =>
    have ih₁ := h₁.finDerives_both
    have ih₂ := h₂.finDerives_both
    refine ⟨.andIntro
      ((FinDerives.andElimLeft (.hyp List.mem_cons_self)).cut
        (ih₁.1.weakenSingleton List.mem_cons_self))
      ((FinDerives.andElimRight (.hyp List.mem_cons_self)).cut
        (ih₂.1.weakenSingleton List.mem_cons_self)),
      .andIntro
      ((FinDerives.andElimLeft (.hyp List.mem_cons_self)).cut
        (ih₁.2.weakenSingleton List.mem_cons_self))
      ((FinDerives.andElimRight (.hyp List.mem_cons_self)).cut
        (ih₂.2.weakenSingleton List.mem_cons_self))⟩
  | or h₁ h₂ =>
    have ih₁ := h₁.finDerives_both
    have ih₂ := h₂.finDerives_both
    refine ⟨.orElim (.hyp List.mem_cons_self)
        (.orIntroLeft (ih₁.1.weakenSingleton List.mem_cons_self))
        (.orIntroRight (ih₂.1.weakenSingleton List.mem_cons_self)),
      .orElim (.hyp List.mem_cons_self)
        (.orIntroLeft (ih₁.2.weakenSingleton List.mem_cons_self))
        (.orIntroRight (ih₂.2.weakenSingleton List.mem_cons_self))⟩
  | neg h₁ =>
    have ih := h₁.finDerives_both
    refine ⟨.negIntro (.negElim
        (ih.2.weakenSingleton List.mem_cons_self)
        (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))),
      .negIntro (.negElim
        (ih.1.weakenSingleton List.mem_cons_self)
        (.hyp (List.mem_cons_of_mem _ List.mem_cons_self)))⟩
  | @dualNeg _ α β h₁ =>
    have ih := h₁.finDerives_both
    have hd₁ : Derives {.dualNeg α} (.dualNeg β) :=
      prop_SD_i ⟨[β], fun _ h ↦ (List.mem_singleton.mp h) ▸ Set.mem_singleton _, ih.2⟩
    have hd₂ : Derives {.dualNeg β} (.dualNeg α) :=
      prop_SD_i ⟨[α], fun _ h ↦ (List.mem_singleton.mp h) ▸ Set.mem_singleton _, ih.1⟩
    rcases hd₁ with ⟨Δ₁, hΔ₁, hd₁⟩
    rcases hd₂ with ⟨Δ₂, hΔ₂, hd₂⟩
    exact ⟨hd₁.weaken fun φ hφ ↦ List.mem_singleton.mpr (Set.mem_singleton_iff.mp (hΔ₁ φ hφ)),
      hd₂.weaken fun φ hφ ↦ List.mem_singleton.mpr (Set.mem_singleton_iff.mp (hΔ₂ φ hφ))⟩
  | @allCong m x α β hαβ =>
    have hsz := (AlphaEqN.size_eq hαβ).symm
    refine ⟨.allIntro ({x} ∪ α.allVars ∪ β.allVars) fun z hz ↦ ?_,
      .allIntro ({x} ∪ α.allVars ∪ β.allVars) fun z hz ↦ ?_⟩
    · have hzα : z ∉ α.allVars := fun hm ↦ hz (by simp [hm])
      have hzβ : z ∉ β.allVars := fun hm ↦ hz (by simp [hm])
      rcases (mapVars_swap_alpha_subst x hzα).symm with ⟨_, h₁⟩
      rcases (AlphaEq.mapVars_equiv (Equiv.swap x z) ⟨m, hαβ⟩) with ⟨_, h₂⟩
      rcases (mapVars_swap_alpha_subst x hzβ) with ⟨_, h₃⟩
      have hαz : FinDerives [.all x α] (α.mapVars (Equiv.swap x z)) :=
        (FinDerives.allElim (.hyp List.mem_cons_self)).cut
          (h₁.finDerives_both.1.weakenSingleton List.mem_cons_self)
      have hmid := h₂.finDerives_both.1
      have hβz := h₃.finDerives_both.1
      exact hαz.cut ((hmid.cut (hβz.weakenSingleton List.mem_cons_self)).weakenSingleton
        List.mem_cons_self)
    · have hzα : z ∉ α.allVars := fun hm ↦ hz (by simp [hm])
      have hzβ : z ∉ β.allVars := fun hm ↦ hz (by simp [hm])
      rcases (mapVars_swap_alpha_subst x hzβ).symm with ⟨_, h₁⟩
      rcases (AlphaEq.mapVars_equiv (Equiv.swap x z) ⟨m, hαβ⟩) with ⟨_, h₂⟩
      rcases (mapVars_swap_alpha_subst x hzα) with ⟨_, h₃⟩
      have hβz : FinDerives [.all x β] (β.mapVars (Equiv.swap x z)) :=
        (FinDerives.allElim (.hyp List.mem_cons_self)).cut
          (h₁.finDerives_both.1.weakenSingleton List.mem_cons_self)
      have hmid := h₂.finDerives_both.2
      have hαz := h₃.finDerives_both.1
      exact hβz.cut ((hmid.cut (hαz.weakenSingleton List.mem_cons_self)).weakenSingleton
        List.mem_cons_self)
  | @exCong m x α β hαβ =>
    have hsz := (AlphaEqN.size_eq hαβ).symm
    refine ⟨.exElim ({x} ∪ α.allVars ∪ β.allVars) (.hyp List.mem_cons_self)
        fun z hz ↦ ?_,
      .exElim ({x} ∪ α.allVars ∪ β.allVars) (.hyp List.mem_cons_self)
        fun z hz ↦ ?_⟩
    · have hzα : z ∉ α.allVars := fun hm ↦ hz (by simp [hm])
      have hzβ : z ∉ β.allVars := fun hm ↦ hz (by simp [hm])
      rcases (mapVars_swap_alpha_subst x hzα).symm with ⟨_, h₁⟩
      rcases (AlphaEq.mapVars_equiv (Equiv.swap x z) ⟨m, hαβ⟩) with ⟨_, h₂⟩
      rcases (mapVars_swap_alpha_subst x hzβ) with ⟨_, h₃⟩
      refine .exIntro (x := x) (y := z) ?_
      have hαz := h₁.finDerives_both.1
      have hmid := h₂.finDerives_both.1
      have hβz := h₃.finDerives_both.1
      exact (hαz.cut ((hmid.cut (hβz.weakenSingleton List.mem_cons_self)).weakenSingleton
        List.mem_cons_self)).weakenSingleton List.mem_cons_self
    · have hzα : z ∉ α.allVars := fun hm ↦ hz (by simp [hm])
      have hzβ : z ∉ β.allVars := fun hm ↦ hz (by simp [hm])
      rcases (mapVars_swap_alpha_subst x hzβ).symm with ⟨_, h₁⟩
      rcases (AlphaEq.mapVars_equiv (Equiv.swap x z) ⟨m, hαβ⟩) with ⟨_, h₂⟩
      rcases (mapVars_swap_alpha_subst x hzα) with ⟨_, h₃⟩
      refine .exIntro (x := x) (y := z) ?_
      have hβz := h₁.finDerives_both.1
      have hmid := h₂.finDerives_both.2
      have hαz := h₃.finDerives_both.1
      exact (hβz.cut ((hmid.cut (hαz.weakenSingleton List.mem_cons_self)).weakenSingleton
        List.mem_cons_self)).weakenSingleton List.mem_cons_self
  | @allRename x y α hy =>
    refine ⟨.allIntro ({x, y} ∪ α.allVars) fun z hz ↦ ?_,
      .allIntro ({x, y} ∪ α.allVars) fun z hz ↦ ?_⟩
    · rcases (subst_swap_alpha_subst x hy hz).symm with ⟨_, h₁⟩
      exact (FinDerives.allElim (.hyp List.mem_cons_self)).cut
        (h₁.finDerives_both.1.weakenSingleton List.mem_cons_self)
    · rcases (subst_swap_alpha_subst x hy hz) with ⟨_, h₁⟩
      exact (FinDerives.allElim (.hyp List.mem_cons_self)).cut
        (h₁.finDerives_both.1.weakenSingleton List.mem_cons_self)
  | @exRename x y α hy =>
    refine ⟨.exElim ({x, y} ∪ α.allVars) (.hyp List.mem_cons_self) fun z hz ↦ ?_,
      .exElim ({x, y} ∪ α.allVars) (.hyp List.mem_cons_self) fun z hz ↦ ?_⟩
    · rcases (subst_swap_alpha_subst x hy hz).symm with ⟨_, h₁⟩
      refine .exIntro (x := y) (y := z) ?_
      exact h₁.finDerives_both.1.weakenSingleton List.mem_cons_self
    · rcases (subst_swap_alpha_subst x hy hz) with ⟨_, h₁⟩
      refine .exIntro (x := x) (y := z) ?_
      exact h₁.finDerives_both.1.weakenSingleton List.mem_cons_self
termination_by (φ.size, n)
decreasing_by
  all_goals
    simp_wf
    try rw [hsz]
    simp_all only []
    first
    | left; omega
    | right; omega

private theorem AlphaEq.finDerives_both {φ ψ : Formula Rel Var} (h : AlphaEq φ ψ) :
    FinDerives [φ] ψ ∧ FinDerives [ψ] φ := by
  rcases h with ⟨n, hn⟩
  exact hn.finDerives_both

private theorem exists_alphaEq_avoiding (φ : Formula Rel Var) (F : Finset Var) :
    ∃ ψ : Formula Rel Var, AlphaEq φ ψ ∧ ∀ v ∈ ψ.allVars, v ∈ φ.freeVars ∨ v ∉ F := by
  induction φ with
  | bot => exact ⟨.bot, .refl _, by simp⟩
  | rel n r args => exact ⟨.rel n r args, .refl _, fun v hv ↦ Or.inl hv⟩
  | and α β ih₁ ih₂ =>
    rcases ih₁ with ⟨α', hα', h₁⟩
    rcases ih₂ with ⟨β', hβ', h₂⟩
    refine ⟨.and α' β', .and hα' hβ', fun v hv ↦ ?_⟩
    simp only [Formula.allVars_and, Formula.freeVars_and, Finset.mem_union] at hv ⊢
    rcases hv with hv | hv
    · exact (h₁ v hv).imp_left Or.inl
    · exact (h₂ v hv).imp_left Or.inr
  | or α β ih₁ ih₂ =>
    rcases ih₁ with ⟨α', hα', h₁⟩
    rcases ih₂ with ⟨β', hβ', h₂⟩
    refine ⟨.or α' β', .or hα' hβ', fun v hv ↦ ?_⟩
    simp only [Formula.allVars_or, Formula.freeVars_or, Finset.mem_union] at hv ⊢
    rcases hv with hv | hv
    · exact (h₁ v hv).imp_left Or.inl
    · exact (h₂ v hv).imp_left Or.inr
  | neg α ih =>
    rcases ih with ⟨α', hα', h₁⟩
    exact ⟨.neg α', .neg hα', h₁⟩
  | dualNeg α ih =>
    rcases ih with ⟨α', hα', h₁⟩
    exact ⟨.dualNeg α', .dualNeg hα', h₁⟩
  | all x α ih =>
    rcases ih with ⟨α', hα', h₁⟩
    set z := freshVar ({x} ∪ α'.allVars ∪ F)
    have hz : z ∉ ({x} ∪ α'.allVars ∪ F) := freshVar_notMem _
    have hzα' : z ∉ α'.allVars := fun hm ↦ hz (by simp [hm])
    have hzF : z ∉ F := fun hm ↦ hz (by simp [hm])
    refine ⟨.all z (α'.mapVars (Equiv.swap x z)), .trans (.allCong hα') (.allRename hzα'), ?_⟩
    intro v hv
    simp only [Formula.allVars_all, Formula.freeVars_all, Finset.mem_insert,
      Finset.mem_erase] at hv ⊢
    rcases hv with rfl | hv
    · exact Or.inr hzF
    · have hu := mem_allVars_mapVars_equiv_iff.mp hv
      by_cases hvz : v = z
      · subst hvz; exact Or.inr hzF
      · by_cases hvx : v = x
        · subst hvx
          rw [Equiv.symm_swap, Equiv.swap_apply_left] at hu
          exact absurd hu hzα'
        · simp only [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hvx hvz] at hu
          exact (h₁ v hu).imp_left fun hm ↦ ⟨hvx, hm⟩
  | ex x α ih =>
    rcases ih with ⟨α', hα', h₁⟩
    set z := freshVar ({x} ∪ α'.allVars ∪ F)
    have hz : z ∉ ({x} ∪ α'.allVars ∪ F) := freshVar_notMem _
    have hzα' : z ∉ α'.allVars := fun hm ↦ hz (by simp [hm])
    have hzF : z ∉ F := fun hm ↦ hz (by simp [hm])
    refine ⟨.ex z (α'.mapVars (Equiv.swap x z)), .trans (.exCong hα') (.exRename hzα'), ?_⟩
    intro v hv
    simp only [Formula.allVars_ex, Formula.freeVars_ex, Finset.mem_insert,
      Finset.mem_erase] at hv ⊢
    rcases hv with rfl | hv
    · exact Or.inr hzF
    · have hu := mem_allVars_mapVars_equiv_iff.mp hv
      by_cases hvz : v = z
      · subst hvz; exact Or.inr hzF
      · by_cases hvx : v = x
        · subst hvx
          rw [Equiv.symm_swap, Equiv.swap_apply_left] at hu
          exact absurd hu hzα'
        · simp only [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hvx hvz] at hu
          exact (h₁ v hu).imp_left fun hm ↦ ⟨hvx, hm⟩

private theorem Formula.mapVars_subst_alpha (σ : Var ≃ Var) (x y : Var) (φ : Formula Rel Var) :
    AlphaEq ((φ.mapVars σ).subst (σ x) (σ y)) ((φ.subst x y).mapVars σ) := by
  induction φ using Formula.subst.induct (Rel := Rel) x y generalizing σ with
  | case1 => simp only [Formula.mapVars_bot, Formula.subst_bot]; exact AlphaEq.refl _
  | case2 n r args =>
    simp only [Formula.mapVars_rel, Formula.subst_rel]
    suffices h : (fun i ↦ if σ (args i) = σ x then σ y else σ (args i)) =
        (fun i ↦ σ (if args i = x then y else args i)) by
      rw [h]; exact .refl _
    funext i
    by_cases hix : args i = x
    · simp [hix]
    · simp [hix, σ.injective.ne hix]
  | case3 _ _ ih₁ ih₂ =>
    simp only [Formula.mapVars_and, Formula.subst_and]; exact .and (ih₁ σ) (ih₂ σ)
  | case4 _ _ ih₁ ih₂ =>
    simp only [Formula.mapVars_or, Formula.subst_or]; exact .or (ih₁ σ) (ih₂ σ)
  | case5 _ ih =>
    simp only [Formula.mapVars_neg, Formula.subst_neg]; exact .neg (ih σ)
  | case6 _ ih =>
    simp only [Formula.mapVars_dualNeg, Formula.subst_dualNeg]; exact .dualNeg (ih σ)
  | case7 =>
    simp only [Formula.mapVars_all, Formula.subst_all, ↓reduceIte]; exact .refl _
  | case8 z α hz hxy _ ih =>
    have hsz : σ z ≠ σ x := σ.injective.ne hz
    have hsxy : σ z = σ y ∧ σ x ∈ (α.mapVars σ).freeVars := by
      refine ⟨congrArg σ hxy.1, ?_⟩
      rw [mem_freeVars_mapVars_equiv_iff, Equiv.symm_apply_apply]
      exact hxy.2
    rw [Formula.mapVars_all, Formula.subst_all, ite_eq_right hsz, ite_eq_left hsxy,
      Formula.subst_all, ite_eq_right hz, ite_eq_left hxy, Formula.mapVars_all]
    dsimp only
    set S₁ := ({σ x, σ y} : Finset Var) ∪ (α.mapVars σ).allVars
    set S₂ := ({x, y} : Finset Var) ∪ α.allVars
    set w₁ := freshVar S₁
    set w₂ := freshVar S₂
    have hw₁ : w₁ ∉ S₁ := freshVar_notMem S₁
    have hw₂ : w₂ ∉ S₂ := freshVar_notMem S₂
    set body₁ := ((α.mapVars σ).mapVars (varVariant id (σ z) w₁)).subst (σ x) (σ y)
    set body₂ := ((α.mapVars (varVariant id z w₂)).subst x y).mapVars σ
    set S₃ := ({σ x, σ y, w₁, σ w₂} : Finset Var) ∪ (α.mapVars σ).allVars ∪
      body₁.allVars ∪ body₂.allVars
    set w₃ := freshVar S₃
    have hw₃ : w₃ ∉ S₃ := freshVar_notMem S₃
    have hw₁_all : w₁ ∉ (α.mapVars σ).allVars := fun h ↦ hw₁ (by simp [S₁, h])
    have hw₂_all : w₂ ∉ α.allVars := fun h ↦ hw₂ (by simp [S₂, h])
    have hstep₁ : AlphaEq (.all w₁ body₁) (.all w₃ (body₁.mapVars (Equiv.swap w₁ w₃))) :=
      .allRename (fun h ↦ hw₃ (by simp [S₃, h]))
    have hstep₂ : AlphaEq (.all w₃ (body₂.mapVars (Equiv.swap (σ w₂) w₃))) (.all (σ w₂) body₂) :=
      (AlphaEq.allRename (fun h ↦ hw₃ (by simp [S₃, h]))).symm
    rcases exists_alphaEq_avoiding ((α.mapVars (varVariant id z w₂)).subst x y)
      {σ.symm w₁, σ.symm w₃} with ⟨γ, hγ, hγ_avoid⟩
    set σ₁ : Var ≃ Var := σ.trans (Equiv.swap (σ w₂) w₁)
    set σ₂ : Var ≃ Var := σ.trans (Equiv.swap (σ w₂) w₃)
    have hσ₁x : σ₁ x = σ x := by
      have h1 : σ x ≠ σ w₂ := σ.injective.ne (fun h ↦ hw₂ (by simp [S₂, h]))
      have h2 : σ x ≠ w₁ := fun h ↦ hw₁ (by simp [S₁, h])
      simp [σ₁, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hσ₁y : σ₁ y = σ y := by
      have h1 : σ y ≠ σ w₂ := σ.injective.ne (fun h ↦ hw₂ (by simp [S₂, h]))
      have h2 : σ y ≠ w₁ := fun h ↦ hw₁ (by simp [S₁, h])
      simp [σ₁, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hbody₁_eq : body₁ =
        ((α.mapVars (varVariant id z w₂)).mapVars σ₁).subst (σ₁ x) (σ₁ y) := by
      rw [hσ₁x, hσ₁y]
      dsimp only [body₁]
      congr 1
      rw [Formula.mapVars_comp, Formula.mapVars_comp]
      apply Formula.mapVars_congr_allVars
      intro v hv
      have hv_ne_w₂ : v ≠ w₂ := fun h ↦ hw₂_all (h ▸ hv)
      have hsv_ne_sw₂ : σ v ≠ σ w₂ := σ.injective.ne hv_ne_w₂
      have hsv_ne_w₁ : σ v ≠ w₁ := fun h ↦ hw₁_all (h ▸
        mem_allVars_mapVars_equiv_iff.mpr (by simpa using hv))
      by_cases hvz : v = z
      · subst hvz; simp [σ₁]
      · have hsvz : σ v ≠ σ z := σ.injective.ne hvz
        simp [Function.comp_def, hvz, hsvz, σ₁,
          Equiv.swap_apply_of_ne_of_ne hsv_ne_sw₂ hsv_ne_w₁]
    have hmid₁ : AlphaEq (body₁.mapVars (Equiv.swap w₁ w₃))
        ((γ.mapVars σ₁).mapVars (Equiv.swap w₁ w₃)) := by
      rw [hbody₁_eq]
      exact (AlphaEq.trans (ih σ₁) (hγ.mapVars_equiv σ₁)).mapVars_equiv (Equiv.swap w₁ w₃)
    have hmid₂ : AlphaEq (γ.mapVars σ₂) (body₂.mapVars (Equiv.swap (σ w₂) w₃)) := by
      have h2 := (hγ.mapVars_equiv σ₂).symm
      have hcomp_lhs : (((α.mapVars (varVariant id z w₂)).subst x y).mapVars σ₂) =
          body₂.mapVars (Equiv.swap (σ w₂) w₃) := by
        dsimp only [body₂]; rw [Formula.mapVars_comp]; rfl
      rw [hcomp_lhs] at h2
      exact h2
    have hγ_bridge : (γ.mapVars σ₁).mapVars (Equiv.swap w₁ w₃) = γ.mapVars σ₂ := by
      rw [Formula.mapVars_comp]
      apply Formula.mapVars_congr_allVars
      intro v hv
      by_cases hvw₂ : v = w₂
      · subst hvw₂
        simp [Function.comp_def, σ₁, σ₂, Equiv.swap_apply_left]
      · have hsv_ne_sw₂ : σ v ≠ σ w₂ := σ.injective.ne hvw₂
        have hsv_ne_w₁ : σ v ≠ w₁ := by
          rcases hγ_avoid v hv with hfv | hnotF
          · have hsub := Formula.freeVars_subst_subset x y
              (α.mapVars (varVariant id z w₂)) hfv
            simp only [Finset.mem_insert, Finset.mem_erase] at hsub
            intro h; apply hw₁
            simp only [S₁, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
            rcases hsub with rfl | ⟨_, hmap⟩
            · exact Or.inl (Or.inr h.symm)
            · have hm := Formula.freeVars_mapVars_subset (varVariant id z w₂) α hmap
              rcases Finset.mem_image.mp hm with ⟨u, hu, rfl⟩
              by_cases huz : u = z
              · subst huz; simp at hvw₂
              · rw [varVariant_of_ne _ _ huz] at h
                right; exact h ▸ mem_allVars_mapVars_equiv_iff.mpr
                  (by simpa using Formula.freeVars_subset_allVars _ hu)
          · intro h; apply hnotF; simp [← h]
        have hsv_ne_w₃ : σ v ≠ w₃ := by
          rcases hγ_avoid v hv with hfv | hnotF
          · have hsub := Formula.freeVars_subst_subset x y
              (α.mapVars (varVariant id z w₂)) hfv
            simp only [Finset.mem_insert, Finset.mem_erase] at hsub
            intro h; apply hw₃
            simp only [S₃, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
            rcases hsub with rfl | ⟨_, hmap⟩
            · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl h.symm))))
            · have hm := Formula.freeVars_mapVars_subset (varVariant id z w₂) α hmap
              rcases Finset.mem_image.mp hm with ⟨u, hu, rfl⟩
              by_cases huz : u = z
              · subst huz; simp at hvw₂
              · rw [varVariant_of_ne _ _ huz] at h
                left; left; right; exact h ▸ mem_allVars_mapVars_equiv_iff.mpr
                  (by simpa using Formula.freeVars_subset_allVars _ hu)
          · intro h; apply hnotF; simp [← h]
        simp [Function.comp_def, σ₁, σ₂, Equiv.swap_apply_of_ne_of_ne hsv_ne_sw₂ hsv_ne_w₁,
          Equiv.swap_apply_of_ne_of_ne hsv_ne_w₁ hsv_ne_w₃,
          Equiv.swap_apply_of_ne_of_ne hsv_ne_sw₂ hsv_ne_w₃]
    rw [hγ_bridge] at hmid₁
    exact .trans hstep₁ (.trans (.allCong (.trans hmid₁ hmid₂)) hstep₂)
  | case9 z α hz hxy ih =>
    have hsz : σ z ≠ σ x := σ.injective.ne hz
    have hsxy : ¬(σ z = σ y ∧ σ x ∈ (α.mapVars σ).freeVars) := by
      intro ⟨h1, h2⟩
      apply hxy
      refine ⟨σ.injective h1, ?_⟩
      rwa [mem_freeVars_mapVars_equiv_iff, Equiv.symm_apply_apply] at h2
    simp only [Formula.mapVars_all, Formula.subst_all, ite_eq_right hz, ite_eq_right hxy,
      ite_eq_right hsz, ite_eq_right hsxy]
    exact .allCong (ih σ)
  | case10 =>
    simp only [Formula.mapVars_ex, Formula.subst_ex, ↓reduceIte]; exact .refl _
  | case11 z α hz hxy _ ih =>
    have hsz : σ z ≠ σ x := σ.injective.ne hz
    have hsxy : σ z = σ y ∧ σ x ∈ (α.mapVars σ).freeVars := by
      refine ⟨congrArg σ hxy.1, ?_⟩
      rw [mem_freeVars_mapVars_equiv_iff, Equiv.symm_apply_apply]
      exact hxy.2
    rw [Formula.mapVars_ex, Formula.subst_ex, ite_eq_right hsz, ite_eq_left hsxy,
      Formula.subst_ex, ite_eq_right hz, ite_eq_left hxy, Formula.mapVars_ex]
    dsimp only
    set S₁ := ({σ x, σ y} : Finset Var) ∪ (α.mapVars σ).allVars
    set S₂ := ({x, y} : Finset Var) ∪ α.allVars
    set w₁ := freshVar S₁
    set w₂ := freshVar S₂
    have hw₁ : w₁ ∉ S₁ := freshVar_notMem S₁
    have hw₂ : w₂ ∉ S₂ := freshVar_notMem S₂
    set body₁ := ((α.mapVars σ).mapVars (varVariant id (σ z) w₁)).subst (σ x) (σ y)
    set body₂ := ((α.mapVars (varVariant id z w₂)).subst x y).mapVars σ
    set S₃ := ({σ x, σ y, w₁, σ w₂} : Finset Var) ∪ (α.mapVars σ).allVars ∪
      body₁.allVars ∪ body₂.allVars
    set w₃ := freshVar S₃
    have hw₃ : w₃ ∉ S₃ := freshVar_notMem S₃
    have hw₁_all : w₁ ∉ (α.mapVars σ).allVars := fun h ↦ hw₁ (by simp [S₁, h])
    have hw₂_all : w₂ ∉ α.allVars := fun h ↦ hw₂ (by simp [S₂, h])
    have hstep₁ : AlphaEq (.ex w₁ body₁) (.ex w₃ (body₁.mapVars (Equiv.swap w₁ w₃))) :=
      .exRename (fun h ↦ hw₃ (by simp [S₃, h]))
    have hstep₂ : AlphaEq (.ex w₃ (body₂.mapVars (Equiv.swap (σ w₂) w₃))) (.ex (σ w₂) body₂) :=
      (AlphaEq.exRename (fun h ↦ hw₃ (by simp [S₃, h]))).symm
    rcases exists_alphaEq_avoiding ((α.mapVars (varVariant id z w₂)).subst x y)
      {σ.symm w₁, σ.symm w₃} with ⟨γ, hγ, hγ_avoid⟩
    set σ₁ : Var ≃ Var := σ.trans (Equiv.swap (σ w₂) w₁)
    set σ₂ : Var ≃ Var := σ.trans (Equiv.swap (σ w₂) w₃)
    have hσ₁x : σ₁ x = σ x := by
      have h1 : σ x ≠ σ w₂ := σ.injective.ne (fun h ↦ hw₂ (by simp [S₂, h]))
      have h2 : σ x ≠ w₁ := fun h ↦ hw₁ (by simp [S₁, h])
      simp [σ₁, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hσ₁y : σ₁ y = σ y := by
      have h1 : σ y ≠ σ w₂ := σ.injective.ne (fun h ↦ hw₂ (by simp [S₂, h]))
      have h2 : σ y ≠ w₁ := fun h ↦ hw₁ (by simp [S₁, h])
      simp [σ₁, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hbody₁_eq : body₁ =
        ((α.mapVars (varVariant id z w₂)).mapVars σ₁).subst (σ₁ x) (σ₁ y) := by
      rw [hσ₁x, hσ₁y]
      dsimp only [body₁]
      congr 1
      rw [Formula.mapVars_comp, Formula.mapVars_comp]
      apply Formula.mapVars_congr_allVars
      intro v hv
      have hv_ne_w₂ : v ≠ w₂ := fun h ↦ hw₂_all (h ▸ hv)
      have hsv_ne_sw₂ : σ v ≠ σ w₂ := σ.injective.ne hv_ne_w₂
      have hsv_ne_w₁ : σ v ≠ w₁ := fun h ↦ hw₁_all (h ▸
        mem_allVars_mapVars_equiv_iff.mpr (by simpa using hv))
      by_cases hvz : v = z
      · subst hvz; simp [σ₁]
      · have hsvz : σ v ≠ σ z := σ.injective.ne hvz
        simp [Function.comp_def, hvz, hsvz, σ₁,
          Equiv.swap_apply_of_ne_of_ne hsv_ne_sw₂ hsv_ne_w₁]
    have hmid₁ : AlphaEq (body₁.mapVars (Equiv.swap w₁ w₃))
        ((γ.mapVars σ₁).mapVars (Equiv.swap w₁ w₃)) := by
      rw [hbody₁_eq]
      exact (AlphaEq.trans (ih σ₁) (hγ.mapVars_equiv σ₁)).mapVars_equiv (Equiv.swap w₁ w₃)
    have hmid₂ : AlphaEq (γ.mapVars σ₂) (body₂.mapVars (Equiv.swap (σ w₂) w₃)) := by
      have h2 := (hγ.mapVars_equiv σ₂).symm
      have hcomp_lhs : (((α.mapVars (varVariant id z w₂)).subst x y).mapVars σ₂) =
          body₂.mapVars (Equiv.swap (σ w₂) w₃) := by
        dsimp only [body₂]; rw [Formula.mapVars_comp]; rfl
      rw [hcomp_lhs] at h2
      exact h2
    have hγ_bridge : (γ.mapVars σ₁).mapVars (Equiv.swap w₁ w₃) = γ.mapVars σ₂ := by
      rw [Formula.mapVars_comp]
      apply Formula.mapVars_congr_allVars
      intro v hv
      by_cases hvw₂ : v = w₂
      · subst hvw₂
        simp [Function.comp_def, σ₁, σ₂, Equiv.swap_apply_left]
      · have hsv_ne_sw₂ : σ v ≠ σ w₂ := σ.injective.ne hvw₂
        have hsv_ne_w₁ : σ v ≠ w₁ := by
          rcases hγ_avoid v hv with hfv | hnotF
          · have hsub := Formula.freeVars_subst_subset x y
              (α.mapVars (varVariant id z w₂)) hfv
            simp only [Finset.mem_insert, Finset.mem_erase] at hsub
            intro h; apply hw₁
            simp only [S₁, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
            rcases hsub with rfl | ⟨_, hmap⟩
            · exact Or.inl (Or.inr h.symm)
            · have hm := Formula.freeVars_mapVars_subset (varVariant id z w₂) α hmap
              rcases Finset.mem_image.mp hm with ⟨u, hu, rfl⟩
              by_cases huz : u = z
              · subst huz; simp at hvw₂
              · rw [varVariant_of_ne _ _ huz] at h
                right; exact h ▸ mem_allVars_mapVars_equiv_iff.mpr
                  (by simpa using Formula.freeVars_subset_allVars _ hu)
          · intro h; apply hnotF; simp [← h]
        have hsv_ne_w₃ : σ v ≠ w₃ := by
          rcases hγ_avoid v hv with hfv | hnotF
          · have hsub := Formula.freeVars_subst_subset x y
              (α.mapVars (varVariant id z w₂)) hfv
            simp only [Finset.mem_insert, Finset.mem_erase] at hsub
            intro h; apply hw₃
            simp only [S₃, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
            rcases hsub with rfl | ⟨_, hmap⟩
            · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl h.symm))))
            · have hm := Formula.freeVars_mapVars_subset (varVariant id z w₂) α hmap
              rcases Finset.mem_image.mp hm with ⟨u, hu, rfl⟩
              by_cases huz : u = z
              · subst huz; simp at hvw₂
              · rw [varVariant_of_ne _ _ huz] at h
                left; left; right; exact h ▸ mem_allVars_mapVars_equiv_iff.mpr
                  (by simpa using Formula.freeVars_subset_allVars _ hu)
          · intro h; apply hnotF; simp [← h]
        simp [Function.comp_def, σ₁, σ₂, Equiv.swap_apply_of_ne_of_ne hsv_ne_sw₂ hsv_ne_w₁,
          Equiv.swap_apply_of_ne_of_ne hsv_ne_w₁ hsv_ne_w₃,
          Equiv.swap_apply_of_ne_of_ne hsv_ne_sw₂ hsv_ne_w₃]
    rw [hγ_bridge] at hmid₁
    exact .trans hstep₁ (.trans (.exCong (.trans hmid₁ hmid₂)) hstep₂)
  | case12 z α hz hxy ih =>
    have hsz : σ z ≠ σ x := σ.injective.ne hz
    have hsxy : ¬(σ z = σ y ∧ σ x ∈ (α.mapVars σ).freeVars) := by
      intro ⟨h1, h2⟩
      apply hxy
      refine ⟨σ.injective h1, ?_⟩
      rwa [mem_freeVars_mapVars_equiv_iff, Equiv.symm_apply_apply] at h2
    simp only [Formula.mapVars_ex, Formula.subst_ex, ite_eq_right hz, ite_eq_right hxy,
      ite_eq_right hsz, ite_eq_right hsxy]
    exact .exCong (ih σ)

/-- Transport a finite derivation `FinDerives Δ φ` along any variable bijection `σ : Var ≃ Var`. -/
theorem FinDerives.mapVarsEquiv (σ : Var ≃ Var) {Δ : List (Formula Rel Var)}
    {φ : Formula Rel Var} (h : FinDerives Δ φ) :
    FinDerives (Δ.map (·.mapVars σ)) (φ.mapVars σ) := by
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
  | dualNegIntro => exact .dualNegIntro
  | dualNegElim _ _ ih ih₀ => exact .dualNegElim ih ih₀
  | stone => exact .stone
  | coStone _ _ ih₁ ih₂ => exact .coStone ih₁ ih₂
  | reg _ _ ih₁ ih₂ => exact .reg ih₁ ih₂
  | @allIntro Δ' x α S _ ih =>
    rw [Formula.mapVars_all]
    refine .allIntro (S.image σ) fun y hy ↦ ?_
    have hsymm : σ.symm y ∉ S := fun hm ↦
      hy (Finset.mem_image.mpr ⟨σ.symm y, hm, σ.apply_symm_apply y⟩)
    have hstep := ih (σ.symm y) hsymm
    have hbridge : FinDerives ((α.subst x (σ.symm y)).mapVars σ :: Δ'.map (·.mapVars σ))
        ((α.mapVars σ).subst (σ x) y) := by
      have hb := ((Formula.mapVars_subst_alpha σ x (σ.symm y) α).finDerives_both.2).weakenSingleton
        (Δ := (α.subst x (σ.symm y)).mapVars σ :: Δ'.map (·.mapVars σ)) List.mem_cons_self
      rwa [σ.apply_symm_apply] at hb
    exact hstep.cut hbridge
  | @allElim Δ' x y α _ ih =>
    rw [Formula.mapVars_all] at ih
    have hstep : FinDerives (Δ'.map (·.mapVars σ)) ((α.mapVars σ).subst (σ x) (σ y)) :=
      .allElim ih
    have hbridge : FinDerives (((α.mapVars σ).subst (σ x) (σ y)) :: Δ'.map (·.mapVars σ))
        ((α.subst x y).mapVars σ) :=
      ((Formula.mapVars_subst_alpha σ x y α).finDerives_both.1).weakenSingleton
        (Δ := ((α.mapVars σ).subst (σ x) (σ y)) :: Δ'.map (·.mapVars σ)) List.mem_cons_self
    exact hstep.cut hbridge
  | @exIntro Δ' x y α _ ih =>
    rw [Formula.mapVars_ex]
    have hbridge : FinDerives (((α.subst x y).mapVars σ) :: Δ'.map (·.mapVars σ))
        ((α.mapVars σ).subst (σ x) (σ y)) :=
      ((Formula.mapVars_subst_alpha σ x y α).finDerives_both.2).weakenSingleton
        (Δ := ((α.subst x y).mapVars σ) :: Δ'.map (·.mapVars σ)) List.mem_cons_self
    exact .exIntro (ih.cut hbridge)
  | @exElim Δ' x α γ S _ _ ih₁ ih₂ =>
    rw [Formula.mapVars_ex] at ih₁
    refine .exElim (S.image σ) ih₁ fun y hy ↦ ?_
    have hsymm : σ.symm y ∉ S := fun hm ↦
      hy (Finset.mem_image.mpr ⟨σ.symm y, hm, σ.apply_symm_apply y⟩)
    have hstep := ih₂ (σ.symm y) hsymm
    have hbridge := (Formula.mapVars_subst_alpha σ x (σ.symm y) α).finDerives_both.1
    rw [σ.apply_symm_apply] at hbridge
    have hbridge' : FinDerives ((α.mapVars σ).subst (σ x) y :: Δ'.map (·.mapVars σ))
        ((α.subst x (σ.symm y)).mapVars σ) :=
      hbridge.weakenSingleton List.mem_cons_self
    exact hbridge'.cut (hstep.weaken fun φ hφ ↦ by
      rcases List.mem_cons.mp hφ with rfl | hφ'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hφ'))

/-- Proposition 1(iii) (Section 2, line 338): if `α ⊣⊢ β` and `δ'` results from
replacing some or all occurrences of `α` by `β` inside `δ`, then `δ' ⊣⊢ δ`. -/
theorem prop_SD_iii {α β δ δ' : Formula Rel Var}
    (h : Derives {α} β ∧ Derives {β} α) (hrep : Formula.ReplaceSpec α β δ δ') :
    Derives {δ'} δ ∧ Derives {δ} δ' := by
  induction hrep with
  | here => exact ⟨h.2, h.1⟩
  | refl _ => exact ⟨Derives.hyp (Set.mem_singleton _), Derives.hyp (Set.mem_singleton _)⟩
  | and _ _ ih₁ ih₂ =>
    have hw {a b : Formula Rel Var} : ({a} : Set _) ⊆ insert a {b} :=
      Set.singleton_subset_iff.mpr (Set.mem_insert _ _)
    refine ⟨.andIntro
        ((Derives.andElimLeft (Derives.hyp (Set.mem_singleton _))).cut (ih₁.1.weaken hw))
        ((Derives.andElimRight (Derives.hyp (Set.mem_singleton _))).cut (ih₂.1.weaken hw)),
      .andIntro
        ((Derives.andElimLeft (Derives.hyp (Set.mem_singleton _))).cut (ih₁.2.weaken hw))
        ((Derives.andElimRight (Derives.hyp (Set.mem_singleton _))).cut (ih₂.2.weaken hw))⟩
  | or _ _ ih₁ ih₂ =>
    have hw {a b : Formula Rel Var} : ({a} : Set _) ⊆ insert a {b} :=
      Set.singleton_subset_iff.mpr (Set.mem_insert _ _)
    refine ⟨.orElim (Derives.hyp (Set.mem_singleton _))
        (.orIntroLeft (ih₁.1.weaken hw)) (.orIntroRight (ih₂.1.weaken hw)),
      .orElim (Derives.hyp (Set.mem_singleton _))
        (.orIntroLeft (ih₁.2.weaken hw)) (.orIntroRight (ih₂.2.weaken hw))⟩
  | neg _ ih =>
    refine ⟨.negIntro (.negElim
        (ih.2.weaken (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
        (.hyp (Set.mem_insert_of_mem _ (Set.mem_singleton _)))),
      .negIntro (.negElim
        (ih.1.weaken (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
        (.hyp (Set.mem_insert_of_mem _ (Set.mem_singleton _))))⟩
  | dualNeg _ ih => exact prop_SD_ii ih
  | @all x γ γ' _ ih =>
    rcases ih.1 with ⟨Δ₁, hΔ₁, hd₁⟩
    rcases ih.2 with ⟨Δ₂, hΔ₂, hd₂⟩
    have hd₁' : FinDerives [γ'] γ :=
      hd₁.weaken fun φ hφ ↦ List.mem_singleton.mpr (Set.mem_singleton_iff.mp (hΔ₁ φ hφ))
    have hd₂' : FinDerives [γ] γ' :=
      hd₂.weaken fun φ hφ ↦ List.mem_singleton.mpr (Set.mem_singleton_iff.mp (hΔ₂ φ hφ))
    refine ⟨⟨[.all x γ'], ⟨fun _ h ↦ (List.mem_singleton.mp h) ▸ Set.mem_singleton _,
        .allIntro ({x} ∪ γ.allVars ∪ γ'.allVars) fun y hy ↦ ?_⟩⟩,
      ⟨[.all x γ], ⟨fun _ h ↦ (List.mem_singleton.mp h) ▸ Set.mem_singleton _,
        .allIntro ({x} ∪ γ.allVars ∪ γ'.allVars) fun y hy ↦ ?_⟩⟩⟩
    · have hyγ : y ∉ γ.allVars := fun hm ↦ hy (by simp [hm])
      have hyγ' : y ∉ γ'.allVars := fun hm ↦ hy (by simp [hm])
      have hstep : FinDerives [.all x γ'] (γ'.mapVars (Equiv.swap x y)) :=
        (FinDerives.allElim (.hyp List.mem_cons_self)).cut
          ((mapVars_swap_alpha_subst x hyγ').symm.finDerives_both.1.weakenSingleton
            List.mem_cons_self)
      have hmap := hd₁'.mapVarsEquiv (Equiv.swap x y)
      have hback := (mapVars_swap_alpha_subst x hyγ).finDerives_both.1
      exact hstep.cut ((hmap.cut (hback.weakenSingleton List.mem_cons_self)).weakenSingleton
        List.mem_cons_self)
    · have hyγ : y ∉ γ.allVars := fun hm ↦ hy (by simp [hm])
      have hyγ' : y ∉ γ'.allVars := fun hm ↦ hy (by simp [hm])
      have hstep : FinDerives [.all x γ] (γ.mapVars (Equiv.swap x y)) :=
        (FinDerives.allElim (.hyp List.mem_cons_self)).cut
          ((mapVars_swap_alpha_subst x hyγ).symm.finDerives_both.1.weakenSingleton
            List.mem_cons_self)
      have hmap := hd₂'.mapVarsEquiv (Equiv.swap x y)
      have hback := (mapVars_swap_alpha_subst x hyγ').finDerives_both.1
      exact hstep.cut ((hmap.cut (hback.weakenSingleton List.mem_cons_self)).weakenSingleton
        List.mem_cons_self)
  | @ex x γ γ' _ ih =>
    rcases ih.1 with ⟨Δ₁, hΔ₁, hd₁⟩
    rcases ih.2 with ⟨Δ₂, hΔ₂, hd₂⟩
    have hd₁' : FinDerives [γ'] γ :=
      hd₁.weaken fun φ hφ ↦ List.mem_singleton.mpr (Set.mem_singleton_iff.mp (hΔ₁ φ hφ))
    have hd₂' : FinDerives [γ] γ' :=
      hd₂.weaken fun φ hφ ↦ List.mem_singleton.mpr (Set.mem_singleton_iff.mp (hΔ₂ φ hφ))
    refine ⟨⟨[.ex x γ'], ⟨fun _ h ↦ (List.mem_singleton.mp h) ▸ Set.mem_singleton _,
        .exElim ({x} ∪ γ.allVars ∪ γ'.allVars) (.hyp List.mem_cons_self) fun y hy ↦ ?_⟩⟩,
      ⟨[.ex x γ], ⟨fun _ h ↦ (List.mem_singleton.mp h) ▸ Set.mem_singleton _,
        .exElim ({x} ∪ γ.allVars ∪ γ'.allVars) (.hyp List.mem_cons_self) fun y hy ↦ ?_⟩⟩⟩
    · refine .exIntro (x := x) (y := y) ?_
      have h1 := (mapVars_swap_alpha_subst x (fun hm ↦ hy (by simp [hm]) : y ∉ γ'.allVars))
        |>.symm.finDerives_both.1
      have h2 := (mapVars_swap_alpha_subst x (fun hm ↦ hy (by simp [hm]) : y ∉ γ.allVars))
        |>.finDerives_both.1
      exact (h1.cut (((hd₁'.mapVarsEquiv (Equiv.swap x y)).cut
        (h2.weakenSingleton List.mem_cons_self)).weakenSingleton
          List.mem_cons_self)).weakenSingleton List.mem_cons_self
    · refine .exIntro (x := x) (y := y) ?_
      have h1 := (mapVars_swap_alpha_subst x (fun hm ↦ hy (by simp [hm]) : y ∉ γ.allVars))
        |>.symm.finDerives_both.1
      have h2 := (mapVars_swap_alpha_subst x (fun hm ↦ hy (by simp [hm]) : y ∉ γ'.allVars))
        |>.finDerives_both.1
      exact (h1.cut (((hd₂'.mapVarsEquiv (Equiv.swap x y)).cut
        (h2.weakenSingleton List.mem_cons_self)).weakenSingleton
          List.mem_cons_self)).weakenSingleton List.mem_cons_self
end ID3Congruence
end Papers.arxiv_2505_09302
