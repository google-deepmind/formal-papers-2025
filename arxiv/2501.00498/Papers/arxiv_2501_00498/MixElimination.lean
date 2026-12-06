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
# Direct Gentzen Mix-Elimination and Cut-Elimination for Peirce-Free Calculi

Direct Gentzen mix-elimination and cut-elimination proofs under standard Lean axioms for
the positive intuitionistic sequent calculus $\mathrm{LJ}^+$ and all Peirce-free connexive
sequent calculi in the unified hierarchy ($\mathrm{sC}$, $\mathrm{sC3}$, $\mathrm{sMC}^*$, and
$\mathrm{sCN}^*$). Every cut-free derivation carries a strictly positive structural height, and
Gentzen's $(\mathrm{mix})$ rule is proved admissible by lexicographic recursion on the size of the
mix formula and the sum of derivation heights.

## Main declarations

- `Papers.arxiv_2501_00498.PosSeqDeriv.height`,
  `Papers.arxiv_2501_00498.SeqDeriv.height`: structural height of cut-free derivations in
  `PosSeqDeriv` and `SeqDeriv`, together with positivity lemmas `height_pos`.
- `Papers.arxiv_2501_00498.PosSeqDeriv.mixLjPlus`,
  `Papers.arxiv_2501_00498.PosSeqDeriv.cutLjPlus`,
  `Papers.arxiv_2501_00498.PosSeqDeriv.cutElimLjPlus`,
  `Papers.arxiv_2501_00498.cut_elimination_ljPlus`: Gentzen mix-elimination, admissibility of
  $(\mathrm{cut})$, and cut-elimination for $\mathrm{LJ}^+$.
- `Papers.arxiv_2501_00498.SeqDeriv.mix`,
  `Papers.arxiv_2501_00498.SeqDeriv.cutOfNoPeirce`,
  `Papers.arxiv_2501_00498.SeqDeriv.cutElimOfNoPeirce`,
  `Papers.arxiv_2501_00498.cut_elimination_of_noPeirce`: uniform mix-elimination and
  cut-elimination for every connexive sequent calculus `L : SeqSystem` with
  `L.hasPeirce = false`.
- `Papers.arxiv_2501_00498.cut_elimination_sC`,
  `Papers.arxiv_2501_00498.cut_elimination_sC3`,
  `Papers.arxiv_2501_00498.cut_elimination_sMCStar`,
  `Papers.arxiv_2501_00498.cut_elimination_sCNStar`: cut-elimination theorems for
  $\mathrm{sC}$, $\mathrm{sC3}$, $\mathrm{sMC}^*$, and $\mathrm{sCN}^*$.

## Source correspondence

- `connexive-logics-EPTCS.tex` (`arXiv:2501.00498`, Section 2 `c3-sequent-calculi-section`):
  `cut-eli-sC` for `LJ^+` and `sC`, the `sC3` part of `cut-eli-C-systems`, and
  `cut-eli-sMC-star` for `sMC^*` and `sCN^*`.

## Formalization Notes

None for the cut-elimination theorems proved in this module.
-/

universe u

public section

namespace Papers.arxiv_2501_00498

/-! ### Cut-Free Derivation Heights -/

namespace PosSeqDeriv

variable {α : Type u} [DecidableEq α]

/-- Structural height of a cut-free positive derivation. -/
def height {L : PosSeqSystem} {Γ : Finset (PosFormula α)} {γ : PosFormula α} :
    PosSeqDeriv L false Γ γ → ℕ
  | .init1 _ _ => 1
  | .cut h _ _ _ => absurd h Bool.false_ne_true
  | .impL _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | .impR _ _ d => d.height + 1
  | .andL _ _ d => d.height + 1
  | .andR _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | .orL _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | .orR1 _ _ d => d.height + 1
  | .orR2 _ _ d => d.height + 1
  | .peirce _ _ _ d => d.height + 1

/-- Every cut-free positive derivation has strictly positive structural height. -/
@[simp] theorem height_pos {L : PosSeqSystem} {Γ : Finset (PosFormula α)} {γ : PosFormula α}
    (d : PosSeqDeriv L false Γ γ) : 0 < d.height := by
  cases d with
  | cut h _ _ _ => exact absurd h Bool.false_ne_true
  | _ => simp [height]

end PosSeqDeriv

namespace SeqDeriv

variable {α : Type u} [DecidableEq α]

/-- Structural height of a cut-free connexive derivation. -/
def height {L : SeqSystem} {Γ : Finset (Formula α)} {γ : Formula α} :
    SeqDeriv L false Γ γ → ℕ
  | .init1 _ _ | .init2 _ _ => 1
  | .cut h _ _ _ => absurd h Bool.false_ne_true
  | .impL _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | .impR _ _ d => d.height + 1
  | .andL _ _ d => d.height + 1
  | .andR _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | .orL _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | .orR1 _ _ d => d.height + 1
  | .orR2 _ _ d => d.height + 1
  | .cnegCnegL _ d => d.height + 1
  | .cnegCnegR _ d => d.height + 1
  | .cnegImpL _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | .cnegImpR _ _ d => d.height + 1
  | .cnegAndL _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | .cnegAndR1 _ _ d => d.height + 1
  | .cnegAndR2 _ _ d => d.height + 1
  | .cnegOrL _ _ d => d.height + 1
  | .cnegOrR _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | .exMiddle _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | .peirce _ _ _ d => d.height + 1
  | .gExMiddle _ _ _ d₁ d₂ => max d₁.height d₂.height + 1

/-- Every cut-free connexive derivation has strictly positive structural height. -/
@[simp] theorem height_pos {L : SeqSystem} {Γ : Finset (Formula α)} {γ : Formula α}
    (d : SeqDeriv L false Γ γ) : 0 < d.height := by
  cases d with
  | cut h _ _ _ => exact absurd h Bool.false_ne_true
  | _ => simp [height]

end SeqDeriv

end Papers.arxiv_2501_00498

end

public section

namespace Papers.arxiv_2501_00498

/-! ### Shared Finset Context Helpers -/

section FinsetHelpers

variable {β : Type u} [DecidableEq β]

private lemma union_erase_insert_subset (Γ Ξ : Finset β) (φ : β) :
    Γ ∪ (insert φ Ξ).erase φ ⊆ Γ ∪ Ξ := by
  intro x hx
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert] at hx ⊢
  tauto

private lemma union_erase_insert_left (Γ Ξ : Finset β) (χ φ : β) :
    Γ ∪ (insert χ Ξ).erase φ ⊆ insert χ (Γ ∪ Ξ.erase φ) := by
  intro x hx
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert] at hx ⊢
  tauto

private lemma union_erase_insert₂_left (Γ Ξ : Finset β) (χ ψ φ : β) :
    Γ ∪ (insert χ (insert ψ Ξ)).erase φ ⊆ insert χ (insert ψ (Γ ∪ Ξ.erase φ)) := by
  intro x hx
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert] at hx ⊢
  tauto

private lemma insert_union_erase_subset {Γ Ξ : Finset β} {σ φ : β} (hne : σ ≠ φ) :
    insert σ (Γ ∪ Ξ.erase φ) ⊆ Γ ∪ (insert σ Ξ).erase φ := by
  intro x hx
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert] at hx ⊢
  rcases hx with rfl | hΓ | ⟨hne', hΞ⟩
  · exact Or.inr ⟨hne, Or.inl rfl⟩
  · exact Or.inl hΓ
  · exact Or.inr ⟨hne', Or.inr hΞ⟩

private lemma insert_union_erase_union_subset {Γ Γ₀ Δ₀ : Finset β} {σ φ : β} (hne : σ ≠ φ) :
    insert σ ((Γ ∪ Γ₀.erase φ) ∪ (Γ ∪ Δ₀.erase φ)) ⊆ Γ ∪ (insert σ (Γ₀ ∪ Δ₀)).erase φ := by
  intro x hx
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert] at hx ⊢
  rcases hx with rfl | (hΓ | ⟨hne', hΓ₀⟩) | (hΓ | ⟨hne', hΔ₀⟩)
  · exact Or.inr ⟨hne, Or.inl rfl⟩
  · exact Or.inl hΓ
  · exact Or.inr ⟨hne', Or.inr (Or.inl hΓ₀)⟩
  · exact Or.inl hΓ
  · exact Or.inr ⟨hne', Or.inr (Or.inr hΔ₀)⟩

private lemma union_erase_self_subset (Γ Ξ : Finset β) (θ σ φ : β) :
    Γ ∪ (Γ ∪ (insert θ Ξ).erase φ).erase θ ⊆ Γ ∪ (insert σ Ξ).erase φ := by
  intro x hx
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert] at hx ⊢
  tauto

private lemma union_erase_self₂_subset (Γ Ξ : Finset β) (θ₁ θ₂ σ φ : β) :
    Γ ∪ (Γ ∪ (Γ ∪ (insert θ₁ (insert θ₂ Ξ)).erase φ).erase θ₁).erase θ₂ ⊆
      Γ ∪ (insert σ Ξ).erase φ := by
  intro x hx
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert] at hx ⊢
  tauto

private lemma union_erase_imp_cut_subset (Γ Γ₀ Δ₀ : Finset β) (θ₁ θ₂ σ φ : β) :
    ((Γ ∪ Γ₀.erase φ) ∪ (insert θ₁ Γ).erase θ₁) ∪ (Γ ∪ (insert θ₂ Δ₀).erase φ).erase θ₂ ⊆
      Γ ∪ (insert σ (Γ₀ ∪ Δ₀)).erase φ := by
  intro x hx
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert] at hx ⊢
  tauto

private lemma insert_union_assoc (σ : β) (Γ₀ Δ₀ R : Finset β) :
    insert σ (Γ₀ ∪ (Δ₀ ∪ R)) = insert σ (Γ₀ ∪ Δ₀) ∪ R := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_union]
  tauto

end FinsetHelpers

/-! ### Cut-Free Mix-Elimination for Positive Intuitionistic Sequent Calculus -/

namespace PosSeqDeriv

variable {α : Type u} [DecidableEq α]

private def castSuc {L : PosSeqSystem} {hasCut : Bool} {Γ : Finset (PosFormula α)}
    {γ₁ γ₂ : PosFormula α} (h : γ₁ = γ₂) (d : PosSeqDeriv L hasCut Γ γ₁) :
    PosSeqDeriv L hasCut Γ γ₂ :=
  h ▸ d

private def isRightOrInit {L : PosSeqSystem} {Γ : Finset (PosFormula α)} {γ : PosFormula α} :
    PosSeqDeriv L false Γ γ → Bool
  | .init1 _ _ | .impR _ _ _ | .andR _ _ _ _ | .orR1 _ _ _ | .orR2 _ _ _ => true
  | _ => false

private lemma isRightOrInit_castSuc {L : PosSeqSystem} {Γ : Finset (PosFormula α)}
    {γ₁ γ₂ : PosFormula α} (h : γ₁ = γ₂) (d : PosSeqDeriv L false Γ γ₁)
    (hd : d.isRightOrInit = true) :
    (castSuc h d).isRightOrInit = true := by
  subst h
  exact hd

private def extractImpR {L : PosSeqSystem} {Γ : Finset (PosFormula α)} {χ ψ : PosFormula α}
    (d : PosSeqDeriv L false Γ (.imp χ ψ)) (hd : d.isRightOrInit = true) :
    PosSeqDeriv L false (insert χ Γ) ψ :=
  match d with
  | .impR _ _ d' => d'
  | .cut h _ _ _ => absurd h Bool.false_ne_true
  | .impL _ _ _ _ | .andL _ _ _ | .orL _ _ _ _ | .peirce _ _ _ _ =>
      absurd hd Bool.false_ne_true

private def extractAndR {L : PosSeqSystem} {Γ : Finset (PosFormula α)} {χ ψ : PosFormula α}
    (d : PosSeqDeriv L false Γ (.and χ ψ)) (hd : d.isRightOrInit = true) :
    PosSeqDeriv L false Γ χ × PosSeqDeriv L false Γ ψ :=
  match d with
  | .andR _ _ d₁ d₂ => (d₁, d₂)
  | .cut h _ _ _ => absurd h Bool.false_ne_true
  | .impL _ _ _ _ | .andL _ _ _ | .orL _ _ _ _ | .peirce _ _ _ _ =>
      absurd hd Bool.false_ne_true

private def extractOrR {L : PosSeqSystem} {Γ : Finset (PosFormula α)} {χ ψ : PosFormula α}
    (d : PosSeqDeriv L false Γ (.or χ ψ)) (hd : d.isRightOrInit = true) :
    PosSeqDeriv L false Γ χ ⊕ PosSeqDeriv L false Γ ψ :=
  match d with
  | .orR1 _ _ d₁ => .inl d₁
  | .orR2 _ _ d₂ => .inr d₂
  | .cut h _ _ _ => absurd h Bool.false_ne_true
  | .impL _ _ _ _ | .andL _ _ _ | .orL _ _ _ _ | .peirce _ _ _ _ =>
      absurd hd Bool.false_ne_true

mutual

  private noncomputable def mixAux {Γ Ξ : Finset (PosFormula α)} {φ γ : PosFormula α}
      (d₁ : PosSeqDeriv .ljPlus false Γ φ) (d₂ : PosSeqDeriv .ljPlus false Ξ γ) :
      PosSeqDeriv .ljPlus false (Γ ∪ Ξ.erase φ) γ :=
    match d₁ with
    | .cut h _ _ _ => absurd h Bool.false_ne_true
    | .peirce h _ _ _ => absurd h Bool.false_ne_true
    | .impL χ ψ d₁a d₁b =>
        let m := castAnt (Finset.insert_union ψ _ _) (mixAux d₁b d₂)
        castAnt (insert_union_assoc (PosFormula.imp χ ψ) _ _ _) (.impL χ ψ d₁a m)
    | .andL χ ψ d₁a =>
        let m := castAnt (by rw [Finset.insert_union, Finset.insert_union]) (mixAux d₁a d₂)
        castAnt (Finset.insert_union (PosFormula.and χ ψ) _ _).symm (.andL χ ψ m)
    | .orL χ ψ d₁a d₁b =>
        let m₁ := castAnt (Finset.insert_union χ _ _) (mixAux d₁a d₂)
        let m₂ := castAnt (Finset.insert_union ψ _ _) (mixAux d₁b d₂)
        castAnt (Finset.insert_union (PosFormula.or χ ψ) _ _).symm (.orL χ ψ m₁ m₂)
    | .init1 p Γ₀ => mixRightAux (.init1 p Γ₀) rfl d₂
    | .impR χ ψ d₁a => mixRightAux (.impR χ ψ d₁a) rfl d₂
    | .andR χ ψ d₁a d₁b => mixRightAux (.andR χ ψ d₁a d₁b) rfl d₂
    | .orR1 χ ψ d₁a => mixRightAux (.orR1 χ ψ d₁a) rfl d₂
    | .orR2 χ ψ d₁b => mixRightAux (.orR2 χ ψ d₁b) rfl d₂
  termination_by (φ.size, d₁.height + d₂.height, 1)
  decreasing_by
    all_goals
      simp only [height]
      first
      | exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))
      | exact Prod.Lex.right _ (Prod.Lex.right _ (by omega))

  private noncomputable def mixRightAux {Γ Ξ : Finset (PosFormula α)} {φ γ : PosFormula α}
      (d₁ : PosSeqDeriv .ljPlus false Γ φ) (h₁ : d₁.isRightOrInit = true)
      (d₂ : PosSeqDeriv .ljPlus false Ξ γ) :
      PosSeqDeriv .ljPlus false (Γ ∪ Ξ.erase φ) γ :=
    match d₂ with
    | .cut h _ _ _ => absurd h Bool.false_ne_true
    | .peirce h _ _ _ => absurd h Bool.false_ne_true
    | .init1 p Ξ₀ =>
        if hEq : PosFormula.var p = φ then
          castSuc hEq.symm (d₁.weaken Finset.subset_union_left)
        else
          .initMem
            (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hEq, Finset.mem_insert_self _ _⟩))
    | .impR χ ψ d₂a =>
        .impR χ ψ ((mixRightAux d₁ h₁ d₂a).weaken (union_erase_insert_left Γ Ξ χ φ))
    | .andR χ ψ d₂a d₂b =>
        .andR χ ψ (mixRightAux d₁ h₁ d₂a) (mixRightAux d₁ h₁ d₂b)
    | .orR1 χ ψ d₂a =>
        .orR1 χ ψ (mixRightAux d₁ h₁ d₂a)
    | .orR2 χ ψ d₂b =>
        .orR2 χ ψ (mixRightAux d₁ h₁ d₂b)
    | .impL (Γ := Γ₀) (Δ := Δ₀) χ ψ d₂a d₂b =>
        let m₁ := mixRightAux d₁ h₁ d₂a
        let m₂ := mixRightAux d₁ h₁ d₂b
        if hEq : PosFormula.imp χ ψ = φ then
          have hχ : χ.size < φ.size := by rw [← hEq]; simp; omega
          have hψ : ψ.size < φ.size := by rw [← hEq]; simp; omega
          let d₁' := extractImpR (castSuc hEq.symm d₁) (isRightOrInit_castSuc hEq.symm d₁ h₁)
          let c₁ := mixAux m₁ d₁'
          let c₂ := mixAux c₁ m₂
          c₂.weaken (union_erase_imp_cut_subset Γ Γ₀ Δ₀ χ ψ (.imp χ ψ) φ)
        else
          (PosSeqDeriv.impL χ ψ m₁ (m₂.weaken (union_erase_insert_left Γ Δ₀ ψ φ))).weaken
            (insert_union_erase_union_subset hEq)
    | .andL (Γ := Ξ₀) χ ψ d₂a =>
        let m := mixRightAux d₁ h₁ d₂a
        if hEq : PosFormula.and χ ψ = φ then
          have hχ : χ.size < φ.size := by rw [← hEq]; simp; omega
          have hψ : ψ.size < φ.size := by rw [← hEq]; simp; omega
          let ⟨d₁a, d₁b⟩ :=
            extractAndR (castSuc hEq.symm d₁) (isRightOrInit_castSuc hEq.symm d₁ h₁)
          let c₁ := mixAux d₁a m
          let c₂ := mixAux d₁b c₁
          c₂.weaken (union_erase_self₂_subset Γ Ξ₀ χ ψ (.and χ ψ) φ)
        else
          (PosSeqDeriv.andL χ ψ (m.weaken (union_erase_insert₂_left Γ Ξ₀ χ ψ φ))).weaken
            (insert_union_erase_subset hEq)
    | .orL (Γ := Ξ₀) χ ψ d₂a d₂b =>
        let m₁ := mixRightAux d₁ h₁ d₂a
        let m₂ := mixRightAux d₁ h₁ d₂b
        if hEq : PosFormula.or χ ψ = φ then
          have hχ : χ.size < φ.size := by rw [← hEq]; simp; omega
          have hψ : ψ.size < φ.size := by rw [← hEq]; simp; omega
          match extractOrR (castSuc hEq.symm d₁) (isRightOrInit_castSuc hEq.symm d₁ h₁) with
          | .inl d₁a => (mixAux d₁a m₁).weaken (union_erase_self_subset Γ Ξ₀ χ (.or χ ψ) φ)
          | .inr d₁b => (mixAux d₁b m₂).weaken (union_erase_self_subset Γ Ξ₀ ψ (.or χ ψ) φ)
        else
          (PosSeqDeriv.orL χ ψ
            (m₁.weaken (union_erase_insert_left Γ Ξ₀ χ φ))
            (m₂.weaken (union_erase_insert_left Γ Ξ₀ ψ φ))).weaken
            (insert_union_erase_subset hEq)
  termination_by (φ.size, d₁.height + d₂.height, 0)
  decreasing_by
    all_goals
      simp only [height]
      first
      | exact Prod.Lex.left _ _ (by omega)
      | exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))

end

/-- Admissibility of Gentzen's `(mix)` rule in cut-free $\mathrm{LJ}^+$. -/
noncomputable def mixLjPlus {Γ Ξ : Finset (PosFormula α)} {φ γ : PosFormula α}
    (d₁ : PosSeqDeriv .ljPlus false Γ φ) (d₂ : PosSeqDeriv .ljPlus false Ξ γ) :
    PosSeqDeriv .ljPlus false (Γ ∪ Ξ.erase φ) γ :=
  mixAux d₁ d₂

/-- Admissibility of `(cut)` in cut-free $\mathrm{LJ}^+$. -/
noncomputable def cutLjPlus {Γ Ξ : Finset (PosFormula α)} {φ γ : PosFormula α}
    (d₁ : PosSeqDeriv .ljPlus false Γ φ) (d₂ : PosSeqDeriv .ljPlus false (insert φ Ξ) γ) :
    PosSeqDeriv .ljPlus false (Γ ∪ Ξ) γ :=
  (mixLjPlus d₁ d₂).weaken (union_erase_insert_subset Γ Ξ φ)

/-- Derivation-level cut-elimination for $\mathrm{LJ}^+$. -/
noncomputable def cutElimLjPlus {Γ : Finset (PosFormula α)} {γ : PosFormula α} :
    PosSeqDeriv .ljPlus true Γ γ → PosSeqDeriv .ljPlus false Γ γ
  | .init1 p Γ => .init1 p Γ
  | .cut _ _ d₁ d₂ => cutLjPlus d₁.cutElimLjPlus d₂.cutElimLjPlus
  | .impL φ ψ d₁ d₂ => .impL φ ψ d₁.cutElimLjPlus d₂.cutElimLjPlus
  | .impR φ ψ d => .impR φ ψ d.cutElimLjPlus
  | .andL φ ψ d => .andL φ ψ d.cutElimLjPlus
  | .andR φ ψ d₁ d₂ => .andR φ ψ d₁.cutElimLjPlus d₂.cutElimLjPlus
  | .orL φ ψ d₁ d₂ => .orL φ ψ d₁.cutElimLjPlus d₂.cutElimLjPlus
  | .orR1 φ ψ d => .orR1 φ ψ d.cutElimLjPlus
  | .orR2 φ ψ d => .orR2 φ ψ d.cutElimLjPlus
  | .peirce h _ _ _ => absurd h Bool.false_ne_true

end PosSeqDeriv

/-- Cut-elimination for the positive intuitionistic sequent calculus $\mathrm{LJ}^+$. -/
theorem cut_elimination_ljPlus {α : Type u} [DecidableEq α]
    {Γ : Finset (PosFormula α)} {γ : PosFormula α} :
    PosSeqProves .ljPlus Γ γ ↔ PosSeqCutFreeProves .ljPlus Γ γ :=
  ⟨fun h ↦ by
    rcases (posSeqProves_iff .ljPlus Γ γ).mp h with ⟨d⟩
    exact (posSeqCutFreeProves_iff .ljPlus Γ γ).mpr ⟨d.cutElimLjPlus⟩,
   fun h ↦ by
    rcases (posSeqCutFreeProves_iff .ljPlus Γ γ).mp h with ⟨d⟩
    exact (posSeqProves_iff .ljPlus Γ γ).mpr ⟨d.toWithCut⟩⟩

/-! ### Cut-Free Mix-Elimination for Peirce-Free Connexive Calculi -/

namespace SeqDeriv

variable {α : Type u} [DecidableEq α]

private def castSuc {L : SeqSystem} {hasCut : Bool} {Γ : Finset (Formula α)}
    {γ₁ γ₂ : Formula α} (h : γ₁ = γ₂) (d : SeqDeriv L hasCut Γ γ₁) :
    SeqDeriv L hasCut Γ γ₂ :=
  h ▸ d

private def isRightOrInit {L : SeqSystem} {Γ : Finset (Formula α)} {γ : Formula α} :
    SeqDeriv L false Γ γ → Bool
  | .init1 _ _ | .init2 _ _
  | .impR _ _ _ | .andR _ _ _ _ | .orR1 _ _ _ | .orR2 _ _ _
  | .cnegCnegR _ _ | .cnegImpR _ _ _ | .cnegAndR1 _ _ _ | .cnegAndR2 _ _ _
  | .cnegOrR _ _ _ _ => true
  | _ => false

private lemma isRightOrInit_castSuc {L : SeqSystem} {Γ : Finset (Formula α)}
    {γ₁ γ₂ : Formula α} (h : γ₁ = γ₂) (d : SeqDeriv L false Γ γ₁)
    (hd : d.isRightOrInit = true) :
    (castSuc h d).isRightOrInit = true := by
  subst h
  exact hd

private def extractImpR {L : SeqSystem} {Γ : Finset (Formula α)} {χ ψ : Formula α}
    (d : SeqDeriv L false Γ (.imp χ ψ)) (hd : d.isRightOrInit = true) :
    SeqDeriv L false (insert χ Γ) ψ :=
  match d with
  | .impR _ _ d' => d'
  | .cut h _ _ _ => absurd h Bool.false_ne_true
  | .impL _ _ _ _ | .andL _ _ _ | .orL _ _ _ _
  | .cnegCnegL _ _ | .cnegImpL _ _ _ _ | .cnegAndL _ _ _ _ | .cnegOrL _ _ _
  | .exMiddle _ _ _ _ | .peirce _ _ _ _ | .gExMiddle _ _ _ _ _ =>
      absurd hd Bool.false_ne_true

private def extractAndR {L : SeqSystem} {Γ : Finset (Formula α)} {χ ψ : Formula α}
    (d : SeqDeriv L false Γ (.and χ ψ)) (hd : d.isRightOrInit = true) :
    SeqDeriv L false Γ χ × SeqDeriv L false Γ ψ :=
  match d with
  | .andR _ _ d₁ d₂ => (d₁, d₂)
  | .cut h _ _ _ => absurd h Bool.false_ne_true
  | .impL _ _ _ _ | .andL _ _ _ | .orL _ _ _ _
  | .cnegCnegL _ _ | .cnegImpL _ _ _ _ | .cnegAndL _ _ _ _ | .cnegOrL _ _ _
  | .exMiddle _ _ _ _ | .peirce _ _ _ _ | .gExMiddle _ _ _ _ _ =>
      absurd hd Bool.false_ne_true

private def extractOrR {L : SeqSystem} {Γ : Finset (Formula α)} {χ ψ : Formula α}
    (d : SeqDeriv L false Γ (.or χ ψ)) (hd : d.isRightOrInit = true) :
    SeqDeriv L false Γ χ ⊕ SeqDeriv L false Γ ψ :=
  match d with
  | .orR1 _ _ d₁ => .inl d₁
  | .orR2 _ _ d₂ => .inr d₂
  | .cut h _ _ _ => absurd h Bool.false_ne_true
  | .impL _ _ _ _ | .andL _ _ _ | .orL _ _ _ _
  | .cnegCnegL _ _ | .cnegImpL _ _ _ _ | .cnegAndL _ _ _ _ | .cnegOrL _ _ _
  | .exMiddle _ _ _ _ | .peirce _ _ _ _ | .gExMiddle _ _ _ _ _ =>
      absurd hd Bool.false_ne_true

private def extractCnegCnegR {L : SeqSystem} {Γ : Finset (Formula α)} {χ : Formula α}
    (d : SeqDeriv L false Γ (.cneg (.cneg χ))) (hd : d.isRightOrInit = true) :
    SeqDeriv L false Γ χ :=
  match d with
  | .cnegCnegR _ d' => d'
  | .cut h _ _ _ => absurd h Bool.false_ne_true
  | .impL _ _ _ _ | .andL _ _ _ | .orL _ _ _ _
  | .cnegCnegL _ _ | .cnegImpL _ _ _ _ | .cnegAndL _ _ _ _ | .cnegOrL _ _ _
  | .exMiddle _ _ _ _ | .peirce _ _ _ _ | .gExMiddle _ _ _ _ _ =>
      absurd hd Bool.false_ne_true

private def extractCnegImpR {L : SeqSystem} {Γ : Finset (Formula α)} {χ ψ : Formula α}
    (d : SeqDeriv L false Γ (.cneg (.imp χ ψ))) (hd : d.isRightOrInit = true) :
    SeqDeriv L false (insert χ Γ) (.cneg ψ) :=
  match d with
  | .cnegImpR _ _ d' => d'
  | .cut h _ _ _ => absurd h Bool.false_ne_true
  | .impL _ _ _ _ | .andL _ _ _ | .orL _ _ _ _
  | .cnegCnegL _ _ | .cnegImpL _ _ _ _ | .cnegAndL _ _ _ _ | .cnegOrL _ _ _
  | .exMiddle _ _ _ _ | .peirce _ _ _ _ | .gExMiddle _ _ _ _ _ =>
      absurd hd Bool.false_ne_true

private def extractCnegAndR {L : SeqSystem} {Γ : Finset (Formula α)} {χ ψ : Formula α}
    (d : SeqDeriv L false Γ (.cneg (.and χ ψ))) (hd : d.isRightOrInit = true) :
    SeqDeriv L false Γ (.cneg χ) ⊕ SeqDeriv L false Γ (.cneg ψ) :=
  match d with
  | .cnegAndR1 _ _ d₁ => .inl d₁
  | .cnegAndR2 _ _ d₂ => .inr d₂
  | .cut h _ _ _ => absurd h Bool.false_ne_true
  | .impL _ _ _ _ | .andL _ _ _ | .orL _ _ _ _
  | .cnegCnegL _ _ | .cnegImpL _ _ _ _ | .cnegAndL _ _ _ _ | .cnegOrL _ _ _
  | .exMiddle _ _ _ _ | .peirce _ _ _ _ | .gExMiddle _ _ _ _ _ =>
      absurd hd Bool.false_ne_true

private def extractCnegOrR {L : SeqSystem} {Γ : Finset (Formula α)} {χ ψ : Formula α}
    (d : SeqDeriv L false Γ (.cneg (.or χ ψ))) (hd : d.isRightOrInit = true) :
    SeqDeriv L false Γ (.cneg χ) × SeqDeriv L false Γ (.cneg ψ) :=
  match d with
  | .cnegOrR _ _ d₁ d₂ => (d₁, d₂)
  | .cut h _ _ _ => absurd h Bool.false_ne_true
  | .impL _ _ _ _ | .andL _ _ _ | .orL _ _ _ _
  | .cnegCnegL _ _ | .cnegImpL _ _ _ _ | .cnegAndL _ _ _ _ | .cnegOrL _ _ _
  | .exMiddle _ _ _ _ | .peirce _ _ _ _ | .gExMiddle _ _ _ _ _ =>
      absurd hd Bool.false_ne_true

mutual

  private noncomputable def mixAux {L : SeqSystem} (hP : L.hasPeirce = false)
      {Γ Ξ : Finset (Formula α)} {φ γ : Formula α}
      (d₁ : SeqDeriv L false Γ φ) (d₂ : SeqDeriv L false Ξ γ) :
      SeqDeriv L false (Γ ∪ Ξ.erase φ) γ :=
    match d₁ with
    | .cut h _ _ _ => absurd h Bool.false_ne_true
    | .peirce h _ _ _ => absurd h (by simp [hP])
    | .impL χ ψ d₁a d₁b =>
        let m := castAnt (Finset.insert_union ψ _ _) (mixAux hP d₁b d₂)
        castAnt (insert_union_assoc (Formula.imp χ ψ) _ _ _) (.impL χ ψ d₁a m)
    | .andL χ ψ d₁a =>
        let m := castAnt (by rw [Finset.insert_union, Finset.insert_union]) (mixAux hP d₁a d₂)
        castAnt (Finset.insert_union (Formula.and χ ψ) _ _).symm (.andL χ ψ m)
    | .orL χ ψ d₁a d₁b =>
        let m₁ := castAnt (Finset.insert_union χ _ _) (mixAux hP d₁a d₂)
        let m₂ := castAnt (Finset.insert_union ψ _ _) (mixAux hP d₁b d₂)
        castAnt (Finset.insert_union (Formula.or χ ψ) _ _).symm (.orL χ ψ m₁ m₂)
    | .cnegCnegL χ d₁a =>
        let m := castAnt (Finset.insert_union χ _ _) (mixAux hP d₁a d₂)
        castAnt (Finset.insert_union (Formula.cneg (.cneg χ)) _ _).symm (.cnegCnegL χ m)
    | .cnegImpL χ ψ d₁a d₁b =>
        let m := castAnt (Finset.insert_union (Formula.cneg ψ) _ _) (mixAux hP d₁b d₂)
        castAnt (insert_union_assoc (Formula.cneg (.imp χ ψ)) _ _ _) (.cnegImpL χ ψ d₁a m)
    | .cnegAndL χ ψ d₁a d₁b =>
        let m₁ := castAnt (Finset.insert_union (Formula.cneg χ) _ _) (mixAux hP d₁a d₂)
        let m₂ := castAnt (Finset.insert_union (Formula.cneg ψ) _ _) (mixAux hP d₁b d₂)
        castAnt (Finset.insert_union (Formula.cneg (.and χ ψ)) _ _).symm (.cnegAndL χ ψ m₁ m₂)
    | .cnegOrL χ ψ d₁a =>
        let m := castAnt (by rw [Finset.insert_union, Finset.insert_union]) (mixAux hP d₁a d₂)
        castAnt (Finset.insert_union (Formula.cneg (.or χ ψ)) _ _).symm (.cnegOrL χ ψ m)
    | .exMiddle hEM χ d₁a d₁b =>
        let m₁ := castAnt (Finset.insert_union (Formula.cneg χ) _ _) (mixAux hP d₁a d₂)
        let m₂ := castAnt (Finset.insert_union χ _ _) (mixAux hP d₁b d₂)
        .exMiddle hEM χ m₁ m₂
    | .gExMiddle hGEM χ ψ d₁a d₁b =>
        let m₁ := castAnt (Finset.insert_union (Formula.imp χ ψ) _ _) (mixAux hP d₁a d₂)
        let m₂ := castAnt (Finset.insert_union χ _ _) (mixAux hP d₁b d₂)
        .gExMiddle hGEM χ ψ m₁ m₂
    | .init1 p Γ₀ => mixRightAux hP (.init1 p Γ₀) rfl d₂
    | .init2 p Γ₀ => mixRightAux hP (.init2 p Γ₀) rfl d₂
    | .impR χ ψ d₁a => mixRightAux hP (.impR χ ψ d₁a) rfl d₂
    | .andR χ ψ d₁a d₁b => mixRightAux hP (.andR χ ψ d₁a d₁b) rfl d₂
    | .orR1 χ ψ d₁a => mixRightAux hP (.orR1 χ ψ d₁a) rfl d₂
    | .orR2 χ ψ d₁b => mixRightAux hP (.orR2 χ ψ d₁b) rfl d₂
    | .cnegCnegR χ d₁a => mixRightAux hP (.cnegCnegR χ d₁a) rfl d₂
    | .cnegImpR χ ψ d₁a => mixRightAux hP (.cnegImpR χ ψ d₁a) rfl d₂
    | .cnegAndR1 χ ψ d₁a => mixRightAux hP (.cnegAndR1 χ ψ d₁a) rfl d₂
    | .cnegAndR2 χ ψ d₁b => mixRightAux hP (.cnegAndR2 χ ψ d₁b) rfl d₂
    | .cnegOrR χ ψ d₁a d₁b => mixRightAux hP (.cnegOrR χ ψ d₁a d₁b) rfl d₂
  termination_by (φ.size, d₁.height + d₂.height, 1)
  decreasing_by
    all_goals
      simp only [height]
      first
      | exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))
      | exact Prod.Lex.right _ (Prod.Lex.right _ (by omega))

  private noncomputable def mixRightAux {L : SeqSystem} (hP : L.hasPeirce = false)
      {Γ Ξ : Finset (Formula α)} {φ γ : Formula α}
      (d₁ : SeqDeriv L false Γ φ) (h₁ : d₁.isRightOrInit = true)
      (d₂ : SeqDeriv L false Ξ γ) :
      SeqDeriv L false (Γ ∪ Ξ.erase φ) γ :=
    match d₂ with
    | .cut h _ _ _ => absurd h Bool.false_ne_true
    | .peirce h _ _ _ => absurd h (by simp [hP])
    | .init1 p Ξ₀ =>
        if hEq : Formula.var p = φ then
          castSuc hEq.symm (d₁.weaken Finset.subset_union_left)
        else
          .initMem
            (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hEq, Finset.mem_insert_self _ _⟩))
    | .init2 p Ξ₀ =>
        if hEq : Formula.cneg (.var p) = φ then
          castSuc hEq.symm (d₁.weaken Finset.subset_union_left)
        else
          .initMem
            (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hEq, Finset.mem_insert_self _ _⟩))
    | .impR χ ψ d₂a =>
        .impR χ ψ ((mixRightAux hP d₁ h₁ d₂a).weaken (union_erase_insert_left Γ Ξ χ φ))
    | .andR χ ψ d₂a d₂b =>
        .andR χ ψ (mixRightAux hP d₁ h₁ d₂a) (mixRightAux hP d₁ h₁ d₂b)
    | .orR1 χ ψ d₂a =>
        .orR1 χ ψ (mixRightAux hP d₁ h₁ d₂a)
    | .orR2 χ ψ d₂b =>
        .orR2 χ ψ (mixRightAux hP d₁ h₁ d₂b)
    | .cnegCnegR χ d₂a =>
        .cnegCnegR χ (mixRightAux hP d₁ h₁ d₂a)
    | .cnegImpR χ ψ d₂a =>
        .cnegImpR χ ψ ((mixRightAux hP d₁ h₁ d₂a).weaken (union_erase_insert_left Γ Ξ χ φ))
    | .cnegAndR1 χ ψ d₂a =>
        .cnegAndR1 χ ψ (mixRightAux hP d₁ h₁ d₂a)
    | .cnegAndR2 χ ψ d₂b =>
        .cnegAndR2 χ ψ (mixRightAux hP d₁ h₁ d₂b)
    | .cnegOrR χ ψ d₂a d₂b =>
        .cnegOrR χ ψ (mixRightAux hP d₁ h₁ d₂a) (mixRightAux hP d₁ h₁ d₂b)
    | .exMiddle hEM χ d₂a d₂b =>
        .exMiddle hEM χ
          ((mixRightAux hP d₁ h₁ d₂a).weaken (union_erase_insert_left Γ Ξ (.cneg χ) φ))
          ((mixRightAux hP d₁ h₁ d₂b).weaken (union_erase_insert_left Γ Ξ χ φ))
    | .gExMiddle hGEM χ ψ d₂a d₂b =>
        .gExMiddle hGEM χ ψ
          ((mixRightAux hP d₁ h₁ d₂a).weaken (union_erase_insert_left Γ Ξ (.imp χ ψ) φ))
          ((mixRightAux hP d₁ h₁ d₂b).weaken (union_erase_insert_left Γ Ξ χ φ))
    | .impL (Γ := Γ₀) (Δ := Δ₀) χ ψ d₂a d₂b =>
        let m₁ := mixRightAux hP d₁ h₁ d₂a
        let m₂ := mixRightAux hP d₁ h₁ d₂b
        if hEq : Formula.imp χ ψ = φ then
          have hχ : χ.size < φ.size := by rw [← hEq]; simp; omega
          have hψ : ψ.size < φ.size := by rw [← hEq]; simp; omega
          let d₁' := extractImpR (castSuc hEq.symm d₁) (isRightOrInit_castSuc hEq.symm d₁ h₁)
          let c₁ := mixAux hP m₁ d₁'
          let c₂ := mixAux hP c₁ m₂
          c₂.weaken (union_erase_imp_cut_subset Γ Γ₀ Δ₀ χ ψ (.imp χ ψ) φ)
        else
          (SeqDeriv.impL χ ψ m₁ (m₂.weaken (union_erase_insert_left Γ Δ₀ ψ φ))).weaken
            (insert_union_erase_union_subset hEq)
    | .andL (Γ := Ξ₀) χ ψ d₂a =>
        let m := mixRightAux hP d₁ h₁ d₂a
        if hEq : Formula.and χ ψ = φ then
          have hχ : χ.size < φ.size := by rw [← hEq]; simp; omega
          have hψ : ψ.size < φ.size := by rw [← hEq]; simp; omega
          let ⟨d₁a, d₁b⟩ :=
            extractAndR (castSuc hEq.symm d₁) (isRightOrInit_castSuc hEq.symm d₁ h₁)
          let c₁ := mixAux hP d₁a m
          let c₂ := mixAux hP d₁b c₁
          c₂.weaken (union_erase_self₂_subset Γ Ξ₀ χ ψ (.and χ ψ) φ)
        else
          (SeqDeriv.andL χ ψ (m.weaken (union_erase_insert₂_left Γ Ξ₀ χ ψ φ))).weaken
            (insert_union_erase_subset hEq)
    | .orL (Γ := Ξ₀) χ ψ d₂a d₂b =>
        let m₁ := mixRightAux hP d₁ h₁ d₂a
        let m₂ := mixRightAux hP d₁ h₁ d₂b
        if hEq : Formula.or χ ψ = φ then
          have hχ : χ.size < φ.size := by rw [← hEq]; simp; omega
          have hψ : ψ.size < φ.size := by rw [← hEq]; simp; omega
          match extractOrR (castSuc hEq.symm d₁) (isRightOrInit_castSuc hEq.symm d₁ h₁) with
          | .inl d₁a =>
              (mixAux hP d₁a m₁).weaken (union_erase_self_subset Γ Ξ₀ χ (.or χ ψ) φ)
          | .inr d₁b =>
              (mixAux hP d₁b m₂).weaken (union_erase_self_subset Γ Ξ₀ ψ (.or χ ψ) φ)
        else
          (SeqDeriv.orL χ ψ
            (m₁.weaken (union_erase_insert_left Γ Ξ₀ χ φ))
            (m₂.weaken (union_erase_insert_left Γ Ξ₀ ψ φ))).weaken
            (insert_union_erase_subset hEq)
    | .cnegCnegL (Γ := Ξ₀) χ d₂a =>
        let m := mixRightAux hP d₁ h₁ d₂a
        if hEq : Formula.cneg (.cneg χ) = φ then
          have hχ : χ.size < φ.size := by rw [← hEq]; simp; omega
          let d₁' :=
            extractCnegCnegR (castSuc hEq.symm d₁) (isRightOrInit_castSuc hEq.symm d₁ h₁)
          (mixAux hP d₁' m).weaken (union_erase_self_subset Γ Ξ₀ χ (.cneg (.cneg χ)) φ)
        else
          (SeqDeriv.cnegCnegL χ (m.weaken (union_erase_insert_left Γ Ξ₀ χ φ))).weaken
            (insert_union_erase_subset hEq)
    | .cnegImpL (Γ := Γ₀) (Δ := Δ₀) χ ψ d₂a d₂b =>
        let m₁ := mixRightAux hP d₁ h₁ d₂a
        let m₂ := mixRightAux hP d₁ h₁ d₂b
        if hEq : Formula.cneg (.imp χ ψ) = φ then
          have hχ : χ.size < φ.size := by rw [← hEq]; simp; omega
          have hψ : (Formula.cneg ψ).size < φ.size := by
            have := Formula.size_pos χ
            rw [← hEq]; simp; omega
          let d₁' :=
            extractCnegImpR (castSuc hEq.symm d₁) (isRightOrInit_castSuc hEq.symm d₁ h₁)
          let c₁ := mixAux hP m₁ d₁'
          let c₂ := mixAux hP c₁ m₂
          c₂.weaken (union_erase_imp_cut_subset Γ Γ₀ Δ₀ χ (.cneg ψ) (.cneg (.imp χ ψ)) φ)
        else
          (SeqDeriv.cnegImpL χ ψ m₁ (m₂.weaken (union_erase_insert_left Γ Δ₀ (.cneg ψ) φ))).weaken
            (insert_union_erase_union_subset hEq)
    | .cnegAndL (Γ := Ξ₀) χ ψ d₂a d₂b =>
        let m₁ := mixRightAux hP d₁ h₁ d₂a
        let m₂ := mixRightAux hP d₁ h₁ d₂b
        if hEq : Formula.cneg (.and χ ψ) = φ then
          have hχ : (Formula.cneg χ).size < φ.size := by
            have := Formula.size_pos ψ
            rw [← hEq]; simp; omega
          have hψ : (Formula.cneg ψ).size < φ.size := by
            have := Formula.size_pos χ
            rw [← hEq]; simp; omega
          match extractCnegAndR (castSuc hEq.symm d₁) (isRightOrInit_castSuc hEq.symm d₁ h₁) with
          | .inl d₁a =>
              (mixAux hP d₁a m₁).weaken
                (union_erase_self_subset Γ Ξ₀ (.cneg χ) (.cneg (.and χ ψ)) φ)
          | .inr d₁b =>
              (mixAux hP d₁b m₂).weaken
                (union_erase_self_subset Γ Ξ₀ (.cneg ψ) (.cneg (.and χ ψ)) φ)
        else
          (SeqDeriv.cnegAndL χ ψ
            (m₁.weaken (union_erase_insert_left Γ Ξ₀ (.cneg χ) φ))
            (m₂.weaken (union_erase_insert_left Γ Ξ₀ (.cneg ψ) φ))).weaken
            (insert_union_erase_subset hEq)
    | .cnegOrL (Γ := Ξ₀) χ ψ d₂a =>
        let m := mixRightAux hP d₁ h₁ d₂a
        if hEq : Formula.cneg (.or χ ψ) = φ then
          have hχ : (Formula.cneg χ).size < φ.size := by
            have := Formula.size_pos ψ
            rw [← hEq]; simp; omega
          have hψ : (Formula.cneg ψ).size < φ.size := by
            have := Formula.size_pos χ
            rw [← hEq]; simp; omega
          let ⟨d₁a, d₁b⟩ :=
            extractCnegOrR (castSuc hEq.symm d₁) (isRightOrInit_castSuc hEq.symm d₁ h₁)
          let c₁ := mixAux hP d₁a m
          let c₂ := mixAux hP d₁b c₁
          c₂.weaken
            (union_erase_self₂_subset Γ Ξ₀ (.cneg χ) (.cneg ψ) (.cneg (.or χ ψ)) φ)
        else
          (SeqDeriv.cnegOrL χ ψ
            (m.weaken (union_erase_insert₂_left Γ Ξ₀ (.cneg χ) (.cneg ψ) φ))).weaken
            (insert_union_erase_subset hEq)
  termination_by (φ.size, d₁.height + d₂.height, 0)
  decreasing_by
    all_goals
      simp only [height]
      first
      | exact Prod.Lex.left _ _ (by omega)
      | exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))

end

/-- Admissibility of Gentzen's `(mix)` rule in any cut-free Peirce-free connexive sequent
calculus. -/
noncomputable def mix {L : SeqSystem} (hP : L.hasPeirce = false)
    {Γ Ξ : Finset (Formula α)} {φ γ : Formula α}
    (d₁ : SeqDeriv L false Γ φ) (d₂ : SeqDeriv L false Ξ γ) :
    SeqDeriv L false (Γ ∪ Ξ.erase φ) γ :=
  mixAux hP d₁ d₂

/-- Admissibility of `(cut)` in any cut-free Peirce-free connexive sequent calculus. -/
noncomputable def cutOfNoPeirce {L : SeqSystem} (hP : L.hasPeirce = false)
    {Γ Ξ : Finset (Formula α)} {φ γ : Formula α}
    (d₁ : SeqDeriv L false Γ φ) (d₂ : SeqDeriv L false (insert φ Ξ) γ) :
    SeqDeriv L false (Γ ∪ Ξ) γ :=
  (mix hP d₁ d₂).weaken (union_erase_insert_subset Γ Ξ φ)

/-- Derivation-level cut-elimination for any Peirce-free connexive sequent calculus. -/
noncomputable def cutElimOfNoPeirce {L : SeqSystem} (hP : L.hasPeirce = false)
    {Γ : Finset (Formula α)} {γ : Formula α} :
    SeqDeriv L true Γ γ → SeqDeriv L false Γ γ
  | .init1 p Γ => .init1 p Γ
  | .init2 p Γ => .init2 p Γ
  | .cut _ _ d₁ d₂ =>
      cutOfNoPeirce hP (cutElimOfNoPeirce hP d₁) (cutElimOfNoPeirce hP d₂)
  | .impL φ ψ d₁ d₂ => .impL φ ψ (cutElimOfNoPeirce hP d₁) (cutElimOfNoPeirce hP d₂)
  | .impR φ ψ d => .impR φ ψ (cutElimOfNoPeirce hP d)
  | .andL φ ψ d => .andL φ ψ (cutElimOfNoPeirce hP d)
  | .andR φ ψ d₁ d₂ => .andR φ ψ (cutElimOfNoPeirce hP d₁) (cutElimOfNoPeirce hP d₂)
  | .orL φ ψ d₁ d₂ => .orL φ ψ (cutElimOfNoPeirce hP d₁) (cutElimOfNoPeirce hP d₂)
  | .orR1 φ ψ d => .orR1 φ ψ (cutElimOfNoPeirce hP d)
  | .orR2 φ ψ d => .orR2 φ ψ (cutElimOfNoPeirce hP d)
  | .cnegCnegL φ d => .cnegCnegL φ (cutElimOfNoPeirce hP d)
  | .cnegCnegR φ d => .cnegCnegR φ (cutElimOfNoPeirce hP d)
  | .cnegImpL φ ψ d₁ d₂ =>
      .cnegImpL φ ψ (cutElimOfNoPeirce hP d₁) (cutElimOfNoPeirce hP d₂)
  | .cnegImpR φ ψ d => .cnegImpR φ ψ (cutElimOfNoPeirce hP d)
  | .cnegAndL φ ψ d₁ d₂ =>
      .cnegAndL φ ψ (cutElimOfNoPeirce hP d₁) (cutElimOfNoPeirce hP d₂)
  | .cnegAndR1 φ ψ d => .cnegAndR1 φ ψ (cutElimOfNoPeirce hP d)
  | .cnegAndR2 φ ψ d => .cnegAndR2 φ ψ (cutElimOfNoPeirce hP d)
  | .cnegOrL φ ψ d => .cnegOrL φ ψ (cutElimOfNoPeirce hP d)
  | .cnegOrR φ ψ d₁ d₂ => .cnegOrR φ ψ (cutElimOfNoPeirce hP d₁) (cutElimOfNoPeirce hP d₂)
  | .exMiddle h φ d₁ d₂ =>
      .exMiddle h φ (cutElimOfNoPeirce hP d₁) (cutElimOfNoPeirce hP d₂)
  | .peirce h _ _ _ => absurd h (by simp [hP])
  | .gExMiddle h φ ψ d₁ d₂ =>
      .gExMiddle h φ ψ (cutElimOfNoPeirce hP d₁) (cutElimOfNoPeirce hP d₂)

end SeqDeriv

/-! ### Cut-Elimination Theorems and Non-Vacuity Witnesses -/

section CutEliminationTheorems

variable {α : Type u} [DecidableEq α]

/-- Cut-elimination for any Peirce-free connexive sequent calculus `L` with
`L.hasPeirce = false`. -/
theorem cut_elimination_of_noPeirce {L : SeqSystem} (hP : L.hasPeirce = false)
    {Γ : Finset (Formula α)} {γ : Formula α} :
    SeqProves L Γ γ ↔ SeqCutFreeProves L Γ γ :=
  ⟨fun h ↦ by
    rcases (seqProves_iff L Γ γ).mp h with ⟨d⟩
    exact (seqCutFreeProves_iff L Γ γ).mpr ⟨d.cutElimOfNoPeirce hP⟩,
   fun h ↦ by
    rcases (seqCutFreeProves_iff L Γ γ).mp h with ⟨d⟩
    exact (seqProves_iff L Γ γ).mpr ⟨d.toWithCut⟩⟩

/-- Cut-elimination for Wansing's basic connexive sequent calculus $\mathrm{sC}$. -/
theorem cut_elimination_sC {Γ : Finset (Formula α)} {γ : Formula α} :
    SeqProves .sC Γ γ ↔ SeqCutFreeProves .sC Γ γ :=
  cut_elimination_of_noPeirce SeqSystem.hasPeirce_sC

/-- Cut-elimination for the connexive sequent calculus $\mathrm{sC3}$. -/
theorem cut_elimination_sC3 {Γ : Finset (Formula α)} {γ : Formula α} :
    SeqProves .sC3 Γ γ ↔ SeqCutFreeProves .sC3 Γ γ :=
  cut_elimination_of_noPeirce SeqSystem.hasPeirce_sC3

/-- Cut-elimination for the alternative material connexive sequent calculus $\mathrm{sMC}^*$. -/
theorem cut_elimination_sMCStar {Γ : Finset (Formula α)} {γ : Formula α} :
    SeqProves .sMCStar Γ γ ↔ SeqCutFreeProves .sMCStar Γ γ :=
  cut_elimination_of_noPeirce SeqSystem.hasPeirce_sMCStar

/-- Cut-elimination for the alternative Cantwell connexive sequent calculus $\mathrm{sCN}^*$. -/
theorem cut_elimination_sCNStar {Γ : Finset (Formula α)} {γ : Formula α} :
    SeqProves .sCNStar Γ γ ↔ SeqCutFreeProves .sCNStar Γ γ :=
  cut_elimination_of_noPeirce SeqSystem.hasPeirce_sCNStar

/-- Sanity witness in $\mathrm{LJ}^+$: transitivity of implication via `(cut)` eliminates to a
genuine cut-free derivation. -/
noncomputable def ljPlusCutElimExample (p q r : α) :
    PosSeqDeriv .ljPlus false {.imp (.var p) (.var q), .imp (.var q) (.var r)}
      (.imp (.var p) (.var r)) :=
  let d₁ : PosSeqDeriv .ljPlus true {.imp (.var p) (.var q), .var p} (.var q) :=
    PosSeqDeriv.castAnt
      (by ext x; simp)
      (.impL (.var p) (.var q) (.init1 p ∅) (.init1 q ∅))
  let d₂ : PosSeqDeriv .ljPlus true (insert (.var q) {.imp (.var q) (.var r)}) (.var r) :=
    PosSeqDeriv.castAnt
      (by ext x; simp; tauto)
      (.impL (.var q) (.var r) (.init1 q ∅) (.init1 r ∅))
  let dCut : PosSeqDeriv .ljPlus true {.imp (.var p) (.var q), .imp (.var q) (.var r)}
      (.imp (.var p) (.var r)) :=
    .impR (.var p) (.var r)
      (PosSeqDeriv.castAnt
        (by ext x; simp; tauto)
        (.cut rfl (.var q) d₁ d₂))
  dCut.cutElimLjPlus

/-- Sanity theorem: the $\mathrm{LJ}^+$ cut-elimination example is cut-free provable. -/
theorem ljPlus_cutElim_example_proves (p q r : α) :
    PosSeqCutFreeProves .ljPlus {.imp (.var p) (.var q), .imp (.var q) (.var r)}
      (.imp (.var p) (.var r)) :=
  (posSeqCutFreeProves_iff .ljPlus _ _).mpr ⟨ljPlusCutElimExample p q r⟩

/-- Sanity witness in $\mathrm{sC3}$: deriving $\sim\sim(\sim p \lor p)$ via `(cut)` on
$\sim p \lor p$ yields a cut-free derivation via `cutElimOfNoPeirce`. -/
noncomputable def sC3CutElimExample (p : α) :
    SeqDeriv .sC3 false ∅ (.cneg (.cneg (.or (.cneg (.var p)) (.var p)))) :=
  let lem : SeqDeriv .sC3 true ∅ (.or (.cneg (.var p)) (.var p)) :=
    .exMiddle rfl (.var p)
      (.orR1 (.cneg (.var p)) (.var p) (.init2 p ∅))
      (.orR2 (.cneg (.var p)) (.var p) (.init1 p ∅))
  let dni : SeqDeriv .sC3 true (insert (.or (.cneg (.var p)) (.var p)) ∅)
      (.cneg (.cneg (.or (.cneg (.var p)) (.var p)))) :=
    .cnegCnegR (.or (.cneg (.var p)) (.var p))
      (SeqDeriv.initFormula .sC3 true (.or (.cneg (.var p)) (.var p)) ∅)
  let dCut : SeqDeriv .sC3 true ∅ (.cneg (.cneg (.or (.cneg (.var p)) (.var p)))) :=
    SeqDeriv.castAnt (Finset.empty_union ∅)
      (.cut rfl (.or (.cneg (.var p)) (.var p)) lem dni)
  dCut.cutElimOfNoPeirce SeqSystem.hasPeirce_sC3

/-- Sanity theorem: the $\mathrm{sC3}$ cut-elimination example is cut-free provable. -/
theorem sC3_cutElim_example_proves (p : α) :
    SeqCutFreeProves .sC3 ∅ (.cneg (.cneg (.or (.cneg (.var p)) (.var p)))) :=
  (seqCutFreeProves_iff .sC3 _ _).mpr ⟨sC3CutElimExample p⟩

/-- Sanity witness in $\mathrm{sMC}^*$ and $\mathrm{sCN}^*$: deriving $\sim\sim((p \to q) \lor p)$
via `(cut)` eliminates to a cut-free derivation. -/
noncomputable def sMCStarCutElimExample (p q : α) :
    SeqDeriv .sMCStar false ∅ (.cneg (.cneg (.or (.imp (.var p) (.var q)) (.var p)))) :=
  let glem : SeqDeriv .sMCStar true ∅ (.or (.imp (.var p) (.var q)) (.var p)) :=
    .gExMiddle rfl (.var p) (.var q)
      (.orR1 (.imp (.var p) (.var q)) (.var p)
        (SeqDeriv.initFormula .sMCStar true (.imp (.var p) (.var q)) ∅))
      (.orR2 (.imp (.var p) (.var q)) (.var p) (.init1 p ∅))
  let dni : SeqDeriv .sMCStar true (insert (.or (.imp (.var p) (.var q)) (.var p)) ∅)
      (.cneg (.cneg (.or (.imp (.var p) (.var q)) (.var p)))) :=
    .cnegCnegR _ (SeqDeriv.initFormula .sMCStar true _ ∅)
  let dCut : SeqDeriv .sMCStar true ∅
      (.cneg (.cneg (.or (.imp (.var p) (.var q)) (.var p)))) :=
    SeqDeriv.castAnt (Finset.empty_union ∅)
      (.cut rfl (.or (.imp (.var p) (.var q)) (.var p)) glem dni)
  dCut.cutElimOfNoPeirce SeqSystem.hasPeirce_sMCStar

/-- Sanity theorem: the $\mathrm{sCN}^*$ cut-elimination example is cut-free provable. -/
theorem sCNStar_cutElim_example_proves (p q : α) :
    SeqCutFreeProves .sCNStar ∅ (.cneg (.cneg (.or (.imp (.var p) (.var q)) (.var p)))) :=
  (seqCutFreeProves_iff .sCNStar _ _).mpr
    ⟨(sMCStarCutElimExample p q).lift
      (fun h ↦ by simp at h)
      (fun h ↦ by simp at h)
      (fun _ ↦ rfl)⟩

end CutEliminationTheorems

end Papers.arxiv_2501_00498
