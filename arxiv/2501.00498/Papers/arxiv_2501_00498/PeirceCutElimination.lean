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
import Papers.arxiv_2501_00498.MixElimination
import PaperLib.Logic.Intuitionistic.Glivenko

/-!
# Africk Cut-Elimination via Peirce, Embeddings, Separation, and Equivalence

Cut-elimination theorems for $\mathrm{LJ}^+ + (\mathrm{Peirce})$, $\mathrm{sMC}$, and
$\mathrm{sCN}$, faithful Gurevich–Vorob'ev–Rautenberg embeddings between $\mathrm{sMC}$ and
$\mathrm{LJ}^+ + (\mathrm{Peirce})$, equivalence between $\mathrm{sMC}$ ($\mathrm{sCN}$) and
$\mathrm{sMC}^*$ ($\mathrm{sCN}^*$), and logical separation of $\mathrm{C}$, $\mathrm{C3}$,
$\mathrm{MC}$, and $\mathrm{CN}$, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_00498.pos_completeness_ljPlusPeirce_cutFree`,
  `Papers.arxiv_2501_00498.cut_elimination_ljPlusPeirce`: Africk completeness and cut-elimination
  for $\mathrm{LJ}^+ + (\mathrm{Peirce})$.
- `Papers.arxiv_2501_00498.SeqDeriv.toPosSeqDeriv`,
  `Papers.arxiv_2501_00498.PosSeqDeriv.toMCSeqDeriv`, `Papers.arxiv_2501_00498.embedding_sMC`,
  `Papers.arxiv_2501_00498.embedding_sMC_cutFree`: faithful embeddings between $\mathrm{sMC}$
  and $\mathrm{LJ}^+ + (\mathrm{Peirce})$.
- `Papers.arxiv_2501_00498.cut_elimination_sMC`, `Papers.arxiv_2501_00498.cut_elimination_sCN`:
  cut-elimination theorems for $\mathrm{sMC}$ and $\mathrm{sCN}$.
- `Papers.arxiv_2501_00498.equivalence_sMC_sMCStar`,
  `Papers.arxiv_2501_00498.equivalence_sCN_sCNStar`: equivalences between $\mathrm{sMC}$
  ($\mathrm{sCN}$) and $\mathrm{sMC}^*$ ($\mathrm{sCN}^*$).
- `Papers.arxiv_2501_00498.separation_C_C3_MC_CN`,
  `Papers.arxiv_2501_00498.separation_theorems`: theorem-level separation among $\mathrm{sC}$,
  $\mathrm{sC3}$, $\mathrm{sMC}$, and $\mathrm{sCN}$.

## Source correspondence

- `connexive-logics-EPTCS.tex` (`arXiv:2501.00498`, Section 2 `c3-sequent-calculi-section`):
  `cut-eli-C-systems`, `separation-theorem`, and `equivalence-sMC and sMC-star`.

## Formalization Notes

None for the definitions and theorems proved in this module.
-/

universe u

public section

namespace Papers.arxiv_2501_00498

/-! ### Intuitionistic Sequent Calculus LJ and Mix-Elimination -/

section IntLJ

private inductive IntSeqDeriv {P : Type u} [DecidableEq P] (hasCut : Bool) :
    Finset (IntFormula P) → IntFormula P → Type u
  | init1 (p : P) (Γ : Finset (IntFormula P)) : IntSeqDeriv hasCut (insert (.var p) Γ) (.var p)
  | botL (Γ : Finset (IntFormula P)) (γ : IntFormula P) : IntSeqDeriv hasCut (insert .bot Γ) γ
  | cut (hCut : hasCut = true) (φ : IntFormula P) {Γ Ξ : Finset (IntFormula P)}
      {γ : IntFormula P} :
      IntSeqDeriv hasCut Γ φ → IntSeqDeriv hasCut (insert φ Ξ) γ → IntSeqDeriv hasCut (Γ ∪ Ξ) γ
  | impL (φ ψ : IntFormula P) {Γ Δ : Finset (IntFormula P)} {γ : IntFormula P} :
      IntSeqDeriv hasCut Γ φ → IntSeqDeriv hasCut (insert ψ Δ) γ →
      IntSeqDeriv hasCut (insert (.imp φ ψ) (Γ ∪ Δ)) γ
  | impR (φ ψ : IntFormula P) {Γ : Finset (IntFormula P)} :
      IntSeqDeriv hasCut (insert φ Γ) ψ → IntSeqDeriv hasCut Γ (.imp φ ψ)
  | andL (φ ψ : IntFormula P) {Γ : Finset (IntFormula P)} {γ : IntFormula P} :
      IntSeqDeriv hasCut (insert φ (insert ψ Γ)) γ → IntSeqDeriv hasCut (insert (.and φ ψ) Γ) γ
  | andR (φ ψ : IntFormula P) {Γ : Finset (IntFormula P)} :
      IntSeqDeriv hasCut Γ φ → IntSeqDeriv hasCut Γ ψ → IntSeqDeriv hasCut Γ (.and φ ψ)
  | orL (φ ψ : IntFormula P) {Γ : Finset (IntFormula P)} {γ : IntFormula P} :
      IntSeqDeriv hasCut (insert φ Γ) γ → IntSeqDeriv hasCut (insert ψ Γ) γ →
      IntSeqDeriv hasCut (insert (.or φ ψ) Γ) γ
  | orR1 (φ ψ : IntFormula P) {Γ : Finset (IntFormula P)} :
      IntSeqDeriv hasCut Γ φ → IntSeqDeriv hasCut Γ (.or φ ψ)
  | orR2 (φ ψ : IntFormula P) {Γ : Finset (IntFormula P)} :
      IntSeqDeriv hasCut Γ ψ → IntSeqDeriv hasCut Γ (.or φ ψ)

private def intSize {P : Type u} : IntFormula P → ℕ
  | .var _ | .bot => 1
  | .and φ ψ | .or φ ψ | .imp φ ψ => intSize φ + intSize ψ + 1

private lemma intSize_pos {P : Type u} (φ : IntFormula P) : 0 < intSize φ := by
  cases φ <;> simp [intSize]

namespace IntSeqDeriv

variable {P : Type u} [DecidableEq P]

private def castAnt {hasCut : Bool} {Γ₁ Γ₂ : Finset (IntFormula P)} {γ : IntFormula P}
    (h : Γ₁ = Γ₂) (d : IntSeqDeriv hasCut Γ₁ γ) : IntSeqDeriv hasCut Γ₂ γ := h ▸ d

private def castSuc {hasCut : Bool} {Γ : Finset (IntFormula P)} {γ₁ γ₂ : IntFormula P}
    (h : γ₁ = γ₂) (d : IntSeqDeriv hasCut Γ γ₁) : IntSeqDeriv hasCut Γ γ₂ := h ▸ d

private def initFormula (hasCut : Bool) :
    ∀ (φ : IntFormula P) (Γ : Finset (IntFormula P)), IntSeqDeriv hasCut (insert φ Γ) φ
  | .var p, Γ => .init1 p Γ | .bot, Γ => .botL Γ .bot
  | .and φ ψ, Γ => .andR φ ψ (.andL φ ψ (initFormula hasCut φ (insert ψ Γ)))
      (.andL φ ψ (castAnt (Finset.insert_comm ψ φ Γ) (initFormula hasCut ψ (insert φ Γ))))
  | .or φ ψ, Γ => .orL φ ψ (.orR1 φ ψ (initFormula hasCut φ Γ)) (.orR2 φ ψ (initFormula hasCut ψ Γ))
  | .imp φ ψ, Γ => .impR φ ψ (castAnt (by rw [Finset.union_self, Finset.insert_comm])
      (.impL φ ψ (initFormula hasCut φ Γ) (initFormula hasCut ψ (insert φ Γ))))

private def initMem {hasCut : Bool} {φ : IntFormula P} {Γ : Finset (IntFormula P)}
    (h : φ ∈ Γ) : IntSeqDeriv hasCut Γ φ :=
  castAnt (Finset.insert_eq_self.mpr h) (initFormula hasCut φ Γ)

private def botMem {hasCut : Bool} {Γ : Finset (IntFormula P)} {γ : IntFormula P}
    (h : (.bot : IntFormula P) ∈ Γ) : IntSeqDeriv hasCut Γ γ :=
  castAnt (Finset.insert_eq_self.mpr h) (.botL Γ γ)

private def weakenOne {hasCut : Bool} (θ : IntFormula P) :
    ∀ {Γ : Finset (IntFormula P)} {γ : IntFormula P},
      IntSeqDeriv hasCut Γ γ → IntSeqDeriv hasCut (insert θ Γ) γ
  | _, _, .init1 p Γ => castAnt (Finset.insert_comm (.var p) θ Γ) (.init1 p (insert θ Γ))
  | _, _, .botL Γ γ => castAnt (Finset.insert_comm .bot θ Γ) (.botL (insert θ Γ) γ)
  | _, _, .cut h φ d₁ d₂ => castAnt (Finset.insert_union θ _ _) (.cut h φ (d₁.weakenOne θ) d₂)
  | _, _, .impL φ ψ d₁ d₂ => castAnt (by rw [Finset.insert_union, Finset.insert_comm])
      (.impL φ ψ (d₁.weakenOne θ) d₂)
  | _, _, .impR φ ψ d => .impR φ ψ (castAnt (Finset.insert_comm θ φ _) (d.weakenOne θ))
  | _, _, .andL (Γ := Γ) φ ψ d => castAnt (Finset.insert_comm (.and φ ψ) θ Γ)
      (.andL φ ψ (castAnt (by rw [Finset.insert_comm θ φ, Finset.insert_comm θ ψ])
        (d.weakenOne θ)))
  | _, _, .andR φ ψ d₁ d₂ => .andR φ ψ (d₁.weakenOne θ) (d₂.weakenOne θ)
  | _, _, .orL (Γ := Γ) φ ψ d₁ d₂ => castAnt (Finset.insert_comm (.or φ ψ) θ Γ)
      (.orL φ ψ (castAnt (Finset.insert_comm θ φ Γ) (d₁.weakenOne θ))
        (castAnt (Finset.insert_comm θ ψ Γ) (d₂.weakenOne θ)))
  | _, _, .orR1 φ ψ d => .orR1 φ ψ (d.weakenOne θ) | _, _, .orR2 φ ψ d => .orR2 φ ψ (d.weakenOne θ)

private def weakenList {hasCut : Bool} :
    ∀ (xs : List (IntFormula P)) {Γ : Finset (IntFormula P)} {γ : IntFormula P},
      IntSeqDeriv hasCut Γ γ → IntSeqDeriv hasCut (xs.toFinset ∪ Γ) γ
  | [], _, _, d => castAnt (by simp) d
  | x :: xs, _, _, d => castAnt (by rw [List.toFinset_cons, Finset.insert_union])
      ((weakenList xs d).weakenOne x)

private noncomputable def weaken {hasCut : Bool} {Γ Γ' : Finset (IntFormula P)}
    {γ : IntFormula P} (hsub : Γ ⊆ Γ') (d : IntSeqDeriv hasCut Γ γ) :
    IntSeqDeriv hasCut Γ' γ :=
  castAnt (by ext x; simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_toList]
              exact ⟨fun h ↦ h.elim id (fun hΓ ↦ hsub hΓ), Or.inl⟩) (weakenList Γ'.toList d)

private def height {Γ : Finset (IntFormula P)} {γ : IntFormula P} : IntSeqDeriv false Γ γ → ℕ
  | .init1 _ _ | .botL _ _ => 1
  | .cut h _ _ _ => absurd h Bool.false_ne_true
  | .impL _ _ d₁ d₂ | .andR _ _ d₁ d₂ | .orL _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | .impR _ _ d | .andL _ _ d | .orR1 _ _ d | .orR2 _ _ d => d.height + 1

private lemma height_pos {Γ : Finset (IntFormula P)} {γ : IntFormula P}
    (d : IntSeqDeriv false Γ γ) : 0 < d.height := by
  cases d with | cut h _ _ _ => exact absurd h Bool.false_ne_true | _ => simp [height]

private def replaceBotAux {Γ : Finset (IntFormula P)} :
    ∀ {δ : IntFormula P}, IntSeqDeriv false Γ δ → δ = .bot →
      ∀ γ : IntFormula P, IntSeqDeriv false Γ γ
  | _, .botL Γ₀ _, _, γ => .botL Γ₀ γ
  | _, .cut h _ _ _, _, _ => absurd h Bool.false_ne_true
  | _, .impL φ ψ d₁ d₂, hδ, γ => .impL φ ψ d₁ (replaceBotAux d₂ hδ γ)
  | _, .andL φ ψ d, hδ, γ => .andL φ ψ (replaceBotAux d hδ γ)
  | _, .orL φ ψ d₁ d₂, hδ, γ => .orL φ ψ (replaceBotAux d₁ hδ γ) (replaceBotAux d₂ hδ γ)
  | _, .init1 _ _, hδ, _ | _, .impR _ _ _, hδ, _ | _, .andR _ _ _ _, hδ, _
  | _, .orR1 _ _ _, hδ, _ | _, .orR2 _ _ _, hδ, _ => nomatch hδ

private def replaceBot {Γ : Finset (IntFormula P)}
    (d : IntSeqDeriv false Γ .bot) (γ : IntFormula P) : IntSeqDeriv false Γ γ :=
  replaceBotAux d rfl γ

private def isRightOrInit {Γ : Finset (IntFormula P)} {γ : IntFormula P} :
    IntSeqDeriv false Γ γ → Bool
  | .init1 _ _ | .impR _ _ _ | .andR _ _ _ _ | .orR1 _ _ _ | .orR2 _ _ _ => true | _ => false

private lemma isRightOrInit_castSuc {Γ : Finset (IntFormula P)}
    {γ₁ γ₂ : IntFormula P} (h : γ₁ = γ₂) (d : IntSeqDeriv false Γ γ₁)
    (hd : d.isRightOrInit = true) : (castSuc h d).isRightOrInit = true := by subst h; exact hd

private def extractImpR {Γ : Finset (IntFormula P)} {χ ψ : IntFormula P}
    (d : IntSeqDeriv false Γ (.imp χ ψ)) (hd : d.isRightOrInit = true) :
    IntSeqDeriv false (insert χ Γ) ψ := match d with
  | .impR _ _ d' => d' | .cut h _ _ _ => absurd h Bool.false_ne_true
  | .botL _ _ | .impL _ _ _ _ | .andL _ _ _ | .orL _ _ _ _ => absurd hd Bool.false_ne_true

private def extractAndR {Γ : Finset (IntFormula P)} {χ ψ : IntFormula P}
    (d : IntSeqDeriv false Γ (.and χ ψ)) (hd : d.isRightOrInit = true) :
    IntSeqDeriv false Γ χ × IntSeqDeriv false Γ ψ := match d with
  | .andR _ _ d₁ d₂ => (d₁, d₂) | .cut h _ _ _ => absurd h Bool.false_ne_true
  | .botL _ _ | .impL _ _ _ _ | .andL _ _ _ | .orL _ _ _ _ => absurd hd Bool.false_ne_true

private def extractOrR {Γ : Finset (IntFormula P)} {χ ψ : IntFormula P}
    (d : IntSeqDeriv false Γ (.or χ ψ)) (hd : d.isRightOrInit = true) :
    IntSeqDeriv false Γ χ ⊕ IntSeqDeriv false Γ ψ := match d with
  | .orR1 _ _ d₁ => .inl d₁ | .orR2 _ _ d₂ => .inr d₂
  | .cut h _ _ _ => absurd h Bool.false_ne_true
  | .botL _ _ | .impL _ _ _ _ | .andL _ _ _ | .orL _ _ _ _ => absurd hd Bool.false_ne_true

private lemma union_erase_insert_left (Γ Ξ : Finset (IntFormula P)) (χ φ : IntFormula P) :
    Γ ∪ (insert χ Ξ).erase φ ⊆ insert χ (Γ ∪ Ξ.erase φ) := fun _ hx ↦ by
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert] at hx ⊢; tauto

private lemma insert_union_erase_subset {Γ Ξ : Finset (IntFormula P)}
    {σ φ : IntFormula P} (hne : σ ≠ φ) :
    insert σ (Γ ∪ Ξ.erase φ) ⊆ Γ ∪ (insert σ Ξ).erase φ := fun _ hx ↦ by
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert] at hx ⊢
  rcases hx with rfl | hΓ | ⟨hne', hΞ⟩
  exacts [Or.inr ⟨hne, Or.inl rfl⟩, Or.inl hΓ, Or.inr ⟨hne', Or.inr hΞ⟩]

private lemma insert_union_erase_union_subset {Γ Γ₀ Δ₀ : Finset (IntFormula P)}
    {σ φ : IntFormula P} (hne : σ ≠ φ) :
    insert σ ((Γ ∪ Γ₀.erase φ) ∪ (Γ ∪ Δ₀.erase φ)) ⊆ Γ ∪ (insert σ (Γ₀ ∪ Δ₀)).erase φ := by
  intro x hx; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert] at hx ⊢
  rcases hx with rfl | (hΓ | ⟨hne', hΓ₀⟩) | (hΓ | ⟨hne', hΔ₀⟩)
  exacts [Or.inr ⟨hne, Or.inl rfl⟩, Or.inl hΓ, Or.inr ⟨hne', Or.inr (Or.inl hΓ₀)⟩,
    Or.inl hΓ, Or.inr ⟨hne', Or.inr (Or.inr hΔ₀)⟩]

mutual

  private noncomputable def mixAux {Γ Ξ : Finset (IntFormula P)} {φ γ : IntFormula P}
      (d₁ : IntSeqDeriv false Γ φ) (d₂ : IntSeqDeriv false Ξ γ) :
      IntSeqDeriv false (Γ ∪ Ξ.erase φ) γ :=
    match d₁ with
    | .cut h _ _ _ => absurd h Bool.false_ne_true
    | .botL Γ₀ _ =>
        castAnt (Finset.insert_union IntFormula.bot Γ₀ _).symm (.botL (Γ₀ ∪ Ξ.erase φ) γ)
    | .impL χ ψ d₁a d₁b =>
        castAnt (by ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto)
          (.impL χ ψ d₁a (castAnt (Finset.insert_union ψ _ _) (mixAux d₁b d₂)))
    | .andL χ ψ d₁a => castAnt (Finset.insert_union (IntFormula.and χ ψ) _ _).symm
        (.andL χ ψ (castAnt (by rw [Finset.insert_union, Finset.insert_union]) (mixAux d₁a d₂)))
    | .orL χ ψ d₁a d₁b => castAnt (Finset.insert_union (IntFormula.or χ ψ) _ _).symm
        (.orL χ ψ (castAnt (Finset.insert_union χ _ _) (mixAux d₁a d₂))
          (castAnt (Finset.insert_union ψ _ _) (mixAux d₁b d₂)))
    | .init1 p Γ₀ => mixRightAux (.init1 p Γ₀) rfl d₂
    | .impR χ ψ d₁a => mixRightAux (.impR χ ψ d₁a) rfl d₂
    | .andR χ ψ d₁a d₁b => mixRightAux (.andR χ ψ d₁a d₁b) rfl d₂
    | .orR1 χ ψ d₁a => mixRightAux (.orR1 χ ψ d₁a) rfl d₂
    | .orR2 χ ψ d₁b => mixRightAux (.orR2 χ ψ d₁b) rfl d₂
  termination_by (intSize φ, d₁.height + d₂.height, 1)
  decreasing_by
    all_goals simp only [height]
    all_goals first | exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))
                    | exact Prod.Lex.right _ (Prod.Lex.right _ (by omega))

  private noncomputable def mixRightAux {Γ Ξ : Finset (IntFormula P)} {φ γ : IntFormula P}
      (d₁ : IntSeqDeriv false Γ φ) (h₁ : d₁.isRightOrInit = true)
      (d₂ : IntSeqDeriv false Ξ γ) : IntSeqDeriv false (Γ ∪ Ξ.erase φ) γ :=
    match d₂ with
    | .cut h _ _ _ => absurd h Bool.false_ne_true
    | .init1 p _ => if hEq : IntFormula.var p = φ then
        castSuc hEq.symm (d₁.weaken Finset.subset_union_left)
      else .initMem (Finset.mem_union_right _
        (Finset.mem_erase.mpr ⟨hEq, Finset.mem_insert_self _ _⟩))
    | .botL _ _ => if hEq : IntFormula.bot = φ then
        ((castSuc hEq.symm d₁).replaceBot γ).weaken Finset.subset_union_left
      else .botMem (Finset.mem_union_right _
        (Finset.mem_erase.mpr ⟨hEq, Finset.mem_insert_self _ _⟩))
    | .impR χ ψ d₂a => .impR χ ψ ((mixRightAux d₁ h₁ d₂a).weaken (union_erase_insert_left Γ Ξ χ φ))
    | .andR χ ψ d₂a d₂b => .andR χ ψ (mixRightAux d₁ h₁ d₂a) (mixRightAux d₁ h₁ d₂b)
    | .orR1 χ ψ d₂a => .orR1 χ ψ (mixRightAux d₁ h₁ d₂a)
    | .orR2 χ ψ d₂b => .orR2 χ ψ (mixRightAux d₁ h₁ d₂b)
    | .impL (Γ := Γ₀) (Δ := Δ₀) χ ψ d₂a d₂b =>
        let m₁ := mixRightAux d₁ h₁ d₂a; let m₂ := mixRightAux d₁ h₁ d₂b
        if hEq : IntFormula.imp χ ψ = φ then
          have hχ : intSize χ < intSize φ := by rw [← hEq]; simp [intSize]; omega
          have hψ : intSize ψ < intSize φ := by rw [← hEq]; simp [intSize]; omega
          let d₁' := extractImpR (castSuc hEq.symm d₁) (isRightOrInit_castSuc hEq.symm d₁ h₁)
          (mixAux (mixAux m₁ d₁') m₂).weaken (fun _ hx ↦ by
            simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert] at hx ⊢; tauto)
        else (IntSeqDeriv.impL χ ψ m₁ (m₂.weaken (union_erase_insert_left Γ Δ₀ ψ φ))).weaken
          (insert_union_erase_union_subset hEq)
    | .andL (Γ := Ξ₀) χ ψ d₂a =>
        let m := mixRightAux d₁ h₁ d₂a
        if hEq : IntFormula.and χ ψ = φ then
          have hχ : intSize χ < intSize φ := by rw [← hEq]; simp [intSize]; omega
          have hψ : intSize ψ < intSize φ := by rw [← hEq]; simp [intSize]; omega
          let ⟨d₁a, d₁b⟩ := extractAndR (castSuc hEq.symm d₁) (isRightOrInit_castSuc hEq.symm d₁ h₁)
          (mixAux d₁b (mixAux d₁a m)).weaken (fun _ hx ↦ by
            simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert] at hx ⊢; tauto)
        else (IntSeqDeriv.andL χ ψ (m.weaken (fun _ hx ↦ by
          simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert] at hx ⊢; tauto))).weaken
          (insert_union_erase_subset hEq)
    | .orL (Γ := Ξ₀) χ ψ d₂a d₂b =>
        let m₁ := mixRightAux d₁ h₁ d₂a; let m₂ := mixRightAux d₁ h₁ d₂b
        if hEq : IntFormula.or χ ψ = φ then
          have hχ : intSize χ < intSize φ := by rw [← hEq]; simp [intSize]; omega
          have hψ : intSize ψ < intSize φ := by rw [← hEq]; simp [intSize]; omega
          match extractOrR (castSuc hEq.symm d₁) (isRightOrInit_castSuc hEq.symm d₁ h₁) with
          | .inl d₁a => (mixAux d₁a m₁).weaken (fun _ hx ↦ by
              simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert] at hx ⊢; tauto)
          | .inr d₁b => (mixAux d₁b m₂).weaken (fun _ hx ↦ by
              simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert] at hx ⊢; tauto)
        else (IntSeqDeriv.orL χ ψ (m₁.weaken (union_erase_insert_left Γ Ξ₀ χ φ))
          (m₂.weaken (union_erase_insert_left Γ Ξ₀ ψ φ))).weaken (insert_union_erase_subset hEq)
  termination_by (intSize φ, d₁.height + d₂.height, 0)
  decreasing_by
    all_goals simp only [height]
    all_goals first | exact Prod.Lex.left _ _ (by omega)
                    | exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))

end

private noncomputable def mix {Γ Ξ : Finset (IntFormula P)} {φ γ : IntFormula P}
    (d₁ : IntSeqDeriv false Γ φ) (d₂ : IntSeqDeriv false Ξ γ) :
    IntSeqDeriv false (Γ ∪ Ξ.erase φ) γ := mixAux d₁ d₂

private noncomputable def cut_lj {Γ Ξ : Finset (IntFormula P)} {φ γ : IntFormula P}
    (d₁ : IntSeqDeriv false Γ φ) (d₂ : IntSeqDeriv false (insert φ Ξ) γ) :
    IntSeqDeriv false (Γ ∪ Ξ) γ := (mix d₁ d₂).weaken (fun _ hx ↦ by
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert] at hx ⊢; tauto)

private noncomputable def cutElim_lj {Γ : Finset (IntFormula P)} {γ : IntFormula P} :
    IntSeqDeriv true Γ γ → IntSeqDeriv false Γ γ
  | .init1 p Γ => .init1 p Γ | .botL Γ γ => .botL Γ γ
  | .cut _ _ d₁ d₂ => cut_lj d₁.cutElim_lj d₂.cutElim_lj
  | .impL φ ψ d₁ d₂ => .impL φ ψ d₁.cutElim_lj d₂.cutElim_lj
  | .impR φ ψ d => .impR φ ψ d.cutElim_lj | .andL φ ψ d => .andL φ ψ d.cutElim_lj
  | .andR φ ψ d₁ d₂ => .andR φ ψ d₁.cutElim_lj d₂.cutElim_lj
  | .orL φ ψ d₁ d₂ => .orL φ ψ d₁.cutElim_lj d₂.cutElim_lj
  | .orR1 φ ψ d => .orR1 φ ψ d.cutElim_lj | .orR2 φ ψ d => .orR2 φ ψ d.cutElim_lj

end IntSeqDeriv

end IntLJ

/-! ### Boolean Completeness and Africk Cut-Free Completeness of LJ+ + (Peirce) -/

section AfrickCompleteness

private def posToInt {P : Type u} : PosFormula P → IntFormula P
  | .var p => .var p
  | .and φ ψ => .and (posToInt φ) (posToInt ψ)
  | .or φ ψ => .or (posToInt φ) (posToInt ψ)
  | .imp φ ψ => .imp (posToInt φ) (posToInt ψ)

private def intVars {P : Type u} [DecidableEq P] : IntFormula P → Finset P
  | .var p => {p}
  | .bot => ∅
  | .and φ ψ | .or φ ψ | .imp φ ψ => intVars φ ∪ intVars ψ

private lemma intVars_posToInt {P : Type u} [DecidableEq P] (φ : PosFormula P) :
    intVars (posToInt φ) = φ.vars := by
  induction φ with
  | var _ => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [posToInt, intVars, ih₁, ih₂]

private lemma intVars_neg {P : Type u} [DecidableEq P] (φ : IntFormula P) :
    intVars φ.neg = intVars φ := by rw [IntFormula.neg_def]; simp [intVars]

private lemma eval_bool_posToInt {P : Type u} (v : P → Bool) (φ : PosFormula P) :
    (posToInt φ).eval v = φ.evalBool v := by
  induction φ with
  | var _ => rfl
  | and φ ψ ih₁ ih₂ => simp only [posToInt, IntFormula.eval_and, PosFormula.evalBool_and, ih₁, ih₂]
                       cases φ.evalBool v <;> cases ψ.evalBool v <;> rfl
  | or φ ψ ih₁ ih₂ => simp only [posToInt, IntFormula.eval_or, PosFormula.evalBool_or, ih₁, ih₂]
                      cases φ.evalBool v <;> cases ψ.evalBool v <;> rfl
  | imp φ ψ ih₁ ih₂ => simp only [posToInt, IntFormula.eval_imp, PosFormula.evalBool_imp, ih₁, ih₂]
                       cases φ.evalBool v <;> cases ψ.evalBool v <;> rfl

private lemma eval_bool_classicProvable {P : Type u} [DecidableEq P] (v : P → Bool)
    (Δ : Set (IntFormula P)) :
    ∀ χ : IntFormula P,
      (∀ p ∈ intVars χ, (if v p then IntFormula.var p else (IntFormula.var p).neg) ∈ Δ) →
      (χ.eval v = true → ClassicIntProvable Δ χ) ∧
      (χ.eval v = false → ClassicIntProvable Δ χ.neg)
  | .var p, h => by
      have hp := h p (Finset.mem_singleton_self p); rw [IntFormula.eval_var]
      cases hv : v p <;> simp only [hv, Bool.false_eq_true, ↓reduceIte] at hp
      · exact ⟨fun h' ↦ by simp at h', fun _ ↦ .hyp hp⟩
      · exact ⟨fun _ ↦ .hyp hp, fun h' ↦ by simp at h'⟩
  | .bot, _ => ⟨fun h ↦ by simp at h, fun _ ↦ by rw [IntFormula.neg_def]; exact .axEFQ .bot⟩
  | .and a b, h => by
      have ha := eval_bool_classicProvable v Δ a (fun p hp ↦ h p (Finset.mem_union_left _ hp))
      have hb := eval_bool_classicProvable v Δ b (fun p hp ↦ h p (Finset.mem_union_right _ hp))
      refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
      · cases haV : a.eval v <;> cases hbV : b.eval v <;> simp [IntFormula.eval_and, haV, hbV] at he
        exact .mp (.mp (.axC3 a b) (ha.1 haV)) (hb.1 hbV)
      · rw [IntFormula.neg_def, ← ClassicIntProvable.insert_iff]; cases haV : a.eval v
        · have hna := (ha.2 haV).mono (Set.subset_insert (a.and b) Δ)
          rw [IntFormula.neg_def] at hna
          exact .mp hna (.mp (.axC1 a b) (.hyp (Set.mem_insert _ _)))
        · cases hbV : b.eval v
          · have hnb := (hb.2 hbV).mono (Set.subset_insert (a.and b) Δ)
            rw [IntFormula.neg_def] at hnb
            exact .mp hnb (.mp (.axC2 a b) (.hyp (Set.mem_insert _ _)))
          · simp [IntFormula.eval_and, haV, hbV] at he
  | .or a b, h => by
      have ha := eval_bool_classicProvable v Δ a (fun p hp ↦ h p (Finset.mem_union_left _ hp))
      have hb := eval_bool_classicProvable v Δ b (fun p hp ↦ h p (Finset.mem_union_right _ hp))
      refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
      · cases haV : a.eval v <;> cases hbV : b.eval v <;> simp [IntFormula.eval_or, haV, hbV] at he
        exacts [.mp (.axD2 a b) (hb.1 hbV), .mp (.axD1 a b) (ha.1 haV),
          .mp (.axD1 a b) (ha.1 haV)]
      · cases haV : a.eval v <;> cases hbV : b.eval v <;> simp [IntFormula.eval_or, haV, hbV] at he
        rw [IntFormula.neg_def]; have hna := ha.2 haV; have hnb := hb.2 hbV
        rw [IntFormula.neg_def] at hna hnb; exact .mp (.mp (.axD3 a b .bot) hna) hnb
  | .imp a b, h => by
      have ha := eval_bool_classicProvable v Δ a (fun p hp ↦ h p (Finset.mem_union_left _ hp))
      have hb := eval_bool_classicProvable v Δ b (fun p hp ↦ h p (Finset.mem_union_right _ hp))
      refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
      · cases haV : a.eval v <;> cases hbV : b.eval v <;> simp [IntFormula.eval_imp, haV, hbV] at he
        · have hna := (ha.2 haV).mono (Set.subset_insert a Δ)
          rw [IntFormula.neg_def] at hna; rw [← ClassicIntProvable.insert_iff]
          exact .mp (.axEFQ b) (.mp hna (.hyp (Set.mem_insert _ _)))
        exacts [.mp (.axI1 b a) (hb.1 hbV), .mp (.axI1 b a) (hb.1 hbV)]
      · cases haV : a.eval v <;> cases hbV : b.eval v <;> simp [IntFormula.eval_imp, haV, hbV] at he
        rw [IntFormula.neg_def, ← ClassicIntProvable.insert_iff]
        have hnb := (hb.2 hbV).mono (Set.subset_insert (a.imp b) Δ); rw [IntFormula.neg_def] at hnb
        exact .mp hnb (.mp (.hyp (Set.mem_insert _ _)) ((ha.1 haV).mono (Set.subset_insert _ _)))

private lemma classicIntProvable_of_eval_bool_aux {P : Type u} [DecidableEq P]
    (S₀ : Finset P) (Γ : Finset (IntFormula P)) (φ : IntFormula P)
    (hΓS : ∀ ψ ∈ Γ, intVars ψ ⊆ S₀) (hφS : intVars φ ⊆ S₀) :
    ∀ (U : Finset P) (v₀ : P → Bool) (Δ : Set (IntFormula P)),
      (∀ q ∈ S₀, q ∉ U → (if v₀ q then IntFormula.var q else (IntFormula.var q).neg) ∈ Δ) →
      (∀ v : P → Bool, (∀ q ∈ S₀, q ∉ U → v q = v₀ q) →
        (∀ ψ ∈ Γ, ψ.eval v = true) → φ.eval v = true) →
      ClassicIntProvable (Δ ∪ (↑Γ : Set (IntFormula P))) φ := by
  intro U; refine Finset.induction_on U ?_ ?_
  · intro v₀ Δ hΔ hv; by_cases hAll : ∀ ψ ∈ Γ, ψ.eval v₀ = true
    · exact ((eval_bool_classicProvable v₀ Δ φ
        (fun p hp ↦ hΔ p (hφS hp) (Finset.notMem_empty p))).1
        (hv v₀ (fun _ _ _ ↦ rfl) hAll)).mono Set.subset_union_left
    · push Not at hAll; rcases hAll with ⟨ψ, hψΓ, hψne⟩
      have hneg := (eval_bool_classicProvable v₀ Δ ψ
        (fun p hp ↦ hΔ p (hΓS ψ hψΓ hp) (Finset.notMem_empty p))).2
        (Bool.eq_false_iff.mpr hψne)
      rw [IntFormula.neg_def] at hneg
      exact .mp (.axEFQ φ) (.mp (hneg.mono Set.subset_union_left)
        (.hyp (Set.mem_union_right _ (Finset.mem_coe.mpr hψΓ))))
  · intro p U' _ ih v₀ Δ hΔ hv
    have step : ∀ (b : Bool) (θ : IntFormula P),
        (if b then IntFormula.var p else (IntFormula.var p).neg) = θ →
        ClassicIntProvable (insert θ Δ ∪ ↑Γ) φ := by
      rintro b θ rfl; refine ih (fun q ↦ if q = p then b else v₀ q) (insert _ Δ) ?_ ?_
      · intro q hqS hqU'; by_cases hqp : q = p
        · rw [hqp]; simp
        · simpa [hqp] using Set.mem_insert_of_mem _ (hΔ q hqS (by simp [hqU', hqp]))
      · intro v hvEq hΓv; refine hv v (fun q hqS hqnot ↦ ?_) hΓv
        have hqp : q ≠ p := fun h ↦ hqnot (h ▸ Finset.mem_insert_self _ _)
        simpa [hqp] using hvEq q hqS (fun h ↦ hqnot (Finset.mem_insert_of_mem h))
    have h₁ := step true (IntFormula.var p) rfl; have h₂ := step false (IntFormula.var p).neg rfl
    rw [Set.insert_union, ClassicIntProvable.insert_iff] at h₁ h₂
    exact .mp (.mp (.mp (.axD3 (IntFormula.var p) (IntFormula.var p).neg φ) h₁) h₂)
      (ClassicIntProvable.em (IntFormula.var p))

private lemma classicIntProvable_of_eval_bool {P : Type u}
    (Γ : Finset (IntFormula P)) (φ : IntFormula P)
    (h : ∀ v : P → Bool, (∀ ψ ∈ Γ, ψ.eval v = true) → φ.eval v = true) :
    ClassicIntProvable (↑Γ : Set (IntFormula P)) φ := by
  classical
  let S₀ : Finset P := Γ.biUnion intVars ∪ intVars φ
  simpa using classicIntProvable_of_eval_bool_aux S₀ Γ φ
    (fun ψ hψ ↦ Finset.Subset.trans (Finset.subset_biUnion_of_mem intVars hψ)
      Finset.subset_union_left)
    Finset.subset_union_right S₀ (fun _ ↦ false) ∅ (fun q hqS hqnot ↦ absurd hqS hqnot)
    (fun v _ ↦ h v)

private lemma intSeqDeriv_of_intProvable {P : Type u} [DecidableEq P]
    {Δ : Set (IntFormula P)} {φ : IntFormula P} (h : IntProvable Δ φ) :
    ∃ Γ₀ : Finset (IntFormula P),
      (↑Γ₀ : Set (IntFormula P)) ⊆ Δ ∧ Nonempty (IntSeqDeriv true Γ₀ φ) := by
  induction h with
  | @hyp θ hmem => exact ⟨{θ}, by simpa using hmem, ⟨IntSeqDeriv.initFormula true θ ∅⟩⟩
  | @mp ψ χ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨Γ₁, h₁, ⟨d₁⟩⟩; rcases ih₂ with ⟨Γ₂, h₂, ⟨d₂⟩⟩
      exact ⟨Γ₁ ∪ Γ₂, by rw [Finset.coe_union]; exact Set.union_subset h₁ h₂,
        ⟨IntSeqDeriv.castAnt (by simp)
          (.cut rfl (ψ.imp χ) d₁ (.impL ψ χ d₂ (IntSeqDeriv.initFormula true χ ∅)))⟩⟩
  | axI1 a b => exact ⟨∅, by simp, ⟨.impR a _ (.impR b _ (IntSeqDeriv.initMem (by simp)))⟩⟩
  | axI2 a b c =>
      refine ⟨∅, by simp, ⟨.impR (a.imp (b.imp c)) _ (.impR (a.imp b) _ (.impR a c ?_))⟩⟩
      have d_bc := IntSeqDeriv.impL a (b.imp c)
        (IntSeqDeriv.initFormula true a ∅) (IntSeqDeriv.initFormula true (b.imp c) ∅)
      have d_b := IntSeqDeriv.impL a b
        (IntSeqDeriv.initFormula true a ∅) (IntSeqDeriv.initFormula true b ∅)
      exact (IntSeqDeriv.cut rfl (b.imp c) d_bc (.impL b c d_b
        (IntSeqDeriv.initFormula true c ∅))).weaken (fun x hx ↦ by
          simp only [Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] at hx ⊢
          tauto)
  | axC1 a b => exact ⟨∅, by simp, ⟨.impR (a.and b) a (.andL a b (IntSeqDeriv.initMem (by simp)))⟩⟩
  | axC2 a b => exact ⟨∅, by simp, ⟨.impR (a.and b) b (.andL a b (IntSeqDeriv.initMem (by simp)))⟩⟩
  | axC3 a b => exact ⟨∅, by simp, ⟨.impR a _ (.impR b _ (.andR a b
      (IntSeqDeriv.initMem (by simp)) (IntSeqDeriv.initMem (by simp))))⟩⟩
  | axD1 a b => exact ⟨∅, by simp, ⟨.impR a _ (.orR1 a b (IntSeqDeriv.initMem (by simp)))⟩⟩
  | axD2 a b => exact ⟨∅, by simp, ⟨.impR b _ (.orR2 a b (IntSeqDeriv.initMem (by simp)))⟩⟩
  | axD3 a b c =>
      refine ⟨∅, by simp, ⟨.impR (a.imp c) _ (.impR (b.imp c) _ (.impR (a.or b) c ?_))⟩⟩
      let Γ₀ : Finset (IntFormula P) := {b.imp c, a.imp c}
      have dL := (IntSeqDeriv.impL a c (IntSeqDeriv.initMem (Finset.mem_insert_self a Γ₀))
        (IntSeqDeriv.initFormula true c ∅)).weaken (Γ' := insert a Γ₀) (fun x hx ↦ by
          simp only [Γ₀, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
            Finset.notMem_empty, or_false] at hx ⊢; tauto)
      have dR := (IntSeqDeriv.impL b c (IntSeqDeriv.initMem (Finset.mem_insert_self b Γ₀))
        (IntSeqDeriv.initFormula true c ∅)).weaken (Γ' := insert b Γ₀) (fun x hx ↦ by
          simp only [Γ₀, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
            Finset.notMem_empty, or_false] at hx ⊢; tauto)
      exact IntSeqDeriv.castAnt
        (by ext x; simp only [Γ₀, Finset.mem_insert, Finset.mem_singleton]; tauto) (.orL a b dL dR)
  | axEFQ a => exact ⟨∅, by simp, ⟨.impR .bot a (.botL ∅ a)⟩⟩

private lemma intSeqDeriv_cutFree_neg_of_evalBool {P : Type u} [DecidableEq P]
    {Γ : Finset (PosFormula P)} {γ : PosFormula P}
    (h : ∀ v : P → Bool, (∀ ψ ∈ Γ, ψ.evalBool v = true) → γ.evalBool v = true) :
    Nonempty (IntSeqDeriv false (insert (posToInt γ).neg (Γ.image posToInt)) (posToInt γ)) := by
  let Δ₀ : Finset (IntFormula P) := insert (posToInt γ).neg (Γ.image posToInt)
  have hcl : ClassicIntProvable (↑Δ₀ : Set (IntFormula P)) .bot := by
    refine classicIntProvable_of_eval_bool Δ₀ .bot fun v hv ↦ ?_
    have hΓ : ∀ ψ ∈ Γ, ψ.evalBool v = true := fun ψ hψ ↦ by
      have hmem := hv (posToInt ψ) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem posToInt hψ))
      rwa [eval_bool_posToInt] at hmem
    have hγT := (eval_bool_posToInt v γ).trans (h v hΓ)
    have hnegT := hv (posToInt γ).neg (Finset.mem_insert_self _ _)
    rw [IntFormula.eval_neg, hγT] at hnegT; exact absurd hnegT (by decide)
  rcases intSeqDeriv_of_intProvable (ClassicIntProvable.iff_intProvable_bot.mp hcl) with
    ⟨Γ₀, hsub, ⟨d⟩⟩
  let d' := (d.weaken (fun θ hθ ↦ Finset.mem_coe.mp (hsub (Finset.mem_coe.mpr hθ)))).cutElim_lj
  exact ⟨d'.replaceBot (posToInt γ)⟩

private def conjAtomsList {P : Type u} (p₀ : P) : List P → PosFormula P
  | [] => .var p₀
  | [p] => .var p
  | p :: q :: ps => .and (.var p) (conjAtomsList p₀ (q :: ps))

private def conjAtomsList_deriv {P : Type u} [DecidableEq P] (p₀ : P) :
    ∀ (xs : List P) {q : P}, q ∈ xs →
      PosSeqDeriv .ljPlus false {conjAtomsList p₀ xs} (.var q)
  | [], _, hq => absurd hq List.not_mem_nil
  | [p], q, hq => by rw [List.mem_singleton.mp hq]; exact .init1 p ∅
  | p :: r :: ps, q, hq =>
      let Z' := conjAtomsList p₀ (r :: ps)
      if hqp : q = p then
        by rw [hqp]; exact PosSeqDeriv.castAnt (by rfl) (.andL (Γ := ∅) (.var p) Z' (.init1 p {Z'}))
      else PosSeqDeriv.castAnt (by rfl) (.andL (Γ := ∅) (.var p) Z'
        ((conjAtomsList_deriv p₀ (r :: ps) ((List.mem_cons.mp hq).resolve_left hqp)).weakenOne
          (.var p)))

private def substBot {P : Type u} (Z : PosFormula P) : IntFormula P → PosFormula P
  | .var p => .var p | .bot => Z
  | .and φ ψ => .and (substBot Z φ) (substBot Z ψ)
  | .or φ ψ => .or (substBot Z φ) (substBot Z ψ)
  | .imp φ ψ => .imp (substBot Z φ) (substBot Z ψ)

private lemma substBot_posToInt {P : Type u} (Z : PosFormula P) (φ : PosFormula P) :
    substBot Z (posToInt φ) = φ := by
  induction φ with
  | var _ => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [posToInt, substBot, ih₁, ih₂]

private lemma substBot_neg_posToInt {P : Type u} (Z : PosFormula P) (φ : PosFormula P) :
    substBot Z (posToInt φ).neg = φ.imp Z := by
  rw [IntFormula.neg_def]; simp [substBot, substBot_posToInt]

private def substBot_bot_deriv {P : Type u} [DecidableEq P] {S : Finset P} {Z : PosFormula P}
    (hAtoms : ∀ p ∈ S, PosSeqDeriv .ljPlus false {Z} (.var p)) :
    ∀ χ : IntFormula P, intVars χ ⊆ S → PosSeqDeriv .ljPlus false {Z} (substBot Z χ)
  | .var p, h => hAtoms p (h (Finset.mem_singleton_self p))
  | .bot, _ => PosSeqDeriv.initFormula .ljPlus false Z ∅
  | .and a b, h => .andR _ _
      (substBot_bot_deriv hAtoms a (Finset.Subset.trans Finset.subset_union_left h))
      (substBot_bot_deriv hAtoms b (Finset.Subset.trans Finset.subset_union_right h))
  | .or a _, h => .orR1 _ _
      (substBot_bot_deriv hAtoms a (Finset.Subset.trans Finset.subset_union_left h))
  | .imp _ b, h => .impR _ _
      ((substBot_bot_deriv hAtoms b (Finset.Subset.trans Finset.subset_union_right h)).weakenOne _)

private lemma intVars_insert_mem {P : Type u} [DecidableEq P] {S : Finset P}
    {φ : IntFormula P} {Γ₀ : Finset (IntFormula P)}
    (hφ : intVars φ ⊆ S) (hΓ : ∀ θ ∈ Γ₀, intVars θ ⊆ S) :
    ∀ θ ∈ insert φ Γ₀, intVars θ ⊆ S := fun θ hθ ↦ by
  rcases Finset.mem_insert.mp hθ with rfl | hθ'; exacts [hφ, hΓ θ hθ']

private noncomputable def substBot_deriv {P : Type u} [DecidableEq P]
    {S : Finset P} {Z : PosFormula P}
    (hAtoms : ∀ p ∈ S, PosSeqDeriv .ljPlus false {Z} (.var p)) :
    ∀ {Θ : Finset (IntFormula P)} {δ : IntFormula P},
      IntSeqDeriv false Θ δ → (∀ ψ ∈ Θ, intVars ψ ⊆ S) → intVars δ ⊆ S →
      PosSeqDeriv .ljPlus false (Θ.image (substBot Z)) (substBot Z δ) :=
  let rec go {Θ : Finset (IntFormula P)} {δ : IntFormula P} :
      IntSeqDeriv false Θ δ → (∀ ψ ∈ Θ, intVars ψ ⊆ S) → intVars δ ⊆ S →
      PosSeqDeriv .ljPlus false (Θ.image (substBot Z)) (substBot Z δ)
    | .init1 p Θ₀, _, _ =>
        PosSeqDeriv.castAnt (by simp [substBot]) (.init1 p (Θ₀.image (substBot Z)))
    | .botL _ _, _, hδ => (substBot_bot_deriv hAtoms δ hδ).weaken (by
        rw [Finset.singleton_subset_iff]
        exact Finset.mem_image.mpr ⟨.bot, Finset.mem_insert_self _ _, rfl⟩)
    | .cut h _ _ _, _, _ => absurd h Bool.false_ne_true
    | .impL φ ψ d₁ d₂, hΘ, hδ =>
        have hImp := hΘ (φ.imp ψ) (Finset.mem_insert_self _ _)
        let pd₁ := go d₁ (fun θ hθ ↦ hΘ θ (Finset.mem_insert_of_mem (Finset.mem_union_left _ hθ)))
          (Finset.Subset.trans Finset.subset_union_left hImp)
        let pd₂ := PosSeqDeriv.castAnt (by rw [Finset.image_insert]) (go d₂
          (intVars_insert_mem (Finset.Subset.trans Finset.subset_union_right hImp)
            fun θ hθ ↦ hΘ θ (Finset.mem_insert_of_mem (Finset.mem_union_right _ hθ))) hδ)
        PosSeqDeriv.castAnt (by rw [Finset.image_insert, Finset.image_union]; rfl)
          (.impL (substBot Z φ) (substBot Z ψ) pd₁ pd₂)
    | .impR φ ψ d, hΘ, hδ =>
        .impR (substBot Z φ) (substBot Z ψ) (PosSeqDeriv.castAnt (by rw [Finset.image_insert])
          (go d (intVars_insert_mem (Finset.Subset.trans Finset.subset_union_left hδ) hΘ)
            (Finset.Subset.trans Finset.subset_union_right hδ)))
    | .andL φ ψ d, hΘ, hδ =>
        have hAnd := hΘ (φ.and ψ) (Finset.mem_insert_self _ _)
        PosSeqDeriv.castAnt (by rw [Finset.image_insert]; rfl) (.andL (substBot Z φ) (substBot Z ψ)
          (PosSeqDeriv.castAnt (by rw [Finset.image_insert, Finset.image_insert]) (go d
            (intVars_insert_mem (Finset.Subset.trans Finset.subset_union_left hAnd)
              (intVars_insert_mem (Finset.Subset.trans Finset.subset_union_right hAnd)
                fun θ hθ ↦ hΘ θ (Finset.mem_insert_of_mem hθ))) hδ)))
    | .andR _ _ d₁ d₂, hΘ, hδ => .andR _ _
        (go d₁ hΘ (Finset.Subset.trans Finset.subset_union_left hδ))
        (go d₂ hΘ (Finset.Subset.trans Finset.subset_union_right hδ))
    | .orL (Γ := Γ₁) φ ψ d₁ d₂, hΘ, hδ =>
        have hOr := hΘ (φ.or ψ) (Finset.mem_insert_self _ _)
        have hRest : ∀ θ ∈ Γ₁, intVars θ ⊆ S := fun θ hθ ↦ hΘ θ (Finset.mem_insert_of_mem hθ)
        PosSeqDeriv.castAnt (by rw [Finset.image_insert]; rfl) (.orL (substBot Z φ) (substBot Z ψ)
          (PosSeqDeriv.castAnt (by rw [Finset.image_insert]) (go d₁
            (intVars_insert_mem (Finset.Subset.trans Finset.subset_union_left hOr) hRest) hδ))
          (PosSeqDeriv.castAnt (by rw [Finset.image_insert]) (go d₂
            (intVars_insert_mem (Finset.Subset.trans Finset.subset_union_right hOr) hRest) hδ)))
    | .orR1 _ _ d, hΘ, hδ => .orR1 _ _ (go d hΘ (Finset.Subset.trans Finset.subset_union_left hδ))
    | .orR2 _ _ d, hΘ, hδ => .orR2 _ _ (go d hΘ (Finset.Subset.trans Finset.subset_union_right hδ))
  go

/-- Boolean completeness of cut-free $\mathrm{LJ}^+ + (\mathrm{Peirce})$ (Africk's theorem):
every classically valid positive sequent `Γ ⇒ γ` is cut-free provable in
$\mathrm{LJ}^+ + (\mathrm{Peirce})$. -/
theorem pos_completeness_ljPlusPeirce_cutFree {P : Type u} [DecidableEq P]
    {Γ : Finset (PosFormula P)} {γ : PosFormula P}
    (h : ∀ v : P → Bool, (∀ ψ ∈ Γ, ψ.evalBool v = true) → γ.evalBool v = true) :
    PosSeqCutFreeProves .ljPlusPeirce Γ γ := by
  classical
  rcases intSeqDeriv_cutFree_neg_of_evalBool h with ⟨d⟩
  rcases PosFormula.vars_nonempty γ with ⟨p₀, _⟩
  let S : Finset P := Γ.biUnion PosFormula.vars ∪ γ.vars
  let Z : PosFormula P := conjAtomsList p₀ S.toList
  have hAtoms : ∀ p ∈ S, PosSeqDeriv .ljPlus false {Z} (.var p) := fun p hp ↦
    conjAtomsList_deriv p₀ S.toList (Finset.mem_toList.mpr hp)
  have hΘ : ∀ θ ∈ insert (posToInt γ).neg (Γ.image posToInt), intVars θ ⊆ S := by
    rintro θ hθ; rcases Finset.mem_insert.mp hθ with rfl | himg
    · rw [intVars_neg, intVars_posToInt]; exact Finset.subset_union_right
    · rcases Finset.mem_image.mp himg with ⟨ψ, hψ, rfl⟩; rw [intVars_posToInt]
      exact Finset.Subset.trans (Finset.subset_biUnion_of_mem PosFormula.vars hψ)
        Finset.subset_union_left
  have pd := substBot_deriv hAtoms d hΘ (by rw [intVars_posToInt]; exact Finset.subset_union_right)
  have hAnt : (insert (posToInt γ).neg (Γ.image posToInt)).image (substBot Z) =
      insert (γ.imp Z) Γ := by
    ext x; simp only [Finset.mem_image, Finset.mem_insert]; constructor
    · rintro ⟨θ, rfl | ⟨ψ, hψ, rfl⟩, rfl⟩
      exacts [Or.inl (substBot_neg_posToInt Z γ), Or.inr (by rwa [substBot_posToInt])]
    · rintro (rfl | hx)
      exacts [⟨(posToInt γ).neg, Or.inl rfl, substBot_neg_posToInt Z γ⟩,
        ⟨posToInt x, Or.inr ⟨x, hx, rfl⟩, substBot_posToInt Z x⟩]
  exact (posSeqCutFreeProves_iff .ljPlusPeirce Γ γ).mpr ⟨.peirce rfl γ Z
    ((substBot_posToInt Z γ).rec
      (motive := fun t _ ↦ PosSeqDeriv .ljPlusPeirce false (insert (γ.imp Z) Γ) t)
      (PosSeqDeriv.castAnt hAnt pd.liftPeirce))⟩

private lemma posSeqDeriv_evalBool_sound {P : Type u} [DecidableEq P]
    {L : PosSeqSystem} {hasCut : Bool} {Γ : Finset (PosFormula P)} {γ : PosFormula P}
    (d : PosSeqDeriv L hasCut Γ γ) :
    ∀ v : P → Bool, (∀ ψ ∈ Γ, ψ.evalBool v = true) → γ.evalBool v = true := by
  induction d with
  | init1 p _ => intro v hv; exact hv (.var p) (Finset.mem_insert_self _ _)
  | cut _ _ _ _ ih₁ ih₂ =>
      intro v hv; exact ih₂ v fun ψ hψ ↦ (Finset.mem_insert.mp hψ).elim
        (fun h ↦ h ▸ ih₁ v fun a ha ↦ hv a (Finset.mem_union_left _ ha))
        (fun h ↦ hv ψ (Finset.mem_union_right _ h))
  | impL φ ψ _ _ ih₁ ih₂ =>
      intro v hv; have hImp := hv (.imp φ ψ) (Finset.mem_insert_self _ _)
      have hφ := ih₁ v fun θ hθ ↦ hv θ (Finset.mem_insert_of_mem (Finset.mem_union_left _ hθ))
      simp only [PosFormula.evalBool_imp, hφ, Bool.not_true, Bool.false_or] at hImp
      exact ih₂ v fun θ hθ ↦ (Finset.mem_insert.mp hθ).elim (fun h ↦ h ▸ hImp)
        (fun h ↦ hv θ (Finset.mem_insert_of_mem (Finset.mem_union_right _ h)))
  | impR φ _ _ ih =>
      intro v hv; simp only [PosFormula.evalBool_imp]; cases hφ : φ.evalBool v
      · simp
      · simp [ih v fun θ hθ ↦ (Finset.mem_insert.mp hθ).elim (fun h ↦ h ▸ hφ) (hv θ)]
  | andL φ ψ _ ih =>
      intro v hv; have hAnd := hv (.and φ ψ) (Finset.mem_insert_self _ _)
      simp only [PosFormula.evalBool_and, Bool.and_eq_true] at hAnd
      exact ih v fun _ hθ ↦ (Finset.mem_insert.mp hθ).elim (fun h ↦ h ▸ hAnd.1) fun hθ' ↦
        (Finset.mem_insert.mp hθ').elim (fun h ↦ h ▸ hAnd.2)
          (fun h ↦ hv _ (Finset.mem_insert_of_mem h))
  | andR _ _ _ _ ih₁ ih₂ =>
      intro v hv; simp only [PosFormula.evalBool_and, Bool.and_eq_true]; exact ⟨ih₁ v hv, ih₂ v hv⟩
  | orL φ ψ _ _ ih₁ ih₂ =>
      intro v hv; have hOr := hv (.or φ ψ) (Finset.mem_insert_self _ _)
      simp only [PosFormula.evalBool_or, Bool.or_eq_true] at hOr; rcases hOr with hφ | hψ
      · exact ih₁ v fun _ hθ ↦ (Finset.mem_insert.mp hθ).elim
          (fun h ↦ h ▸ hφ) (fun h ↦ hv _ (Finset.mem_insert_of_mem h))
      · exact ih₂ v fun _ hθ ↦ (Finset.mem_insert.mp hθ).elim
          (fun h ↦ h ▸ hψ) (fun h ↦ hv _ (Finset.mem_insert_of_mem h))
  | orR1 _ _ _ ih | orR2 _ _ _ ih => intro v hv; simp [PosFormula.evalBool_or, ih v hv]
  | peirce _ φ ψ _ ih =>
      intro v hv; cases hφ : φ.evalBool v
      · have hImp : (φ.imp ψ).evalBool v = true := by simp [PosFormula.evalBool_imp, hφ]
        have hT := ih v fun θ hθ ↦ (Finset.mem_insert.mp hθ).elim (fun h ↦ h ▸ hImp) (hv θ)
        rw [hT] at hφ; contradiction
      · rfl

/-- Cut-elimination theorem for $\mathrm{LJ}^+ + (\mathrm{Peirce})$. -/
theorem cut_elimination_ljPlusPeirce {P : Type u} [DecidableEq P]
    {Γ : Finset (PosFormula P)} {γ : PosFormula P} :
    PosSeqProves .ljPlusPeirce Γ γ ↔ PosSeqCutFreeProves .ljPlusPeirce Γ γ :=
  ⟨fun h ↦ by rcases (posSeqProves_iff .ljPlusPeirce Γ γ).mp h with ⟨d⟩
              exact pos_completeness_ljPlusPeirce_cutFree (posSeqDeriv_evalBool_sound d),
   fun h ↦ by rcases (posSeqCutFreeProves_iff .ljPlusPeirce Γ γ).mp h with ⟨d⟩
              exact (posSeqProves_iff .ljPlusPeirce Γ γ).mpr ⟨d.toWithCut⟩⟩

end AfrickCompleteness

/-! ### Gurevich–Vorob'ev–Rautenberg Embedding (`sMC ↔ LJ^+ + (Peirce)`) -/

section Embedding

private def posCastSuc {α : Type u} [DecidableEq α] {L : PosSeqSystem} {hasCut : Bool}
    {Γ : Finset (PosFormula α)} {γ₁ γ₂ : PosFormula α} (h : γ₁ = γ₂)
    (d : PosSeqDeriv L hasCut Γ γ₁) : PosSeqDeriv L hasCut Γ γ₂ := h ▸ d

/-- Forward Gurevich–Vorob'ev–Rautenberg translation of derivations from $\mathrm{sMC}$ into
$\mathrm{LJ}^+ + (\mathrm{Peirce})$, preserving cut-freeness. -/
def SeqDeriv.toPosSeqDeriv {α : Type u} [DecidableEq α] {hasCut : Bool}
    {Γ : Finset (Formula α)} {γ : Formula α} :
    SeqDeriv .sMC hasCut Γ γ →
      PosSeqDeriv .ljPlusPeirce hasCut (Γ.image Formula.fTrans) γ.fTrans
  | .init1 p Γ₀ => PosSeqDeriv.castAnt (by rw [Finset.image_insert, Formula.fTrans_var])
      (.init1 (.inl p) (Γ₀.image Formula.fTrans))
  | .init2 p Γ₀ => PosSeqDeriv.castAnt (by rw [Finset.image_insert, Formula.fTrans_cneg_var])
      (posCastSuc (Formula.fTrans_cneg_var p).symm (.init1 (.inr p) (Γ₀.image Formula.fTrans)))
  | .cut hCut φ d₁ d₂ => PosSeqDeriv.castAnt (by rw [Finset.image_union]) (.cut hCut φ.fTrans
      d₁.toPosSeqDeriv (PosSeqDeriv.castAnt (Finset.image_insert _ _ _) d₂.toPosSeqDeriv))
  | .impL φ ψ d₁ d₂ => PosSeqDeriv.castAnt
      (by rw [Finset.image_insert, Finset.image_union, Formula.fTrans_imp]) (.impL φ.fTrans ψ.fTrans
        d₁.toPosSeqDeriv (PosSeqDeriv.castAnt (Finset.image_insert _ _ _) d₂.toPosSeqDeriv))
  | .impR φ ψ d => posCastSuc (Formula.fTrans_imp φ ψ).symm (.impR φ.fTrans ψ.fTrans
      (PosSeqDeriv.castAnt (Finset.image_insert _ _ _) d.toPosSeqDeriv))
  | .andL (Γ := Γ₀) φ ψ d => PosSeqDeriv.castAnt (by rw [Finset.image_insert, Formula.fTrans_and])
      (.andL (Γ := Γ₀.image Formula.fTrans) φ.fTrans ψ.fTrans
        (PosSeqDeriv.castAnt (by rw [Finset.image_insert, Finset.image_insert]) d.toPosSeqDeriv))
  | .andR φ ψ d₁ d₂ => posCastSuc (Formula.fTrans_and φ ψ).symm
      (.andR φ.fTrans ψ.fTrans d₁.toPosSeqDeriv d₂.toPosSeqDeriv)
  | .orL (Γ := Γ₀) φ ψ d₁ d₂ => PosSeqDeriv.castAnt (by rw [Finset.image_insert, Formula.fTrans_or])
      (.orL (Γ := Γ₀.image Formula.fTrans) φ.fTrans ψ.fTrans
        (PosSeqDeriv.castAnt (Finset.image_insert _ _ _) d₁.toPosSeqDeriv)
        (PosSeqDeriv.castAnt (Finset.image_insert _ _ _) d₂.toPosSeqDeriv))
  | .orR1 φ ψ d =>
      posCastSuc (Formula.fTrans_or φ ψ).symm (.orR1 φ.fTrans ψ.fTrans d.toPosSeqDeriv)
  | .orR2 φ ψ d =>
      posCastSuc (Formula.fTrans_or φ ψ).symm (.orR2 φ.fTrans ψ.fTrans d.toPosSeqDeriv)
  | .cnegCnegL φ d => PosSeqDeriv.castAnt
      (by rw [Finset.image_insert, Finset.image_insert, Formula.fTrans_cneg_cneg]) d.toPosSeqDeriv
  | .cnegCnegR φ d => posCastSuc (Formula.fTrans_cneg_cneg φ).symm d.toPosSeqDeriv
  | .cnegImpL φ ψ d₁ d₂ => PosSeqDeriv.castAnt
      (by rw [Finset.image_insert, Finset.image_union, Formula.fTrans_cneg_imp])
      (.impL φ.fTrans ψ.cneg.fTrans d₁.toPosSeqDeriv
        (PosSeqDeriv.castAnt (Finset.image_insert _ _ _) d₂.toPosSeqDeriv))
  | .cnegImpR φ ψ d => posCastSuc (Formula.fTrans_cneg_imp φ ψ).symm (.impR φ.fTrans ψ.cneg.fTrans
      (PosSeqDeriv.castAnt (Finset.image_insert _ _ _) d.toPosSeqDeriv))
  | .cnegAndL (Γ := Γ₀) φ ψ d₁ d₂ => PosSeqDeriv.castAnt
      (by rw [Finset.image_insert, Formula.fTrans_cneg_and]) (.orL (Γ := Γ₀.image Formula.fTrans)
        φ.cneg.fTrans ψ.cneg.fTrans (PosSeqDeriv.castAnt (Finset.image_insert _ _ _)
          d₁.toPosSeqDeriv) (PosSeqDeriv.castAnt (Finset.image_insert _ _ _) d₂.toPosSeqDeriv))
  | .cnegAndR1 φ ψ d => posCastSuc (Formula.fTrans_cneg_and φ ψ).symm
      (.orR1 φ.cneg.fTrans ψ.cneg.fTrans d.toPosSeqDeriv)
  | .cnegAndR2 φ ψ d => posCastSuc (Formula.fTrans_cneg_and φ ψ).symm
      (.orR2 φ.cneg.fTrans ψ.cneg.fTrans d.toPosSeqDeriv)
  | .cnegOrL (Γ := Γ₀) φ ψ d => PosSeqDeriv.castAnt
      (by rw [Finset.image_insert, Formula.fTrans_cneg_or]) (.andL (Γ := Γ₀.image Formula.fTrans)
        φ.cneg.fTrans ψ.cneg.fTrans (PosSeqDeriv.castAnt (by rw [Finset.image_insert,
          Finset.image_insert]) d.toPosSeqDeriv))
  | .cnegOrR φ ψ d₁ d₂ => posCastSuc (Formula.fTrans_cneg_or φ ψ).symm
      (.andR φ.cneg.fTrans ψ.cneg.fTrans d₁.toPosSeqDeriv d₂.toPosSeqDeriv)
  | .exMiddle hEM _ _ _ => absurd hEM (by simp [SeqSystem.hasExMiddle_sMC])
  | .peirce _ φ ψ d => .peirce rfl φ.fTrans ψ.fTrans
      (PosSeqDeriv.castAnt (by rw [Finset.image_insert, Formula.fTrans_imp]) d.toPosSeqDeriv)
  | .gExMiddle hGEM _ _ _ _ => absurd hGEM (by simp [SeqSystem.hasGExMiddle_sMC])

private def normPair {α : Type u} : Formula α → Formula α × Formula α
  | .var p => (.var p, .cneg (.var p))
  | .and φ ψ => let p := normPair φ; let q := normPair ψ; (.and p.1 q.1, .or p.2 q.2)
  | .or φ ψ => let p := normPair φ; let q := normPair ψ; (.or p.1 q.1, .and p.2 q.2)
  | .imp φ ψ => let p := normPair φ; let q := normPair ψ; (.imp p.1 q.1, .imp p.1 q.2)
  | .cneg φ => let p := normPair φ; (p.2, p.1)

private def isNNF {α : Type u} : Formula α → Bool
  | .var _ | .cneg (.var _) => true
  | .and φ ψ | .or φ ψ | .imp φ ψ => isNNF φ && isNNF ψ
  | .cneg _ => false

private lemma isNNF_normPair {α : Type u} (φ : Formula α) :
    isNNF (normPair φ).1 = true ∧ isNNF (normPair φ).2 = true := by
  induction φ with
  | var _ => simp [normPair, isNNF]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [normPair, isNNF, ih₁.1, ih₁.2, ih₂.1, ih₂.2]
  | imp _ _ ih₁ ih₂ => simp [normPair, isNNF, ih₁.1, ih₂.1, ih₂.2]
  | cneg _ ih => exact ⟨ih.2, ih.1⟩

private lemma fTrans_normPair {α : Type u} (φ : Formula α) :
    (normPair φ).1.fTrans = φ.fTrans ∧ (normPair φ).2.fTrans = φ.cneg.fTrans := by
  induction φ with
  | var _ => simp [normPair]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [normPair, ih₁.1, ih₁.2, ih₂.1, ih₂.2]
  | imp _ _ ih₁ ih₂ => simp [normPair, ih₁.1, ih₂.1, ih₂.2]
  | cneg _ ih => exact ⟨ih.2, by rw [normPair, Formula.fTrans_cneg_cneg]; exact ih.1⟩

private lemma eq_of_isNNF_fTrans_eq {α : Type u} :
    ∀ {φ γ : Formula α}, isNNF φ = true → isNNF γ = true → φ.fTrans = γ.fTrans → φ = γ
  | .var _, .var _, _, _, h => by
      simp only [Formula.fTrans_var, PosFormula.var.injEq, Sum.inl.injEq] at h; rw [h]
  | .cneg (.var _), .cneg (.var _), _, _, h => by
      simp only [Formula.fTrans_cneg_var, PosFormula.var.injEq, Sum.inr.injEq] at h; rw [h]
  | .and _ _, .and _ _, hφ, hγ, h => by
      simp only [isNNF, Bool.and_eq_true] at hφ hγ
      simp only [Formula.fTrans_and, PosFormula.and.injEq] at h
      rw [eq_of_isNNF_fTrans_eq hφ.1 hγ.1 h.1, eq_of_isNNF_fTrans_eq hφ.2 hγ.2 h.2]
  | .or _ _, .or _ _, hφ, hγ, h => by
      simp only [isNNF, Bool.and_eq_true] at hφ hγ
      simp only [Formula.fTrans_or, PosFormula.or.injEq] at h
      rw [eq_of_isNNF_fTrans_eq hφ.1 hγ.1 h.1, eq_of_isNNF_fTrans_eq hφ.2 hγ.2 h.2]
  | .imp _ _, .imp _ _, hφ, hγ, h => by
      simp only [isNNF, Bool.and_eq_true] at hφ hγ
      simp only [Formula.fTrans_imp, PosFormula.imp.injEq] at h
      rw [eq_of_isNNF_fTrans_eq hφ.1 hγ.1 h.1, eq_of_isNNF_fTrans_eq hφ.2 hγ.2 h.2]
  | .var _, .cneg (.var _), _, _, h | .cneg (.var _), .var _, _, _, h
  | .var _, .and _ _, _, _, h | .var _, .or _ _, _, _, h | .var _, .imp _ _, _, _, h
  | .cneg (.var _), .and _ _, _, _, h | .cneg (.var _), .or _ _, _, _, h
  | .cneg (.var _), .imp _ _, _, _, h | .and _ _, .var _, _, _, h
  | .and _ _, .cneg (.var _), _, _, h | .and _ _, .or _ _, _, _, h | .and _ _, .imp _ _, _, _, h
  | .or _ _, .var _, _, _, h | .or _ _, .cneg (.var _), _, _, h | .or _ _, .and _ _, _, _, h
  | .or _ _, .imp _ _, _, _, h | .imp _ _, .var _, _, _, h | .imp _ _, .cneg (.var _), _, _, h
  | .imp _ _, .and _ _, _, _, h | .imp _ _, .or _ _, _, _, h => by simp at h
  | .cneg (.cneg _), _, hφ, _, _ | .cneg (.and _ _), _, hφ, _, _
  | .cneg (.or _ _), _, hφ, _, _ | .cneg (.imp _ _), _, hφ, _, _ => by simp [isNNF] at hφ
  | _, .cneg (.cneg _), _, hγ, _ | _, .cneg (.and _ _), _, hγ, _
  | _, .cneg (.or _ _), _, hγ, _ | _, .cneg (.imp _ _), _, hγ, _ => by simp [isNNF] at hγ

private noncomputable def seq_to_norm_pair {α : Type u} [DecidableEq α] :
    ∀ (φ : Formula α),
      (SeqDeriv .sC false {φ} (normPair φ).1 × SeqDeriv .sC false {(normPair φ).1} φ) ×
      (SeqDeriv .sC false {φ.cneg} (normPair φ).2 × SeqDeriv .sC false {(normPair φ).2} φ.cneg)
  | .var p => ((.init1 p ∅, .init1 p ∅), (.init2 p ∅, .init2 p ∅))
  | .and a b => let pa := seq_to_norm_pair a; let pb := seq_to_norm_pair b
      ((.andR _ _ (.andL (Γ := ∅) a b (pa.1.1.weaken (by simp)))
          (.andL (Γ := ∅) a b (pb.1.1.weaken (by simp))),
        .andR a b (.andL (Γ := ∅) (normPair a).1 (normPair b).1 (pa.1.2.weaken (by simp)))
          (.andL (Γ := ∅) (normPair a).1 (normPair b).1 (pb.1.2.weaken (by simp)))),
       (.cnegAndL (Γ := ∅) a b (.orR1 (normPair a).2 (normPair b).2 pa.2.1)
          (.orR2 (normPair a).2 (normPair b).2 pb.2.1),
        .orL (Γ := ∅) (normPair a).2 (normPair b).2 (.cnegAndR1 a b pa.2.2)
          (.cnegAndR2 a b pb.2.2)))
  | .or a b => let pa := seq_to_norm_pair a; let pb := seq_to_norm_pair b
      ((.orL (Γ := ∅) a b (.orR1 (normPair a).1 (normPair b).1 pa.1.1)
          (.orR2 (normPair a).1 (normPair b).1 pb.1.1),
        .orL (Γ := ∅) (normPair a).1 (normPair b).1 (.orR1 a b pa.1.2) (.orR2 a b pb.1.2)),
       (.andR _ _ (.cnegOrL (Γ := ∅) a b (pa.2.1.weaken (by simp)))
          (.cnegOrL (Γ := ∅) a b (pb.2.1.weaken (by simp))),
        .cnegOrR a b (.andL (Γ := ∅) (normPair a).2 (normPair b).2 (pa.2.2.weaken (by simp)))
          (.andL (Γ := ∅) (normPair a).2 (normPair b).2 (pb.2.2.weaken (by simp)))))
  | .imp a b => let pa := seq_to_norm_pair a; let pb := seq_to_norm_pair b
      ((.impR (Γ := {a.imp b}) (normPair a).1 (normPair b).1
          (SeqDeriv.castAnt (by ext x; simp; tauto) (.impL (Δ := ∅) a b pa.1.2 pb.1.1)),
        .impR (Γ := {(normPair a).1.imp (normPair b).1}) a b (SeqDeriv.castAnt
          (by ext x; simp; tauto) (.impL (Δ := ∅) (normPair a).1 (normPair b).1 pa.1.1 pb.1.2))),
       (.impR (Γ := {(a.imp b).cneg}) (normPair a).1 (normPair b).2
          (SeqDeriv.castAnt (by ext x; simp; tauto) (.cnegImpL (Δ := ∅) a b pa.1.2 pb.2.1)),
        .cnegImpR (Γ := {(normPair a).1.imp (normPair b).2}) a b (SeqDeriv.castAnt
          (by ext x; simp; tauto) (.impL (Δ := ∅) (normPair a).1 (normPair b).2 pa.1.1 pb.2.2))))
  | .cneg a => let pa := seq_to_norm_pair a
      ((pa.2.1, pa.2.2), (.cnegCnegL (Γ := ∅) a pa.1.1, .cnegCnegR a pa.1.2))

private noncomputable def seq_of_fTrans_eq {α : Type u} [DecidableEq α]
    {φ γ : Formula α} (h : φ.fTrans = γ.fTrans) : SeqDeriv .sC false {φ} γ :=
  have hNorm : (normPair φ).1 = (normPair γ).1 :=
    eq_of_isNNF_fTrans_eq (isNNF_normPair φ).1 (isNNF_normPair γ).1
      (by rw [(fTrans_normPair φ).1, (fTrans_normPair γ).1, h])
  let d₁ := (seq_to_norm_pair φ).1.1
  let d₂ : SeqDeriv .sC false {(normPair φ).1} γ := hNorm ▸ (seq_to_norm_pair γ).1.2
  (SeqDeriv.cutOfNoPeirce SeqSystem.hasPeirce_sC d₁
    (SeqDeriv.castAnt (Γ₂ := insert (normPair φ).1 ∅) (by rfl) d₂)).weaken (by simp)

private def applyImpR {α : Type u} [DecidableEq α] {hasCut : Bool}
    {Γ : Finset (Formula α)} {χ₁ χ₂ : PosFormula (α ⊕ α)} : ∀ (γ : Formula α),
    γ.fTrans = χ₁.imp χ₂ → (∀ (a b : Formula α), a.fTrans = χ₁ → b.fTrans = χ₂ →
      SeqDeriv .sMC hasCut (insert a Γ) b) → SeqDeriv .sMC hasCut Γ γ
  | .imp a b, h, k => by
      rw [Formula.fTrans_imp] at h
      exact .impR a b (k a b (PosFormula.imp.inj h).1 (PosFormula.imp.inj h).2)
  | .cneg (.imp a b), h, k => by
      rw [Formula.fTrans_cneg_imp] at h
      exact .cnegImpR a b (k a (.cneg b) (PosFormula.imp.inj h).1 (PosFormula.imp.inj h).2)
  | .cneg (.cneg γ'), h, k => .cnegCnegR γ' (applyImpR γ' (Formula.fTrans_cneg_cneg γ' ▸ h) k)
  | .var _, h, _ | .and _ _, h, _ | .or _ _, h, _ | .cneg (.var _), h, _
  | .cneg (.and _ _), h, _ | .cneg (.or _ _), h, _ => False.elim (by simp at h)

private def applyAndR {α : Type u} [DecidableEq α] {hasCut : Bool}
    {Γ : Finset (Formula α)} {χ₁ χ₂ : PosFormula (α ⊕ α)} : ∀ (γ : Formula α),
    γ.fTrans = χ₁.and χ₂ → (∀ (a b : Formula α), a.fTrans = χ₁ → b.fTrans = χ₂ →
      SeqDeriv .sMC hasCut Γ a × SeqDeriv .sMC hasCut Γ b) → SeqDeriv .sMC hasCut Γ γ
  | .and a b, h, k => by
      rw [Formula.fTrans_and] at h
      let p := k a b (PosFormula.and.inj h).1 (PosFormula.and.inj h).2; exact .andR a b p.1 p.2
  | .cneg (.or a b), h, k => by
      rw [Formula.fTrans_cneg_or] at h
      let p := k (.cneg a) (.cneg b) (PosFormula.and.inj h).1 (PosFormula.and.inj h).2
      exact .cnegOrR a b p.1 p.2
  | .cneg (.cneg γ'), h, k => .cnegCnegR γ' (applyAndR γ' (Formula.fTrans_cneg_cneg γ' ▸ h) k)
  | .var _, h, _ | .or _ _, h, _ | .imp _ _, h, _ | .cneg (.var _), h, _
  | .cneg (.and _ _), h, _ | .cneg (.imp _ _), h, _ => False.elim (by simp at h)

private def applyOrR1 {α : Type u} [DecidableEq α] {hasCut : Bool}
    {Γ : Finset (Formula α)} {χ₁ χ₂ : PosFormula (α ⊕ α)} : ∀ (γ : Formula α),
    γ.fTrans = χ₁.or χ₂ → (∀ (a : Formula α), a.fTrans = χ₁ → SeqDeriv .sMC hasCut Γ a) →
    SeqDeriv .sMC hasCut Γ γ
  | .or a b, h, k => by rw [Formula.fTrans_or] at h; exact .orR1 a b (k a (PosFormula.or.inj h).1)
  | .cneg (.and a b), h, k => by
      rw [Formula.fTrans_cneg_and] at h; exact .cnegAndR1 a b (k (.cneg a) (PosFormula.or.inj h).1)
  | .cneg (.cneg γ'), h, k => .cnegCnegR γ' (applyOrR1 γ' (Formula.fTrans_cneg_cneg γ' ▸ h) k)
  | .var _, h, _ | .and _ _, h, _ | .imp _ _, h, _ | .cneg (.var _), h, _
  | .cneg (.or _ _), h, _ | .cneg (.imp _ _), h, _ => False.elim (by simp at h)

private def applyOrR2 {α : Type u} [DecidableEq α] {hasCut : Bool}
    {Γ : Finset (Formula α)} {χ₁ χ₂ : PosFormula (α ⊕ α)} : ∀ (γ : Formula α),
    γ.fTrans = χ₁.or χ₂ → (∀ (b : Formula α), b.fTrans = χ₂ → SeqDeriv .sMC hasCut Γ b) →
    SeqDeriv .sMC hasCut Γ γ
  | .or a b, h, k => by rw [Formula.fTrans_or] at h; exact .orR2 a b (k b (PosFormula.or.inj h).2)
  | .cneg (.and a b), h, k => by
      rw [Formula.fTrans_cneg_and] at h; exact .cnegAndR2 a b (k (.cneg b) (PosFormula.or.inj h).2)
  | .cneg (.cneg γ'), h, k => .cnegCnegR γ' (applyOrR2 γ' (Formula.fTrans_cneg_cneg γ' ▸ h) k)
  | .var _, h, _ | .and _ _, h, _ | .imp _ _, h, _ | .cneg (.var _), h, _
  | .cneg (.or _ _), h, _ | .cneg (.imp _ _), h, _ => False.elim (by simp at h)

private def applyImpL {α : Type u} [DecidableEq α] {hasCut : Bool}
    {Γ₁ Γ₂ : Finset (Formula α)} {γ : Formula α} {χ₁ χ₂ : PosFormula (α ⊕ α)} :
    ∀ (θ : Formula α), θ.fTrans = χ₁.imp χ₂ → (∀ (a b : Formula α), a.fTrans = χ₁ →
      b.fTrans = χ₂ → SeqDeriv .sMC hasCut Γ₁ a × SeqDeriv .sMC hasCut (insert b Γ₂) γ) →
    SeqDeriv .sMC hasCut (insert θ (Γ₁ ∪ Γ₂)) γ
  | .imp a b, h, k => by
      rw [Formula.fTrans_imp] at h
      let p := k a b (PosFormula.imp.inj h).1 (PosFormula.imp.inj h).2; exact .impL a b p.1 p.2
  | .cneg (.imp a b), h, k => by
      rw [Formula.fTrans_cneg_imp] at h
      let p := k a (.cneg b) (PosFormula.imp.inj h).1 (PosFormula.imp.inj h).2
      exact .cnegImpL a b p.1 p.2
  | .cneg (.cneg θ'), h, k => .cnegCnegL θ' (applyImpL θ' (Formula.fTrans_cneg_cneg θ' ▸ h) k)
  | .var _, h, _ | .and _ _, h, _ | .or _ _, h, _ | .cneg (.var _), h, _
  | .cneg (.and _ _), h, _ | .cneg (.or _ _), h, _ => False.elim (by simp at h)

private def applyAndL {α : Type u} [DecidableEq α] {hasCut : Bool}
    {Γ₀ : Finset (Formula α)} {γ : Formula α} {χ₁ χ₂ : PosFormula (α ⊕ α)} :
    ∀ (θ : Formula α), θ.fTrans = χ₁.and χ₂ → (∀ (a b : Formula α), a.fTrans = χ₁ →
      b.fTrans = χ₂ → SeqDeriv .sMC hasCut (insert a (insert b Γ₀)) γ) →
    SeqDeriv .sMC hasCut (insert θ Γ₀) γ
  | .and a b, h, k => by
      rw [Formula.fTrans_and] at h
      exact .andL a b (k a b (PosFormula.and.inj h).1 (PosFormula.and.inj h).2)
  | .cneg (.or a b), h, k => by
      rw [Formula.fTrans_cneg_or] at h
      exact .cnegOrL a b (k (.cneg a) (.cneg b) (PosFormula.and.inj h).1 (PosFormula.and.inj h).2)
  | .cneg (.cneg θ'), h, k => .cnegCnegL θ' (applyAndL θ' (Formula.fTrans_cneg_cneg θ' ▸ h) k)
  | .var _, h, _ | .or _ _, h, _ | .imp _ _, h, _ | .cneg (.var _), h, _
  | .cneg (.and _ _), h, _ | .cneg (.imp _ _), h, _ => False.elim (by simp at h)

private def applyOrL {α : Type u} [DecidableEq α] {hasCut : Bool}
    {Γ₀ : Finset (Formula α)} {γ : Formula α} {χ₁ χ₂ : PosFormula (α ⊕ α)} :
    ∀ (θ : Formula α), θ.fTrans = χ₁.or χ₂ → (∀ (a b : Formula α), a.fTrans = χ₁ →
      b.fTrans = χ₂ → SeqDeriv .sMC hasCut (insert a Γ₀) γ ×
        SeqDeriv .sMC hasCut (insert b Γ₀) γ) → SeqDeriv .sMC hasCut (insert θ Γ₀) γ
  | .or a b, h, k => by
      rw [Formula.fTrans_or] at h
      let p := k a b (PosFormula.or.inj h).1 (PosFormula.or.inj h).2; exact .orL a b p.1 p.2
  | .cneg (.and a b), h, k => by
      rw [Formula.fTrans_cneg_and] at h
      let p := k (.cneg a) (.cneg b) (PosFormula.or.inj h).1 (PosFormula.or.inj h).2
      exact .cnegAndL a b p.1 p.2
  | .cneg (.cneg θ'), h, k => .cnegCnegL θ' (applyOrL θ' (Formula.fTrans_cneg_cneg θ' ▸ h) k)
  | .var _, h, _ | .and _ _, h, _ | .imp _ _, h, _ | .cneg (.var _), h, _
  | .cneg (.or _ _), h, _ | .cneg (.imp _ _), h, _ => False.elim (by simp at h)

private lemma filter_image_eq_of_subset {α : Type u} [DecidableEq α]
    {Γ : Finset (Formula α)} {Δ : Finset (PosFormula (α ⊕ α))}
    (hsub : Δ ⊆ Γ.image Formula.fTrans) :
    (Γ.filter (·.fTrans ∈ Δ)).image Formula.fTrans = Δ := by
  ext y; simp only [Finset.mem_image, Finset.mem_filter]; constructor
  · rintro ⟨x, ⟨_, hxy⟩, rfl⟩; exact hxy
  · intro hy; rcases Finset.mem_image.mp (hsub hy) with ⟨x, hx, rfl⟩; exact ⟨x, ⟨hx, hy⟩, rfl⟩

private noncomputable def choosePreimage {α : Type u} [DecidableEq α] {Γ : Finset (Formula α)}
    {Δ : Finset (PosFormula (α ⊕ α))} {φ : PosFormula (α ⊕ α)}
    (hΔ : insert φ Δ = Γ.image Formula.fTrans) : { θ : Formula α // θ ∈ Γ ∧ θ.fTrans = φ } :=
  Classical.indefiniteDescription _ (Finset.mem_image.mp (hΔ ▸ Finset.mem_insert_self _ _))

/-- Backward Gurevich–Vorob'ev–Rautenberg translation: any derivation in
$\mathrm{LJ}^+ + (\mathrm{Peirce})$ of `Γ.image fTrans ⇒ γ.fTrans` lifts back to a derivation
in $\mathrm{sMC}$ of `Γ ⇒ γ`, preserving cut-freeness (`hasCut`). -/
noncomputable def PosSeqDeriv.toMCSeqDeriv {α : Type u} [DecidableEq α] {hasCut : Bool}
    {Δ : Finset (PosFormula (α ⊕ α))} {χ : PosFormula (α ⊕ α)}
    (d : PosSeqDeriv .ljPlusPeirce hasCut Δ χ) :
    ∀ (Γ : Finset (Formula α)) (γ : Formula α),
      Δ = Γ.image Formula.fTrans → χ = γ.fTrans → SeqDeriv .sMC hasCut Γ γ := by
  induction d with
  | init1 p _ =>
      intro Γ γ hΔ hχ
      rcases choosePreimage hΔ with ⟨θ, hθΓ, hθeq⟩
      have d₁ : SeqDeriv .sMC false {θ} γ := (seq_of_fTrans_eq (hθeq.trans hχ)).lift
        (fun h ↦ by simp at h) (fun h ↦ by simp at h) (fun h ↦ by simp at h)
      cases hasCut
      · exact d₁.weaken (Finset.singleton_subset_iff.mpr hθΓ)
      · exact d₁.toWithCut.weaken (Finset.singleton_subset_iff.mpr hθΓ)
  | @cut hCut φ Δ₁ Δ₂ _ _ _ ih₁ ih₂ =>
      intro Γ γ hΔ hχ
      have hSub₁ : Δ₁ ⊆ Γ.image Formula.fTrans := hΔ ▸ Finset.subset_union_left
      have hSub₂ : Δ₂ ⊆ Γ.image Formula.fTrans := hΔ ▸ Finset.subset_union_right
      let a := Formula.ofPosDoubled φ; have ha : a.fTrans = φ := Formula.fTrans_ofPosDoubled φ
      exact (SeqDeriv.cut hCut a
        (ih₁ (Γ.filter (·.fTrans ∈ Δ₁)) a (filter_image_eq_of_subset hSub₁).symm ha.symm)
        (ih₂ (insert a (Γ.filter (·.fTrans ∈ Δ₂))) γ
          (by rw [Finset.image_insert, ha, filter_image_eq_of_subset hSub₂]) hχ)).weaken
        (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  | @impL φ ψ Δ₁ Δ₂ _ _ _ ih₁ ih₂ =>
      intro Γ γ hΔ hχ
      rcases choosePreimage hΔ with ⟨θ, hθΓ, hθeq⟩
      have hSub₁ : Δ₁ ⊆ Γ.image Formula.fTrans :=
        fun x hx ↦ hΔ ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
      have hSub₂ : Δ₂ ⊆ Γ.image Formula.fTrans :=
        fun x hx ↦ hΔ ▸ Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)
      let Γ₁ := Γ.filter (·.fTrans ∈ Δ₁); let Γ₂ := Γ.filter (·.fTrans ∈ Δ₂)
      refine (applyImpL (Γ₁ := Γ₁) (Γ₂ := Γ₂) (γ := γ) θ hθeq fun a b ha hb ↦ ?_).weaken
        (Finset.insert_subset hθΓ (Finset.union_subset (Finset.filter_subset _ _)
          (Finset.filter_subset _ _)))
      exact (ih₁ Γ₁ a (filter_image_eq_of_subset hSub₁).symm ha.symm,
        ih₂ (insert b Γ₂) γ (by rw [Finset.image_insert, hb, filter_image_eq_of_subset hSub₂]) hχ)
  | impR _ _ _ ih =>
      intro Γ γ hΔ hχ
      exact applyImpR γ hχ.symm fun a b ha hb ↦
        ih (insert a Γ) b (by rw [Finset.image_insert, ha, hΔ]) hb.symm
  | @andL φ ψ Δ₀ _ _ ih =>
      intro Γ γ hΔ hχ
      rcases choosePreimage hΔ with ⟨θ, hθΓ, hθeq⟩
      have hSub : Δ₀ ⊆ Γ.image Formula.fTrans := fun x hx ↦ hΔ ▸ Finset.mem_insert_of_mem hx
      let Γ₀ := Γ.filter (·.fTrans ∈ Δ₀)
      refine (applyAndL (Γ₀ := Γ₀) (γ := γ) θ hθeq fun a b ha hb ↦ ?_).weaken
        (Finset.insert_subset hθΓ (Finset.filter_subset _ _))
      exact ih (insert a (insert b Γ₀)) γ (by
        rw [Finset.image_insert, Finset.image_insert, ha, hb, filter_image_eq_of_subset hSub]) hχ
  | andR _ _ _ _ ih₁ ih₂ =>
      intro Γ γ hΔ hχ
      exact applyAndR γ hχ.symm fun a b ha hb ↦ (ih₁ Γ a hΔ ha.symm, ih₂ Γ b hΔ hb.symm)
  | @orL φ ψ Δ₀ _ _ _ ih₁ ih₂ =>
      intro Γ γ hΔ hχ
      rcases choosePreimage hΔ with ⟨θ, hθΓ, hθeq⟩
      have hSub : Δ₀ ⊆ Γ.image Formula.fTrans := fun x hx ↦ hΔ ▸ Finset.mem_insert_of_mem hx
      let Γ₀ := Γ.filter (·.fTrans ∈ Δ₀)
      refine (applyOrL (Γ₀ := Γ₀) (γ := γ) θ hθeq fun a b ha hb ↦ ?_).weaken
        (Finset.insert_subset hθΓ (Finset.filter_subset _ _))
      exact (ih₁ (insert a Γ₀) γ (by rw [Finset.image_insert, ha, filter_image_eq_of_subset hSub])
          hχ,
        ih₂ (insert b Γ₀) γ (by rw [Finset.image_insert, hb, filter_image_eq_of_subset hSub]) hχ)
  | orR1 _ _ _ ih => intro Γ γ hΔ hχ; exact applyOrR1 γ hχ.symm fun a ha ↦ ih Γ a hΔ ha.symm
  | orR2 _ _ _ ih => intro Γ γ hΔ hχ; exact applyOrR2 γ hχ.symm fun b hb ↦ ih Γ b hΔ hb.symm
  | peirce _ _ ψ _ ih =>
      intro Γ γ hΔ hχ
      let ψ₀ := Formula.ofPosDoubled ψ; have hψ₀ : ψ₀.fTrans = ψ := Formula.fTrans_ofPosDoubled ψ
      refine .peirce rfl γ ψ₀ (ih (insert (γ.imp ψ₀) Γ) γ ?_ hχ)
      rw [Finset.image_insert, Formula.fTrans_imp, hψ₀, ← hχ, hΔ]

/-- Faithful embedding of $\mathrm{sMC}$ into $\mathrm{LJ}^+ + (\mathrm{Peirce})$ (with cut). -/
theorem embedding_sMC {α : Type u} [DecidableEq α]
    {Γ : Finset (Formula α)} {γ : Formula α} :
    SeqProves .sMC Γ γ ↔ PosSeqProves .ljPlusPeirce (Γ.image Formula.fTrans) γ.fTrans :=
  ⟨fun h ↦ by rcases (seqProves_iff .sMC Γ γ).mp h with ⟨d⟩
              exact (posSeqProves_iff .ljPlusPeirce _ _).mpr ⟨d.toPosSeqDeriv⟩,
   fun h ↦ by rcases (posSeqProves_iff .ljPlusPeirce _ _).mp h with ⟨d⟩
              exact (seqProves_iff .sMC Γ γ).mpr ⟨d.toMCSeqDeriv Γ γ rfl rfl⟩⟩

/-- Cut-free faithful embedding of $\mathrm{sMC}$ into $\mathrm{LJ}^+ + (\mathrm{Peirce})$. -/
theorem embedding_sMC_cutFree {α : Type u} [DecidableEq α]
    {Γ : Finset (Formula α)} {γ : Formula α} :
    SeqCutFreeProves .sMC Γ γ ↔
      PosSeqCutFreeProves .ljPlusPeirce (Γ.image Formula.fTrans) γ.fTrans :=
  ⟨fun h ↦ by rcases (seqCutFreeProves_iff .sMC Γ γ).mp h with ⟨d⟩
              exact (posSeqCutFreeProves_iff .ljPlusPeirce _ _).mpr ⟨d.toPosSeqDeriv⟩,
   fun h ↦ by rcases (posSeqCutFreeProves_iff .ljPlusPeirce _ _).mp h with ⟨d⟩
              exact (seqCutFreeProves_iff .sMC Γ γ).mpr ⟨d.toMCSeqDeriv Γ γ rfl rfl⟩⟩

end Embedding

/-! ### Cut-Elimination for `sMC` and `sCN`, Equivalence with `sMC*`/`sCN*`, and Separation -/

section MainResults

/-- Cut-elimination theorem for the material connexive sequent calculus $\mathrm{sMC}$. -/
theorem cut_elimination_sMC {α : Type u} [DecidableEq α]
    {Γ : Finset (Formula α)} {γ : Formula α} :
    SeqProves .sMC Γ γ ↔ SeqCutFreeProves .sMC Γ γ :=
  embedding_sMC.trans (cut_elimination_ljPlusPeirce.trans embedding_sMC_cutFree.symm)

private def formulaVars {α : Type u} [DecidableEq α] : Formula α → Finset α
  | .var p => {p}
  | .cneg φ => formulaVars φ
  | .and φ ψ | .or φ ψ | .imp φ ψ => formulaVars φ ∪ formulaVars ψ

private lemma evalBool_fTrans_congr_pair {α : Type u} [DecidableEq α]
    (v₁ v₂ : α ⊕ α → Bool) (φ : Formula α)
    (h : ∀ p ∈ formulaVars φ, v₁ (.inl p) = v₂ (.inl p) ∧ v₁ (.inr p) = v₂ (.inr p)) :
    φ.fTrans.evalBool v₁ = φ.fTrans.evalBool v₂ ∧
    φ.cneg.fTrans.evalBool v₁ = φ.cneg.fTrans.evalBool v₂ := by
  induction φ with
  | var p => have hp := h p (Finset.mem_singleton_self p); simp [hp.1, hp.2]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
      have h₁ := ih₁ (fun p hp ↦ h p (Finset.mem_union_left _ hp))
      have h₂ := ih₂ (fun p hp ↦ h p (Finset.mem_union_right _ hp)); simp [h₁.1, h₁.2, h₂.1, h₂.2]
  | imp _ _ ih₁ ih₂ =>
      have h₁ := ih₁ (fun p hp ↦ h p (Finset.mem_union_left _ hp))
      have h₂ := ih₂ (fun p hp ↦ h p (Finset.mem_union_right _ hp)); simp [h₁.1, h₂.1, h₂.2]
  | cneg _ ih => have ha := ih h; exact ⟨ha.2, by simp [ha.1]⟩

private def evalH {α : Type u} {H : Type*} [HeytingAlgebra H]
    (v : α ⊕ α → H) (φ : Formula α) : H := (posToInt φ.fTrans).eval v

private lemma evalH_cneg_or_top {α : Type u} {H : Type*} [HeytingAlgebra H]
    {v : α ⊕ α → H} (hv : ∀ p : α, v (.inl p) = ⊤ ∨ v (.inr p) = ⊤) (φ : Formula α) :
    evalH v φ = ⊤ ∨ evalH v φ.cneg = ⊤ := by
  induction φ with
  | var p => simpa [evalH, posToInt] using hv p
  | and _ _ iha ihb =>
      simp only [evalH, Formula.fTrans_and, Formula.fTrans_cneg_and, posToInt,
        IntFormula.eval_and, IntFormula.eval_or] at iha ihb ⊢
      rcases iha with ha | ha' <;> rcases ihb with hb | hb'
      exacts [Or.inl (by simp [ha, hb]), Or.inr (by simp [hb']),
        Or.inr (by simp [ha']), Or.inr (by simp [ha'])]
  | or _ _ iha ihb =>
      simp only [evalH, Formula.fTrans_or, Formula.fTrans_cneg_or, posToInt,
        IntFormula.eval_or, IntFormula.eval_and] at iha ihb ⊢
      rcases iha with ha | ha' <;> rcases ihb with hb | hb'
      exacts [Or.inl (by simp [ha]), Or.inl (by simp [ha]),
        Or.inl (by simp [hb]), Or.inr (by simp [ha', hb'])]
  | imp _ _ _ ihb =>
      simp only [evalH, Formula.fTrans_imp, Formula.fTrans_cneg_imp, posToInt,
        IntFormula.eval_imp] at ihb ⊢
      rcases ihb with hb | hb'; exacts [Or.inl (by simp [hb]), Or.inr (by simp [hb'])]
  | cneg _ ih => simp only [evalH, Formula.fTrans_cneg_cneg] at ih ⊢; exact ih.symm

private lemma le_evalH_insert {α : Type u} [DecidableEq α] {H : Type*} [HeytingAlgebra H]
    {v : α ⊕ α → H} {x : H} {φ : Formula α} {Γ : Finset (Formula α)} (hφ : x ≤ evalH v φ)
    (hΓ : ∀ θ ∈ Γ, x ≤ evalH v θ) : ∀ θ ∈ insert φ Γ, x ≤ evalH v θ := fun _ hθ ↦
  (Finset.mem_insert.mp hθ).elim (fun h ↦ h ▸ hφ) (hΓ _)

private lemma seqDeriv_heyting_sound {α : Type u} [DecidableEq α] {L : SeqSystem}
    {hasCut : Bool} {Γ : Finset (Formula α)} {γ : Formula α} (d : SeqDeriv L hasCut Γ γ)
    {H : Type*} [HeytingAlgebra H] (v : α ⊕ α → H)
    (hEM : L.hasExMiddle = true → ∀ p : α, v (.inl p) = ⊤ ∨ v (.inr p) = ⊤)
    (hP : L.hasPeirce = true → ∀ a b : H, ((a ⇨ b) ⇨ a) ≤ a)
    (hG : L.hasGExMiddle = true → ∀ a b : H, (a ⇨ b) ⊔ a = ⊤) :
    ∀ x : H, (∀ ψ ∈ Γ, x ≤ evalH v ψ) → x ≤ evalH v γ := by
  induction d with
  | init1 p _ => intro x hΓ; exact hΓ (.var p) (Finset.mem_insert_self _ _)
  | init2 p _ => intro x hΓ; exact hΓ (.cneg (.var p)) (Finset.mem_insert_self _ _)
  | cut _ _ _ _ ih₁ ih₂ =>
      intro x hΓ
      exact ih₂ x (le_evalH_insert (ih₁ x fun a ha ↦ hΓ a (Finset.mem_union_left _ ha))
        fun ψ hψ ↦ hΓ ψ (Finset.mem_union_right _ hψ))
  | impL φ ψ _ _ ih₁ ih₂ =>
      intro x hΓ
      have hImp : x ≤ evalH v φ ⇨ evalH v ψ := by
        simpa [evalH, posToInt] using hΓ (.imp φ ψ) (Finset.mem_insert_self _ _)
      have hψ := le_trans (le_inf hImp (ih₁ x fun θ hθ ↦
        hΓ θ (Finset.mem_insert_of_mem (Finset.mem_union_left _ hθ)))) himp_inf_le
      exact ih₂ x (le_evalH_insert hψ
        fun θ hθ ↦ hΓ θ (Finset.mem_insert_of_mem (Finset.mem_union_right _ hθ)))
  | impR φ _ _ ih =>
      intro x hΓ; simp only [evalH, Formula.fTrans_imp, posToInt, IntFormula.eval_imp]
      exact le_himp_iff.mpr (ih _ (le_evalH_insert inf_le_right fun _ h ↦
        le_trans inf_le_left (hΓ _ h)))
  | andL φ ψ _ ih =>
      intro x hΓ
      have hAnd : x ≤ evalH v φ ⊓ evalH v ψ := by
        simpa [evalH, posToInt] using hΓ (.and φ ψ) (Finset.mem_insert_self _ _)
      exact ih x (le_evalH_insert (le_trans hAnd inf_le_left)
        (le_evalH_insert (le_trans hAnd inf_le_right) fun _ h ↦ hΓ _ (Finset.mem_insert_of_mem h)))
  | andR _ _ _ _ ih₁ ih₂ =>
      intro x hΓ; exact le_inf (ih₁ x hΓ) (ih₂ x hΓ)
  | orL φ ψ _ _ ih₁ ih₂ =>
      intro x hΓ
      have hOr : x ≤ evalH v φ ⊔ evalH v ψ := by
        simpa [evalH, posToInt] using hΓ (.or φ ψ) (Finset.mem_insert_self _ _)
      have hRest (y : H) := fun θ hθ ↦ le_trans (inf_le_left : x ⊓ y ≤ x)
        (hΓ θ (Finset.mem_insert_of_mem hθ))
      exact le_trans (le_inf (le_refl x) hOr) <| by
        rw [inf_sup_left]; exact sup_le (ih₁ _ (le_evalH_insert inf_le_right (hRest _)))
          (ih₂ _ (le_evalH_insert inf_le_right (hRest _)))
  | orR1 _ _ _ ih => intro x hΓ; exact le_trans (ih x hΓ) le_sup_left
  | orR2 _ _ _ ih => intro x hΓ; exact le_trans (ih x hΓ) le_sup_right
  | cnegCnegL φ _ ih =>
      intro x hΓ; exact ih x (le_evalH_insert (by
        simpa [evalH, Formula.fTrans_cneg_cneg] using
          hΓ (.cneg (.cneg φ)) (Finset.mem_insert_self _ _))
        fun _ h ↦ hΓ _ (Finset.mem_insert_of_mem h))
  | cnegCnegR _ _ ih => intro x hΓ; simpa [evalH, Formula.fTrans_cneg_cneg] using ih x hΓ
  | cnegImpL φ ψ _ _ ih₁ ih₂ =>
      intro x hΓ
      have hImp : x ≤ evalH v φ ⇨ evalH v ψ.cneg := by
        simpa [evalH, posToInt] using hΓ (.cneg (.imp φ ψ)) (Finset.mem_insert_self _ _)
      have hψ := le_trans (le_inf hImp (ih₁ x fun θ hθ ↦
        hΓ θ (Finset.mem_insert_of_mem (Finset.mem_union_left _ hθ)))) himp_inf_le
      exact ih₂ x (le_evalH_insert hψ
        fun θ hθ ↦ hΓ θ (Finset.mem_insert_of_mem (Finset.mem_union_right _ hθ)))
  | cnegImpR φ _ _ ih =>
      intro x hΓ; exact le_himp_iff.mpr (ih _ (le_evalH_insert inf_le_right fun _ h ↦
        le_trans inf_le_left (hΓ _ h)))
  | cnegAndL φ ψ _ _ ih₁ ih₂ =>
      intro x hΓ
      have hOr : x ≤ evalH v φ.cneg ⊔ evalH v ψ.cneg := by
        simpa [evalH, posToInt] using hΓ (.cneg (.and φ ψ)) (Finset.mem_insert_self _ _)
      have hRest (y : H) := fun θ hθ ↦ le_trans (inf_le_left : x ⊓ y ≤ x)
        (hΓ θ (Finset.mem_insert_of_mem hθ))
      exact le_trans (le_inf (le_refl x) hOr) <| by
        rw [inf_sup_left]; exact sup_le (ih₁ _ (le_evalH_insert inf_le_right (hRest _)))
          (ih₂ _ (le_evalH_insert inf_le_right (hRest _)))
  | cnegAndR1 _ _ _ ih => intro x hΓ; exact le_trans (ih x hΓ) le_sup_left
  | cnegAndR2 _ _ _ ih => intro x hΓ; exact le_trans (ih x hΓ) le_sup_right
  | cnegOrL φ ψ _ ih =>
      intro x hΓ
      have hAnd : x ≤ evalH v φ.cneg ⊓ evalH v ψ.cneg := by
        simpa [evalH, posToInt] using hΓ (.cneg (.or φ ψ)) (Finset.mem_insert_self _ _)
      exact ih x (le_evalH_insert (le_trans hAnd inf_le_left)
        (le_evalH_insert (le_trans hAnd inf_le_right) fun _ h ↦ hΓ _ (Finset.mem_insert_of_mem h)))
  | cnegOrR _ _ _ _ ih₁ ih₂ => intro x hΓ; exact le_inf (ih₁ x hΓ) (ih₂ x hΓ)
  | exMiddle h φ _ _ ih₁ ih₂ =>
      intro x hΓ; rcases evalH_cneg_or_top (hEM h) φ with hφ | hφ'
      · exact ih₂ x (le_evalH_insert (hφ ▸ le_top) hΓ)
      · exact ih₁ x (le_evalH_insert (hφ' ▸ le_top) hΓ)
  | peirce h φ ψ _ ih =>
      intro x hΓ
      have hSub := ih (x ⊓ evalH v (φ.imp ψ))
        (le_evalH_insert inf_le_right fun θ hθ ↦ le_trans inf_le_left (hΓ θ hθ))
      exact le_trans (le_himp_iff.mpr (by simpa [evalH, posToInt] using hSub)) (hP h _ _)
  | gExMiddle h φ ψ _ _ ih₁ ih₂ =>
      intro x hΓ
      have hRest (y : H) := fun θ hθ ↦ le_trans (inf_le_left : x ⊓ y ≤ x) (hΓ θ hθ)
      have h₁ := ih₁ (x ⊓ (evalH v φ ⇨ evalH v ψ)) (le_evalH_insert (by
        simp only [evalH, Formula.fTrans_imp, posToInt, IntFormula.eval_imp]
        exact inf_le_right) (hRest _))
      exact le_trans (le_inf (le_refl x) (le_of_le_of_eq le_top (hG h _ _).symm)) <| by
        rw [inf_sup_left]; exact sup_le h₁ (ih₂ _ (le_evalH_insert inf_le_right (hRest _)))

private lemma evalH_bool_eq_evalBool {α : Type u} (v : α ⊕ α → Bool) (φ : Formula α) :
    evalH v φ = φ.fTrans.evalBool v := by simpa [evalH] using eval_bool_posToInt v φ.fTrans

private lemma seqCutFree_sCN_of_paired_evalBool {α : Type u} [DecidableEq α] {γ : Formula α} :
    ∀ (xs : List α) (Δ : Finset (Formula α)),
      (∀ v : α ⊕ α → Bool, (∀ p ∈ xs, v (.inl p) = true ∨ v (.inr p) = true) →
        (∀ ψ ∈ Δ, ψ.fTrans.evalBool v = true) → γ.fTrans.evalBool v = true) →
      SeqCutFreeProves .sCN Δ γ
  | [], Δ, h => by
      have hpos := pos_completeness_ljPlusPeirce_cutFree (Γ := Δ.image Formula.fTrans)
        (γ := γ.fTrans) fun v hv ↦ h v (fun _ hp ↦ nomatch hp) fun ψ hψ ↦
          hv ψ.fTrans (Finset.mem_image_of_mem _ hψ)
      rcases (seqCutFreeProves_iff .sMC Δ γ).mp (embedding_sMC_cutFree.mpr hpos) with ⟨d⟩
      exact (seqCutFreeProves_iff .sCN Δ γ).mpr
        ⟨d.lift (fun h ↦ by simp at h) (fun _ ↦ rfl) (fun h ↦ by simp at h)⟩
  | p :: ps, Δ, h => by
      have d₁ := seqCutFree_sCN_of_paired_evalBool ps (insert (.cneg (.var p)) Δ) fun v hps hΔ ↦
        h v (fun q hq ↦ (List.mem_cons.mp hq).elim (fun e ↦ Or.inr (by
          simpa [e] using hΔ (.cneg (.var p)) (Finset.mem_insert_self _ _))) (hps q))
          (fun ψ hψ ↦ hΔ ψ (Finset.mem_insert_of_mem hψ))
      have d₂ := seqCutFree_sCN_of_paired_evalBool ps (insert (.var p) Δ) fun v hps hΔ ↦
        h v (fun q hq ↦ (List.mem_cons.mp hq).elim (fun e ↦ Or.inl (by
          simpa [e] using hΔ (.var p) (Finset.mem_insert_self _ _))) (hps q))
          (fun ψ hψ ↦ hΔ ψ (Finset.mem_insert_of_mem hψ))
      rcases (seqCutFreeProves_iff .sCN _ γ).mp d₁ with ⟨d₁'⟩
      rcases (seqCutFreeProves_iff .sCN _ γ).mp d₂ with ⟨d₂'⟩
      exact (seqCutFreeProves_iff .sCN Δ γ).mpr ⟨.exMiddle rfl (.var p) d₁' d₂'⟩

/-- Cut-elimination theorem for the Cantwell connexive sequent calculus $\mathrm{sCN}$. -/
theorem cut_elimination_sCN {α : Type u} [DecidableEq α]
    {Γ : Finset (Formula α)} {γ : Formula α} :
    SeqProves .sCN Γ γ ↔ SeqCutFreeProves .sCN Γ γ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases (seqProves_iff .sCN Γ γ).mp h with ⟨d⟩
    let S : Finset α := Γ.biUnion formulaVars ∪ formulaVars γ
    refine seqCutFree_sCN_of_paired_evalBool S.toList Γ fun v hS hΓ ↦ ?_
    let v' : α ⊕ α → Bool
      | .inl p => if p ∈ S then v (.inl p) else true
      | .inr p => if p ∈ S then v (.inr p) else true
    have hv' : ∀ p : α, v' (.inl p) = ⊤ ∨ v' (.inr p) = ⊤ := fun p ↦ by
      by_cases hp : p ∈ S
      · simpa [v', hp] using hS p (Finset.mem_toList.mpr hp)
      · exact Or.inl (by simp [v', hp])
    have hs := seqDeriv_heyting_sound d v' (fun _ ↦ hv')
      (fun _ a b ↦ by cases a <;> cases b <;> decide)
      (fun h _ _ ↦ absurd h (by simp [SeqSystem.hasGExMiddle_sCN])) true fun ψ hψ ↦ by
        rw [evalH_bool_eq_evalBool, (evalBool_fTrans_congr_pair v' v ψ (fun p hp ↦ by
          have hpS : p ∈ S := Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨ψ, hψ, hp⟩)
          simp [v', hpS])).1]
        exact (hΓ ψ hψ).symm.le
    rw [evalH_bool_eq_evalBool] at hs
    have hγ' : γ.fTrans.evalBool v' = true := (Bool.le_iff_imp.mp hs) rfl
    rwa [← (evalBool_fTrans_congr_pair v' v γ (fun p hp ↦ by
      have hpS : p ∈ S := Finset.mem_union_right _ hp; simp [v', hpS])).1]
  · rcases (seqCutFreeProves_iff .sCN Γ γ).mp h with ⟨d⟩
    exact (seqProves_iff .sCN Γ γ).mpr ⟨d.toWithCut⟩

private def seqDeriv_sMC_gex_axiom {α : Type u} [DecidableEq α]
    (hasCut : Bool) (φ ψ : Formula α) : SeqDeriv .sMC hasCut ∅ (.or (.imp φ ψ) φ) :=
  .peirce rfl ((φ.imp ψ).or φ) ψ (.orR1 _ _ (.impR φ ψ
    (SeqDeriv.castAnt (by ext x; simp; tauto)
      (.impL (Δ := ∅) ((φ.imp ψ).or φ) ψ
        (.orR2 (φ.imp ψ) φ (SeqDeriv.initFormula .sMC hasCut φ ∅))
        (SeqDeriv.initFormula .sMC hasCut ψ ∅)))))

private def seqDeriv_trans {α : Type u} [DecidableEq α] {L₁ L₂ : SeqSystem}
    {hasCut₁ hasCut₂ : Bool} (hC : hasCut₁ = true → hasCut₂ = true)
    (hEM : L₁.hasExMiddle = true → ∀ (Γ : Finset (Formula α)) (γ φ : Formula α),
      SeqDeriv L₂ hasCut₂ (insert φ.cneg Γ) γ → SeqDeriv L₂ hasCut₂ (insert φ Γ) γ →
      SeqDeriv L₂ hasCut₂ Γ γ)
    (hP : L₁.hasPeirce = true → ∀ (Γ : Finset (Formula α)) (φ ψ : Formula α),
      SeqDeriv L₂ hasCut₂ (insert (φ.imp ψ) Γ) φ → SeqDeriv L₂ hasCut₂ Γ φ)
    (hG : L₁.hasGExMiddle = true → ∀ (Γ : Finset (Formula α)) (γ φ ψ : Formula α),
      SeqDeriv L₂ hasCut₂ (insert (φ.imp ψ) Γ) γ → SeqDeriv L₂ hasCut₂ (insert φ Γ) γ →
      SeqDeriv L₂ hasCut₂ Γ γ) :
    ∀ {Γ : Finset (Formula α)} {γ : Formula α},
      SeqDeriv L₁ hasCut₁ Γ γ → SeqDeriv L₂ hasCut₂ Γ γ :=
  let rec go {Γ : Finset (Formula α)} {γ : Formula α} :
      SeqDeriv L₁ hasCut₁ Γ γ → SeqDeriv L₂ hasCut₂ Γ γ
    | .init1 p Γ₀ => .init1 p Γ₀ | .init2 p Γ₀ => .init2 p Γ₀
    | .cut h φ d₁ d₂ => .cut (hC h) φ (go d₁) (go d₂)
    | .impL φ ψ d₁ d₂ => .impL φ ψ (go d₁) (go d₂) | .impR φ ψ d => .impR φ ψ (go d)
    | .andL φ ψ d => .andL φ ψ (go d) | .andR φ ψ d₁ d₂ => .andR φ ψ (go d₁) (go d₂)
    | .orL φ ψ d₁ d₂ => .orL φ ψ (go d₁) (go d₂) | .orR1 φ ψ d => .orR1 φ ψ (go d)
    | .orR2 φ ψ d => .orR2 φ ψ (go d) | .cnegCnegL φ d => .cnegCnegL φ (go d)
    | .cnegCnegR φ d => .cnegCnegR φ (go d) | .cnegImpL φ ψ d₁ d₂ => .cnegImpL φ ψ (go d₁) (go d₂)
    | .cnegImpR φ ψ d => .cnegImpR φ ψ (go d) | .cnegAndL φ ψ d₁ d₂ => .cnegAndL φ ψ (go d₁) (go d₂)
    | .cnegAndR1 φ ψ d => .cnegAndR1 φ ψ (go d) | .cnegAndR2 φ ψ d => .cnegAndR2 φ ψ (go d)
    | .cnegOrL φ ψ d => .cnegOrL φ ψ (go d) | .cnegOrR φ ψ d₁ d₂ => .cnegOrR φ ψ (go d₁) (go d₂)
    | .exMiddle h φ d₁ d₂ => hEM h _ _ φ (go d₁) (go d₂) | .peirce h φ ψ d => hP h _ φ ψ (go d)
    | .gExMiddle h φ ψ d₁ d₂ => hG h _ _ φ ψ (go d₁) (go d₂)
  go

/-- Equivalence between $\mathrm{sMC}$ and $\mathrm{sMC}^*$ (both with cut and cut-free). -/
theorem equivalence_sMC_sMCStar {α : Type u} [DecidableEq α]
    {Γ : Finset (Formula α)} {γ : Formula α} :
    (SeqProves .sMC Γ γ ↔ SeqProves .sMCStar Γ γ) ∧
    (SeqCutFreeProves .sMC Γ γ ↔ SeqCutFreeProves .sMCStar Γ γ) := by
  have hProves : SeqProves .sMC Γ γ ↔ SeqProves .sMCStar Γ γ :=
    ⟨fun h ↦ let ⟨d⟩ := (seqProves_iff .sMC Γ γ).mp h; (seqProves_iff .sMCStar _ _).mpr
      ⟨seqDeriv_trans id (fun h ↦ by simp at h)
        (fun _ Γ' φ ψ d' ↦ .gExMiddle rfl φ ψ d' (SeqDeriv.initFormula .sMCStar true φ Γ'))
        (fun h ↦ by simp at h) d⟩,
     fun h ↦ let ⟨d⟩ := (seqProves_iff .sMCStar Γ γ).mp h; (seqProves_iff .sMC _ _).mpr
      ⟨seqDeriv_trans id (fun h ↦ by simp at h) (fun h ↦ by simp at h)
        (fun _ _ _ φ ψ d₁ d₂ ↦ SeqDeriv.castAnt (Finset.empty_union _) (.cut rfl ((φ.imp ψ).or φ)
          (seqDeriv_sMC_gex_axiom true φ ψ) (.orL (φ.imp ψ) φ d₁ d₂))) d⟩⟩
  exact ⟨hProves, cut_elimination_sMC.symm.trans (hProves.trans cut_elimination_sMCStar)⟩

/-- Equivalence between $\mathrm{sCN}$ and $\mathrm{sCN}^*$ (both with cut and cut-free). -/
theorem equivalence_sCN_sCNStar {α : Type u} [DecidableEq α]
    {Γ : Finset (Formula α)} {γ : Formula α} :
    (SeqProves .sCN Γ γ ↔ SeqProves .sCNStar Γ γ) ∧
    (SeqCutFreeProves .sCN Γ γ ↔ SeqCutFreeProves .sCNStar Γ γ) := by
  have hProves : SeqProves .sCN Γ γ ↔ SeqProves .sCNStar Γ γ :=
    ⟨fun h ↦ let ⟨d⟩ := (seqProves_iff .sCN Γ γ).mp h; (seqProves_iff .sCNStar _ _).mpr
      ⟨seqDeriv_trans id (fun _ _ _ φ d₁ d₂ ↦ .exMiddle rfl φ d₁ d₂)
        (fun _ Γ' φ ψ d' ↦ .gExMiddle rfl φ ψ d' (SeqDeriv.initFormula .sCNStar true φ Γ'))
        (fun h ↦ by simp at h) d⟩,
     fun h ↦ let ⟨d⟩ := (seqProves_iff .sCNStar Γ γ).mp h; (seqProves_iff .sCN _ _).mpr
      ⟨seqDeriv_trans id (fun _ _ _ φ d₁ d₂ ↦ .exMiddle rfl φ d₁ d₂) (fun h ↦ by simp at h)
        (fun _ _ _ φ ψ d₁ d₂ ↦ SeqDeriv.castAnt (Finset.empty_union _) (.cut rfl ((φ.imp ψ).or φ)
          ((seqDeriv_sMC_gex_axiom true φ ψ).lift (fun h ↦ by simp at h) (fun _ ↦ rfl)
            (fun h ↦ by simp at h)) (.orL (φ.imp ψ) φ d₁ d₂))) d⟩⟩
  exact ⟨hProves, cut_elimination_sCN.symm.trans (hProves.trans cut_elimination_sCNStar)⟩

/-- Excluded middle `∼p ∨ p` is cut-free provable in $\mathrm{sC3}$. -/
theorem seqCutFree_sC3_em {α : Type u} [DecidableEq α] (p : α) :
    SeqCutFreeProves .sC3 ∅ (.or (.cneg (.var p)) (.var p)) :=
  (seqCutFreeProves_iff .sC3 ∅ _).mpr
    ⟨.exMiddle rfl (.var p) (.orR1 _ _ (.init2 p ∅)) (.orR2 _ _ (.init1 p ∅))⟩

/-- Peirce's law `((p → q) → p) → p` is cut-free provable in $\mathrm{sMC}$. -/
theorem seqCutFree_sMC_peirce {α : Type u} [DecidableEq α] (p q : α) :
    SeqCutFreeProves .sMC ∅ (.imp (.imp (.imp (.var p) (.var q)) (.var p)) (.var p)) :=
  (seqCutFreeProves_iff .sMC ∅ _).mpr
    ⟨.impR (Γ := ∅) _ _ (.peirce rfl (.var p) (.var q) (SeqDeriv.castAnt (by ext x; simp; tauto)
      (.impL (Δ := ∅) ((Formula.var p).imp (Formula.var q)) (Formula.var p)
        (SeqDeriv.initFormula .sMC false ((Formula.var p).imp (Formula.var q)) ∅) (.init1 p ∅))))⟩

/-- Excluded middle `∼p ∨ p` is not provable in $\mathrm{sMC}$. -/
theorem not_seqProves_sMC_em {α : Type u} [DecidableEq α] (p : α) :
    ¬ SeqProves .sMC ∅ (.or (.cneg (.var p)) (.var p)) := by
  intro h; rcases (seqProves_iff .sMC ∅ _).mp h with ⟨d⟩
  have hs := seqDeriv_heyting_sound d (fun _ ↦ (false : Bool))
    (fun h ↦ absurd h (by simp [SeqSystem.hasExMiddle_sMC]))
    (fun _ a b ↦ by cases a <;> cases b <;> decide)
    (fun h ↦ absurd h (by simp [SeqSystem.hasGExMiddle_sMC])) true (fun _ hm ↦ nomatch hm)
  simp only [evalH_bool_eq_evalBool, Formula.fTrans_or, Formula.fTrans_cneg_var, Formula.fTrans_var,
    PosFormula.evalBool_or, PosFormula.evalBool_var, Bool.or_self] at hs
  exact absurd hs (by decide)

/-- Peirce's law `((p → q) → p) → p` is not provable in $\mathrm{sC3}$ when `p ≠ q`. -/
theorem not_seqProves_sC3_peirce {α : Type u} [DecidableEq α] {p q : α} (hpq : p ≠ q) :
    ¬ SeqProves .sC3 ∅ (.imp (.imp (.imp (.var p) (.var q)) (.var p)) (.var p)) := by
  intro h; rcases (seqProves_iff .sC3 ∅ _).mp h with ⟨d⟩
  let instD : DistribLattice (Fin 3) :=
    { le := (· ≤ ·), lt := (· < ·), inf := min, sup := max, le_refl := by decide,
      le_trans := by decide, lt_iff_le_not_ge := by decide, le_antisymm := by decide,
      inf_le_left := by decide, inf_le_right := by decide, le_inf := by decide,
      le_sup_left := by decide, le_sup_right := by decide, sup_le := by decide,
      le_sup_inf := by decide }
  let instB : BoundedOrder (Fin 3) :=
    { top := 2, bot := 0, le_top := by decide, bot_le := by decide }
  let instH := @HeytingAlgebra.ofHImp (Fin 3) instD instB
    (fun a b ↦ if a ≤ b then 2 else b) (by decide)
  let v : α ⊕ α → Fin 3
    | .inl x => if x = p then 1 else if x = q then 0 else 2 | .inr _ => 2
  have hs := @seqDeriv_heyting_sound α _ .sC3 true ∅ _ d (Fin 3) instH v
    (fun _ _ ↦ Or.inr rfl) (fun h ↦ absurd h (by simp [SeqSystem.hasPeirce_sC3]))
    (fun h ↦ absurd h (by simp [SeqSystem.hasGExMiddle_sC3])) 2 (fun _ hm ↦ nomatch hm)
  change (2 : Fin 3) ≤
    @evalH α (Fin 3) instH v (.imp (.imp (.imp (.var p) (.var q)) (.var p)) (.var p)) at hs
  simp only [evalH, Formula.fTrans_imp, Formula.fTrans_var, posToInt, IntFormula.eval_imp,
    IntFormula.eval_var, v, ↓reduceIte, hpq.symm] at hs
  exact absurd hs (by decide)

/-- Theorem-level separation of all six unordered pairs among $\mathrm{sC}$, $\mathrm{sC3}$,
$\mathrm{sMC}$, and $\mathrm{sCN}$ at any pair of distinct atoms `p ≠ q`. -/
theorem separation_C_C3_MC_CN {α : Type u} [DecidableEq α] {p q : α} (hpq : p ≠ q) :
    (SeqCutFreeProves .sC3 ∅ (.or (.cneg (.var p)) (.var p)) ∧
      ¬ SeqProves .sC ∅ (.or (.cneg (.var p)) (.var p))) ∧
    (SeqCutFreeProves .sMC ∅ (.imp (.imp (.imp (.var p) (.var q)) (.var p)) (.var p)) ∧
      ¬ SeqProves .sC ∅ (.imp (.imp (.imp (.var p) (.var q)) (.var p)) (.var p))) ∧
    (SeqCutFreeProves .sCN ∅ (.or (.cneg (.var p)) (.var p)) ∧
      ¬ SeqProves .sC ∅ (.or (.cneg (.var p)) (.var p))) ∧
    (SeqCutFreeProves .sC3 ∅ (.or (.cneg (.var p)) (.var p)) ∧
      ¬ SeqProves .sMC ∅ (.or (.cneg (.var p)) (.var p)) ∧
      SeqCutFreeProves .sMC ∅ (.imp (.imp (.imp (.var p) (.var q)) (.var p)) (.var p)) ∧
      ¬ SeqProves .sC3 ∅ (.imp (.imp (.imp (.var p) (.var q)) (.var p)) (.var p))) ∧
    (SeqCutFreeProves .sCN ∅ (.imp (.imp (.imp (.var p) (.var q)) (.var p)) (.var p)) ∧
      ¬ SeqProves .sC3 ∅ (.imp (.imp (.imp (.var p) (.var q)) (.var p)) (.var p))) ∧
    (SeqCutFreeProves .sCN ∅ (.or (.cneg (.var p)) (.var p)) ∧
      ¬ SeqProves .sMC ∅ (.or (.cneg (.var p)) (.var p))) := by
  have hem3 := seqCutFree_sC3_em p; have hpeirceMC := seqCutFree_sMC_peirce p q
  have hnotMC := not_seqProves_sMC_em p; have hnotC3 := not_seqProves_sC3_peirce hpq
  have hnotC_em : ¬ SeqProves .sC ∅ (.or (.cneg (.var p)) (.var p)) := fun h ↦
    let ⟨d⟩ := (seqProves_iff .sC ∅ _).mp h; hnotMC ((seqProves_iff .sMC ∅ _).mpr
      ⟨d.lift (fun h ↦ by simp at h) (fun h ↦ by simp at h) (fun h ↦ by simp at h)⟩)
  have hnotC_peirce :
      ¬ SeqProves .sC ∅ (.imp (.imp (.imp (.var p) (.var q)) (.var p)) (.var p)) := fun h ↦
    let ⟨d⟩ := (seqProves_iff .sC ∅ _).mp h; hnotC3 ((seqProves_iff .sC3 ∅ _).mpr
      ⟨d.lift (fun h ↦ by simp at h) (fun h ↦ by simp at h) (fun h ↦ by simp at h)⟩)
  have hemCN : SeqCutFreeProves .sCN ∅ (.or (.cneg (.var p)) (.var p)) :=
    let ⟨d⟩ := (seqCutFreeProves_iff .sC3 ∅ _).mp hem3
    (seqCutFreeProves_iff .sCN _ _).mpr ⟨d.lift (fun _ ↦ rfl) (fun h ↦ by simp at h)
      (fun h ↦ by simp at h)⟩
  have hpeirceCN :
      SeqCutFreeProves .sCN ∅ (.imp (.imp (.imp (.var p) (.var q)) (.var p)) (.var p)) :=
    let ⟨d⟩ := (seqCutFreeProves_iff .sMC ∅ _).mp hpeirceMC
    (seqCutFreeProves_iff .sCN _ _).mpr ⟨d.lift (fun h ↦ by simp at h) (fun _ ↦ rfl)
      (fun h ↦ by simp at h)⟩
  exact ⟨⟨hem3, hnotC_em⟩, ⟨hpeirceMC, hnotC_peirce⟩, ⟨hemCN, hnotC_em⟩,
    ⟨hem3, hnotMC, hpeirceMC, hnotC3⟩, ⟨hpeirceCN, hnotC3⟩, ⟨hemCN, hnotMC⟩⟩

/-- Existential theorem-level separation across all nontrivial atom alphabets `[Nontrivial α]`. -/
theorem separation_theorems {α : Type u} [DecidableEq α] [Nontrivial α] :
    (∃ γ : Formula α, SeqCutFreeProves .sC3 ∅ γ ∧ ¬ SeqProves .sC ∅ γ) ∧
    (∃ γ : Formula α, SeqCutFreeProves .sMC ∅ γ ∧ ¬ SeqProves .sC ∅ γ) ∧
    (∃ γ : Formula α, SeqCutFreeProves .sCN ∅ γ ∧ ¬ SeqProves .sC ∅ γ) ∧
    (∃ γ : Formula α, SeqCutFreeProves .sC3 ∅ γ ∧ ¬ SeqProves .sMC ∅ γ) ∧
    (∃ γ : Formula α, SeqCutFreeProves .sMC ∅ γ ∧ ¬ SeqProves .sC3 ∅ γ) ∧
    (∃ γ : Formula α, SeqCutFreeProves .sCN ∅ γ ∧ ¬ SeqProves .sC3 ∅ γ) ∧
    (∃ γ : Formula α, SeqCutFreeProves .sCN ∅ γ ∧ ¬ SeqProves .sMC ∅ γ) := by
  obtain ⟨p, q, hpq⟩ := exists_pair_ne α; have h := separation_C_C3_MC_CN hpq
  exact ⟨⟨_, h.1⟩, ⟨_, h.2.1⟩, ⟨_, h.2.2.1⟩, ⟨_, h.2.2.2.1.1, h.2.2.2.1.2.1⟩,
    ⟨_, h.2.2.2.1.2.2⟩, ⟨_, h.2.2.2.2.1⟩, ⟨_, h.2.2.2.2.2⟩⟩

/-- Concrete `Fin 2` separation witness instantiating `separation_C_C3_MC_CN`. -/
theorem separation_fin2_witness :
    (∃ γ : Formula (Fin 2), SeqCutFreeProves .sC3 ∅ γ ∧ ¬ SeqProves .sMC ∅ γ) ∧
    (∃ γ : Formula (Fin 2), SeqCutFreeProves .sMC ∅ γ ∧ ¬ SeqProves .sC3 ∅ γ) :=
  have h := separation_C_C3_MC_CN (show (0 : Fin 2) ≠ 1 by decide)
  ⟨⟨_, h.2.2.2.1.1, h.2.2.2.1.2.1⟩, ⟨_, h.2.2.2.1.2.2⟩⟩

end MainResults

end Papers.arxiv_2501_00498
