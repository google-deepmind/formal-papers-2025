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
public import Papers.arxiv_2501_00498.NaturalDeduction

/-!
# Equivalence and Normalization for Connexive Natural Deduction Systems

Translation between the connexive natural deduction family ($\mathrm{nC}$, $\mathrm{nC3}$,
$\mathrm{nMC}$, $\mathrm{nCN}$) and the cut-free connexive sequent calculus family
($\mathrm{sC}$, $\mathrm{sC3}$, $\mathrm{sMC}^*$, $\mathrm{sCN}^*$), together with the
provability equivalence and normalization theorems proved under standard Lean axioms via
cut-elimination (`cut_elimination_of_noPeirce`).

## Main declarations

- `Papers.arxiv_2501_00498.NDeriv.toSeqDeriv`, `Papers.arxiv_2501_00498.nd_to_seq`:
  translation from natural deduction derivations to sequent calculus derivations.
- `Papers.arxiv_2501_00498.seqCutFree_to_normalND_subset`,
  `Papers.arxiv_2501_00498.padOpenOne`, `Papers.arxiv_2501_00498.padOpenFinset`,
  `Papers.arxiv_2501_00498.seqCutFree_to_normalND_exact`,
  `Papers.arxiv_2501_00498.seqCutFree_empty_to_normalND`: translation from cut-free sequent
  derivations to normal natural deduction derivations, with exact open-assumption padding under
  $(\mathrm{EM})$ or $(\mathrm{GEM})$.
- `Papers.arxiv_2501_00498.equivalence_nd_seq`,
  `Papers.arxiv_2501_00498.equivalence_nC_sC`,
  `Papers.arxiv_2501_00498.equivalence_nC3_sC3`,
  `Papers.arxiv_2501_00498.equivalence_nMC_sMCStar`,
  `Papers.arxiv_2501_00498.equivalence_nCN_sCNStar`: provability equivalence between the
  natural deduction systems and their companion sequent calculi.
- `Papers.arxiv_2501_00498.normalization_exact`,
  `Papers.arxiv_2501_00498.normalization_closed_nC`,
  `Papers.arxiv_2501_00498.normalization_subset`: normalization theorems for $\mathrm{nC}$,
  $\mathrm{nC3}$, $\mathrm{nMC}$, and $\mathrm{nCN}$.
- `Papers.arxiv_2501_00498.normal_nC_elim_has_nonvar_oa`,
  `Papers.arxiv_2501_00498.normal_nC_var_eq_assume`,
  `Papers.arxiv_2501_00498.erratum_lemma_nc_systems_nC_counterexample`,
  `Papers.arxiv_2501_00498.erratum_normalization_nC_counterexample`: counterexamples showing
  open-assumption inclusion rather than exact equality for open derivations in $\mathrm{nC}$,
  contrasted with positive exact-equality witnesses in $\mathrm{nC3}$ and $\mathrm{nMC}$.

## Source correspondence

- `connexive-logics-EPTCS.tex` (`arXiv:2501.00498v1`, Section 3):
  Lemma 3.7 (parts 1 and 2), Theorem 3.8 (equivalence between the $\mathrm{nC}$
  and $\mathrm{sC}$ families), and Theorem 3.9 (normalization for $\mathrm{nC}$,
  $\mathrm{nC3}$, $\mathrm{nMC}$, and $\mathrm{nCN}$).

## Formalization notes

- For open derivations in $\mathrm{nC}$ (without $(\mathrm{EM})$ or $(\mathrm{GEM})$),
  Lemma 3.7 (part 2(a)) and Theorem 3.9 in `arXiv:2501.00498v1` hold with
  $\mathrm{oa}(\mathcal{D}') \subseteq \Gamma$ and $\mathrm{oa}(\mathcal{D}') \subseteq
  \mathrm{oa}(\mathcal{D})$ rather than exact equality $\mathrm{oa}(\mathcal{D}') = \Gamma$
  or $\mathrm{oa}(\mathcal{D}') = \mathrm{oa}(\mathcal{D})$, because $\mathrm{nC}$ lacks a
  normal way to reintroduce unused open assumptions. Exact open-assumption equality holds for
  $\mathrm{nC3}$, $\mathrm{nMC}$, $\mathrm{nCN}$, and closed derivations in $\mathrm{nC}$
  ($\Gamma = \emptyset$). Compiling counterexamples for open $\mathrm{nC}$ derivations are
  included below.
-/

universe u

public section

namespace Papers.arxiv_2501_00498

namespace Formula

/-- A conjunction formula `φ ∧ ψ` is never equal to its right conjunct `ψ`. -/
theorem and_ne_right {α : Type u} (φ ψ : Formula α) : φ.and ψ ≠ ψ := by
  intro h
  have hs := congrArg Formula.size h
  simp only [size_and] at hs
  omega

/-- A negated disjunction `∼(φ ∨ ψ)` is never equal to the negated right disjunct `∼ψ`. -/
theorem cneg_or_ne_cneg_right {α : Type u} (φ ψ : Formula α) :
    Formula.cneg (φ.or ψ) ≠ .cneg ψ := by
  intro h
  have hs := congrArg Formula.size h
  simp only [size_cneg, size_or] at hs
  omega

end Formula

/-- Pad a normal natural deduction derivation `d : NDeriv L [] β` with a single additional open
assumption `θ` using `(EM)` or `(GEM)`, preserving normality and yielding `oa = insert θ d.oa`.
-/
def padOpenOne {α : Type u} [DecidableEq α] {L : NatDedSystem}
    (hEG : L.hasEM = true ∨ L.hasGEM = true) (θ : Formula α) {β : Formula α}
    (d : NDeriv L [] β) (hd : d.IsNormal) :
    { d' : NDeriv L [] β // d'.IsNormal ∧ d'.oa = insert θ d.oa } :=
  if hEM : L.hasEM = true then
    ⟨.emRule hEM (.imp θ β) (d.insertCtx0 (.cneg (.imp θ β)))
        (.impE (.bound ⟨0, by simp⟩) (.assume θ)),
      by simp [(NDeriv.isNormal_iff _).mp hd], by ext x; simp⟩
  else if hGEM : L.hasGEM = true then
    ⟨.gemRule hGEM θ β (.impE (.bound ⟨0, by simp⟩) (.assume θ)) (d.insertCtx0 θ),
      by simp [(NDeriv.isNormal_iff _).mp hd], by ext x; simp⟩
  else
    False.elim (by rcases hEG with h | h <;> contradiction)

end Papers.arxiv_2501_00498

end

public section

namespace Papers.arxiv_2501_00498

/-! ### Helper Lemmas -/

section Helpers

variable {α : Type u} [DecidableEq α]

private lemma union_cut_left_eq (A B C : Finset (Formula α)) :
    (A ∪ C) ∪ ((B ∪ C) ∪ ∅) = (A ∪ B) ∪ C := by
  ext x
  simp only [Finset.mem_union, Finset.notMem_empty, or_false]
  tauto

private lemma union_split_cut_eq (A B D C : Finset (Formula α)) :
    (A ∪ C) ∪ (B ∪ D ∪ C) = (A ∪ B ∪ D) ∪ C := by
  ext x
  simp only [Finset.mem_union]
  tauto

private lemma union_sub_left (A B C : Finset (Formula α)) :
    A ∪ C ⊆ (A ∪ B) ∪ C := by
  intro x hx
  simp only [Finset.mem_union] at hx ⊢
  tauto

private lemma union_sub_right (A B C : Finset (Formula α)) :
    B ∪ C ⊆ (A ∪ B) ∪ C := by
  intro x hx
  simp only [Finset.mem_union] at hx ⊢
  tauto

private lemma union_insert_split_left {θ : Formula α} (A B C : Finset (Formula α)) :
    A ∪ insert θ C ⊆ insert θ (A ∪ B ∪ C) := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_union] at hx ⊢
  tauto

private lemma union_insert_split_right {θ : Formula α} (A B C : Finset (Formula α)) :
    B ∪ insert θ C ⊆ insert θ (A ∪ B ∪ C) := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_union] at hx ⊢
  tauto

private lemma union_insert_em_left {θ : Formula α} (A B C : Finset (Formula α)) :
    A ∪ insert θ C ⊆ insert θ ((A ∪ B) ∪ C) := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_union] at hx ⊢
  tauto

private lemma union_insert_em_right {θ : Formula α} (A B C : Finset (Formula α)) :
    B ∪ insert θ C ⊆ insert θ ((A ∪ B) ∪ C) := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_union] at hx ⊢
  tauto

private lemma substOpen1_oa_subset {a c : Formula α} {Γ : Finset (Formula α)}
    {S S₁ : Finset (Formula α)} (hS : S ⊆ insert a Γ) (hS₁ : S₁ ⊆ S.erase a ∪ {c}) :
    S₁ ⊆ insert c Γ := by
  intro x hx
  rcases Finset.mem_union.mp (hS₁ hx) with hx' | hxc
  · rcases Finset.mem_erase.mp hx' with ⟨hxa, hxS⟩
    rcases Finset.mem_insert.mp (hS hxS) with rfl | hΓ
    · exact absurd rfl hxa
    · exact Finset.mem_insert_of_mem hΓ
  · rw [Finset.mem_singleton.mp hxc]
    exact Finset.mem_insert_self _ _

private lemma substOpen_bin_oa_subset {a c : Formula α} {Γ Δ : Finset (Formula α)}
    {S₁ S₂ S' : Finset (Formula α)} (hS₁ : S₁ ⊆ Γ) (hS₂ : S₂ ⊆ insert a Δ)
    (hS' : S' ⊆ S₂.erase a ∪ ({c} ∪ S₁)) :
    S' ⊆ insert c (Γ ∪ Δ) := by
  intro x hx
  rcases Finset.mem_union.mp (hS' hx) with hx₂ | hx₁
  · rcases Finset.mem_erase.mp hx₂ with ⟨hxa, hxS₂⟩
    rcases Finset.mem_insert.mp (hS₂ hxS₂) with rfl | hΔ
    · exact absurd rfl hxa
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hΔ)
  · rcases Finset.mem_union.mp hx₁ with hxc | hxS₁
    · rw [Finset.mem_singleton.mp hxc]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hS₁ hxS₁))

private lemma substOpen2_oa_subset {a b c : Formula α} {Γ : Finset (Formula α)}
    {S S₁ S₂ : Finset (Formula α)} (hS : S ⊆ insert a (insert b Γ))
    (hS₁ : S₁ ⊆ S.erase a ∪ {c}) (hS₂ : S₂ ⊆ S₁.erase b ∪ {c}) :
    S₂ ⊆ insert c Γ := by
  intro x hx
  rcases Finset.mem_union.mp (hS₂ hx) with hx₁ | hxc
  · rcases Finset.mem_erase.mp hx₁ with ⟨hxb, hxS₁⟩
    rcases Finset.mem_union.mp (hS₁ hxS₁) with hx' | hxc'
    · rcases Finset.mem_erase.mp hx' with ⟨hxa, hxS⟩
      have hmem := hS hxS
      simp only [Finset.mem_insert] at hmem ⊢
      rcases hmem with rfl | rfl | hΓ
      · exact absurd rfl hxa
      · exact absurd rfl hxb
      · exact Or.inr hΓ
    · rw [Finset.mem_singleton.mp hxc']
      exact Finset.mem_insert_self _ _
  · rw [Finset.mem_singleton.mp hxc]
    exact Finset.mem_insert_self _ _

private lemma erase_insert_subset_of_subset {a : Formula α} {S Γ : Finset (Formula α)}
    (h : S ⊆ insert a Γ) : S.erase a ⊆ Γ := by
  intro x hx
  rcases Finset.mem_erase.mp hx with ⟨hxa, hxS⟩
  rcases Finset.mem_insert.mp (h hxS) with rfl | hΓ
  · exact absurd rfl hxa
  · exact hΓ

end Helpers

/-! ### Translation from Natural Deduction to Sequent Calculus -/

namespace NDeriv

variable {α : Type u} [DecidableEq α]

/-- Translate any natural deduction derivation `d : NDeriv L Γ φ` in a connexive system `L` with
`L.hasNeg = true` into a sequent calculus derivation of `oa(d) ∪ Γ.toFinset ⇒ φ` in
`L.toSeqSystem`. -/
noncomputable def toSeqDeriv {L : NatDedSystem} (hNeg : L.hasNeg = true) :
    ∀ {Γ : List (Formula α)} {φ : Formula α} (d : NDeriv L Γ φ),
      SeqDeriv L.toSeqSystem true (d.oa ∪ Γ.toFinset) φ
  | _, _, .assume φ =>
      SeqDeriv.initMem (Finset.mem_union_left _ (Finset.mem_singleton_self φ))
  | Γ, _, .bound i =>
      SeqDeriv.initMem (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.get_mem Γ i)))
  | _, _, .impI φ ψ d =>
      .impR φ ψ (SeqDeriv.castAnt (by
        ext x
        simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
        tauto) (d.toSeqDeriv hNeg))
  | _, _, .impE (φ := φ) (ψ := ψ) d₁ d₂ =>
      SeqDeriv.castAnt (union_cut_left_eq _ _ _)
        (.cut rfl (.imp φ ψ) (d₁.toSeqDeriv hNeg)
          (.impL φ ψ (d₂.toSeqDeriv hNeg) (SeqDeriv.initFormula L.toSeqSystem true ψ ∅)))
  | _, _, .andI d₁ d₂ =>
      .andR _ _
        ((d₁.toSeqDeriv hNeg).weaken (union_sub_left _ _ _))
        ((d₂.toSeqDeriv hNeg).weaken (union_sub_right _ _ _))
  | _, _, .andE1 (φ := φ) (ψ := ψ) d =>
      SeqDeriv.castAnt (Finset.union_empty _)
        (.cut rfl (.and φ ψ) (d.toSeqDeriv hNeg)
          (.andL φ ψ (SeqDeriv.initFormula L.toSeqSystem true φ {ψ})))
  | _, _, .andE2 (φ := φ) (ψ := ψ) d =>
      SeqDeriv.castAnt (Finset.union_empty _)
        (.cut rfl (.and φ ψ) (d.toSeqDeriv hNeg)
          (.andL φ ψ (SeqDeriv.initMem (by simp : ψ ∈ insert φ (insert ψ ∅)))))
  | _, _, .orI1 ψ d => .orR1 _ ψ (d.toSeqDeriv hNeg)
  | _, _, .orI2 φ d => .orR2 φ _ (d.toSeqDeriv hNeg)
  | Γ, _, .orE (φ := φ) (ψ := ψ) d₁ d₂ d₃ =>
      SeqDeriv.castAnt (union_split_cut_eq _ _ _ _)
        (.cut rfl (.or φ ψ) (d₁.toSeqDeriv hNeg)
          (.orL φ ψ
            ((d₂.toSeqDeriv hNeg).weaken (by
              rw [List.toFinset_cons]
              exact union_insert_split_left d₂.oa d₃.oa Γ.toFinset))
            ((d₃.toSeqDeriv hNeg).weaken (by
              rw [List.toFinset_cons]
              exact union_insert_split_right d₂.oa d₃.oa Γ.toFinset))))
  | _, _, .cnegCnegI _ d => .cnegCnegR _ (d.toSeqDeriv hNeg)
  | _, _, .cnegCnegE _ (φ := φ) d =>
      SeqDeriv.castAnt (Finset.union_empty _)
        (.cut rfl (.cneg (.cneg φ)) (d.toSeqDeriv hNeg)
          (.cnegCnegL φ (SeqDeriv.initFormula L.toSeqSystem true φ ∅)))
  | _, _, .cnegImpI _ φ ψ d =>
      .cnegImpR φ ψ (SeqDeriv.castAnt (by
        ext x
        simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
        tauto) (d.toSeqDeriv hNeg))
  | _, _, .cnegImpE _ (φ := φ) (ψ := ψ) d₁ d₂ =>
      SeqDeriv.castAnt (union_cut_left_eq _ _ _)
        (.cut rfl (.cneg (.imp φ ψ)) (d₁.toSeqDeriv hNeg)
          (.cnegImpL φ ψ (d₂.toSeqDeriv hNeg)
            (SeqDeriv.initFormula L.toSeqSystem true (.cneg ψ) ∅)))
  | _, _, .cnegAndI1 _ ψ d => .cnegAndR1 _ ψ (d.toSeqDeriv hNeg)
  | _, _, .cnegAndI2 _ φ d => .cnegAndR2 φ _ (d.toSeqDeriv hNeg)
  | Γ, _, .cnegAndE _ (φ := φ) (ψ := ψ) d₁ d₂ d₃ =>
      SeqDeriv.castAnt (union_split_cut_eq _ _ _ _)
        (.cut rfl (.cneg (.and φ ψ)) (d₁.toSeqDeriv hNeg)
          (.cnegAndL φ ψ
            ((d₂.toSeqDeriv hNeg).weaken (by
              rw [List.toFinset_cons]
              exact union_insert_split_left d₂.oa d₃.oa Γ.toFinset))
            ((d₃.toSeqDeriv hNeg).weaken (by
              rw [List.toFinset_cons]
              exact union_insert_split_right d₂.oa d₃.oa Γ.toFinset))))
  | _, _, .cnegOrI _ d₁ d₂ =>
      .cnegOrR _ _
        ((d₁.toSeqDeriv hNeg).weaken (union_sub_left _ _ _))
        ((d₂.toSeqDeriv hNeg).weaken (union_sub_right _ _ _))
  | _, _, .cnegOrE1 _ (φ := φ) (ψ := ψ) d =>
      SeqDeriv.castAnt (Finset.union_empty _)
        (.cut rfl (.cneg (.or φ ψ)) (d.toSeqDeriv hNeg)
          (.cnegOrL φ ψ (SeqDeriv.initFormula L.toSeqSystem true (.cneg φ) {Formula.cneg ψ})))
  | _, _, .cnegOrE2 _ (φ := φ) (ψ := ψ) d =>
      SeqDeriv.castAnt (Finset.union_empty _)
        (.cut rfl (.cneg (.or φ ψ)) (d.toSeqDeriv hNeg)
          (.cnegOrL φ ψ (SeqDeriv.initMem
            (by simp : Formula.cneg ψ ∈ insert (Formula.cneg φ) (insert (Formula.cneg ψ) ∅)))))
  | Γ, _, .emRule hEM φ d₁ d₂ =>
      .exMiddle (NatDedSystem.hasExMiddle_toSeqSystem L ▸ hEM) φ
        ((d₁.toSeqDeriv hNeg).weaken (by
          rw [List.toFinset_cons]
          exact union_insert_em_left d₁.oa d₂.oa Γ.toFinset))
        ((d₂.toSeqDeriv hNeg).weaken (by
          rw [List.toFinset_cons]
          exact union_insert_em_right d₁.oa d₂.oa Γ.toFinset))
  | Γ, _, .gemRule hGEM φ ψ d₁ d₂ =>
      .gExMiddle (NatDedSystem.hasGExMiddle_toSeqSystem L ▸ hGEM) φ ψ
        ((d₁.toSeqDeriv hNeg).weaken (by
          rw [List.toFinset_cons]
          exact union_insert_em_left d₁.oa d₂.oa Γ.toFinset))
        ((d₂.toSeqDeriv hNeg).weaken (by
          rw [List.toFinset_cons]
          exact union_insert_em_right d₁.oa d₂.oa Γ.toFinset))

end NDeriv

/-- Specialize `NDeriv.toSeqDeriv` at the empty bound context: every natural deduction derivation
in `L` (`L.hasNeg = true`) with open assumptions `Δ` and conclusion `β` translates to a sequent
derivation of `Δ ⇒ β` in `L.toSeqSystem`. -/
theorem nd_to_seq {α : Type u} [DecidableEq α] {L : NatDedSystem} (hNeg : L.hasNeg = true)
    {Δ : Finset (Formula α)} {β : Formula α} (d : NDeriv L [] β) (hoa : d.oa = Δ) :
    SeqProves L.toSeqSystem Δ β := by
  refine (seqProves_iff L.toSeqSystem Δ β).mpr ?_
  have hs := d.toSeqDeriv hNeg
  rw [hoa, List.toFinset_nil, Finset.union_empty] at hs
  exact ⟨hs⟩

/-! ### Translation from Cut-Free Sequent Calculus to Normal Natural Deduction -/

section SeqToND

variable {α : Type u} [DecidableEq α]

/-- Translate any cut-free sequent derivation `d : SeqDeriv L.toSeqSystem false Γ β` (for
`L.hasNeg = true`) into a normal natural deduction derivation `d' : NDeriv L [] β` satisfying
`d'.oa ⊆ Γ`. -/
def seqCutFreeToNormalNDSubset {L : NatDedSystem} (hNeg : L.hasNeg = true) :
    ∀ {Γ : Finset (Formula α)} {β : Formula α},
      SeqDeriv L.toSeqSystem false Γ β → { d' : NDeriv L [] β // d'.IsNormal ∧ d'.oa ⊆ Γ }
  | _, _, .init1 p Γ =>
      ⟨.assume (.var p), by simp, Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)⟩
  | _, _, .init2 p Γ =>
      ⟨.assume (.cneg (.var p)), by simp,
        Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)⟩
  | _, _, .cut h _ _ _ => absurd h Bool.false_ne_true
  | _, _, .peirce h _ _ _ => absurd h (by simp [NatDedSystem.hasPeirce_toSeqSystem])
  | _, _, .impL φ ψ d₁ d₂ =>
      let ⟨e₁, he₁, hsub₁⟩ := seqCutFreeToNormalNDSubset hNeg d₁
      let ⟨e₂, he₂, hsub₂⟩ := seqCutFreeToNormalNDSubset hNeg d₂
      let m : NDeriv L [] ψ := .impE (.assume (.imp φ ψ)) e₁
      have hm : m.IsNormal := by simp [m, (NDeriv.isNormal_iff _).mp he₁]
      have hmSplit : m.isIntroOrElimSplit = false := by simp [m]
      ⟨e₂.substOpen ψ m, he₂.substOpen hm hmSplit,
        substOpen_bin_oa_subset hsub₁ hsub₂
          (by simpa [m] using NDeriv.oa_substOpen_subset ψ m e₂)⟩
  | _, _, .impR φ ψ d₁ =>
      let ⟨e, he, hsub⟩ := seqCutFreeToNormalNDSubset hNeg d₁
      ⟨.impI φ ψ (e.abstractOpen0 φ), by simp [(NDeriv.isNormal_iff _).mp he],
        by simpa using erase_insert_subset_of_subset hsub⟩
  | _, _, .andL φ ψ d₁ =>
      let ⟨e, he, hsub⟩ := seqCutFreeToNormalNDSubset hNeg d₁
      let m₁ : NDeriv L [] φ := .andE1 (.assume (.and φ ψ))
      let m₂ : NDeriv L [] ψ := .andE2 (.assume (.and φ ψ))
      have hm₁ : m₁.IsNormal := by simp [m₁]
      have hm₂ : m₂.IsNormal := by simp [m₂]
      have hm₁Split : m₁.isIntroOrElimSplit = false := by simp [m₁]
      have hm₂Split : m₂.isIntroOrElimSplit = false := by simp [m₂]
      let e₁ := e.substOpen φ m₁
      have he₁ : e₁.IsNormal := he.substOpen hm₁ hm₁Split
      ⟨e₁.substOpen ψ m₂, he₁.substOpen hm₂ hm₂Split,
        substOpen2_oa_subset hsub
          (by simpa [e₁, m₁] using NDeriv.oa_substOpen_subset φ m₁ e)
          (by simpa [m₂] using NDeriv.oa_substOpen_subset ψ m₂ e₁)⟩
  | _, _, .andR _ _ d₁ d₂ =>
      let ⟨e₁, he₁, hsub₁⟩ := seqCutFreeToNormalNDSubset hNeg d₁
      let ⟨e₂, he₂, hsub₂⟩ := seqCutFreeToNormalNDSubset hNeg d₂
      ⟨.andI e₁ e₂, by simp [(NDeriv.isNormal_iff _).mp he₁, (NDeriv.isNormal_iff _).mp he₂],
        by simpa using Finset.union_subset hsub₁ hsub₂⟩
  | _, _, .orL φ ψ d₁ d₂ =>
      let ⟨e₁, he₁, hsub₁⟩ := seqCutFreeToNormalNDSubset hNeg d₁
      let ⟨e₂, he₂, hsub₂⟩ := seqCutFreeToNormalNDSubset hNeg d₂
      ⟨.orE (.assume (.or φ ψ)) (e₁.abstractOpen0 φ) (e₂.abstractOpen0 ψ),
        by simp [(NDeriv.isNormal_iff _).mp he₁, (NDeriv.isNormal_iff _).mp he₂],
        by
          simpa using Finset.union_subset
            (Finset.union_subset (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
              ((erase_insert_subset_of_subset hsub₁).trans (Finset.subset_insert _ _)))
            ((erase_insert_subset_of_subset hsub₂).trans (Finset.subset_insert _ _))⟩
  | _, _, .orR1 _ ψ d₁ =>
      let ⟨e₁, he₁, hsub₁⟩ := seqCutFreeToNormalNDSubset hNeg d₁
      ⟨.orI1 ψ e₁, by simp [(NDeriv.isNormal_iff _).mp he₁], hsub₁⟩
  | _, _, .orR2 φ _ d₂ =>
      let ⟨e₂, he₂, hsub₂⟩ := seqCutFreeToNormalNDSubset hNeg d₂
      ⟨.orI2 φ e₂, by simp [(NDeriv.isNormal_iff _).mp he₂], hsub₂⟩
  | _, _, .cnegCnegL φ d₁ =>
      let ⟨e, he, hsub⟩ := seqCutFreeToNormalNDSubset hNeg d₁
      let m : NDeriv L [] φ := .cnegCnegE hNeg (.assume (.cneg (.cneg φ)))
      have hm : m.IsNormal := by simp [m]
      have hmSplit : m.isIntroOrElimSplit = false := by simp [m]
      ⟨e.substOpen φ m, he.substOpen hm hmSplit,
        substOpen1_oa_subset hsub (by simpa [m] using NDeriv.oa_substOpen_subset φ m e)⟩
  | _, _, .cnegCnegR _ d₁ =>
      let ⟨e, he, hsub⟩ := seqCutFreeToNormalNDSubset hNeg d₁
      ⟨.cnegCnegI hNeg e, by simp [(NDeriv.isNormal_iff _).mp he], hsub⟩
  | _, _, .cnegImpL φ ψ d₁ d₂ =>
      let ⟨e₁, he₁, hsub₁⟩ := seqCutFreeToNormalNDSubset hNeg d₁
      let ⟨e₂, he₂, hsub₂⟩ := seqCutFreeToNormalNDSubset hNeg d₂
      let m : NDeriv L [] (.cneg ψ) := .cnegImpE hNeg (.assume (.cneg (.imp φ ψ))) e₁
      have hm : m.IsNormal := by simp [m, (NDeriv.isNormal_iff _).mp he₁]
      have hmSplit : m.isIntroOrElimSplit = false := by simp [m]
      ⟨e₂.substOpen (.cneg ψ) m, he₂.substOpen hm hmSplit,
        substOpen_bin_oa_subset hsub₁ hsub₂
          (by simpa [m] using NDeriv.oa_substOpen_subset (.cneg ψ) m e₂)⟩
  | _, _, .cnegImpR φ ψ d₁ =>
      let ⟨e, he, hsub⟩ := seqCutFreeToNormalNDSubset hNeg d₁
      ⟨.cnegImpI hNeg φ ψ (e.abstractOpen0 φ), by simp [(NDeriv.isNormal_iff _).mp he],
        by simpa using erase_insert_subset_of_subset hsub⟩
  | _, _, .cnegAndL φ ψ d₁ d₂ =>
      let ⟨e₁, he₁, hsub₁⟩ := seqCutFreeToNormalNDSubset hNeg d₁
      let ⟨e₂, he₂, hsub₂⟩ := seqCutFreeToNormalNDSubset hNeg d₂
      ⟨.cnegAndE hNeg (.assume (.cneg (.and φ ψ)))
          (e₁.abstractOpen0 (.cneg φ)) (e₂.abstractOpen0 (.cneg ψ)),
        by simp [(NDeriv.isNormal_iff _).mp he₁, (NDeriv.isNormal_iff _).mp he₂],
        by
          simpa using Finset.union_subset
            (Finset.union_subset (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
              ((erase_insert_subset_of_subset hsub₁).trans (Finset.subset_insert _ _)))
            ((erase_insert_subset_of_subset hsub₂).trans (Finset.subset_insert _ _))⟩
  | _, _, .cnegAndR1 _ ψ d₁ =>
      let ⟨e₁, he₁, hsub₁⟩ := seqCutFreeToNormalNDSubset hNeg d₁
      ⟨.cnegAndI1 hNeg ψ e₁, by simp [(NDeriv.isNormal_iff _).mp he₁], hsub₁⟩
  | _, _, .cnegAndR2 φ _ d₂ =>
      let ⟨e₂, he₂, hsub₂⟩ := seqCutFreeToNormalNDSubset hNeg d₂
      ⟨.cnegAndI2 hNeg φ e₂, by simp [(NDeriv.isNormal_iff _).mp he₂], hsub₂⟩
  | _, _, .cnegOrL φ ψ d₁ =>
      let ⟨e, he, hsub⟩ := seqCutFreeToNormalNDSubset hNeg d₁
      let m₁ : NDeriv L [] (.cneg φ) := .cnegOrE1 hNeg (.assume (.cneg (.or φ ψ)))
      let m₂ : NDeriv L [] (.cneg ψ) := .cnegOrE2 hNeg (.assume (.cneg (.or φ ψ)))
      have hm₁ : m₁.IsNormal := by simp [m₁]
      have hm₂ : m₂.IsNormal := by simp [m₂]
      have hm₁Split : m₁.isIntroOrElimSplit = false := by simp [m₁]
      have hm₂Split : m₂.isIntroOrElimSplit = false := by simp [m₂]
      let e₁ := e.substOpen (.cneg φ) m₁
      have he₁ : e₁.IsNormal := he.substOpen hm₁ hm₁Split
      ⟨e₁.substOpen (.cneg ψ) m₂, he₁.substOpen hm₂ hm₂Split,
        substOpen2_oa_subset hsub
          (by simpa [e₁, m₁] using NDeriv.oa_substOpen_subset (.cneg φ) m₁ e)
          (by simpa [m₂] using NDeriv.oa_substOpen_subset (.cneg ψ) m₂ e₁)⟩
  | _, _, .cnegOrR _ _ d₁ d₂ =>
      let ⟨e₁, he₁, hsub₁⟩ := seqCutFreeToNormalNDSubset hNeg d₁
      let ⟨e₂, he₂, hsub₂⟩ := seqCutFreeToNormalNDSubset hNeg d₂
      ⟨.cnegOrI hNeg e₁ e₂,
        by simp [(NDeriv.isNormal_iff _).mp he₁, (NDeriv.isNormal_iff _).mp he₂],
        by simpa using Finset.union_subset hsub₁ hsub₂⟩
  | _, _, .exMiddle hEM φ d₁ d₂ =>
      let ⟨e₁, he₁, hsub₁⟩ := seqCutFreeToNormalNDSubset hNeg d₁
      let ⟨e₂, he₂, hsub₂⟩ := seqCutFreeToNormalNDSubset hNeg d₂
      ⟨.emRule (NatDedSystem.hasExMiddle_toSeqSystem _ ▸ hEM) φ
          (e₁.abstractOpen0 (.cneg φ)) (e₂.abstractOpen0 φ),
        by simp [(NDeriv.isNormal_iff _).mp he₁, (NDeriv.isNormal_iff _).mp he₂],
        by
          simpa using Finset.union_subset
            (erase_insert_subset_of_subset hsub₁)
            (erase_insert_subset_of_subset hsub₂)⟩
  | _, _, .gExMiddle hGEM φ ψ d₁ d₂ =>
      let ⟨e₁, he₁, hsub₁⟩ := seqCutFreeToNormalNDSubset hNeg d₁
      let ⟨e₂, he₂, hsub₂⟩ := seqCutFreeToNormalNDSubset hNeg d₂
      ⟨.gemRule (NatDedSystem.hasGExMiddle_toSeqSystem _ ▸ hGEM) φ ψ
          (e₁.abstractOpen0 (.imp φ ψ)) (e₂.abstractOpen0 φ),
        by simp [(NDeriv.isNormal_iff _).mp he₁, (NDeriv.isNormal_iff _).mp he₂],
        by
          simpa using Finset.union_subset
            (erase_insert_subset_of_subset hsub₁)
            (erase_insert_subset_of_subset hsub₂)⟩

private def padOpenList {L : NatDedSystem} (hEG : L.hasEM = true ∨ L.hasGEM = true) :
    ∀ (xs : List (Formula α)) {β : Formula α} (d : NDeriv L [] β),
      d.IsNormal → { d' : NDeriv L [] β // d'.IsNormal ∧ d'.oa = xs.toFinset ∪ d.oa }
  | [], _, d, hd => ⟨d, hd, by simp⟩
  | θ :: xs, _, d, hd =>
      let ⟨d₁, hd₁, hoa₁⟩ := padOpenList hEG xs d hd
      let ⟨d₂, hd₂, hoa₂⟩ := padOpenOne hEG θ d₁ hd₁
      ⟨d₂, hd₂, by
        rw [hoa₂, hoa₁, List.toFinset_cons]
        ext x
        simp only [Finset.mem_insert, Finset.mem_union]
        tauto⟩

/-- Pad a normal derivation `d : NDeriv L [] β` with `d.oa ⊆ Γ` up to exact open-assumption set
`Γ` whenever `L` includes `(EM)` or `(GEM)`. -/
noncomputable def padOpenFinset {L : NatDedSystem} (hEG : L.hasEM = true ∨ L.hasGEM = true)
    {Γ : Finset (Formula α)} {β : Formula α} (d : NDeriv L [] β) (hd : d.IsNormal)
    (hsub : d.oa ⊆ Γ) :
    { d' : NDeriv L [] β // d'.IsNormal ∧ d'.oa = Γ } :=
  let ⟨d', hd', hoa'⟩ := padOpenList hEG (Γ \ d.oa).toList d hd
  ⟨d', hd', by
    rw [hoa']
    ext x
    simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_toList, Finset.mem_sdiff]
    exact ⟨fun hx ↦ hx.elim And.left (fun h ↦ hsub h), fun hx ↦ by
      classical
      by_cases h : x ∈ d.oa
      · exact Or.inr h
      · exact Or.inl ⟨hx, h⟩⟩⟩

/-- Every cut-free sequent derivation in `L.toSeqSystem` (when `L.hasNeg = true` and `L` has `(EM)`
or `(GEM)`) yields a normal natural deduction derivation with exact open-assumption set `Γ`. -/
theorem seqCutFree_to_normalND_exact {L : NatDedSystem} (hNeg : L.hasNeg = true)
    (hEG : L.hasEM = true ∨ L.hasGEM = true) {Γ : Finset (Formula α)} {β : Formula α} :
    SeqCutFreeProves L.toSeqSystem Γ β → ∃ d' : NDeriv L [] β, d'.IsNormal ∧ d'.oa = Γ := by
  intro h
  rcases (seqCutFreeProves_iff L.toSeqSystem Γ β).mp h with ⟨d⟩
  obtain ⟨d₀, hd₀, hsub⟩ := seqCutFreeToNormalNDSubset hNeg d
  obtain ⟨d', hd', hoa⟩ := padOpenFinset hEG d₀ hd₀ hsub
  exact ⟨d', hd', hoa⟩

/-- Every cut-free derivation of an empty-antecedent sequent `∅ ⇒ β` in `L.toSeqSystem` (for any
`L` with `L.hasNeg = true`, including `nC`) yields a closed normal natural deduction derivation of
`β`. -/
theorem seqCutFree_empty_to_normalND {L : NatDedSystem} (hNeg : L.hasNeg = true)
    {β : Formula α} :
    SeqCutFreeProves L.toSeqSystem ∅ β → ∃ d' : NDeriv L [] β, d'.IsNormal ∧ d'.oa = ∅ := by
  intro h
  rcases (seqCutFreeProves_iff L.toSeqSystem ∅ β).mp h with ⟨d⟩
  obtain ⟨d', hd', hsub⟩ := seqCutFreeToNormalNDSubset hNeg d
  exact ⟨d', hd', Finset.subset_empty.mp hsub⟩

/-- Every cut-free sequent derivation in `L.toSeqSystem` (when `L.hasNeg = true`) yields a
normal natural deduction derivation with open assumptions included in `Γ`. -/
theorem seqCutFree_to_normalND_subset {L : NatDedSystem} (hNeg : L.hasNeg = true)
    {Γ : Finset (Formula α)} {β : Formula α} :
    SeqCutFreeProves L.toSeqSystem Γ β → ∃ d' : NDeriv L [] β, d'.IsNormal ∧ d'.oa ⊆ Γ := by
  intro h
  rcases (seqCutFreeProves_iff L.toSeqSystem Γ β).mp h with ⟨d⟩
  obtain ⟨d', hd', hsub⟩ := seqCutFreeToNormalNDSubset hNeg d
  exact ⟨d', hd', hsub⟩

end SeqToND

/-! ### Equivalence and Normalization Theorems -/

section MainTheorems

variable {α : Type u} [DecidableEq α]

/-- Provability equivalence between a connexive natural deduction system `L` (`L.hasNeg = true`)
and its companion sequent calculus `L.toSeqSystem`. -/
theorem equivalence_nd_seq {L : NatDedSystem} (hNeg : L.hasNeg = true) (φ : Formula α) :
    SeqProves L.toSeqSystem ∅ φ ↔ NatDedProves L φ := by
  constructor
  · intro h
    have hcf : SeqCutFreeProves L.toSeqSystem ∅ φ :=
      (cut_elimination_of_noPeirce (NatDedSystem.hasPeirce_toSeqSystem L)).mp h
    obtain ⟨d', _, hoa⟩ := seqCutFree_empty_to_normalND hNeg hcf
    exact (natDedProves_iff L φ).mpr ⟨d', hoa⟩
  · intro h
    rcases (natDedProves_iff L φ).mp h with ⟨d, hoa⟩
    exact nd_to_seq hNeg d hoa

/-- Provability equivalence between $\mathrm{nC}$ and $\mathrm{sC}$. -/
theorem equivalence_nC_sC (φ : Formula α) : SeqProves .sC ∅ φ ↔ NatDedProves .nC φ :=
  equivalence_nd_seq NatDedSystem.hasNeg_nC φ

/-- Provability equivalence between $\mathrm{nC3}$ and $\mathrm{sC3}$. -/
theorem equivalence_nC3_sC3 (φ : Formula α) : SeqProves .sC3 ∅ φ ↔ NatDedProves .nC3 φ :=
  equivalence_nd_seq NatDedSystem.hasNeg_nC3 φ

/-- Provability equivalence between $\mathrm{nMC}$ and $\mathrm{sMC}^*$. -/
theorem equivalence_nMC_sMCStar (φ : Formula α) :
    SeqProves .sMCStar ∅ φ ↔ NatDedProves .nMC φ :=
  equivalence_nd_seq NatDedSystem.hasNeg_nMC φ

/-- Provability equivalence between $\mathrm{nCN}$ and $\mathrm{sCN}^*$. -/
theorem equivalence_nCN_sCNStar (φ : Formula α) :
    SeqProves .sCNStar ∅ φ ↔ NatDedProves .nCN φ :=
  equivalence_nd_seq NatDedSystem.hasNeg_nCN φ

/-- Exact open-assumption normalization for systems with `(EM)` or `(GEM)` ($\mathrm{nC3}$,
$\mathrm{nMC}$, $\mathrm{nCN}$). -/
theorem normalization_exact {L : NatDedSystem} (hNeg : L.hasNeg = true)
    (hEG : L.hasEM = true ∨ L.hasGEM = true) {β : Formula α} (d : NDeriv L [] β) :
    ∃ d' : NDeriv L [] β, d'.IsNormal ∧ d'.oa = d.oa := by
  have hseq : SeqProves L.toSeqSystem d.oa β := nd_to_seq hNeg d rfl
  have hcf : SeqCutFreeProves L.toSeqSystem d.oa β :=
    (cut_elimination_of_noPeirce (NatDedSystem.hasPeirce_toSeqSystem L)).mp hseq
  exact seqCutFree_to_normalND_exact hNeg hEG hcf

/-- Exact normalization for closed derivations in $\mathrm{nC}$. -/
theorem normalization_closed_nC {β : Formula α} (d : NDeriv .nC [] β) (hoa : d.oa = ∅) :
    ∃ d' : NDeriv .nC [] β, d'.IsNormal ∧ d'.oa = ∅ := by
  have hseq : SeqProves .sC ∅ β := nd_to_seq NatDedSystem.hasNeg_nC d hoa
  have hcf : SeqCutFreeProves .sC ∅ β := cut_elimination_sC.mp hseq
  exact seqCutFree_empty_to_normalND NatDedSystem.hasNeg_nC hcf

/-- Uniform normalization with open-assumption inclusion across all connexive natural deduction
systems (`L.hasNeg = true`, including open derivations in $\mathrm{nC}$). -/
theorem normalization_subset {L : NatDedSystem} (hNeg : L.hasNeg = true)
    {β : Formula α} (d : NDeriv L [] β) :
    ∃ d' : NDeriv L [] β, d'.IsNormal ∧ d'.oa ⊆ d.oa := by
  have hseq : SeqProves L.toSeqSystem d.oa β := nd_to_seq hNeg d rfl
  have hcf : SeqCutFreeProves L.toSeqSystem d.oa β :=
    (cut_elimination_of_noPeirce (NatDedSystem.hasPeirce_toSeqSystem L)).mp hseq
  rcases (seqCutFreeProves_iff L.toSeqSystem d.oa β).mp hcf with ⟨dcf⟩
  obtain ⟨d', hd', hsub⟩ := seqCutFreeToNormalNDSubset hNeg dcf
  exact ⟨d', hd', hsub⟩

end MainTheorems

/-! ### Open-Assumption Counterexamples for `nC` and Non-Vacuity Witnesses -/

section CounterexamplesAndWitnesses

variable {α : Type u} [DecidableEq α]

private lemma isIntroRoot_false_of_isIntroOrElimSplit_false {L : NatDedSystem}
    {Γ : List (Formula α)} {φ : Formula α} {d : NDeriv L Γ φ}
    (h : d.isIntroOrElimSplit = false) : d.isIntroRoot = false := by
  cases d <;> first | rfl | exact absurd h (Bool.false_ne_true ∘ Eq.symm)

/-- Every non-assumption normal derivation in $\mathrm{nC}$ with empty bound context whose root is
not an introduction rule contains at least one non-atomic open assumption. -/
theorem normal_nC_elim_has_nonvar_oa :
    ∀ {φ : Formula α} (d : NDeriv .nC [] φ),
      d.IsNormal → d.isIntroRoot = false → d ≠ .assume φ →
      ∃ ψ ∈ d.oa, ∀ r : α, ψ ≠ .var r
  | _, .assume _, _, _, hne => absurd rfl hne
  | _, .bound i, _, _, _ => Fin.elim0 i
  | _, .impI _ _ _, _, hIntro, _ | _, .andI _ _, _, hIntro, _
  | _, .orI1 _ _, _, hIntro, _ | _, .orI2 _ _, _, hIntro, _
  | _, .cnegCnegI _ _, _, hIntro, _ | _, .cnegImpI _ _ _ _, _, hIntro, _
  | _, .cnegAndI1 _ _ _, _, hIntro, _ | _, .cnegAndI2 _ _ _, _, hIntro, _
  | _, .cnegOrI _ _ _, _, hIntro, _ => absurd hIntro (Bool.false_ne_true ∘ Eq.symm)
  | _, .emRule hEM _ _ _, _, _, _ => by simp at hEM
  | _, .gemRule hGEM _ _ _ _, _, _, _ => by simp at hGEM
  | _, .impE (φ := χ) (ψ := φ) d₁ d₂, hNorm, _, _ => by
      classical
      simp only [NDeriv.isNormal_iff, NDeriv.isNormal_impE, Bool.and_eq_true,
        Bool.not_eq_true'] at hNorm
      have hd₁Intro := isIntroRoot_false_of_isIntroOrElimSplit_false hNorm.1.1
      by_cases hAssm : d₁ = .assume (.imp χ φ)
      · exact ⟨.imp χ φ, by rw [hAssm]; simp, fun _ hr ↦ by cases hr⟩
      · obtain ⟨ψ, hψ, hnv⟩ := normal_nC_elim_has_nonvar_oa d₁ hNorm.1.2 hd₁Intro hAssm
        exact ⟨ψ, by simp [hψ], hnv⟩
  | _, .andE1 (φ := φ) (ψ := ψ) d₁, hNorm, _, _ => by
      classical
      simp only [NDeriv.isNormal_iff, NDeriv.isNormal_andE1, Bool.and_eq_true,
        Bool.not_eq_true'] at hNorm
      have hd₁Intro := isIntroRoot_false_of_isIntroOrElimSplit_false hNorm.1
      by_cases hAssm : d₁ = .assume (.and φ ψ)
      · exact ⟨.and φ ψ, by rw [hAssm]; simp, fun _ hr ↦ by cases hr⟩
      · obtain ⟨χ, hχ, hnv⟩ := normal_nC_elim_has_nonvar_oa d₁ hNorm.2 hd₁Intro hAssm
        exact ⟨χ, by simp [hχ], hnv⟩
  | _, .andE2 (φ := φ) (ψ := ψ) d₁, hNorm, _, _ => by
      classical
      simp only [NDeriv.isNormal_iff, NDeriv.isNormal_andE2, Bool.and_eq_true,
        Bool.not_eq_true'] at hNorm
      have hd₁Intro := isIntroRoot_false_of_isIntroOrElimSplit_false hNorm.1
      by_cases hAssm : d₁ = .assume (.and φ ψ)
      · exact ⟨.and φ ψ, by rw [hAssm]; simp, fun _ hr ↦ by cases hr⟩
      · obtain ⟨χ, hχ, hnv⟩ := normal_nC_elim_has_nonvar_oa d₁ hNorm.2 hd₁Intro hAssm
        exact ⟨χ, by simp [hχ], hnv⟩
  | _, .orE (φ := φ) (ψ := ψ) d₁ d₂ d₃, hNorm, _, _ => by
      classical
      simp only [NDeriv.isNormal_iff, NDeriv.isNormal_orE, Bool.and_eq_true,
        Bool.not_eq_true'] at hNorm
      have hd₁Intro := isIntroRoot_false_of_isIntroOrElimSplit_false hNorm.1.1.1
      by_cases hAssm : d₁ = .assume (.or φ ψ)
      · exact ⟨.or φ ψ, by rw [hAssm]; simp, fun _ hr ↦ by cases hr⟩
      · obtain ⟨χ, hχ, hnv⟩ := normal_nC_elim_has_nonvar_oa d₁ hNorm.1.1.2 hd₁Intro hAssm
        exact ⟨χ, by simp [hχ], hnv⟩
  | _, .cnegCnegE _ (φ := φ) d₁, hNorm, _, _ => by
      classical
      simp only [NDeriv.isNormal_iff, NDeriv.isNormal_cnegCnegE, Bool.and_eq_true,
        Bool.not_eq_true'] at hNorm
      have hd₁Intro := isIntroRoot_false_of_isIntroOrElimSplit_false hNorm.1
      by_cases hAssm : d₁ = .assume (.cneg (.cneg φ))
      · exact ⟨.cneg (.cneg φ), by rw [hAssm]; simp, fun _ hr ↦ by cases hr⟩
      · obtain ⟨χ, hχ, hnv⟩ := normal_nC_elim_has_nonvar_oa d₁ hNorm.2 hd₁Intro hAssm
        exact ⟨χ, by simp [hχ], hnv⟩
  | _, .cnegImpE _ (φ := φ) (ψ := ψ) d₁ d₂, hNorm, _, _ => by
      classical
      simp only [NDeriv.isNormal_iff, NDeriv.isNormal_cnegImpE, Bool.and_eq_true,
        Bool.not_eq_true'] at hNorm
      have hd₁Intro := isIntroRoot_false_of_isIntroOrElimSplit_false hNorm.1.1
      by_cases hAssm : d₁ = .assume (.cneg (.imp φ ψ))
      · exact ⟨.cneg (.imp φ ψ), by rw [hAssm]; simp, fun _ hr ↦ by cases hr⟩
      · obtain ⟨χ, hχ, hnv⟩ := normal_nC_elim_has_nonvar_oa d₁ hNorm.1.2 hd₁Intro hAssm
        exact ⟨χ, by simp [hχ], hnv⟩
  | _, .cnegAndE _ (φ := φ) (ψ := ψ) d₁ d₂ d₃, hNorm, _, _ => by
      classical
      simp only [NDeriv.isNormal_iff, NDeriv.isNormal_cnegAndE, Bool.and_eq_true,
        Bool.not_eq_true'] at hNorm
      have hd₁Intro := isIntroRoot_false_of_isIntroOrElimSplit_false hNorm.1.1.1
      by_cases hAssm : d₁ = .assume (.cneg (.and φ ψ))
      · exact ⟨.cneg (.and φ ψ), by rw [hAssm]; simp, fun _ hr ↦ by cases hr⟩
      · obtain ⟨χ, hχ, hnv⟩ := normal_nC_elim_has_nonvar_oa d₁ hNorm.1.1.2 hd₁Intro hAssm
        exact ⟨χ, by simp [hχ], hnv⟩
  | _, .cnegOrE1 _ (φ := φ) (ψ := ψ) d₁, hNorm, _, _ => by
      classical
      simp only [NDeriv.isNormal_iff, NDeriv.isNormal_cnegOrE1, Bool.and_eq_true,
        Bool.not_eq_true'] at hNorm
      have hd₁Intro := isIntroRoot_false_of_isIntroOrElimSplit_false hNorm.1
      by_cases hAssm : d₁ = .assume (.cneg (.or φ ψ))
      · exact ⟨.cneg (.or φ ψ), by rw [hAssm]; simp, fun _ hr ↦ by cases hr⟩
      · obtain ⟨χ, hχ, hnv⟩ := normal_nC_elim_has_nonvar_oa d₁ hNorm.2 hd₁Intro hAssm
        exact ⟨χ, by simp [hχ], hnv⟩
  | _, .cnegOrE2 _ (φ := φ) (ψ := ψ) d₁, hNorm, _, _ => by
      classical
      simp only [NDeriv.isNormal_iff, NDeriv.isNormal_cnegOrE2, Bool.and_eq_true,
        Bool.not_eq_true'] at hNorm
      have hd₁Intro := isIntroRoot_false_of_isIntroOrElimSplit_false hNorm.1
      by_cases hAssm : d₁ = .assume (.cneg (.or φ ψ))
      · exact ⟨.cneg (.or φ ψ), by rw [hAssm]; simp, fun _ hr ↦ by cases hr⟩
      · obtain ⟨χ, hχ, hnv⟩ := normal_nC_elim_has_nonvar_oa d₁ hNorm.2 hd₁Intro hAssm
        exact ⟨χ, by simp [hχ], hnv⟩

private lemma isIntroRoot_false_of_var_aux :
    ∀ {Γ : List (Formula α)} {φ : Formula α} (d : NDeriv .nC Γ φ),
      Γ = [] → (∃ p, φ = .var p) → d.isIntroRoot = false
  | _, _, .assume _, _, _ => rfl
  | _, _, .bound i, hΓ, _ => by subst hΓ; exact Fin.elim0 i
  | _, _, .impE _ _, _, _ | _, _, .andE1 _, _, _ | _, _, .andE2 _, _, _
  | _, _, .orE _ _ _, _, _ | _, _, .cnegCnegE _ _, _, _ | _, _, .cnegImpE _ _ _, _, _
  | _, _, .cnegAndE _ _ _ _, _, _ | _, _, .cnegOrE1 _ _, _, _
  | _, _, .cnegOrE2 _ _, _, _ => rfl
  | _, _, .impI _ _ _, _, ⟨_, hp⟩ | _, _, .andI _ _, _, ⟨_, hp⟩
  | _, _, .orI1 _ _, _, ⟨_, hp⟩ | _, _, .orI2 _ _, _, ⟨_, hp⟩
  | _, _, .cnegCnegI _ _, _, ⟨_, hp⟩ | _, _, .cnegImpI _ _ _ _, _, ⟨_, hp⟩
  | _, _, .cnegAndI1 _ _ _, _, ⟨_, hp⟩ | _, _, .cnegAndI2 _ _ _, _, ⟨_, hp⟩
  | _, _, .cnegOrI _ _ _, _, ⟨_, hp⟩ => by cases hp
  | _, _, .emRule hEM _ _ _, _, _ => by simp at hEM
  | _, _, .gemRule hGEM _ _ _ _, _, _ => by simp at hGEM

/-- Any normal derivation in $\mathrm{nC}$ of an atomic variable `var p` whose open assumptions are
all atomic variables must equal `NDeriv.assume (.var p)`. -/
theorem normal_nC_var_eq_assume {p : α} (d : NDeriv .nC [] (.var p)) (hd : d.IsNormal)
    (hVars : ∀ ψ ∈ d.oa, ∃ r : α, ψ = .var r) : d = .assume (.var p) := by
  classical
  by_contra hne
  obtain ⟨ψ, hψ, hnv⟩ :=
    normal_nC_elim_has_nonvar_oa d hd (isIntroRoot_false_of_var_aux d rfl ⟨p, rfl⟩) hne
  obtain ⟨r, rfl⟩ := hVars ψ hψ
  exact hnv r rfl

/-- Counterexample showing that for distinct atoms `p ≠ q`, `{p, q} ⇒ p` is cut-free provable in
$\mathrm{sC}$, whereas no normal derivation in $\mathrm{nC}$ of `p` has exact open-assumption set
`{p, q}`. -/
theorem erratum_lemma_nc_systems_nC_counterexample {p q : α} (hne : p ≠ q) :
    SeqCutFreeProves .sC {.var p, .var q} (.var p) ∧
      ¬ ∃ d' : NDeriv .nC [] (.var p), d'.IsNormal ∧ d'.oa = {.var p, .var q} := by
  refine ⟨(seqCutFreeProves_iff .sC _ _).mpr ⟨.init1 p {.var q}⟩, ?_⟩
  rintro ⟨d', hd', hoa⟩
  have hVars : ∀ ψ ∈ d'.oa, ∃ r : α, ψ = .var r := by
    intro ψ hψ
    rw [hoa] at hψ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hψ
    rcases hψ with rfl | rfl
    · exact ⟨p, rfl⟩
    · exact ⟨q, rfl⟩
  have heq := normal_nC_var_eq_assume d' hd' hVars
  have hoa' : d'.oa = {.var p} := by simp [heq]
  rw [hoa'] at hoa
  have hmem : Formula.var q ∈ ({.var p} : Finset (Formula α)) := by
    rw [hoa]
    simp
  simp only [Finset.mem_singleton, Formula.var.injEq] at hmem
  exact hne hmem.symm

end CounterexamplesAndWitnesses

section ConcreteWitnesses

/-- Concrete `Fin 2` counterexample showing `SeqCutFreeProves .sC {.var 0, .var 1} (.var 0)` with
no normal `nC` derivation having exact open-assumption set `{.var 0, .var 1}`. -/
theorem erratum_lemma_nc_systems_nC_counterexample_fin2 :
    SeqCutFreeProves (α := Fin 2) .sC {.var 0, .var 1} (.var 0) ∧
      ¬ ∃ d' : NDeriv (α := Fin 2) .nC [] (.var 0),
        d'.IsNormal ∧ d'.oa = {.var 0, .var 1} :=
  erratum_lemma_nc_systems_nC_counterexample (by decide : (0 : Fin 2) ≠ 1)

/-- Counterexample showing that a non-normal derivation `d` in $\mathrm{nC}$ with `oa(d) = {p, q}`
and `end(d) = p` has no normal derivation `d'` in $\mathrm{nC}$ with `oa(d') = oa(d)`. -/
theorem erratum_normalization_nC_counterexample {α : Type u} [DecidableEq α] {p q : α}
    (hne : p ≠ q) :
    ∃ d : NDeriv .nC [] (.var p), d.oa = {.var p, .var q} ∧
      ¬ ∃ d' : NDeriv .nC [] (.var p), d'.IsNormal ∧ d'.oa = {.var p, .var q} := by
  refine ⟨.impE (.impI (.var q) (.var p) (.assume (.var p))) (.assume (.var q)), ?_,
    (erratum_lemma_nc_systems_nC_counterexample hne).2⟩
  simp

/-- Concrete `Fin 2` counterexample showing open-assumption shrinkage under normalization in
$\mathrm{nC}$. -/
theorem erratum_normalization_nC_counterexample_fin2 :
    ∃ d : NDeriv (α := Fin 2) .nC [] (.var 0), d.oa = {.var 0, .var 1} ∧
      ¬ ∃ d' : NDeriv (α := Fin 2) .nC [] (.var 0),
        d'.IsNormal ∧ d'.oa = {.var 0, .var 1} :=
  erratum_normalization_nC_counterexample (by decide : (0 : Fin 2) ≠ 1)

/-- Positive non-vacuity witness: in $\mathrm{nC3}$ (with `(EM)`), a normal derivation of `.var 0`
with exact open-assumption set `{.var 0, .var 1}` exists. -/
theorem nonvacuity_nC3_exact_oa :
    ∃ d' : NDeriv (α := Fin 2) .nC3 [] (.var 0),
      d'.IsNormal ∧ d'.oa = {.var 0, .var 1} := by
  obtain ⟨d', hd', hoa⟩ :=
    padOpenOne (α := Fin 2) (L := .nC3) (Or.inl rfl) (.var 1) (.assume (.var 0)) (by simp)
  refine ⟨d', hd', ?_⟩
  rw [hoa, NDeriv.oa_assume]
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Positive non-vacuity witness: in $\mathrm{nMC}$ (with `(GEM)`), a normal derivation of `.var 0`
with exact open-assumption set `{.var 0, .var 1}` exists. -/
theorem nonvacuity_nMC_exact_oa :
    ∃ d' : NDeriv (α := Fin 2) .nMC [] (.var 0),
      d'.IsNormal ∧ d'.oa = {.var 0, .var 1} := by
  obtain ⟨d', hd', hoa⟩ :=
    padOpenOne (α := Fin 2) (L := .nMC) (Or.inr rfl) (.var 1) (.assume (.var 0)) (by simp)
  refine ⟨d', hd', ?_⟩
  rw [hoa, NDeriv.oa_assume]
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

end ConcreteWitnesses

end Papers.arxiv_2501_00498
