module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Barroso-Nascimento, Ekaterina
   Piotrovskaya, Elaine Pimentel, "A Sequent Calculus Perspective on Base-Extension Semantics
   (Technical Report)", arXiv:2505.18589 (v1), https://arxiv.org/abs/2505.18589. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_18589.Defs

/-!
# Sequent-Based Base-Extension Semantics: Support, Entailment, and Validity

Inductive support relation `Supports`, confluence of right-hand connective decomposition on finite
sets of formulas, semantic entailment `Entails`, structural validity `Valid`, cut-free validity
`CutFreeValid`, base monotonicity, and right weakening (`arXiv:2505.18589v2`, Section 2.2).

## Main declarations

- `Supports`, `Entails`, `Valid`, `CutFreeValid`, `CutFreeValid.valid`.
- `Supports.mono`, `Entails.mono_base`, `Supports.weaken_atomSet`, `Supports.weaken_insert`,
  `Supports.weaken`.
- Semantic clause equivalences `supports_atomSet_iff`, `supports_insert_bot`,
  `supports_insert_and`, `supports_insert_or`, `supports_insert_imp`, `entails_empty_left`,
  `entails_singleton_left`.

## Source correspondence

- `Sequent-PtS.tex` (`\label{def:support}`, lines 346–366):
  `Supports`, `Entails`, `supports_atomSet_iff`, `supports_insert_and`, `supports_insert_or`,
  `supports_insert_imp`, `supports_insert_bot`, `entails_iff`.
- `Sequent-PtS.tex` (`\label{def:validity}`, lines 368–370):
  `Valid`, `CutFreeValid`, `valid_iff`, `cutFreeValid_iff`, `CutFreeValid.valid`.
- `Sequent-PtS.tex` (`\label{lm:monotonicity}`, lines 407–409) and
  `appendix-proofs.tex` (lines 1–19): `Supports.mono`,
  `Entails.mono_base`.
- `Sequent-PtS.tex` (`\label{lemma:weak}`, lines 448–450, right
  weakening) and `appendix-proofs.tex` (lines 45–64):
  `Supports.weaken_insert`, `Supports.weaken`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_18589

universe u

section SupportAndValidity
variable {At : Type u}

private def SupportsAux [DecidableEq At] (Δ : Finset (IntFormula At)) (B : SequentBase At) : Prop :=
  if setDegree Δ = 0 then AtomicDerives B ∅ (extractAtoms Δ)
  else ∀ φ : IntFormula At, match φ with
    | .var _ => True
    | .bot => .bot ∈ Δ → SupportsAux (Δ.erase .bot) B
    | .and A B' => .and A B' ∈ Δ →
        SupportsAux (insert A (Δ.erase (.and A B'))) B ∧
        SupportsAux (insert B' (Δ.erase (.and A B'))) B
    | .or A B' => .or A B' ∈ Δ → SupportsAux (insert A (insert B' (Δ.erase (.or A B')))) B
    | .imp A B' => .imp A B' ∈ Δ → ∀ ⦃C : SequentBase At⦄, B ⊆ C → ∀ Θ_At : Finset At,
        SupportsAux (insert A (atomSet Θ_At)) C →
        SupportsAux (atomSet Θ_At ∪ insert B' (Δ.erase (.imp A B'))) C
termination_by setDegree Δ
decreasing_by
  · have h := add_setDegree_erase ‹.bot ∈ Δ›; simp at h; omega
  · have h := add_setDegree_erase ‹.and A B' ∈ Δ›
    have := setDegree_insert_le A (Δ.erase (.and A B')); simp at h; omega
  · have h := add_setDegree_erase ‹.and A B' ∈ Δ›
    have := setDegree_insert_le B' (Δ.erase (.and A B')); simp at h; omega
  · have h := add_setDegree_erase ‹.or A B' ∈ Δ›
    have := setDegree_insert_le A (insert B' (Δ.erase (.or A B')))
    have := setDegree_insert_le B' (Δ.erase (.or A B')); simp at h; omega
  · have h := add_setDegree_erase ‹.imp A B' ∈ Δ›; have := setDegree_insert_le A (atomSet Θ_At)
    simp at h this; omega
  · have h := add_setDegree_erase ‹.imp A B' ∈ Δ›
    have := setDegree_insert_le B' (Δ.erase (.imp A B'))
    rw [setDegree_atomSet_union]; simp at h; omega

private def StepRel [DecidableEq At] (R : SequentBase At → Finset (IntFormula At) → Prop)
    (φ : IntFormula At) (B : SequentBase At) (Γ₀ : Finset (IntFormula At)) : Prop :=
  match φ with
  | .var _ => False
  | .bot => R B Γ₀
  | .and A B' => R B (insert A Γ₀) ∧ R B (insert B' Γ₀)
  | .or A B' => R B (insert A (insert B' Γ₀))
  | .imp A B' => ∀ ⦃C : SequentBase At⦄, B ⊆ C → ∀ Θ_At : Finset At,
      SupportsAux (insert A (atomSet Θ_At)) C → R C (atomSet Θ_At ∪ insert B' Γ₀)
private abbrev StepAt [DecidableEq At] (B : SequentBase At) (φ : IntFormula At)
    (Γ₀ : Finset (IntFormula At)) : Prop := StepRel (fun B' S ↦ SupportsAux S B') φ B Γ₀

private lemma supportsAux_of_eq_zero [DecidableEq At] {Δ : Finset (IntFormula At)}
    {B : SequentBase At} (h : setDegree Δ = 0) :
    SupportsAux Δ B ↔ AtomicDerives B ∅ (extractAtoms Δ) := by rw [SupportsAux]; simp [h]
private lemma supportsAux_of_ne_zero [DecidableEq At] {Δ : Finset (IntFormula At)}
    {B : SequentBase At} (h : setDegree Δ ≠ 0) :
    SupportsAux Δ B ↔ ∀ φ ∈ Δ, 0 < formulaDegree φ → StepAt B φ (Δ.erase φ) := by
  rw [SupportsAux]; simp only [h, ↓reduceIte]
  refine ⟨fun hΔ φ hφ hpos ↦ by have hs := hΔ φ; cases φ <;> simp_all [StepAt, StepRel],
    fun hΔ φ ↦ ?_⟩
  cases φ with
  | var _ => trivial
  | bot | and _ _ | or _ _ | imp _ _ => exact fun hφ ↦ hΔ _ hφ (by simp)

private lemma sCongr [DecidableEq At] {B : SequentBase At} {S T : Finset (IntFormula At)}
    (hs : SupportsAux S B)
    (h : ∀ χ, χ ∈ S ↔ χ ∈ T := by intro; simp only [Finset.mem_union, Finset.mem_insert]; grind) :
    SupportsAux T B := Finset.ext h ▸ hs
private lemma insert₂_comm [DecidableEq At] (a b c : IntFormula At) (S : Finset (IntFormula At)) :
    insert a (insert b (insert c S)) = insert c (insert a (insert b S)) := by
  rw [Finset.insert_comm b c, Finset.insert_comm a c]

private lemma supportsAux_mono [DecidableEq At] {Δ : Finset (IntFormula At)}
    {B C : SequentBase At} (hsupp : SupportsAux Δ B) (hBC : B ⊆ C) : SupportsAux Δ C := by
  by_cases hzero : setDegree Δ = 0
  · rw [supportsAux_of_eq_zero hzero] at hsupp ⊢; exact hsupp.mono_base hBC
  · rw [supportsAux_of_ne_zero hzero] at hsupp ⊢
    intro φ hφ hpos; have hstep := hsupp φ hφ hpos; have h_er := add_setDegree_erase hφ
    cases φ with
    | var _ => simp at hpos
    | bot => exact supportsAux_mono hstep hBC
    | and A B' => exact ⟨supportsAux_mono hstep.1 hBC, supportsAux_mono hstep.2 hBC⟩
    | or A B' => exact supportsAux_mono hstep hBC
    | imp _ _ => exact fun _ hCD Θ_At hA ↦ hstep (hBC.trans hCD) Θ_At hA
termination_by setDegree Δ
decreasing_by
  · simp at h_er; omega
  · have := setDegree_insert_le A (Δ.erase (.and A B')); simp at h_er; omega
  · have := setDegree_insert_le B' (Δ.erase (.and A B')); simp at h_er; omega
  · have := setDegree_insert_le A (insert B' (Δ.erase (.or A B')))
    have := setDegree_insert_le B' (Δ.erase (.or A B')); simp at h_er; omega

private lemma supportsAux_weaken_atomSet [DecidableEq At] {Δ : Finset (IntFormula At)}
    {B : SequentBase At} (Ω_At : Finset At) (hsupp : SupportsAux Δ B) :
    SupportsAux (atomSet Ω_At ∪ Δ) B := by
  by_cases hzero : setDegree Δ = 0
  · have hzero' : setDegree (atomSet Ω_At ∪ Δ) = 0 := by rwa [setDegree_atomSet_union]
    rw [supportsAux_of_eq_zero hzero] at hsupp; rw [supportsAux_of_eq_zero hzero']
    exact hsupp.weaken Finset.Subset.rfl fun _ hp ↦
      mem_extractAtoms_iff.mpr (Finset.mem_union.mpr (Or.inr (mem_extractAtoms_iff.mp hp)))
  · have hzero' : setDegree (atomSet Ω_At ∪ Δ) ≠ 0 := by rwa [setDegree_atomSet_union]
    rw [supportsAux_of_ne_zero hzero] at hsupp; rw [supportsAux_of_ne_zero hzero']
    intro φ hφ hpos
    have hnot : φ ∉ atomSet Ω_At := fun hm ↦ by
      rcases mem_atomSet_iff.mp hm with ⟨_, -, rfl⟩; simp at hpos
    have hφΔ : φ ∈ Δ := (Finset.mem_union.mp hφ).elim (fun hΩ ↦ absurd hΩ hnot) id
    have her : (atomSet Ω_At ∪ Δ).erase φ = atomSet Ω_At ∪ Δ.erase φ := by
      ext ψ; simp only [Finset.mem_erase, Finset.mem_union]; grind
    rw [her]; have hstep := hsupp φ hφΔ hpos; have h_er := add_setDegree_erase hφΔ
    cases φ with
    | var _ => simp at hpos
    | bot => exact supportsAux_weaken_atomSet Ω_At hstep
    | and A B' => simp only [StepAt, StepRel, ← Finset.union_insert]
                  exact ⟨supportsAux_weaken_atomSet Ω_At hstep.1,
                    supportsAux_weaken_atomSet Ω_At hstep.2⟩
    | or A B' => simp only [StepAt, StepRel, ← Finset.union_insert]
                 exact supportsAux_weaken_atomSet Ω_At hstep
    | imp A B' => simp only [StepAt, StepRel, ← Finset.union_insert]; intro _ hBC Θ_At hA
                  exact sCongr (supportsAux_weaken_atomSet Ω_At (hstep hBC Θ_At hA))
termination_by setDegree Δ
decreasing_by
  · simp at h_er; omega
  · have := setDegree_insert_le A (Δ.erase (.and A B')); simp at h_er; omega
  · have := setDegree_insert_le B' (Δ.erase (.and A B')); simp at h_er; omega
  · have := setDegree_insert_le A (insert B' (Δ.erase (.or A B')))
    have := setDegree_insert_le B' (Δ.erase (.or A B')); simp at h_er; omega
  · have := setDegree_insert_le B' (Δ.erase (.imp A B'))
    rw [setDegree_atomSet_union]; simp at h_er; omega

private abbrev StepIffLt [DecidableEq At] (m : ℕ) : Prop :=
  ∀ {Γ : Finset (IntFormula At)} {B' : SequentBase At} (χ : IntFormula At),
    0 < formulaDegree χ → setDegree Γ + formulaDegree χ < m →
    (SupportsAux (insert χ Γ) B' ↔ StepAt B' χ Γ)
private abbrev WeakenLt [DecidableEq At] (m : ℕ) : Prop :=
  ∀ {Γ : Finset (IntFormula At)} {A : IntFormula At} {B' : SequentBase At},
    setDegree Γ + formulaDegree A < m → SupportsAux Γ B' → SupportsAux (insert A Γ) B'

private lemma stepAt_insert_iff [DecidableEq At] {m : ℕ} (hK : StepIffLt (At := At) m)
    {Γ' : Finset (IntFormula At)} {φ ψ : IntFormula At} {B : SequentBase At}
    (hposφ : 0 < formulaDegree φ) (hposψ : 0 < formulaDegree ψ)
    (hm : formulaDegree ψ + formulaDegree φ + setDegree Γ' ≤ m) :
    StepAt B ψ (insert φ Γ') ↔ StepRel (fun B' S ↦ StepAt B' φ S) ψ B Γ' := by
  cases ψ with
  | var _ => simp at hposψ
  | bot => simp only [formulaDegree_bot] at hm; exact hK φ hposφ (by omega)
  | and C D =>
    simp only [formulaDegree_and] at hm
    change SupportsAux (insert C (insert φ Γ')) B ∧ SupportsAux (insert D (insert φ Γ')) B ↔ _
    have := setDegree_insert_le C Γ'; have := setDegree_insert_le D Γ'
    rw [Finset.insert_comm C φ, Finset.insert_comm D φ,
      hK φ hposφ (by omega), hK φ hposφ (by omega)]; rfl
  | or C D =>
    simp only [formulaDegree_or] at hm
    change SupportsAux (insert C (insert D (insert φ Γ'))) B ↔ _
    have := setDegree_insert_le C (insert D Γ'); have := setDegree_insert_le D Γ'
    rw [insert₂_comm C D φ, hK φ hposφ (by omega)]; rfl
  | imp C D =>
    simp only [formulaDegree_imp] at hm
    change (∀ ⦃C_base : SequentBase At⦄, B ⊆ C_base → ∀ Θ_At : Finset At,
      SupportsAux (insert C (atomSet Θ_At)) C_base →
      SupportsAux (atomSet Θ_At ∪ insert D (insert φ Γ')) C_base) ↔ _
    refine forall₂_congr fun _ _ ↦ forall₂_congr fun Θ_At _ ↦ ?_
    have := setDegree_insert_le D Γ'
    have eq : atomSet Θ_At ∪ insert D (insert φ Γ') = insert φ (atomSet Θ_At ∪ insert D Γ') := by
      ext; simp only [Finset.mem_union, Finset.mem_insert]; grind
    rw [eq, hK φ hposφ (by rw [setDegree_atomSet_union]; omega)]

private lemma stepAt_comm [DecidableEq At] {m : ℕ} (hK : StepIffLt (At := At) m)
    {Γ' : Finset (IntFormula At)} {φ ψ : IntFormula At} {B : SequentBase At}
    (hposφ : 0 < formulaDegree φ) (hposψ : 0 < formulaDegree ψ)
    (hm : formulaDegree φ + formulaDegree ψ + setDegree Γ' ≤ m)
    (hφ : StepAt B φ (insert ψ Γ')) : StepAt B ψ (insert φ Γ') := by
  have h₁ := (stepAt_insert_iff hK hposψ hposφ hm).mp hφ
  rw [stepAt_insert_iff hK hposφ hposψ (by omega)]
  cases φ with
  | var _ => simp at hposφ
  | bot => cases ψ with
    | var _ => simp at hposψ
    | bot | and _ _ | or _ _ | imp _ _ => exact h₁
  | and _ _ => cases ψ with
    | var _ => simp at hposψ
    | bot => exact h₁
    | and _ _ => exact ⟨⟨sCongr h₁.1.1, sCongr h₁.2.1⟩, ⟨sCongr h₁.1.2, sCongr h₁.2.2⟩⟩
    | or _ _ => exact ⟨sCongr h₁.1, sCongr h₁.2⟩
    | imp _ _ => exact fun _ hBC Θ hC ↦ ⟨sCongr (h₁.1 hBC Θ hC), sCongr (h₁.2 hBC Θ hC)⟩
  | or _ _ => cases ψ with
    | var _ => simp at hposψ
    | bot => exact h₁
    | and _ _ => exact ⟨sCongr h₁.1, sCongr h₁.2⟩
    | or _ _ => exact sCongr h₁
    | imp _ _ => exact fun _ hBC Θ hC ↦ sCongr (h₁ hBC Θ hC)
  | imp _ _ => cases ψ with
    | var _ => simp at hposψ
    | bot => exact h₁
    | and _ _ => exact ⟨fun _ hBC Θ hA ↦ sCongr (h₁ hBC Θ hA).1,
        fun _ hBC Θ hA ↦ sCongr (h₁ hBC Θ hA).2⟩
    | or _ _ => exact fun _ hBC Θ hC ↦ sCongr (h₁ hBC Θ hC)
    | imp _ _ => exact fun _ hBC Θ₂ hC _ hCD Θ₁ hA₁ ↦ sCongr (
        h₁ (hBC.trans hCD) Θ₁ hA₁ Set.Subset.rfl Θ₂ (supportsAux_mono hC hCD))

private lemma stepAt_of_supportsAux [DecidableEq At] {m : ℕ} (hW : WeakenLt (At := At) m)
    {Γ : Finset (IntFormula At)} {φ : IntFormula At} {B : SequentBase At}
    (hpos : 0 < formulaDegree φ) (hm : setDegree Γ + formulaDegree φ ≤ m)
    (hΓ : SupportsAux Γ B) : StepAt B φ Γ := by
  cases φ with
  | var _ => simp at hpos
  | bot => exact hΓ
  | and A₁ A₂ => simp at hm; exact ⟨hW (by omega) hΓ, hW (by omega) hΓ⟩
  | or A₁ A₂ =>
    simp at hm; have h₂ := hW (A := A₂) (by omega) hΓ; have := setDegree_insert_le A₂ Γ
    exact hW (by omega) h₂
  | imp A₁ A₂ =>
    simp at hm; intro C hBC Θ_At _; rw [Finset.union_insert]
    exact hW (by rw [setDegree_atomSet_union]; omega)
      (supportsAux_weaken_atomSet Θ_At (supportsAux_mono hΓ hBC))

private lemma stepAt_and_weaken_deg [DecidableEq At] (m : ℕ) :
    StepIffLt (At := At) (m + 1) ∧ WeakenLt (At := At) (m + 1) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hK_lt : StepIffLt (At := At) m := fun _ hpos hlt ↦
      (ih _ (Nat.lt_of_lt_of_le hlt le_rfl)).1 _ hpos (Nat.lt_succ_self _)
    have hW_lt : WeakenLt (At := At) m := fun hlt ↦
      (ih _ (Nat.lt_of_lt_of_le hlt le_rfl)).2 (Nat.lt_succ_self _)
    have hKm : StepIffLt (At := At) (m + 1) := by
      intro Γ B φ hpos hm; replace hm : setDegree Γ + formulaDegree φ ≤ m := by omega
      by_cases hmem : φ ∈ Γ
      · rw [Finset.insert_eq_of_mem hmem]
        refine ⟨stepAt_of_supportsAux hW_lt hpos hm, fun hstep ↦ ?_⟩
        have := add_setDegree_erase hmem; have hΓ_eq := Finset.insert_erase hmem
        rw [← hΓ_eq]; apply (hK_lt φ hpos (by omega)).mpr
        rw [← hΓ_eq, stepAt_insert_iff hK_lt hpos hpos (by omega)] at hstep
        cases φ with
        | var _ => simp at hpos
        | bot => exact hstep
        | and _ _ => exact ⟨sCongr hstep.1.1, sCongr hstep.2.2⟩
        | or _ _ => exact sCongr hstep
        | imp _ _ => exact fun _ hBC Θ hA₁ ↦ sCongr (hstep hBC Θ hA₁ Set.Subset.rfl Θ hA₁)
      · have := setDegree_insert_of_notMem hmem; have her := Finset.erase_insert hmem
        rw [supportsAux_of_ne_zero (by omega)]
        refine ⟨fun hall ↦ by simpa [her] using hall φ (Finset.mem_insert_self φ Γ) hpos,
          fun hφ ψ hψ hposψ ↦ ?_⟩
        rcases Finset.mem_insert.mp hψ with rfl | hψΓ
        · simpa [her] using hφ
        · have hneq : ψ ≠ φ := fun hEq ↦ hmem (hEq ▸ hψΓ)
          have := add_setDegree_erase hψΓ; rw [Finset.erase_insert_of_ne hneq.symm]
          rw [← Finset.insert_erase hψΓ] at hφ
          exact stepAt_comm hK_lt hpos hposψ (by omega) hφ
    refine ⟨hKm, fun {Γ A B} hm hΓ ↦ ?_⟩
    cases A with
    | var p => simpa using supportsAux_weaken_atomSet {p} hΓ
    | bot | and _ _ | or _ _ | imp _ _ =>
      exact (hKm _ (by simp) hm).mpr (stepAt_of_supportsAux hW_lt (by simp) (by omega) hΓ)

private lemma supportsAux_insert_iff_stepAt [DecidableEq At] {Γ : Finset (IntFormula At)}
    {φ : IntFormula At} {B : SequentBase At} (hpos : 0 < formulaDegree φ) :
    SupportsAux (insert φ Γ) B ↔ StepAt B φ Γ :=
  (stepAt_and_weaken_deg (setDegree Γ + formulaDegree φ)).1 φ hpos (Nat.lt_succ_self _)

/-- Support relation `⊩_B Δ` for a finite set of formulas `Δ` in sequent base `B`. -/
def Supports (B : SequentBase At) (Δ : Finset (IntFormula At)) : Prop := by
  classical exact SupportsAux Δ B
private lemma supports_iff_aux [inst : DecidableEq At] {B : SequentBase At}
    {Δ : Finset (IntFormula At)} : Supports B Δ ↔ SupportsAux Δ B := by
  unfold Supports; exact Subsingleton.elim (Classical.decEq At) inst ▸ Iff.rfl

/-- Semantic entailment `Γ ⊩_B Δ` in base `B` over extensions `C ⊇ B` and atomic contexts. -/
def Entails (B : SequentBase At) (Γ Δ : Finset (IntFormula At)) : Prop := by
  classical exact ∀ ⦃C : SequentBase At⦄, B ⊆ C → ∀ Θ : IntFormula At → Finset At,
    (∀ A ∈ Γ, Supports C (insert A (atomSet (Θ A)))) → Supports C (atomSet (Γ.biUnion Θ) ∪ Δ)
/-- Characterization of semantic entailment `Γ ⊩_B Δ` via base extensions and atomic contexts. -/
theorem entails_iff [inst : DecidableEq At] {B : SequentBase At} {Γ Δ : Finset (IntFormula At)} :
    Entails B Γ Δ ↔ ∀ ⦃C : SequentBase At⦄, B ⊆ C → ∀ Θ : IntFormula At → Finset At,
      (∀ A ∈ Γ, Supports C (insert A (atomSet (Θ A)))) →
        Supports C (atomSet (Γ.biUnion Θ) ∪ Δ) := by
  unfold Entails; exact Subsingleton.elim (Classical.decEq At) inst ▸ Iff.rfl

/-- Base monotonicity of support: if `Supports B Δ` and `B ⊆ C`, then `Supports C Δ`. -/
theorem Supports.mono {B C : SequentBase At} {Δ : Finset (IntFormula At)}
    (h : Supports B Δ) (hBC : B ⊆ C) : Supports C Δ := by
  classical exact supports_iff_aux.mpr (supportsAux_mono (supports_iff_aux.mp h) hBC)
/-- Base monotonicity of entailment: if `Entails B Γ Δ` and `B ⊆ C`, then `Entails C Γ Δ`. -/
theorem Entails.mono_base {B C : SequentBase At} {Γ Δ : Finset (IntFormula At)}
    (h : Entails B Γ Δ) (hBC : B ⊆ C) : Entails C Γ Δ := by
  classical
  rw [entails_iff] at h ⊢; exact fun _ hCD Θ hΘ ↦ h (hBC.trans hCD) Θ hΘ
/-- Right weakening of support by an atomic context `atomSet Ω_At`. -/
theorem Supports.weaken_atomSet [DecidableEq At] {B : SequentBase At}
    {Δ : Finset (IntFormula At)} (Ω_At : Finset At) (h : Supports B Δ) :
    Supports B (atomSet Ω_At ∪ Δ) :=
  supports_iff_aux.mpr (supportsAux_weaken_atomSet Ω_At (supports_iff_aux.mp h))
/-- Right weakening of support by inserting a single formula `A`. -/
theorem Supports.weaken_insert [DecidableEq At] {B : SequentBase At}
    {Γ : Finset (IntFormula At)} (A : IntFormula At) (h : Supports B Γ) :
    Supports B (insert A Γ) :=
  supports_iff_aux.mpr ((stepAt_and_weaken_deg (setDegree Γ + formulaDegree A)).2
    (Nat.lt_succ_self _) (supports_iff_aux.mp h))

private lemma supports_union_right [DecidableEq At] {B : SequentBase At}
    {Γ : Finset (IntFormula At)} (h : Supports B Γ) :
    ∀ Δ : Finset (IntFormula At), Supports B (Γ ∪ Δ) := fun Δ ↦ by
  induction Δ using Finset.induction_on with
  | empty => simpa using h
  | insert a _ _ ih => rw [Finset.union_insert]; exact ih.weaken_insert a

/-- Subset weakening of support: if `Γ ⊆ Γ'` and `Supports B Γ`, then `Supports B Γ'`. -/
theorem Supports.weaken {B : SequentBase At} {Γ Γ' : Finset (IntFormula At)}
    (hsub : Γ ⊆ Γ') (h : Supports B Γ) : Supports B Γ' := by
  classical exact Finset.union_eq_right.mpr hsub ▸ supports_union_right h Γ'

/-- Atomic support clause: `Supports B (atomSet Γ_At)` iff `AtomicDerives B ∅ Γ_At`. -/
@[simp] theorem supports_atomSet_iff (B : SequentBase At) (Γ_At : Finset At) :
    Supports B (atomSet Γ_At) ↔ AtomicDerives B ∅ Γ_At := by
  classical
  rw [supports_iff_aux, supportsAux_of_eq_zero (setDegree_atomSet Γ_At), extractAtoms_atomSet]
/-- Empty-succedent support reduces to `AtomicDerives B ∅ ∅`. -/
@[simp] theorem supports_empty_iff (B : SequentBase At) :
    Supports B ∅ ↔ AtomicDerives B ∅ ∅ := by simpa using supports_atomSet_iff B ∅
/-- Singleton atomic support reduces to `AtomicDerives B ∅ {p}`. -/
@[simp] theorem supports_singleton_var_iff (B : SequentBase At) (p : At) :
    Supports B {IntFormula.var p} ↔ AtomicDerives B ∅ {p} := by
  simpa using supports_atomSet_iff B {p}
/-- Semantic clause for falsum `bot`: `Supports B (insert .bot Γ) ↔ Supports B Γ`. -/
@[simp] theorem supports_insert_bot [DecidableEq At] (B : SequentBase At)
    (Γ : Finset (IntFormula At)) : Supports B (insert .bot Γ) ↔ Supports B Γ := by
  rw [supports_iff_aux, supports_iff_aux]; exact supportsAux_insert_iff_stepAt (by simp)
/-- Semantic clause for singleton falsum `{.bot}`. -/
@[simp] theorem supports_singleton_bot (B : SequentBase At) :
    Supports B {.bot} ↔ Supports B ∅ := by classical simpa using supports_insert_bot B ∅
/-- Semantic clause for conjunction `A.and B'`. -/
@[simp] theorem supports_insert_and [DecidableEq At] (B : SequentBase At)
    (A B' : IntFormula At) (Γ : Finset (IntFormula At)) :
    Supports B (insert (A.and B') Γ) ↔ Supports B (insert A Γ) ∧ Supports B (insert B' Γ) := by
  rw [supports_iff_aux, supports_iff_aux, supports_iff_aux]
  exact supportsAux_insert_iff_stepAt (by simp)
/-- Semantic clause for singleton conjunction `{A.and B'}`. -/
@[simp] theorem supports_singleton_and (B : SequentBase At) (A B' : IntFormula At) :
    Supports B {A.and B'} ↔ Supports B {A} ∧ Supports B {B'} := by
  classical simpa using supports_insert_and B A B' ∅
/-- Semantic clause for disjunction `A.or B'`. -/
@[simp] theorem supports_insert_or [DecidableEq At] (B : SequentBase At)
    (A B' : IntFormula At) (Γ : Finset (IntFormula At)) :
    Supports B (insert (A.or B') Γ) ↔ Supports B (insert A (insert B' Γ)) := by
  rw [supports_iff_aux, supports_iff_aux]; exact supportsAux_insert_iff_stepAt (by simp)
/-- Semantic clause for singleton disjunction `{A.or B'}`. -/
@[simp] theorem supports_singleton_or [DecidableEq At] (B : SequentBase At) (A B' : IntFormula At) :
    Supports B {A.or B'} ↔ Supports B {A, B'} := by simpa using supports_insert_or B A B' ∅
/-- Empty-antecedent entailment `∅ ⊩_B Δ` coincides with `Supports B Δ`. -/
@[simp] theorem entails_empty_left (B : SequentBase At) (Δ : Finset (IntFormula At)) :
    Entails B ∅ Δ ↔ Supports B Δ := by
  classical
  rw [entails_iff]; exact ⟨fun h ↦ by simpa using h Set.Subset.rfl (fun _ ↦ ∅) (by simp),
    fun h _ hBC _ _ ↦ by simpa using h.mono hBC⟩

/-- Single-formula left entailment `{A} ⊩_B Δ` characterized via atomic contexts `Θ_At`. -/
theorem entails_singleton_left [DecidableEq At] (B : SequentBase At) (A : IntFormula At)
    (Δ : Finset (IntFormula At)) : Entails B {A} Δ ↔ ∀ ⦃C : SequentBase At⦄, B ⊆ C →
      ∀ Θ_At : Finset At, Supports C (insert A (atomSet Θ_At)) → Supports C (atomSet Θ_At ∪ Δ) := by
  rw [entails_iff]
  exact ⟨fun h _ hBC Θ_At hA ↦ by simpa using h hBC (fun _ ↦ Θ_At) (by simpa using hA),
    fun h _ hBC Θ hΘ ↦ by simpa using h hBC (Θ A) (hΘ A (Finset.mem_singleton_self A))⟩

/-- Semantic clause for implication `A.imp B'`. -/
@[simp] theorem supports_insert_imp [DecidableEq At] (B : SequentBase At)
    (A B' : IntFormula At) (Γ : Finset (IntFormula At)) :
    Supports B (insert (A.imp B') Γ) ↔ Entails B {A} (insert B' Γ) := by
  rw [supports_iff_aux, supportsAux_insert_iff_stepAt (by simp), StepAt, StepRel,
    entails_singleton_left]; simp_rw [supports_iff_aux]
/-- Semantic clause for singleton implication `{A.imp B'}`. -/
@[simp] theorem supports_singleton_imp (B : SequentBase At) (A B' : IntFormula At) :
    Supports B {A.imp B'} ↔ Entails B {A} {B'} := by
  classical simpa using supports_insert_imp B A B' ∅

/-- Structural validity `Γ ⊩ Δ`, holding when `Γ ⊩_B Δ` for all bases `B ⊇ stBase`. -/
def Valid (Γ Δ : Finset (IntFormula At)) : Prop :=
  ∀ ⦃B : SequentBase At⦄, stBase ⊆ B → Entails B Γ Δ
/-- Definitional unfolding of `Valid`. -/
lemma valid_def (Γ Δ : Finset (IntFormula At)) :
    Valid Γ Δ = (∀ ⦃B : SequentBase At⦄, stBase ⊆ B → Entails B Γ Δ) := by rfl
/-- Characterization of structural validity `Valid Γ Δ` via extensions of `stBase`. -/
theorem valid_iff {Γ Δ : Finset (IntFormula At)} :
    Valid Γ Δ ↔ ∀ ⦃B : SequentBase At⦄, stBase ⊆ B → Entails B Γ Δ := by rfl

/-- Cut-free validity `Γ ⊩^cf Δ`, holding when `Γ ⊩_B Δ` for all bases `B ⊇ hsBase`. -/
def CutFreeValid (Γ Δ : Finset (IntFormula At)) : Prop :=
  ∀ ⦃B : SequentBase At⦄, hsBase ⊆ B → Entails B Γ Δ
/-- Definitional unfolding of `CutFreeValid`. -/
lemma cutFreeValid_def (Γ Δ : Finset (IntFormula At)) :
    CutFreeValid Γ Δ = (∀ ⦃B : SequentBase At⦄, hsBase ⊆ B → Entails B Γ Δ) := by rfl
/-- Characterization of cut-free validity `CutFreeValid Γ Δ` via extensions of `hsBase`. -/
theorem cutFreeValid_iff {Γ Δ : Finset (IntFormula At)} :
    CutFreeValid Γ Δ ↔ ∀ ⦃B : SequentBase At⦄, hsBase ⊆ B → Entails B Γ Δ := by rfl
/-- Cut-free validity implies structural validity since `hsBase ⊆ stBase`. -/
theorem CutFreeValid.valid {Γ Δ : Finset (IntFormula At)} (h : CutFreeValid Γ Δ) :
    Valid Γ Δ := fun _ hB ↦ h (hsBase_subset_stBase.trans hB)

end SupportAndValidity

end Papers.arxiv_2505_18589
