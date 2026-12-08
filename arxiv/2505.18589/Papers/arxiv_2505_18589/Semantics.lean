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

public import Papers.arxiv_2505_18589.Prerequisites.Logic.ProofTheory.SequentCalculus.MultiplicativeClassical
public import Papers.arxiv_2505_18589.Support

import Mathlib.Data.Fintype.Option

/-!
# Sequent-Based Base-Extension Semantics: Validity Characterization, Structural Rules, and Soundness

Characterization of structural and cut-free validity via `stBase` and `hsBase`, arbitrary-context
lifting of semantic entailment, admissibility of weakening and contraction, and soundness of the
multiplicative classical sequent calculus $\mathrm{CLp}$ (`arXiv:2505.18589v2`, Sections 2.2, 3, 5).

## Main declarations

- `valid_iff_entails_stBase`, `cutFreeValid_iff_entails_hsBase`.
- `entails_image_iff_arbitrary_contexts`, `entails_fin_iff_arbitrary_contexts`,
  `entails_iff_arbitrary_contexts`, `entails_insert_left_iff_arbitrary_contexts`,
  `Entails.apply_supports`, `Entails.apply_singleton`, `Entails.specialize_left`.
- `Entails.weaken_insert_left`, `Entails.weaken`, `Valid.weaken`, `CutFreeValid.weaken`,
  `Supports.contract`, `Entails.contract_left`, `Entails.apply_supports_contract`.
- `entails_init`..`valid_botR`, `clpDeriv_entails`, `clpProves_entails`, `soundness`,
  `cutFree_soundness`, `not_atomicDerives_stBase_empty_left`, `not_supports_hsBase_var_zero`,
  `not_valid_var_zero`, `cutFreeValid_excluded_middle`, `valid_excluded_middle`.

## Source correspondence

- `Sequent-PtS.tex` (`\label{thm:validity}`, lines 411–421):
  `valid_iff_entails_stBase`, `cutFreeValid_iff_entails_hsBase`.
- `Sequent-PtS.tex` (`\label{lemma:arbitrarycontexts}`,
  lines 437–446) and `appendix-proofs.tex` (lines 22–43):
  `entails_image_iff_arbitrary_contexts`, `entails_fin_iff_arbitrary_contexts`,
  `entails_iff_arbitrary_contexts`, `entails_insert_left_iff_arbitrary_contexts`,
  `Entails.apply_supports`, `Entails.apply_singleton`, `Entails.specialize_left`.
- `Sequent-PtS.tex` (`\label{lemma:weak}`,
  lines 448–456) and `appendix-proofs.tex` (lines 45–82):
  `Entails.weaken_insert_left`, `Entails.weaken`, `Valid.weaken`, `CutFreeValid.weaken`,
  `Supports.contract`, `Entails.contract_left`, `Entails.apply_supports_contract`.
- `Sequent-PtS.tex` (`\label{thm:soundness}`, lines 538–598;
  line 782) and `appendix-proofs.tex` (lines 85–109):
  `entails_init`..`valid_botR`, `clpDeriv_entails`, `clpProves_entails`, `soundness`,
  `cutFree_soundness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_18589

universe u

section ValidityAndStructuralRules
variable {At : Type u}

/-- Structural validity `Γ ⊩ Δ` coincides with `Γ ⊩_{stBase} Δ` in the minimal structural base. -/
theorem valid_iff_entails_stBase {Γ Δ : Finset (IntFormula At)} :
    Valid Γ Δ ↔ Entails stBase Γ Δ :=
  valid_iff.trans ⟨fun h ↦ h Set.Subset.rfl, fun h _ hB ↦ h.mono_base hB⟩
/-- Cut-free validity `Γ ⊩^cf Δ` coincides with `Γ ⊩_{hsBase} Δ` in the minimal cut-free base. -/
theorem cutFreeValid_iff_entails_hsBase {Γ Δ : Finset (IntFormula At)} :
    CutFreeValid Γ Δ ↔ Entails hsBase Γ Δ :=
  cutFreeValid_iff.trans ⟨fun h ↦ h Set.Subset.rfl, fun h _ hB ↦ h.mono_base hB⟩

/-! ### Entailment with Arbitrary Formula Contexts -/

private lemma atomSet_biUnion [DecidableEq At] {α : Type*} (s : Finset α) (g : α → Finset At) :
    atomSet (s.biUnion g) = s.biUnion fun x ↦ atomSet (g x) := by
  ext φ; simp only [mem_atomSet_iff, Finset.mem_biUnion]
  exact ⟨fun ⟨p, ⟨x, hx, hp⟩, hφ⟩ ↦ ⟨x, hx, p, hp, hφ⟩,
    fun ⟨x, hx, p, hp, hφ⟩ ↦ ⟨p, ⟨x, hx, hp⟩, hφ⟩⟩
private lemma biUnion_union_left {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s₁ s₂ : Finset α) (g : α → Finset β) :
    (s₁ ∪ s₂).biUnion g = s₁.biUnion g ∪ s₂.biUnion g := by
  ext x; simp [or_and_right, exists_or]
private lemma sCongr {B : SequentBase At} {S T : Finset (IntFormula At)} (hs : Supports B S)
    (h : ∀ χ, χ ∈ S ↔ χ ∈ T := by
      intro; grind [Finset.biUnion_insert, biUnion_union_left, atomSet_union]) :
    Supports B T := Finset.ext h ▸ hs
private lemma biUnion_update_ite [DecidableEq At] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Θ : ι → Finset (IntFormula At)) (k : ι) (S : Finset (IntFormula At)) :
    (Finset.univ.biUnion fun i ↦ if i = k then S else Θ i) =
      S ∪ (Finset.univ.erase k).biUnion Θ := by
  ext χ; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_erase]
  exact ⟨fun ⟨i, hi⟩ ↦ if h : i = k then Or.inl (by simp_all)
      else Or.inr ⟨i, ⟨h, trivial⟩, by simp_all⟩,
    by rintro (h | ⟨i, ⟨hik, -⟩, hi⟩); exacts [⟨k, by simp [h]⟩, ⟨i, by simp [hik, hi]⟩]⟩
private lemma sum_setDegree_update_ite {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Θ : ι → Finset (IntFormula At)) (k : ι) (S : Finset (IntFormula At)) :
    (∑ i : ι, setDegree (if i = k then S else Θ i)) =
      setDegree S + ∑ i ∈ Finset.univ.erase k, setDegree (Θ i) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]; simp only [↓reduceIte, add_right_inj]
  exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]

private lemma entails_image_arbitrary_contexts_aux [DecidableEq At] {ι : Type*} [Fintype ι]
    {B : SequentBase At} {f : ι → IntFormula At} {Δ : Finset (IntFormula At)}
    (hEnt : Entails B (Finset.univ.image f) Δ) :
    ∀ (m : ℕ) ⦃C : SequentBase At⦄, B ⊆ C → ∀ Θ : ι → Finset (IntFormula At),
      (∑ i : ι, setDegree (Θ i)) = m → (∀ i : ι, Supports C (insert (f i) (Θ i))) →
      Supports C (Finset.univ.biUnion Θ ∪ Δ) := by
  classical
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro C hBC Θ hm hΘ
    by_cases hm0 : m = 0
    · subst hm0
      have hdeg0 (i : ι) : setDegree (Θ i) = 0 := Finset.sum_eq_zero_iff.mp hm i (Finset.mem_univ i)
      let Θ_At : IntFormula At → Finset At := fun φ ↦
        if h : ∃ i : ι, f i = φ then extractAtoms (Θ h.choose) else ∅
      have hpick (i : ι) : ∃ j : ι, f j = f i ∧ atomSet (Θ_At (f i)) = Θ j := by
        have hex : ∃ j : ι, f j = f i := ⟨i, rfl⟩
        exact ⟨hex.choose, hex.choose_spec, by
          simp only [Θ_At, hex, ↓reduceDIte]
          exact atomSet_extractAtoms_of_setDegree_eq_zero (hdeg0 hex.choose)⟩
      have hprem : ∀ φ ∈ Finset.univ.image f, Supports C (insert φ (atomSet (Θ_At φ))) := by
        intro φ hφ; rcases Finset.mem_image.mp hφ with ⟨i, -, rfl⟩
        rcases hpick i with ⟨j, hfj, hΘj⟩; rw [hΘj, ← hfj]; exact hΘ j
      refine (entails_iff.mp hEnt hBC Θ_At hprem).weaken
        (Finset.union_subset_union_left fun χ hχ ↦ ?_)
      rw [atomSet_biUnion, Finset.mem_biUnion] at hχ
      rcases hχ with ⟨_, hφ, hχφ⟩; rcases Finset.mem_image.mp hφ with ⟨i, -, rfl⟩
      rcases hpick i with ⟨j, -, hΘj⟩
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hΘj ▸ hχφ⟩
    · have ⟨k, hk0⟩ : ∃ k : ι, setDegree (Θ k) ≠ 0 := by
        by_contra! hall; exact hm0 (hm.symm.trans (Finset.sum_eq_zero fun i _ ↦ hall i))
      rcases exists_pos_formulaDegree_of_setDegree_ne_zero hk0 with ⟨F, hF, hFpos⟩
      let Ω : Finset (IntFormula At) := (Θ k).erase F
      have hΘk : insert F Ω = Θ k := Finset.insert_erase hF
      have hdeg_k : formulaDegree F + setDegree Ω = setDegree (Θ k) := add_setDegree_erase hF
      have hsum_k : setDegree (Θ k) + ∑ i ∈ Finset.univ.erase k, setDegree (Θ i) = m := by
        rw [← hm, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have hgoal_eq : Finset.univ.biUnion Θ ∪ Δ =
          insert F (Ω ∪ (Finset.univ.erase k).biUnion Θ ∪ Δ) := by
        have hfun : (fun i ↦ if i = k then Θ k else Θ i) = Θ := by
          funext i; split_ifs with h <;> simp [h]
        have h1 : Finset.univ.biUnion Θ = Θ k ∪ (Finset.univ.erase k).biUnion Θ := by
          simpa [hfun] using biUnion_update_ite Θ k (Θ k)
        rw [h1, ← hΘk]; ext; grind
      have hFk : Supports C (insert F (insert (f k) Ω)) := by
        rw [Finset.insert_comm, hΘk]; exact hΘ k
      have runIH : ∀ ⦃D : SequentBase At⦄, C ⊆ D → ∀ S : Finset (IntFormula At),
          setDegree S < setDegree (Θ k) → Supports D (insert (f k) S) →
          Supports D (S ∪ (Finset.univ.erase k).biUnion Θ ∪ Δ) := by
        intro D hCD S hSlt hSk
        let Θ' : ι → Finset (IntFormula At) := fun i ↦ if i = k then S else Θ i
        have hdeg' : (∑ i : ι, setDegree (Θ' i)) < m := by rw [sum_setDegree_update_ite]; omega
        have hsupp' := ih _ hdeg' (hBC.trans hCD) Θ' rfl fun i ↦ by
          by_cases hik : i = k
          · subst hik; simpa [Θ'] using hSk
          · simpa [Θ', hik] using (hΘ i).mono hCD
        rwa [biUnion_update_ite] at hsupp'
      rw [hgoal_eq]
      cases F with
      | var _ => simp at hFpos
      | bot =>
        rw [supports_insert_bot] at hFk ⊢
        exact runIH Set.Subset.rfl Ω (by simp at hdeg_k; omega) hFk
      | and A B' =>
        rw [supports_insert_and] at hFk ⊢
        have := setDegree_insert_le A Ω; have := setDegree_insert_le B' Ω
        simp only [formulaDegree_and] at hdeg_k
        exact ⟨sCongr (runIH Set.Subset.rfl (insert A Ω) (by omega) (sCongr hFk.1)),
          sCongr (runIH Set.Subset.rfl (insert B' Ω) (by omega) (sCongr hFk.2))⟩
      | or A B' =>
        rw [supports_insert_or] at hFk ⊢
        have := setDegree_insert_le A (insert B' Ω); have := setDegree_insert_le B' Ω
        simp only [formulaDegree_or] at hdeg_k
        exact sCongr (runIH Set.Subset.rfl (insert A (insert B' Ω)) (by omega) (sCongr hFk))
      | imp A B' =>
        rw [supports_insert_imp, entails_singleton_left] at hFk ⊢
        refine fun ⦃D⦄ hCD Ω_At hA ↦ ?_
        have := setDegree_insert_le B' Ω; simp only [formulaDegree_imp] at hdeg_k
        have hdegS : setDegree (atomSet Ω_At ∪ insert B' Ω) < setDegree (Θ k) := by
          rw [setDegree_atomSet_union]; omega
        exact sCongr (runIH hCD (atomSet Ω_At ∪ insert B' Ω) hdegS (sCongr (hFk hCD Ω_At hA)))

/-- Finite-family characterization of `{f i} ⊩_B Δ` over arbitrary formula contexts `Θ i`. -/
theorem entails_image_iff_arbitrary_contexts [DecidableEq At] {ι : Type*} [Fintype ι]
    {B : SequentBase At} (f : ι → IntFormula At) (Δ : Finset (IntFormula At)) :
    Entails B (Finset.univ.image f) Δ ↔
      ∀ ⦃C : SequentBase At⦄, B ⊆ C → ∀ Θ : ι → Finset (IntFormula At),
        (∀ i : ι, Supports C (insert (f i) (Θ i))) → Supports C (Finset.univ.biUnion Θ ∪ Δ) := by
  refine ⟨fun hEnt C hBC Θ hΘ ↦
      entails_image_arbitrary_contexts_aux hEnt _ hBC Θ rfl hΘ, fun hrhs ↦ ?_⟩
  rw [entails_iff]; intro C hBC Θ_At hΘ
  have hsupp := hrhs hBC (fun i ↦ atomSet (Θ_At (f i))) fun i ↦
    hΘ (f i) (Finset.mem_image_of_mem f (Finset.mem_univ i))
  have hEq : (Finset.univ.biUnion fun i ↦ atomSet (Θ_At (f i))) =
      atomSet ((Finset.univ.image f).biUnion Θ_At) := by rw [atomSet_biUnion]; ext χ; simp
  rwa [hEq] at hsupp
/-- `Fin n`-indexed characterization of `{A i} ⊩_B Δ` over arbitrary formula contexts `Θ i`. -/
theorem entails_fin_iff_arbitrary_contexts [DecidableEq At] {n : ℕ} {B : SequentBase At}
    (A : Fin n → IntFormula At) (Δ : Finset (IntFormula At)) :
    Entails B (Finset.univ.image A) Δ ↔
      ∀ ⦃C : SequentBase At⦄, B ⊆ C → ∀ Θ : Fin n → Finset (IntFormula At),
        (∀ i : Fin n, Supports C (insert (A i) (Θ i))) → Supports C (Finset.univ.biUnion Θ ∪ Δ) :=
  entails_image_iff_arbitrary_contexts A Δ
/-- Set-indexed characterization of `Γ ⊩_B Δ` over arbitrary formula contexts `Θ A`. -/
theorem entails_iff_arbitrary_contexts [DecidableEq At] {B : SequentBase At}
    {Γ Δ : Finset (IntFormula At)} :
    Entails B Γ Δ ↔
      ∀ ⦃C : SequentBase At⦄, B ⊆ C → ∀ Θ : IntFormula At → Finset (IntFormula At),
        (∀ A ∈ Γ, Supports C (insert A (Θ A))) → Supports C (Γ.biUnion Θ ∪ Δ) := by
  have himg : (Finset.univ.image (Subtype.val : {A // A ∈ Γ} → IntFormula At)) = Γ := by ext; simp
  conv_lhs => rw [← himg]
  rw [entails_image_iff_arbitrary_contexts]
  refine ⟨fun h C hBC Θ hΘ ↦ ?_, fun h C hBC Θ hΘ ↦ ?_⟩
  · have hsupp := h hBC (fun a : {A // A ∈ Γ} ↦ Θ a.1) fun a ↦ hΘ a.1 a.2
    have hEq : (Finset.univ.biUnion fun a : {A // A ∈ Γ} ↦ Θ a.1) = Γ.biUnion Θ := by ext; simp
    rwa [hEq] at hsupp
  · let Θ' : IntFormula At → Finset (IntFormula At) := fun A ↦
      if hA : A ∈ Γ then Θ ⟨A, hA⟩ else ∅
    have hsupp := h hBC Θ' fun A hA ↦ by simpa [Θ', hA] using hΘ ⟨A, hA⟩
    have hEq : Γ.biUnion Θ' = Finset.univ.biUnion Θ := by
      ext χ; simp only [Θ', Finset.mem_biUnion, Finset.mem_univ, true_and, Subtype.exists]
      exact ⟨fun ⟨A, hA, hχ⟩ ↦ ⟨A, hA, by simpa [hA] using hχ⟩,
        fun ⟨A, hA, hχ⟩ ↦ ⟨A, hA, by simpa [hA] using hχ⟩⟩
    rwa [hEq] at hsupp

/-- Applies `insert A Γ ⊩_B Δ` in `C ⊇ B` to context `Ω` for `A` and family `Θ` on `Γ`. -/
theorem Entails.apply_supports [DecidableEq At] {B C : SequentBase At} {A : IntFormula At}
    {Γ Δ Ω : Finset (IntFormula At)} {Θ : IntFormula At → Finset (IntFormula At)}
    (hEnt : Entails B (insert A Γ) Δ) (hBC : B ⊆ C)
    (hA : Supports C (insert A Ω)) (hΓ : ∀ x ∈ Γ, Supports C (insert x (Θ x))) :
    Supports C (Ω ∪ Γ.biUnion Θ ∪ Δ) := by
  let f : Option {x // x ∈ Γ} → IntFormula At | none => A | some x => x.1
  let Θ' : Option {x // x ∈ Γ} → Finset (IntFormula At) | none => Ω | some x => Θ x.1
  have himg : Finset.univ.image f = insert A Γ := by ext; simp [f, Option.exists, eq_comm]
  have hsupp := (entails_image_iff_arbitrary_contexts f Δ).mp (himg.symm ▸ hEnt) hBC Θ' fun
    | none => hA | some x => hΓ x.1 x.2
  have hEq : Finset.univ.biUnion Θ' = Ω ∪ Γ.biUnion Θ := by ext; simp [Θ', Option.exists]
  rwa [hEq] at hsupp
/-- Characterization of `insert A Γ ⊩_B Δ` separating the context `Ω` of `A` from `Θ` on `Γ`. -/
theorem entails_insert_left_iff_arbitrary_contexts [DecidableEq At] {B : SequentBase At}
    (A : IntFormula At) (Γ Δ : Finset (IntFormula At)) :
    Entails B (insert A Γ) Δ ↔
      ∀ ⦃C : SequentBase At⦄, B ⊆ C → ∀ (Ω : Finset (IntFormula At))
        (Θ : IntFormula At → Finset (IntFormula At)),
        Supports C (insert A Ω) → (∀ x ∈ Γ, Supports C (insert x (Θ x))) →
        Supports C (Ω ∪ Γ.biUnion Θ ∪ Δ) := by
  refine ⟨fun hEnt C hBC Ω Θ hA hΓ ↦ hEnt.apply_supports hBC hA hΓ, fun hrhs ↦ ?_⟩
  rw [entails_iff_arbitrary_contexts]; intro C hBC Θ hΘ; rw [Finset.biUnion_insert]
  exact hrhs hBC (Θ A) Θ (hΘ A (Finset.mem_insert_self A Γ))
    fun x hx ↦ hΘ x (Finset.mem_insert_of_mem hx)
/-- Applies a single-antecedent entailment `{A} ⊩_B Δ` in `C ⊇ B` to a formula context `Ω`. -/
theorem Entails.apply_singleton [DecidableEq At] {B C : SequentBase At} {A : IntFormula At}
    {Δ Ω : Finset (IntFormula At)} (hEnt : Entails B {A} Δ) (hBC : B ⊆ C)
    (hA : Supports C (insert A Ω)) : Supports C (Ω ∪ Δ) := by
  have hEnt' : Entails B (insert A ∅) Δ := by simpa using hEnt
  simpa using hEnt'.apply_supports hBC hA (Θ := fun _ ↦ ∅) (by simp)
/-- Partial evaluation of `insert A Γ ⊩_B Δ` against `⊩_C insert A Ω`, yielding `Γ ⊩_C Ω ∪ Δ`. -/
theorem Entails.specialize_left [DecidableEq At] {B C : SequentBase At} {A : IntFormula At}
    {Γ Δ Ω : Finset (IntFormula At)} (hEnt : Entails B (insert A Γ) Δ) (hBC : B ⊆ C)
    (hA : Supports C (insert A Ω)) : Entails C Γ (Ω ∪ Δ) := by
  rw [entails_iff]; intro D hCD Θ hΘ
  have hsupp := hEnt.apply_supports (hBC.trans hCD) (hA.mono hCD)
    (Θ := fun x ↦ atomSet (Θ x)) hΘ
  rw [← atomSet_biUnion] at hsupp; exact sCongr hsupp

/-! ### Admissibility of Weakening and Contraction -/

/-- Admissibility of simultaneous left and right subset weakening for `Entails`. -/
theorem Entails.weaken {B : SequentBase At} {Γ Γ' Δ Δ' : Finset (IntFormula At)}
    (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ') (h : Entails B Γ Δ) : Entails B Γ' Δ' := by
  classical
  rw [entails_iff] at h ⊢; intro C hBC Θ hΘ
  refine (h hBC Θ fun φ hφ ↦ hΘ φ (hΓ hφ)).weaken (Finset.union_subset_union ?_ hΔ)
  rw [atomSet_biUnion, atomSet_biUnion]; exact Finset.biUnion_subset_biUnion_of_subset_left _ hΓ
/-- Admissibility of single-formula left weakening: if `Γ ⊩_B Δ`, then `insert A Γ ⊩_B Δ`. -/
theorem Entails.weaken_insert_left [DecidableEq At] {B : SequentBase At}
    {Γ Δ : Finset (IntFormula At)} (A : IntFormula At) (h : Entails B Γ Δ) :
    Entails B (insert A Γ) Δ := h.weaken (Finset.subset_insert A Γ) Finset.Subset.rfl
/-- Admissibility of simultaneous left and right subset weakening for `Valid`. -/
theorem Valid.weaken {Γ Γ' Δ Δ' : Finset (IntFormula At)}
    (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ') (h : Valid Γ Δ) : Valid Γ' Δ' :=
  valid_iff.mpr fun _ hB ↦ (valid_iff.mp h hB).weaken hΓ hΔ
/-- Admissibility of simultaneous left and right subset weakening for `CutFreeValid`. -/
theorem CutFreeValid.weaken {Γ Γ' Δ Δ' : Finset (IntFormula At)}
    (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ') (h : CutFreeValid Γ Δ) : CutFreeValid Γ' Δ' :=
  cutFreeValid_iff.mpr fun _ hB ↦ (cutFreeValid_iff.mp h hB).weaken hΓ hΔ
/-- Admissibility of right contraction for `Supports`. -/
theorem Supports.contract [DecidableEq At] {B : SequentBase At} {Γ : Finset (IntFormula At)}
    {A : IntFormula At} (h : Supports B (insert A (insert A Γ))) : Supports B (insert A Γ) := by
  simpa using h
/-- Admissibility of left contraction for `Entails`. -/
theorem Entails.contract_left [DecidableEq At] {B : SequentBase At}
    {Γ Δ : Finset (IntFormula At)} {A : IntFormula At}
    (h : Entails B (insert A (insert A Γ)) Δ) : Entails B (insert A Γ) Δ := by simpa using h
/-- Indexed contraction of two left formulas `A₁, A₂` against a shared context `Ω` in `C ⊇ B`. -/
theorem Entails.apply_supports_contract [DecidableEq At] {B C : SequentBase At}
    {A₁ A₂ : IntFormula At} {Γ Δ Ω : Finset (IntFormula At)}
    (hEnt : Entails B (insert A₁ (insert A₂ Γ)) Δ) (hBC : B ⊆ C)
    (hA₁ : Supports C (insert A₁ Ω)) (hA₂ : Supports C (insert A₂ Ω)) :
    Entails C Γ (Ω ∪ Δ) := by
  have h₂ := (hEnt.specialize_left hBC hA₁).specialize_left Set.Subset.rfl hA₂
  rwa [← Finset.union_assoc, Finset.union_idempotent] at h₂

/-! ### Soundness of Classical Propositional Sequent Calculus -/

/-- Base-entailment preservation for the initial axiom `insert A Γ ⇒ insert A Δ`. -/
theorem entails_init [DecidableEq At] {B : SequentBase At} {Γ Δ : Finset (IntFormula At)}
    {A : IntFormula At} : Entails B (insert A Γ) (insert A Δ) := by
  rw [entails_iff]; intro C _ Θ hΘ
  refine (hΘ A (Finset.mem_insert_self A Γ)).weaken fun χ hχ ↦ ?_
  rcases Finset.mem_insert.mp hχ with rfl | hχA
  · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  · rw [atomSet_biUnion]
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨A, Finset.mem_insert_self A Γ, hχA⟩)
/-- Validity of the initial axiom `insert A Γ ⇒ insert A Δ`. -/
theorem valid_init [DecidableEq At] {Γ Δ : Finset (IntFormula At)} {A : IntFormula At} :
    Valid (insert A Γ) (insert A Δ) := valid_iff_entails_stBase.mpr entails_init
/-- Base-entailment preservation for the left conjunction rule `L∧`. -/
theorem entails_andL [DecidableEq At] {B : SequentBase At} {A B' : IntFormula At}
    {Γ Δ : Finset (IntFormula At)} (h : Entails B (insert A (insert B' Γ)) Δ) :
    Entails B (insert (A.and B') Γ) Δ := by
  rw [entails_iff]; intro C hBC Θ hΘ
  obtain ⟨hA, hB⟩ := (supports_insert_and C A B' _).mp
    (hΘ (A.and B') (Finset.mem_insert_self _ _))
  exact sCongr (entails_iff.mp (h.apply_supports_contract hBC hA hB) Set.Subset.rfl Θ
    fun x hx ↦ hΘ x (Finset.mem_insert_of_mem hx))
/-- Validity preservation for the left conjunction rule `L∧`. -/
theorem valid_andL [DecidableEq At] {A B' : IntFormula At} {Γ Δ : Finset (IntFormula At)}
    (h : Valid (insert A (insert B' Γ)) Δ) : Valid (insert (A.and B') Γ) Δ :=
  valid_iff_entails_stBase.mpr (entails_andL (valid_iff_entails_stBase.mp h))
/-- Base-entailment preservation for the multiplicative right conjunction rule `R∧`. -/
theorem entails_andR [DecidableEq At] {B : SequentBase At} {A B' : IntFormula At}
    {Γ Δ Γ' Δ' : Finset (IntFormula At)} (h₁ : Entails B Γ (insert A Δ))
    (h₂ : Entails B Γ' (insert B' Δ')) : Entails B (Γ ∪ Γ') (insert (A.and B') (Δ ∪ Δ')) := by
  rw [entails_iff]; intro C hBC Θ hΘ
  have s₁ := entails_iff.mp h₁ hBC Θ fun x hx ↦ hΘ x (Finset.mem_union_left _ hx)
  have s₂ := entails_iff.mp h₂ hBC Θ fun x hx ↦ hΘ x (Finset.mem_union_right _ hx)
  have w₁ : Supports C (insert A (atomSet ((Γ ∪ Γ').biUnion Θ) ∪ (Δ ∪ Δ'))) :=
    s₁.weaken fun _ _ ↦ by grind [biUnion_union_left, atomSet_union]
  have w₂ : Supports C (insert B' (atomSet ((Γ ∪ Γ').biUnion Θ) ∪ (Δ ∪ Δ'))) :=
    s₂.weaken fun _ _ ↦ by grind [biUnion_union_left, atomSet_union]
  exact sCongr ((supports_insert_and C A B' _).mpr ⟨w₁, w₂⟩)
/-- Validity preservation for the multiplicative right conjunction rule `R∧`. -/
theorem valid_andR [DecidableEq At] {A B' : IntFormula At} {Γ Δ Γ' Δ' : Finset (IntFormula At)}
    (h₁ : Valid Γ (insert A Δ)) (h₂ : Valid Γ' (insert B' Δ')) :
    Valid (Γ ∪ Γ') (insert (A.and B') (Δ ∪ Δ')) :=
  valid_iff_entails_stBase.mpr
    (entails_andR (valid_iff_entails_stBase.mp h₁) (valid_iff_entails_stBase.mp h₂))
/-- Base-entailment preservation for the multiplicative left disjunction rule `L∨`. -/
theorem entails_orL [DecidableEq At] {B : SequentBase At} {A B' : IntFormula At}
    {Γ Δ Γ' Δ' : Finset (IntFormula At)} (h₁ : Entails B (insert A Γ) Δ)
    (h₂ : Entails B (insert B' Γ') Δ') : Entails B (insert (A.or B') (Γ ∪ Γ')) (Δ ∪ Δ') := by
  rw [entails_iff]; intro C hBC Θ hΘ
  have hOr : Supports C (insert B' (insert A (atomSet (Θ (A.or B'))))) :=
    sCongr ((supports_insert_or C A B' _).mp (hΘ (A.or B') (Finset.mem_insert_self _ _)))
  have s₂ : Supports C (insert A (atomSet (Γ'.biUnion Θ) ∪ atomSet (Θ (A.or B')) ∪ Δ')) :=
    sCongr (entails_iff.mp (h₂.specialize_left hBC hOr) Set.Subset.rfl Θ fun x hx ↦
      hΘ x (Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)))
  exact sCongr (entails_iff.mp (h₁.specialize_left hBC s₂) Set.Subset.rfl Θ fun x hx ↦
    hΘ x (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)))
/-- Validity preservation for the multiplicative left disjunction rule `L∨`. -/
theorem valid_orL [DecidableEq At] {A B' : IntFormula At} {Γ Δ Γ' Δ' : Finset (IntFormula At)}
    (h₁ : Valid (insert A Γ) Δ) (h₂ : Valid (insert B' Γ') Δ') :
    Valid (insert (A.or B') (Γ ∪ Γ')) (Δ ∪ Δ') :=
  valid_iff_entails_stBase.mpr
    (entails_orL (valid_iff_entails_stBase.mp h₁) (valid_iff_entails_stBase.mp h₂))
/-- Base-entailment preservation for the right disjunction rule `R∨`. -/
theorem entails_orR [DecidableEq At] {B : SequentBase At} {A B' : IntFormula At}
    {Γ Δ : Finset (IntFormula At)} (h : Entails B Γ (insert A (insert B' Δ))) :
    Entails B Γ (insert (A.or B') Δ) := by
  rw [entails_iff]; intro C hBC Θ hΘ
  have s := sCongr (T := insert A (insert B' (atomSet (Γ.biUnion Θ) ∪ Δ)))
    (entails_iff.mp h hBC Θ hΘ)
  exact sCongr ((supports_insert_or C A B' _).mpr s)
/-- Validity preservation for the right disjunction rule `R∨`. -/
theorem valid_orR [DecidableEq At] {A B' : IntFormula At} {Γ Δ : Finset (IntFormula At)}
    (h : Valid Γ (insert A (insert B' Δ))) : Valid Γ (insert (A.or B') Δ) :=
  valid_iff_entails_stBase.mpr (entails_orR (valid_iff_entails_stBase.mp h))
/-- Base-entailment preservation for the multiplicative left implication rule `L→`. -/
theorem entails_impL [DecidableEq At] {B : SequentBase At} {A B' : IntFormula At}
    {Γ Δ Γ' Δ' : Finset (IntFormula At)} (h₁ : Entails B Γ (insert A Δ))
    (h₂ : Entails B (insert B' Γ') Δ') : Entails B (insert (A.imp B') (Γ ∪ Γ')) (Δ ∪ Δ') := by
  rw [entails_iff]; intro C hBC Θ hΘ
  have hImp : Entails C {A} (insert B' (atomSet (Θ (A.imp B')))) :=
    (supports_insert_imp C A B' _).mp (hΘ (A.imp B') (Finset.mem_insert_self _ _))
  have s₁ : Supports C (insert A (atomSet (Γ.biUnion Θ) ∪ Δ)) :=
    sCongr (entails_iff.mp h₁ hBC Θ fun x hx ↦
      hΘ x (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)))
  have sB : Supports C (insert B' (atomSet (Γ.biUnion Θ) ∪ Δ ∪ atomSet (Θ (A.imp B')))) :=
    sCongr (hImp.apply_singleton Set.Subset.rfl s₁)
  exact sCongr (entails_iff.mp (h₂.specialize_left hBC sB) Set.Subset.rfl Θ fun x hx ↦
    hΘ x (Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)))
/-- Validity preservation for the multiplicative left implication rule `L→`. -/
theorem valid_impL [DecidableEq At] {A B' : IntFormula At} {Γ Δ Γ' Δ' : Finset (IntFormula At)}
    (h₁ : Valid Γ (insert A Δ)) (h₂ : Valid (insert B' Γ') Δ') :
    Valid (insert (A.imp B') (Γ ∪ Γ')) (Δ ∪ Δ') :=
  valid_iff_entails_stBase.mpr
    (entails_impL (valid_iff_entails_stBase.mp h₁) (valid_iff_entails_stBase.mp h₂))
/-- Base-entailment preservation for the right implication rule `R→`. -/
theorem entails_impR [DecidableEq At] {B : SequentBase At} {A B' : IntFormula At}
    {Γ Δ : Finset (IntFormula At)} (h : Entails B (insert A Γ) (insert B' Δ)) :
    Entails B Γ (insert (A.imp B') Δ) := by
  rw [entails_iff]; intro C hBC Θ hΘ
  refine sCongr ((supports_insert_imp C A B' (atomSet (Γ.biUnion Θ) ∪ Δ)).mpr ?_)
  rw [entails_singleton_left]; refine fun ⦃D⦄ hCD Ω_At hA ↦ ?_
  exact sCongr (entails_iff.mp (h.specialize_left (hBC.trans hCD) hA) Set.Subset.rfl Θ
    fun x hx ↦ (hΘ x hx).mono hCD)
/-- Validity preservation for the right implication rule `R→`. -/
theorem valid_impR [DecidableEq At] {A B' : IntFormula At} {Γ Δ : Finset (IntFormula At)}
    (h : Valid (insert A Γ) (insert B' Δ)) : Valid Γ (insert (A.imp B') Δ) :=
  valid_iff_entails_stBase.mpr (entails_impR (valid_iff_entails_stBase.mp h))
/-- Base-entailment preservation for the left falsum axiom `insert .bot Γ ⇒ Δ`. -/
theorem entails_botL [DecidableEq At] {B : SequentBase At} {Γ Δ : Finset (IntFormula At)} :
    Entails B (insert .bot Γ) Δ := by
  rw [entails_iff]; intro C _ Θ hΘ
  refine ((supports_insert_bot C _).mp (hΘ .bot (Finset.mem_insert_self .bot Γ))).weaken
    fun χ hχ ↦ Finset.mem_union_left _ ?_
  rw [atomSet_biUnion]; exact Finset.mem_biUnion.mpr ⟨.bot, Finset.mem_insert_self .bot Γ, hχ⟩
/-- Validity of the left falsum axiom `insert .bot Γ ⇒ Δ`. -/
theorem valid_botL [DecidableEq At] {Γ Δ : Finset (IntFormula At)} : Valid (insert .bot Γ) Δ :=
  valid_iff_entails_stBase.mpr entails_botL
/-- Base-entailment preservation for the right falsum weakening rule `R⊥`. -/
theorem entails_botR [DecidableEq At] {B : SequentBase At} {Γ Δ : Finset (IntFormula At)}
    (h : Entails B Γ Δ) : Entails B Γ (insert .bot Δ) := by
  rw [entails_iff]; intro C hBC Θ hΘ
  exact sCongr ((supports_insert_bot C _).mpr (entails_iff.mp h hBC Θ hΘ))
/-- Validity preservation for the right falsum weakening rule `R⊥`. -/
theorem valid_botR [DecidableEq At] {Γ Δ : Finset (IntFormula At)} (h : Valid Γ Δ) :
    Valid Γ (insert .bot Δ) :=
  valid_iff_entails_stBase.mpr (entails_botR (valid_iff_entails_stBase.mp h))

/-- Every cut-free $\mathrm{CLp}$ derivation `d : CLpDeriv Γ Δ` is semantically entailed in `B`. -/
theorem clpDeriv_entails [DecidableEq At] {B : SequentBase At} {Γ Δ : Finset (IntFormula At)}
    (d : IntFormula.CLpDeriv Γ Δ) : Entails B Γ Δ := by
  induction d with
  | init => exact entails_init | botL => exact entails_botL | botR _ ih => exact entails_botR ih
  | andL _ _ _ ih => exact entails_andL ih | andR _ _ _ _ ih₁ ih₂ => exact entails_andR ih₁ ih₂
  | orL _ _ _ _ ih₁ ih₂ => exact entails_orL ih₁ ih₂ | orR _ _ _ ih => exact entails_orR ih
  | impL _ _ _ _ ih₁ ih₂ => exact entails_impL ih₁ ih₂ | impR _ _ _ ih => exact entails_impR ih
/-- Provability in $\mathrm{CLp}$ implies semantic entailment in every atomic sequent base `B`. -/
theorem clpProves_entails {B : SequentBase At} {Γ Δ : Finset (IntFormula At)}
    (h : IntFormula.CLpProves Γ Δ) : Entails B Γ Δ := by
  classical
  rcases IntFormula.clpProves_iff.mp h with ⟨d⟩; exact clpDeriv_entails d
/-- Soundness of $\mathrm{CLp}$ with respect to structural validity `Valid`. -/
theorem soundness {Γ Δ : Finset (IntFormula At)} (h : IntFormula.CLpProves Γ Δ) : Valid Γ Δ :=
  valid_iff_entails_stBase.mpr (clpProves_entails h)
/-- Soundness of $\mathrm{CLp}$ with respect to cut-free validity `CutFreeValid`. -/
theorem cutFree_soundness {Γ Δ : Finset (IntFormula At)} (h : IntFormula.CLpProves Γ Δ) :
    CutFreeValid Γ Δ :=
  cutFreeValid_iff_entails_hsBase.mpr (clpProves_entails h)

/-! ### Semantic Consistency and Concrete Non-Vacuity -/

private lemma atomicDeduction_stBase_nonempty_left [DecidableEq At] {Γ_At Δ_At : Finset At}
    (d : AtomicDeduction stBase Γ_At Δ_At) : Γ_At.Nonempty := by
  induction d with
  | @axiomWeaken Γ₀ Δ₀ Θ_At Ω_At hr =>
    rcases mem_stBase_iff.mp hr with ⟨p, Γ', Δ', hEq⟩ | ⟨p, Γ₁, Δ₁, Γ₂, Δ₂, hEq⟩
    · have hc := congrArg AtomicSequentRule.conclusion hEq
      simp only [AtomicSequentRule.atomicAxiom_conclusion, ainitRule_conclusion,
        AtomicSequent.mk.injEq] at hc
      exact ⟨p, Finset.mem_union_right _ (hc.1 ▸ Finset.mem_insert_self p Γ')⟩
    · have hp := congrArg AtomicSequentRule.premises hEq; simp at hp
  | mix r Θ Ω hr _ ih =>
    rcases mem_stBase_iff.mp hr with ⟨p, Γ', Δ', rfl⟩ | ⟨p, Γ₁, Δ₁, Γ₂, Δ₂, rfl⟩
    · simp only [ainitRule_conclusion]
      exact ⟨p, Finset.mem_union_right _ (Finset.mem_insert_self p Γ')⟩
    · let i₀ : Fin (acutRule p Γ₁ Δ₁ Γ₂ Δ₂).premises.length := ⟨0, by simp⟩
      rcases ih i₀ with ⟨q, hq⟩
      simp only [i₀, acutRule_premises, List.get_eq_getElem, List.getElem_cons_zero] at hq
      simp only [acutRule_conclusion]
      rcases Finset.mem_union.mp hq with hqΘ | hqΓ₁
      · exact ⟨q, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ i₀, hqΘ⟩)⟩
      · exact ⟨q, Finset.mem_union_right _ (Finset.mem_union_left _ hqΓ₁)⟩

/-- No atomic sequent with empty antecedent is derivable in `stBase`. -/
theorem not_atomicDerives_stBase_empty_left (Δ_At : Finset At) :
    ¬ AtomicDerives (stBase : SequentBase At) ∅ Δ_At := by
  classical
  rintro h; rcases atomicDerives_iff.mp h with ⟨d⟩
  exact Finset.not_nonempty_empty (atomicDeduction_stBase_nonempty_left d)
/-- Concrete non-support sanity check: `hsBase` does not support the singleton atom `{var 0}`. -/
theorem not_supports_hsBase_var_zero : ¬ Supports (hsBase : SequentBase ℕ) {IntFormula.var 0} :=
  fun h ↦ not_atomicDerives_stBase_empty_left {0}
    ((supports_singleton_var_iff _ 0).mp (h.mono hsBase_subset_stBase))
/-- Concrete invalidity sanity check: `∅ ⇒ {var 0}` is not structurally valid over `ℕ`. -/
theorem not_valid_var_zero : ¬ Valid (∅ : Finset (IntFormula ℕ)) {IntFormula.var 0} := by
  rw [valid_iff_entails_stBase, entails_empty_left, supports_singleton_var_iff]
  exact not_atomicDerives_stBase_empty_left {0}
/-- Concrete non-vacuity check: excluded middle `(var 0).or (var 0).neg` is cut-free valid. -/
theorem cutFreeValid_excluded_middle :
    CutFreeValid (∅ : Finset (IntFormula ℕ)) {(IntFormula.var 0).or (IntFormula.var 0).neg} := by
  apply cutFree_soundness; rw [IntFormula.clpProves_iff]
  let p : IntFormula ℕ := IntFormula.var 0
  have d₀ : IntFormula.CLpDeriv (insert p ∅) (insert IntFormula.bot (insert p ∅)) :=
    Finset.insert_comm p IntFormula.bot ∅ ▸ IntFormula.CLpDeriv.init ∅ (insert IntFormula.bot ∅) p
  have d₁ : IntFormula.CLpDeriv ∅ (insert p (insert p.neg ∅)) :=
    Finset.insert_comm p.neg p ∅ ▸ IntFormula.neg_def p ▸
      IntFormula.CLpDeriv.impR p IntFormula.bot d₀
  exact ⟨by simpa using IntFormula.CLpDeriv.orR p p.neg d₁⟩
/-- Concrete non-vacuity check: excluded middle `(var 0).or (var 0).neg` is structurally valid. -/
theorem valid_excluded_middle :
    Valid (∅ : Finset (IntFormula ℕ)) {(IntFormula.var 0).or (IntFormula.var 0).neg} :=
  cutFreeValid_excluded_middle.valid

end ValidityAndStructuralRules

end Papers.arxiv_2505_18589
