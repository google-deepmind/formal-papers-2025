module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Mierzewski, "Probabilistically
   stable revision and comparative probability: a representation theorem and applications",
   arXiv:2509.02495 (v1), https://arxiv.org/abs/2509.02495. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02495.SystemP
public import Mathlib.Data.Fin.VecNotation

/-!
# The Nonmonotonic Logic of Leitgeb Acceptance and Selection Structures

This module formalizes Sections 3.2 and 3.3 of Krzysztof Mierzewski, *Probabilistically stable
revision and comparative probability: a representation theorem and applications*
(`arXiv:2509.02495v1`), establishing the nonmonotonic inference properties of `tauConseq` and
`lockeanConseq`, regular counterexamples to disjunctive case reasoning and Cautious Cut, the
impossibility of order-minimization semantics for $\tau$-generated revision, and $t$-representable
selection structures under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_02495.tauConseq_refl`, `Papers.arxiv_2509_02495.tauConseq_mono_right`,
  `Papers.arxiv_2509_02495.tauConseq_inter_right`, `Papers.arxiv_2509_02495.tauConseq_wand`,
  `Papers.arxiv_2509_02495.tauConseq_vcm`,
  `Papers.arxiv_2509_02495.tauConseq_inter_of_not_compl`: $(\mathsf{Ref})$,
  $(\mathsf{Right\ Weakening})$, $(\mathsf{And})$, $(\mathsf{WAnd})$, $(\mathsf{VCM})$, and
  Rational Monotonicity $(\mathsf{RM})$ for $\tau$-consequence and $\tau_t$-models.
- `Papers.arxiv_2509_02495.lockeanConseq`, `Papers.arxiv_2509_02495.isSystemO_lockeanConseq`:
  Lockean conditional-probability consequence and soundness for System $\mathsf{O}$.
- `Papers.arxiv_2509_02495.exists_regular_not_or_exOr_wor_tauConseq`,
  `Papers.arxiv_2509_02495.exists_regular_not_cut_tauConseq`, `Papers.arxiv_2509_02495.urnDist`,
  `Papers.arxiv_2509_02495.urnDist_fails_or_exOr_wor`: regular counterexamples to
  $(\mathsf{Or})$, $(\mathsf{exOr})$, $(\mathsf{WOr})$, and $(\mathsf{Cut})$, plus the $4$-$3$-$3$
  urn example.
- `Papers.arxiv_2509_02495.minOrder`, `Papers.arxiv_2509_02495.nonRationalizableDist`,
  `Papers.arxiv_2509_02495.not_exists_minOrder_eq_stableRevisionOp`,
  `Papers.arxiv_2509_02495.RepresentsSelection`,
  `Papers.arxiv_2509_02495.IsRepresentableSelection`,
  `Papers.arxiv_2509_02495.IsRegularRepresentableSelection`,
  `Papers.arxiv_2509_02495.isRegularRepresentableSelection_iff`: order-minimization
  non-rationalizability and $t$-representable selection structures.

## Source correspondence

Source file: `main.tex` (`arXiv:2509.02495v1`):

- Section 3.2 (`main.tex:317-391, 410`), Observations 9 and 10: `tauConseq_refl`,
  `tauConseq_mono_right`, `tauConseq_inter_right`,
  `tauConseq_inter_of_not_compl`, `tauConseq_wand`, `tauConseq_vcm`, `lockeanConseq`,
  `isSystemO_lockeanConseq`, `exists_regular_not_or_exOr_wor_tauConseq`,
  `exists_regular_not_cut_tauConseq`, `urnDist`, `urnDist_fails_or_exOr_wor`.
- Section 3.3 (`main.tex:412-455`), Example 11 and
  Definition 12: `minOrder`, `nonRationalizableDist`, `not_exists_minOrder_eq_stableRevisionOp`,
  `RepresentsSelection`, `IsRepresentableSelection`, `IsRegularRepresentableSelection`,
  `isRegularRepresentableSelection_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_02495

open ProbabilityTheory PropositionalLogic
open scoped BigOperators

/-! ### Section 3.2: Semantic Inference Properties of $\tau$-Consequence -/

section TauConseqProperties

variable {Ω : Type*} [Fintype Ω]

/-- Reflexivity $(\mathsf{Ref})$ for $\tau$-consequence when $t \in [1/2, 1)$. -/
theorem tauConseq_refl {μ : Ω → ℝ} (hμ : IsProbDist μ) {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t < 1)
    (A : Set Ω) : tauConseq μ t A A :=
  (tauConseq_iff μ t A A).mpr (stableRevisionOp_subset hμ ht0 ht1 A)

/-- Right Weakening $(\mathsf{Right\ Weakening})$ for $\tau$-consequence. -/
theorem tauConseq_mono_right {μ : Ω → ℝ} {t : ℝ} {A B C : Set Ω}
    (hAB : tauConseq μ t A B) (hBC : B ⊆ C) : tauConseq μ t A C :=
  (tauConseq_iff μ t A C).mpr (((tauConseq_iff μ t A B).mp hAB).trans hBC)

/-- Conjunction $(\mathsf{And})$ in the consequent for $\tau$-consequence. -/
theorem tauConseq_inter_right {μ : Ω → ℝ} {t : ℝ} {A B C : Set Ω}
    (hAB : tauConseq μ t A B) (hAC : tauConseq μ t A C) : tauConseq μ t A (B ∩ C) :=
  (tauConseq_iff μ t A (B ∩ C)).mpr
    (Set.subset_inter ((tauConseq_iff μ t A B).mp hAB) ((tauConseq_iff μ t A C).mp hAC))

/-- Rational Monotonicity $(\mathsf{RM})$ for $\tau$-consequence: for any probability distribution
$\mu$ and threshold $t \in [1/2, 1)$, if $A \not\mathrel{\mid\!\sim_{\mu, t}} B^c$ and
$A \mathrel{\mid\!\sim_{\mu, t}} C$, then $A \cap B \mathrel{\mid\!\sim_{\mu, t}} C$, proved by
establishing that $\tau_t(\mu_A) \cap B$ is $(\mu_{A \cap B}, t)$-stable. -/
theorem tauConseq_inter_of_not_compl {μ : Ω → ℝ} (hμ : IsProbDist μ) {t : ℝ}
    (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) {A B C : Set Ω}
    (hnot : ¬ tauConseq μ t A Bᶜ) (hAC : tauConseq μ t A C) :
    tauConseq μ t (A ∩ B) C := by
  have hApos : 0 < eventProb μ A := by
    by_contra hle
    exact hnot ((tauConseq_iff μ t A Bᶜ).mpr
      (by rw [stableRevisionOp_of_eventProb_le_zero t (not_lt.mp hle)]; exact Set.empty_subset _))
  obtain ⟨ω₀, hω₀op, hω₀B⟩ : ∃ ω₀ ∈ stableRevisionOp μ t A, ω₀ ∈ B := by
    rw [tauConseq_iff, Set.not_subset] at hnot
    obtain ⟨ω₀, hω₀, hnotc⟩ := hnot; exact ⟨ω₀, hω₀, not_not.mp hnotc⟩
  obtain ⟨hω₀A, hω₀pos⟩ := mem_and_pos_of_mem_stableRevisionOp hμ ht0 ht1 hω₀op
  have hABpos : 0 < eventProb μ (A ∩ B) :=
    lt_of_lt_of_le hω₀pos (single_le_eventProb hμ.nonneg ⟨hω₀A, hω₀B⟩)
  set T := tauRule t (condProbDist μ A)
  have hω₀T : ω₀ ∈ T := by rwa [stableRevisionOp_eq_tauRule_condProbDist t hApos] at hω₀op
  have hTC : T ⊆ C := by
    have hsub := (tauConseq_iff μ t A C).mp hAC
    rwa [stableRevisionOp_eq_tauRule_condProbDist t hApos] at hsub
  have hT_stable : IsProbStable (condProbDist μ A) t T :=
    isProbStable_tauRule (isProbDist_condProbDist hμ hApos) ht0 ht1
  have hTB_stable : IsProbStable (condProbDist μ (A ∩ B)) t (T ∩ B) := by
    rw [isProbStable_iff]
    refine ⟨⟨ω₀, hω₀T, hω₀B⟩, fun Y ⟨x, ⟨hxT, hxB⟩, hxY⟩ hYpos ↦ ?_⟩
    rw [eventProb_condProbDist, condEventProb_def, div_pos_iff_of_pos_right hABpos] at hYpos
    have hBYA_eq : (B ∩ Y) ∩ A = Y ∩ (A ∩ B) := by ext; simp; tauto
    have hBY_pos : 0 < eventProb (condProbDist μ A) (B ∩ Y) := by
      rw [eventProb_condProbDist, condEventProb_def, hBYA_eq]; exact div_pos hYpos hApos
    have hgt : t < condEventProb (condProbDist μ A) T (B ∩ Y) :=
      hT_stable.condEventProb_gt ⟨x, hxT, hxB, hxY⟩ hBY_pos
    rw [condEventProb_condProbDist μ T A (B ∩ Y) hApos, condEventProb_def] at hgt
    rw [condEventProb_condProbDist μ (T ∩ B) (A ∩ B) Y hABpos, condEventProb_def]
    have hnum_eq : (T ∩ A) ∩ ((B ∩ Y) ∩ A) = ((T ∩ B) ∩ (A ∩ B)) ∩ (Y ∩ (A ∩ B)) := by
      ext z; simp only [Set.mem_inter_iff]; exact ⟨fun h ↦ by tauto, fun h ↦ by tauto⟩
    rwa [hnum_eq, hBYA_eq] at hgt
  rw [tauConseq_iff, stableRevisionOp_eq_tauRule_condProbDist t hABpos]
  exact (tauRule_subset_of_isProbStable hTB_stable).trans (Set.inter_subset_left.trans hTC)

/-- Weak Conjunction $(\mathsf{WAnd})$ for $\tau$-consequence when $t \in [1/2, 1)$. -/
theorem tauConseq_wand {μ : Ω → ℝ} (hμ : IsProbDist μ) {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t < 1)
    {A B C : Set Ω} (hAB : tauConseq μ t A B) (hneg : tauConseq μ t (A ∩ Cᶜ) C) :
    tauConseq μ t A (B ∩ C) := by
  refine tauConseq_inter_right hAB ((tauConseq_iff μ t A C).mpr fun ω hω ↦ ?_)
  obtain ⟨hωA, hωpos⟩ := mem_and_pos_of_mem_stableRevisionOp hμ ht0 ht1 hω
  by_contra hωC
  have hACpos : 0 < eventProb μ (A ∩ Cᶜ) :=
    lt_of_lt_of_le hωpos (single_le_eventProb hμ.nonneg ⟨hωA, hωC⟩)
  obtain ⟨z, hz⟩ := (stableRevisionOp_nonempty_iff hμ ht0 ht1 (A ∩ Cᶜ)).mpr hACpos
  exact (stableRevisionOp_subset hμ ht0 ht1 (A ∩ Cᶜ) hz).2 ((tauConseq_iff μ t _ C).mp hneg hz)

/-- Very Cautious Monotonicity $(\mathsf{VCM})$ for $\tau$-consequence when $t \in [1/2, 1)$. -/
theorem tauConseq_vcm {μ : Ω → ℝ} (hμ : IsProbDist μ) {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t < 1)
    {A B C : Set Ω} (hABC : tauConseq μ t A (B ∩ C)) : tauConseq μ t (A ∩ B) C := by
  rcases le_or_gt (eventProb μ A) 0 with hAle | hApos
  · rw [tauConseq_iff, stableRevisionOp_of_eventProb_le_zero t
      ((eventProb_mono hμ.nonneg Set.inter_subset_left).trans hAle)]
    exact Set.empty_subset C
  · obtain ⟨ω, hω⟩ := (stableRevisionOp_nonempty_iff hμ ht0 ht1 A).mpr hApos
    have hnot : ¬ tauConseq μ t A Bᶜ := fun hc ↦
      (tauConseq_iff μ t A Bᶜ).mp hc hω (((tauConseq_iff μ t A (B ∩ C)).mp hABC hω).1)
    exact tauConseq_inter_of_not_compl hμ ht0 ht1 hnot
      (tauConseq_mono_right hABC Set.inter_subset_right)

/-- Any probabilistic $\alpha$-model whose acceptance rule is $\tau_t$ with $t \in [1/2, 1)$
validates $(\mathsf{Ref})$, $(\mathsf{Left\ Equivalence})$, $(\mathsf{Right\ Weakening})$,
$(\mathsf{And})$, $(\mathsf{WAnd})$, $(\mathsf{VCM})$, and $(\mathsf{RM})$. -/
theorem AlphaModel.klmRules_of_tauRule {Φ : Type*} (M : AlphaModel Φ Ω) {t : ℝ}
    (hα : M.α = tauRule t) (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) :
    KLMRef M.SatisfiesCond ∧ KLMLeftEquiv M.SatisfiesCond ∧ KLMRightWeakening M.SatisfiesCond ∧
      KLMAnd M.SatisfiesCond ∧ KLMWAnd M.SatisfiesCond ∧ KLMVCM M.SatisfiesCond ∧
      KLMRM M.SatisfiesCond := by
  have hiff : ∀ φ ψ, M.SatisfiesCond φ ψ ↔
      tauConseq M.μ t (truthSet M.val φ) (truthSet M.val ψ) := fun φ ψ ↦ by
    rw [M.satisfiesCond_iff, hα, tauConseq_iff_eq_zero_or_subset M.hμ t, or_comm]
  refine ⟨fun φ ↦ (hiff φ φ).mpr (tauConseq_refl M.hμ ht0 ht1 _),
    fun _ _ _ heq hφ ↦ (hiff _ _).mpr ((heq.truthSet_eq M.val) ▸ (hiff _ _).mp hφ),
    fun _ _ _ hφ hent ↦ (hiff _ _).mpr (tauConseq_mono_right ((hiff _ _).mp hφ)
      (hent.truthSet_subset M.val)),
    fun _ _ _ h1 h2 ↦ (hiff _ _).mpr (by
      rw [truthSet_and]; exact tauConseq_inter_right ((hiff _ _).mp h1) ((hiff _ _).mp h2)),
    fun _ _ _ h1 h2 ↦ (hiff _ _).mpr (by
      have h2' := (hiff _ _).mp h2; rw [truthSet_and, truthSet_neg] at h2'; rw [truthSet_and]
      exact tauConseq_wand M.hμ ht0 ht1 ((hiff _ _).mp h1) h2'),
    fun _ _ _ h ↦ (hiff _ _).mpr (by
      have h' := (hiff _ _).mp h; rw [truthSet_and] at h' ⊢
      exact tauConseq_vcm M.hμ ht0 ht1 h'),
    fun φ ψ γ h1 hnot ↦ (hiff (.and φ ψ) γ).mpr (by
      have hnot' : ¬ tauConseq M.μ t (truthSet M.val φ) (truthSet M.val ψ)ᶜ := by
        rw [← truthSet_neg, ← hiff]; exact hnot
      rw [truthSet_and]; exact tauConseq_inter_of_not_compl M.hμ ht0 ht1 hnot' ((hiff φ γ).mp h1))⟩

end TauConseqProperties

/-! ### Lockean Conditional-Probability Consequence and System $\mathsf{O}$ -/

section LockeanConseq

variable {Ω : Type*} [Fintype Ω]

/-- Lockean threshold consequence $A \mathrel{\mid\!\sim_\lambda} B$: either $\mu(A) = 0$ or
$\mu(B \mid A) > t$. -/
def lockeanConseq (μ : Ω → ℝ) (t : ℝ) (A B : Set Ω) : Prop :=
  eventProb μ A = 0 ∨ t < condEventProb μ B A

lemma lockeanConseq_def (μ : Ω → ℝ) (t : ℝ) (A B : Set Ω) :
    lockeanConseq μ t A B = (eventProb μ A = 0 ∨ t < condEventProb μ B A) := by rfl
@[simp] lemma lockeanConseq_iff {μ : Ω → ℝ} {t : ℝ} {A B : Set Ω} :
    lockeanConseq μ t A B ↔ eventProb μ A = 0 ∨ t < condEventProb μ B A := Iff.rfl

/-- Reflexivity for `lockeanConseq` when $t < 1$. -/
theorem lockeanConseq_refl {μ : Ω → ℝ} (hμ : IsProbDist μ) {t : ℝ} (ht1 : t < 1) (A : Set Ω) :
    lockeanConseq μ t A A := by
  rcases eq_or_lt_of_le (eventProb_nonneg hμ.nonneg A) with h0 | hpos
  · exact Or.inl h0.symm
  · refine Or.inr ?_; rw [condEventProb_def, Set.inter_self, div_self hpos.ne']; exact ht1

/-- Right monotonicity for `lockeanConseq`. -/
theorem lockeanConseq_mono_right {μ : Ω → ℝ} (hμ : IsProbDist μ) {t : ℝ} {A B C : Set Ω}
    (hAB : lockeanConseq μ t A B) (hBC : B ⊆ C) : lockeanConseq μ t A C := by
  rcases hAB with h0 | hgt
  · exact Or.inl h0
  · rcases eq_or_lt_of_le (eventProb_nonneg hμ.nonneg A) with hA0 | hApos
    · exact Or.inl hA0.symm
    · exact Or.inr (hgt.trans_le (div_le_div_of_nonneg_right
        (eventProb_mono hμ.nonneg (Set.inter_subset_inter_left A hBC)) hApos.le))

/-- Weak Conjunction $(\mathsf{WAnd})$ for `lockeanConseq` when $0 \le t$. -/
theorem lockeanConseq_wand {μ : Ω → ℝ} (hμ : IsProbDist μ) {t : ℝ} (ht0 : 0 ≤ t) {A B C : Set Ω}
    (hAB : lockeanConseq μ t A B) (hneg : lockeanConseq μ t (A ∩ Cᶜ) C) :
    lockeanConseq μ t A (B ∩ C) := by
  have hAC0 : eventProb μ (A ∩ Cᶜ) = 0 := by
    rcases hneg with h0 | hgt
    · exact h0
    · exfalso
      have hemp : C ∩ (A ∩ Cᶜ) = ∅ := by ext; simp; tauto
      rw [condEventProb_def, hemp, eventProb_empty, zero_div] at hgt; linarith
  rcases hAB with h0 | hgt
  · exact Or.inl h0
  · refine Or.inr ?_
    have hsub : (B ∩ A) \ C ⊆ A ∩ Cᶜ := fun _ hx ↦ ⟨hx.1.2, hx.2⟩
    have hdiff0 : eventProb μ ((B ∩ A) \ C) = 0 :=
      le_antisymm ((eventProb_mono hμ.nonneg hsub).trans hAC0.le) (eventProb_nonneg hμ.nonneg _)
    have hinter_eq : eventProb μ ((B ∩ C) ∩ A) = eventProb μ (B ∩ A) := by
      have hsum := eventProb_inter_add_diff μ (B ∩ A) C
      have heq : (B ∩ A) ∩ C = (B ∩ C) ∩ A := by ext; simp; tauto
      rwa [heq, hdiff0, add_zero] at hsum
    rwa [condEventProb_def, hinter_eq, ← condEventProb_def]

/-- Weak Disjunction $(\mathsf{WOr})$ for `lockeanConseq`. -/
theorem lockeanConseq_wor {μ : Ω → ℝ} (hμ : IsProbDist μ) {t : ℝ} {A B C : Set Ω}
    (h1 : lockeanConseq μ t (A ∩ B) C) (h2 : lockeanConseq μ t (A ∩ Bᶜ) C) :
    lockeanConseq μ t A C := by
  rcases eq_or_lt_of_le (eventProb_nonneg hμ.nonneg A) with hA0 | hApos
  · exact Or.inl hA0.symm
  · refine Or.inr ?_
    have hA_split : eventProb μ (A ∩ B) + eventProb μ (A ∩ Bᶜ) = eventProb μ A := by
      have h := eventProb_inter_add_diff μ A B; rwa [Set.sdiff_eq] at h
    have hmul : t * eventProb μ A = t * eventProb μ (A ∩ B) + t * eventProb μ (A ∩ Bᶜ) := by
      rw [← hA_split, mul_add]
    have hCA_split :
        eventProb μ (C ∩ (A ∩ B)) + eventProb μ (C ∩ (A ∩ Bᶜ)) = eventProb μ (C ∩ A) := by
      have h := eventProb_inter_add_diff μ (C ∩ A) B
      have h1_eq : (C ∩ A) ∩ B = C ∩ (A ∩ B) := by ext; simp; tauto
      have h2_eq : (C ∩ A) \ B = C ∩ (A ∩ Bᶜ) := by ext; simp; tauto
      rwa [h1_eq, h2_eq] at h
    have h_part : ∀ X : Set Ω, lockeanConseq μ t X C →
        eventProb μ X = 0 ∧ eventProb μ (C ∩ X) = 0 ∨
          0 < eventProb μ X ∧ t * eventProb μ X < eventProb μ (C ∩ X) := fun X hX ↦ by
      rcases eq_or_lt_of_le (eventProb_nonneg hμ.nonneg X) with hX0 | hXpos
      · exact Or.inl ⟨hX0.symm, le_antisymm
          ((eventProb_mono hμ.nonneg Set.inter_subset_right).trans hX0.symm.le)
          (eventProb_nonneg hμ.nonneg _)⟩
      · rcases hX with h0 | hgt
        · linarith
        · rw [condEventProb_def, lt_div_iff₀ hXpos] at hgt; exact Or.inr ⟨hXpos, hgt⟩
    rw [condEventProb_def, lt_div_iff₀ hApos]
    rcases h_part (A ∩ B) h1 with ⟨hz1, hcz1⟩ | ⟨hp1, hlt1⟩ <;>
      rcases h_part (A ∩ Bᶜ) h2 with ⟨hz2, hcz2⟩ | ⟨hp2, hlt2⟩
    · linarith
    · have ht0 : t * eventProb μ (A ∩ B) = 0 := by rw [hz1, mul_zero]
      linarith
    · have ht0 : t * eventProb μ (A ∩ Bᶜ) = 0 := by rw [hz2, mul_zero]
      linarith
    · linarith

/-- Very Cautious Monotonicity $(\mathsf{VCM})$ for `lockeanConseq`. -/
theorem lockeanConseq_vcm {μ : Ω → ℝ} (hμ : IsProbDist μ) {t : ℝ} {A B C : Set Ω}
    (hABC : lockeanConseq μ t A (B ∩ C)) : lockeanConseq μ t (A ∩ B) C := by
  rcases eq_or_lt_of_le (eventProb_nonneg hμ.nonneg (A ∩ B)) with hAB0 | hABpos
  · exact Or.inl hAB0.symm
  · have hAB_le_A : eventProb μ (A ∩ B) ≤ eventProb μ A :=
      eventProb_mono hμ.nonneg Set.inter_subset_left
    rcases hABC with hA0 | hgt
    · linarith
    · refine Or.inr (hgt.trans_le ?_)
      rw [condEventProb_def, condEventProb_def]
      have heq : (B ∩ C) ∩ A = C ∩ (A ∩ B) := by ext; simp; tauto
      rw [heq]
      exact div_le_div_of_nonneg_left (eventProb_nonneg hμ.nonneg _) hABpos hAB_le_A

/-- Lockean conditional-probability consequence validates all six rules of Hawthorne's System
$\mathsf{O}$ for every probability distribution $\mu$ and threshold $t \in [0, 1)$. -/
theorem isSystemO_lockeanConseq {Φ : Type*} {μ : Ω → ℝ} (hμ : IsProbDist μ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) (val : Φ → Set Ω) :
    IsSystemO (fun φ ψ ↦ lockeanConseq μ t (truthSet val φ) (truthSet val ψ)) := by
  refine ⟨fun φ ↦ lockeanConseq_refl hμ ht1 _, fun _ _ _ heq hφ ↦ ?_,
    fun _ _ _ hφ hent ↦ lockeanConseq_mono_right hμ hφ (hent.truthSet_subset val),
    fun _ _ _ h1 h2 ↦ ?_, fun _ _ _ h1 h2 ↦ ?_, fun _ _ _ h ↦ ?_⟩
  · dsimp only at hφ ⊢; rwa [← heq.truthSet_eq val]
  · dsimp only at h1 h2 ⊢; rw [truthSet_and, truthSet_neg] at h2; rw [truthSet_and]
    exact lockeanConseq_wand hμ ht0 h1 h2
  · dsimp only at h1 h2 ⊢; rw [truthSet_and] at h1; rw [truthSet_and, truthSet_neg] at h2
    exact lockeanConseq_wor hμ h1 h2
  · dsimp only at h ⊢; rw [truthSet_and] at h ⊢; exact lockeanConseq_vcm hμ h

end LockeanConseq

/-! ### Failure of $(\mathsf{Or})$, $(\mathsf{exOr})$, $(\mathsf{WOr})$, and $(\mathsf{Cut})$ -/

section FailureWitnesses

private lemma sum_two_erase {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {ω₁ ω₂ : Ω} (h12 : ω₁ ≠ ω₂)
    (f : Ω → ℝ) :
    (∑ x : Ω, f x) = f ω₁ + f ω₂ + ∑ x ∈ (Finset.univ.erase ω₁).erase ω₂, f x := by
  have h1 := (Finset.add_sum_erase Finset.univ f (Finset.mem_univ ω₁)).symm
  have hω₂ : ω₂ ∈ (Finset.univ : Finset Ω).erase ω₁ :=
    Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ ω₂⟩
  linarith [(Finset.add_sum_erase (Finset.univ.erase ω₁) f hω₂).symm]

private lemma card_two_erase {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {ω₁ ω₂ : Ω} (h12 : ω₁ ≠ ω₂) :
    ((Finset.univ.erase ω₁).erase ω₂).card = Fintype.card Ω - 2 := by
  have hω₂ : ω₂ ∈ (Finset.univ : Finset Ω).erase ω₁ :=
    Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ ω₂⟩
  rw [Finset.card_erase_of_mem hω₂, Finset.card_erase_of_mem (Finset.mem_univ ω₁), Fintype.card]
  omega

private lemma compl_singleton_inter_pair {Ω : Type*} {ω₁ ω₂ : Ω} (h12 : ω₁ ≠ ω₂) :
    ({ω₁} : Set Ω)ᶜ ∩ {ω₁, ω₂} = {ω₂} := by
  ext z; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff,
    Set.mem_insert_iff]
  exact ⟨fun ⟨hz1, hz⟩ ↦ hz.resolve_left hz1, fun hz ↦ ⟨hz ▸ h12.symm, Or.inr hz⟩⟩

/-- On every finite state space $\Omega$ with $|\Omega| \ge 3$ and for every threshold
$t \in [1/2, 1)$, there exist a regular probability distribution $\mu$ and events $A, C \subseteq
\Omega$ such that $A \mathrel{\mid\!\sim_{\mu, t}} C$ and $A^c \mathrel{\mid\!\sim_{\mu, t}} C$
both hold while $\Omega \not\mathrel{\mid\!\sim_{\mu, t}} C$, simultaneously witnessing the failure
of $(\mathsf{Or})$, $(\mathsf{exOr})$, and $(\mathsf{WOr})$. -/
theorem exists_regular_not_or_exOr_wor_tauConseq {Ω : Type*} [Fintype Ω]
    (hcard : 3 ≤ Fintype.card Ω) {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) :
    ∃ (μ : Ω → ℝ) (A C : Set Ω),
      IsRegularProbDist μ ∧ tauConseq μ t A C ∧ tauConseq μ t Aᶜ C ∧
        ¬ tauConseq μ t Set.univ C := by
  classical
  let e : Fin (Fintype.card Ω) ≃ Ω := (Fintype.equivFin Ω).symm
  let ω₁ : Ω := e ⟨0, by omega⟩; let ω₂ : Ω := e ⟨1, by omega⟩
  have h12 : ω₁ ≠ ω₂ := fun h ↦ by have := e.injective h; simp at this
  let Rest : Finset Ω := (Finset.univ.erase ω₁).erase ω₂
  have hRest_card : Rest.card = Fintype.card Ω - 2 := card_two_erase h12
  have hm_ge : (1 : ℝ) ≤ (Rest.card : ℝ) := by exact_mod_cast (show 1 ≤ Rest.card by omega)
  have hm_pos : (0 : ℝ) < (Rest.card : ℝ) := by linarith
  let c : ℝ := (1 - t) / (2 * (Rest.card : ℝ))
  have hc_pos : 0 < c := div_pos (sub_pos.mpr ht1) (by linarith)
  have hc_sum : (Rest.card : ℝ) * c = (1 - t) / 2 := by dsimp [c]; field_simp [hm_pos.ne']
  let μ : Ω → ℝ := fun x ↦ if x = ω₁ then t else if x = ω₂ then (1 - t) / 2 else c
  have hμ_pos : ∀ x : Ω, 0 < μ x := fun x ↦ by dsimp [μ]; split_ifs <;> linarith
  have hRest_val : ∀ x ∈ Rest, μ x = c := fun x hx ↦ by
    simp [μ, (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1, (Finset.mem_erase.mp hx).1]
  have hμ_reg : IsRegularProbDist μ := by
    rw [isRegularProbDist_iff, isProbDist_iff]
    refine ⟨⟨fun x ↦ (hμ_pos x).le, ?_⟩, hμ_pos⟩
    rw [sum_two_erase h12 μ, Finset.sum_congr rfl fun x hx ↦ hRest_val x hx]
    simp only [μ, ↓reduceIte, h12.symm, Finset.sum_const, nsmul_eq_mul, hc_sum]; ring
  let A : Set Ω := ({ω₁, ω₂} : Set Ω)ᶜ; let C : Set Ω := ({ω₂} : Set Ω)ᶜ
  refine ⟨μ, A, C, hμ_reg, ?_, ?_, ?_⟩
  · exact tauConseq_mono_right (tauConseq_refl hμ_reg.isProbDist ht0 ht1 A)
      fun _ hxA hx2 ↦ hxA (Or.inr hx2)
  · rw [show Aᶜ = {ω₁, ω₂} from compl_compl _]
    have hB_pos : 0 < eventProb μ {ω₁, ω₂} :=
      (eventProb_pos_iff hμ_reg {ω₁, ω₂}).mpr ⟨ω₁, Set.mem_insert ω₁ {ω₂}⟩
    rw [tauConseq_iff, stableRevisionOp_eq_tauRule_condProbDist t hB_pos]
    have h1_stable : IsProbStable (condProbDist μ {ω₁, ω₂}) t {ω₁} := by
      refine isProbStable_of_forall_mem_gt (isProbDist_condProbDist hμ_reg.isProbDist hB_pos)
        (by linarith) ht1 (Set.singleton_nonempty ω₁) fun x hx ↦ ?_
      rw [Set.mem_singleton_iff.mp hx, condProbDist_of_mem μ (Set.mem_insert ω₁ {ω₂}),
        eventProb_condProbDist, condEventProb_def, compl_singleton_inter_pair h12,
        eventProb_singleton, ← mul_div_assoc]
      have hμ1 : μ ω₁ = t := by simp [μ]
      have hμ2 : μ ω₂ = (1 - t) / 2 := by simp [μ, h12.symm]
      have hprod : (t / (1 - t)) * ((1 - t) / 2) = t / 2 := by field_simp [(sub_pos.mpr ht1).ne']
      rw [hμ1, hμ2, hprod]
      exact div_lt_div_of_pos_right (by linarith) hB_pos
    have h1_sub_C : ({ω₁} : Set Ω) ⊆ C := Set.singleton_subset_iff.mpr h12
    exact (tauRule_subset_of_isProbStable h1_stable).trans h1_sub_C
  · rw [tauConseq_iff, stableRevisionOp_univ hμ_reg.isProbDist t]
    intro hsub
    obtain ⟨hne, hgt⟩ := tauRule_nonempty_and_forall_mem_gt hμ_reg.isProbDist ht0 ht1
    set S := tauRule t μ
    have hω₂_compl : ω₂ ∈ Sᶜ := fun h2S ↦ hsub h2S rfl
    by_cases hS1 : S ⊆ {ω₁}
    · obtain ⟨x, hxS⟩ := hne
      have hS_eq : S = {ω₁} :=
        Set.Subset.antisymm hS1 (Set.singleton_subset_iff.mpr (hS1 hxS ▸ hxS))
      have hineq := hgt ω₁ (hS1 hxS ▸ hxS)
      rw [hS_eq, eventProb_compl hμ_reg.isProbDist {ω₁}, eventProb_singleton] at hineq
      have hμ1 : μ ω₁ = t := by simp [μ]
      rw [hμ1, div_mul_cancel₀ t (sub_pos.mpr ht1).ne'] at hineq
      exact lt_irrefl t hineq
    · obtain ⟨r, hrS, hr1⟩ := Set.not_subset.mp hS1
      have hμr : μ r = c := by simp [μ, show r ≠ ω₁ from hr1, show r ≠ ω₂ from hsub hrS]
      have hc_le : c ≤ (1 - t) / 2 := by
        dsimp [c]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith [sub_pos.mpr ht1]
      have hSc_ge : (1 - t) / 2 ≤ eventProb μ Sᶜ := by
        simpa [μ, h12.symm] using single_le_eventProb hμ_reg.nonneg hω₂_compl
      have hk_ge : 1 ≤ t / (1 - t) := by rw [le_div_iff₀ (sub_pos.mpr ht1)]; linarith
      have hmul_ge : (1 - t) / 2 ≤ (t / (1 - t)) * eventProb μ Sᶜ := by
        calc (1 - t) / 2 = 1 * ((1 - t) / 2) := (one_mul _).symm
          _ ≤ (t / (1 - t)) * eventProb μ Sᶜ :=
            mul_le_mul hk_ge hSc_ge (by linarith) (by linarith)
      linarith [hgt r hrS, hμr]

/-- On every finite state space $\Omega$ with $|\Omega| \ge 3$ and for every threshold
$t \in [1/2, 1)$, there exist a regular probability distribution $\mu$ and events $A, B, C
\subseteq \Omega$ such that $A \mathrel{\mid\!\sim_{\mu, t}} B$ and
$A \cap B \mathrel{\mid\!\sim_{\mu, t}} C$ hold while $A \not\mathrel{\mid\!\sim_{\mu, t}} C$,
witnessing the failure of Cautious Cut $(\mathsf{Cut})$. -/
theorem exists_regular_not_cut_tauConseq {Ω : Type*} [Fintype Ω]
    (hcard : 3 ≤ Fintype.card Ω) {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) :
    ∃ (μ : Ω → ℝ) (A B C : Set Ω),
      IsRegularProbDist μ ∧ tauConseq μ t A B ∧ tauConseq μ t (A ∩ B) C ∧
        ¬ tauConseq μ t A C := by
  classical
  let e : Fin (Fintype.card Ω) ≃ Ω := (Fintype.equivFin Ω).symm
  let ω₁ : Ω := e ⟨0, by omega⟩; let ω₂ : Ω := e ⟨1, by omega⟩
  have h12 : ω₁ ≠ ω₂ := fun h ↦ by have := e.injective h; simp at this
  let Rest : Finset Ω := (Finset.univ.erase ω₁).erase ω₂
  have hRest_card : Rest.card = Fintype.card Ω - 2 := card_two_erase h12
  have hm_pos : (0 : ℝ) < (Rest.card : ℝ) := by exact_mod_cast (show 0 < Rest.card by omega)
  let k : ℝ := t / (1 - t)
  have hk_ge : 1 ≤ k := by dsimp [k]; rw [le_div_iff₀ (sub_pos.mpr ht1)]; linarith
  let w₁ : ℝ := k * (k + 1 / 2) + 1 / 2; let w₂ : ℝ := k + 1 / 2
  let w : Ω → ℝ := fun x ↦ if x = ω₁ then w₁ else if x = ω₂ then w₂ else 1 / (Rest.card : ℝ)
  have hw_pos : ∀ x : Ω, 0 < w x := fun x ↦ by
    dsimp [w, w₁, w₂]; split_ifs
    · nlinarith
    · linarith
    · exact div_pos one_pos hm_pos
  have hRest_w : ∑ x ∈ Rest, w x = 1 := by
    have hcongr : ∀ x ∈ Rest, w x = 1 / (Rest.card : ℝ) := fun x hx ↦ by
      simp [w, (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1, (Finset.mem_erase.mp hx).1]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hm_pos.ne']
  let Z : ℝ := w₁ + w₂ + 1
  have hZ_pos : 0 < Z := by dsimp [Z, w₁, w₂]; nlinarith
  have hw_sum : ∑ x : Ω, w x = Z := by rw [sum_two_erase h12 w, hRest_w]; simp [w, h12.symm, Z]
  let μ : Ω → ℝ := fun x ↦ w x / Z
  have hμ_reg : IsRegularProbDist μ := by
    rw [isRegularProbDist_iff, isProbDist_iff]
    refine ⟨⟨fun x ↦ (div_pos (hw_pos x) hZ_pos).le, ?_⟩, fun x ↦ div_pos (hw_pos x) hZ_pos⟩
    rw [← Finset.sum_div, hw_sum, div_self hZ_pos.ne']
  refine ⟨μ, Set.univ, {ω₁, ω₂}, {ω₁}, hμ_reg, ?_, ?_, ?_⟩
  · rw [tauConseq_iff, stableRevisionOp_univ hμ_reg.isProbDist t]
    have hR_prob : eventProb μ ({ω₁, ω₂} : Set Ω)ᶜ = 1 / Z := by
      have h := eventProb_compl hμ_reg.isProbDist ({ω₁, ω₂} : Set Ω)
      rw [eventProb_pair μ h12] at h
      have hμ1 : μ ω₁ = w₁ / Z := by simp [μ, w]
      have hμ2 : μ ω₂ = w₂ / Z := by simp [μ, w, h12.symm]
      have hZ_eq : Z = w₁ + w₂ + 1 := rfl
      rw [h, hμ1, hμ2]; field_simp [hZ_pos.ne']; linarith
    refine tauRule_subset_of_isProbStable (isProbStable_of_forall_mem_gt hμ_reg.isProbDist
      (by linarith) ht1 ⟨ω₁, Set.mem_insert ω₁ {ω₂}⟩ fun x hx ↦ ?_)
    rw [hR_prob]; change k * (1 / Z) < μ x; rw [mul_one_div]
    rcases hx with rfl | hx2
    · have hμ1 : μ ω₁ = w₁ / Z := by simp [μ, w]
      rw [hμ1]; exact div_lt_div_of_pos_right (by dsimp [w₁]; nlinarith) hZ_pos
    · rw [Set.mem_singleton_iff.mp hx2]
      have hμ2 : μ ω₂ = w₂ / Z := by simp [μ, w, h12.symm]
      rw [hμ2]; exact div_lt_div_of_pos_right (by dsimp [w₂]; linarith) hZ_pos
  · rw [Set.univ_inter]
    have hB_pos : 0 < eventProb μ {ω₁, ω₂} :=
      (eventProb_pos_iff hμ_reg {ω₁, ω₂}).mpr ⟨ω₁, Set.mem_insert ω₁ {ω₂}⟩
    rw [tauConseq_iff, stableRevisionOp_eq_tauRule_condProbDist t hB_pos]
    refine tauRule_subset_of_isProbStable (isProbStable_of_forall_mem_gt
      (isProbDist_condProbDist hμ_reg.isProbDist hB_pos) (by linarith) ht1
      (Set.singleton_nonempty ω₁) fun x hx ↦ ?_)
    rw [Set.mem_singleton_iff.mp hx, condProbDist_of_mem μ (Set.mem_insert ω₁ {ω₂}),
      eventProb_condProbDist, condEventProb_def, compl_singleton_inter_pair h12,
      eventProb_singleton, ← mul_div_assoc]
    have hμ1 : μ ω₁ = w₁ / Z := by simp [μ, w]
    have hμ2 : μ ω₂ = w₂ / Z := by simp [μ, w, h12.symm]
    refine div_lt_div_of_pos_right ?_ hB_pos
    change k * μ ω₂ < μ ω₁; rw [hμ1, hμ2, ← mul_div_assoc]
    exact div_lt_div_of_pos_right (by dsimp [w₁, w₂]; linarith) hZ_pos
  · rw [tauConseq_iff, stableRevisionOp_univ hμ_reg.isProbDist t]
    intro hsub
    obtain ⟨⟨x, hxS⟩, hgt⟩ := tauRule_nonempty_and_forall_mem_gt hμ_reg.isProbDist ht0 ht1
    have hS_eq : tauRule t μ = {ω₁} :=
      Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr (hsub hxS ▸ hxS))
    have hineq := hgt ω₁ (hS_eq ▸ Set.mem_singleton ω₁)
    rw [hS_eq, eventProb_compl hμ_reg.isProbDist {ω₁}, eventProb_singleton] at hineq
    have hμ1 : μ ω₁ = w₁ / Z := by simp [μ, w]
    have h1_sub : 1 - w₁ / Z = (w₂ + 1) / Z := by
      have hZ_eq : Z = w₁ + w₂ + 1 := rfl; field_simp [hZ_pos.ne']; linarith
    change k * (1 - μ ω₁) < μ ω₁ at hineq
    rw [hμ1, h1_sub, ← mul_div_assoc, div_lt_div_iff_of_pos_right hZ_pos] at hineq
    dsimp [w₁, w₂] at hineq; nlinarith

/-- Concrete $4$-$3$-$3$ Red/Green/Blue urn distribution $(4/10, 3/10, 3/10)$ on `Fin 3`
($0 = \mathsf{Red}$, $1 = \mathsf{Green}$, $2 = \mathsf{Blue}$). -/
noncomputable def urnDist : Fin 3 → ℝ := ![4 / 10, 3 / 10, 3 / 10]
lemma urnDist_def : urnDist = ![4 / 10, 3 / 10, 3 / 10] := by rfl

/-- The $4$-$3$-$3$ urn distribution is a regular probability distribution on `Fin 3`. -/
theorem isRegularProbDist_urnDist : IsRegularProbDist urnDist := by
  rw [isRegularProbDist_iff, isProbDist_iff, Fin.sum_univ_three]
  refine ⟨⟨fun i ↦ ?_, by norm_num [urnDist]⟩, fun i ↦ ?_⟩ <;> fin_cases i <;> norm_num [urnDist]

/-- Concrete $4$-$3$-$3$ urn counterexample at threshold $t = 1/2$: both
$\mathsf{Red} \vee \mathsf{Blue} = \{0, 2\}$ and $\mathsf{Green} = \{1\}$ $\tau$-entail
$\neg\mathsf{Blue} = \{2\}^c$, whereas the full space $\Omega$ does not. -/
theorem urnDist_fails_or_exOr_wor :
    tauConseq urnDist (1 / 2) ({0, 2} : Set (Fin 3)) ({2} : Set (Fin 3))ᶜ ∧
    tauConseq urnDist (1 / 2) ({1} : Set (Fin 3)) ({2} : Set (Fin 3))ᶜ ∧
    ¬ tauConseq urnDist (1 / 2) Set.univ ({2} : Set (Fin 3))ᶜ := by
  have hreg := isRegularProbDist_urnDist
  refine ⟨?_, tauConseq_mono_right (tauConseq_refl hreg.isProbDist le_rfl (by norm_num) {1})
    (by simp), ?_⟩
  · have hRB_pos : 0 < eventProb urnDist ({0, 2} : Set (Fin 3)) := by
      rw [eventProb_def, Fin.sum_univ_three]; norm_num [urnDist]
    rw [tauConseq_iff, stableRevisionOp_eq_tauRule_condProbDist (1 / 2) hRB_pos]
    have h0_stable : IsProbStable (condProbDist urnDist ({0, 2} : Set (Fin 3))) (1 / 2) {0} := by
      refine isProbStable_of_forall_mem_gt (isProbDist_condProbDist hreg.isProbDist hRB_pos)
        (by norm_num) (by norm_num) (Set.singleton_nonempty 0) fun x hx ↦ ?_
      rw [Set.mem_singleton_iff.mp hx, condProbDist_of_mem urnDist (by simp),
        eventProb_condProbDist, condEventProb_def, eventProb_def, eventProb_def,
        Fin.sum_univ_three, Fin.sum_univ_three]
      norm_num [urnDist]
    have h0_sub : ({0} : Set (Fin 3)) ⊆ ({2} : Set (Fin 3))ᶜ := by simp
    exact (tauRule_subset_of_isProbStable h0_stable).trans h0_sub
  · rw [tauConseq_iff, stableRevisionOp_univ hreg.isProbDist (1 / 2)]
    intro hsub
    obtain ⟨⟨x, hxS⟩, hgt⟩ :=
      tauRule_nonempty_and_forall_mem_gt hreg.isProbDist le_rfl (by norm_num)
    have h2_compl : (2 : Fin 3) ∈ (tauRule (1 / 2) urnDist)ᶜ := fun h2 ↦ hsub h2 rfl
    by_cases h1 : (1 : Fin 3) ∈ tauRule (1 / 2) urnDist
    · have hineq := hgt 1 h1
      have hge := single_le_eventProb hreg.nonneg h2_compl
      norm_num [urnDist] at hineq hge; linarith
    · have hx0 : x = 0 := by
        have hx2 : x ≠ 2 := hsub hxS
        fin_cases x <;> simp_all
      have hineq := hgt 0 (hx0 ▸ hxS)
      have hsub_c : ({1, 2} : Set (Fin 3)) ⊆ (tauRule (1 / 2) urnDist)ᶜ := fun y hy ↦ by
        rcases hy with rfl | hy2; · exact h1
        · rw [Set.mem_singleton_iff.mp hy2]; exact h2_compl
      have hge := eventProb_mono hreg.nonneg hsub_c
      rw [eventProb_def, Fin.sum_univ_three] at hge
      norm_num [urnDist] at hineq hge; linarith

end FailureWitnesses

/-! ### Section 3.3: Order-Minimization Non-Rationalizability and Selection Structures -/

section SelectionStructures

/-- Order-minimization selection operator $\min(r \upharpoonright E)$, selecting all states in $E$
not strictly dominated within $E$ under $r$. -/
def minOrder {Ω : Type*} (r : Ω → Ω → Prop) (E : Set Ω) : Set Ω := {ω ∈ E | ¬ ∃ v ∈ E, r v ω}

lemma minOrder_def {Ω : Type*} (r : Ω → Ω → Prop) (E : Set Ω) :
    minOrder r E = {ω ∈ E | ¬ ∃ v ∈ E, r v ω} := by rfl
lemma mem_minOrder_iff {Ω : Type*} {r : Ω → Ω → Prop} {E : Set Ω} {ω : Ω} :
    ω ∈ minOrder r E ↔ ω ∈ E ∧ ¬ ∃ v ∈ E, r v ω := Iff.rfl

/-- Every state selected by `minOrder r E` belongs to $E$. -/
lemma minOrder_subset {Ω : Type*} (r : Ω → Ω → Prop) (E : Set Ω) : minOrder r E ⊆ E :=
  fun _ h ↦ h.1

/-- Any binary relation $r$ on $\Omega$ satisfying $\min(r \upharpoonright \Omega) = E$ also
satisfies $\min(r \upharpoonright E) = E$. -/
theorem minOrder_eq_of_univ_eq {Ω : Type*} {r : Ω → Ω → Prop} {E : Set Ω}
    (h : minOrder r Set.univ = E) : minOrder r E = E := by
  refine Set.Subset.antisymm (minOrder_subset r E) fun ω hωE ↦ ⟨hωE, ?_⟩
  have hω : ω ∈ minOrder r Set.univ := h ▸ hωE
  exact fun ⟨v, _, hrv⟩ ↦ hω.2 ⟨v, Set.mem_univ v, hrv⟩

/-- Shoham-driven revision coincides with `minOrder (kappaLt q μ)` on positive-probability
events. -/
theorem inducedRevisionPlan_kappaRule_eq_minOrder {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
    (hμ : IsProbDist μ) {q : ℝ} (hq : 1 ≤ q) {X : Set Ω} (hX : 0 < eventProb μ X) :
    inducedRevisionPlan (kappaRule q) μ X = minOrder (kappaLt q μ) X :=
  inducedRevisionPlan_kappaRule_eq hμ hq hX

/-- Counterexample distribution $(2/5, 7/20, 1/4) = (0.4, 0.35, 0.25)$ on `Fin 3` witnessing
non-rationalizability of probabilistically stable revision via order minimization. -/
noncomputable def nonRationalizableDist : Fin 3 → ℝ := ![2 / 5, 7 / 20, 1 / 4]
lemma nonRationalizableDist_def : nonRationalizableDist = ![2 / 5, 7 / 20, 1 / 4] := by rfl

/-- `nonRationalizableDist` is a regular probability distribution on `Fin 3`. -/
theorem isRegularProbDist_nonRationalizableDist : IsRegularProbDist nonRationalizableDist := by
  rw [isRegularProbDist_iff, isProbDist_iff, Fin.sum_univ_three]
  refine ⟨⟨fun i ↦ ?_, by norm_num [nonRationalizableDist]⟩, fun i ↦ ?_⟩ <;>
    fin_cases i <;> norm_num [nonRationalizableDist]

/-- Unconditionally at threshold $t = 1/2$, $\sigma_{\mu, 1/2}(\Omega) = \{0, 1\}$ for
$\mu = (0.4, 0.35, 0.25)$. -/
theorem stableRevisionOp_nonRationalizableDist_univ :
    stableRevisionOp nonRationalizableDist (1 / 2) Set.univ = ({0, 1} : Set (Fin 3)) := by
  have hreg := isRegularProbDist_nonRationalizableDist
  rw [stableRevisionOp_univ hreg.isProbDist (1 / 2)]
  have h01_stable : IsProbStable nonRationalizableDist (1 / 2) ({0, 1} : Set (Fin 3)) :=
    isProbStable_of_forall_mem_gt hreg.isProbDist (by norm_num) (by norm_num) ⟨0, by simp⟩
      fun x hx ↦ by
        rw [eventProb_def, Fin.sum_univ_three]
        rcases hx with rfl | hx1 <;> [skip; rw [Set.mem_singleton_iff.mp hx1]] <;>
          norm_num [nonRationalizableDist]
  have hsub : tauRule (1 / 2) nonRationalizableDist ⊆ {0, 1} :=
    tauRule_subset_of_isProbStable h01_stable
  refine Set.Subset.antisymm hsub fun x hx ↦ ?_
  obtain ⟨⟨y, hyS⟩, hgt⟩ :=
    tauRule_nonempty_and_forall_mem_gt hreg.isProbDist le_rfl (by norm_num)
  have h2c : (2 : Fin 3) ∈ (tauRule (1 / 2) nonRationalizableDist)ᶜ :=
    fun h2 ↦ by have := hsub h2; simp at this
  by_contra hxnot
  rcases hx with rfl | hx1
  · have hy1 : y = 1 := (hsub hyS).resolve_left fun hy0 ↦ hxnot (hy0 ▸ hyS)
    have hineq := hgt 1 (hy1 ▸ hyS)
    have hge := eventProb_mono hreg.nonneg (show ({0, 2} : Set (Fin 3)) ⊆
      (tauRule (1 / 2) nonRationalizableDist)ᶜ from fun z hz ↦ by
        rcases hz with rfl | hz2 <;> [exact hxnot; exact Set.mem_singleton_iff.mp hz2 ▸ h2c])
    rw [eventProb_def, Fin.sum_univ_three] at hge; norm_num [nonRationalizableDist] at hineq hge
    linarith
  · rw [Set.mem_singleton_iff.mp hx1] at hxnot
    have hy0 : y = 0 := (hsub hyS).resolve_right fun hy1 ↦
      hxnot (Set.mem_singleton_iff.mp hy1 ▸ hyS)
    have hineq := hgt 0 (hy0 ▸ hyS)
    have hge := eventProb_mono hreg.nonneg (show ({1, 2} : Set (Fin 3)) ⊆
      (tauRule (1 / 2) nonRationalizableDist)ᶜ from fun z hz ↦ by
        rcases hz with rfl | hz2 <;> [exact hxnot; exact Set.mem_singleton_iff.mp hz2 ▸ h2c])
    rw [eventProb_def, Fin.sum_univ_three] at hge; norm_num [nonRationalizableDist] at hineq hge
    linarith

/-- Upon learning $E = \{0, 1\}$ at threshold $t = 1/2$, $\sigma_{\mu, 1/2}(\{0, 1\}) = \{0\}$
for $\mu = (0.4, 0.35, 0.25)$. -/
theorem stableRevisionOp_nonRationalizableDist_pair :
    stableRevisionOp nonRationalizableDist (1 / 2) ({0, 1} : Set (Fin 3)) = {0} := by
  have hreg := isRegularProbDist_nonRationalizableDist
  have hpos : 0 < eventProb nonRationalizableDist ({0, 1} : Set (Fin 3)) :=
    (eventProb_pos_iff hreg {0, 1}).mpr ⟨0, by simp⟩
  rw [stableRevisionOp_eq_tauRule_condProbDist (1 / 2) hpos]
  have h0_stable :
      IsProbStable (condProbDist nonRationalizableDist ({0, 1} : Set (Fin 3))) (1 / 2) {0} := by
    refine isProbStable_of_forall_mem_gt (isProbDist_condProbDist hreg.isProbDist hpos)
      (by norm_num) (by norm_num) (Set.singleton_nonempty 0) fun x hx ↦ ?_
    rw [Set.mem_singleton_iff.mp hx, condProbDist_of_mem nonRationalizableDist (by simp),
      eventProb_condProbDist, condEventProb_def, eventProb_def, eventProb_def,
      Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num [nonRationalizableDist]
  have hsub : tauRule (1 / 2) (condProbDist nonRationalizableDist {0, 1}) ⊆ {0} :=
    tauRule_subset_of_isProbStable h0_stable
  obtain ⟨⟨z, hz⟩, _⟩ := tauRule_nonempty_and_forall_mem_gt
    (isProbDist_condProbDist hreg.isProbDist hpos) le_rfl (by norm_num)
  have hz0 : z = 0 := Set.mem_singleton_iff.mp (hsub hz)
  exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr (hz0 ▸ hz))

/-- Probabilistically stable revision cannot be tracked by order-minimization: there exists no
binary relation $r$ on `Fin 3` whose order-minimization operator `minOrder r` coincides with
`stableRevisionOp nonRationalizableDist (1 / 2)`. -/
theorem not_exists_minOrder_eq_stableRevisionOp :
    ¬ ∃ r : Fin 3 → Fin 3 → Prop,
      ∀ E : Set (Fin 3), minOrder r E = stableRevisionOp nonRationalizableDist (1 / 2) E := by
  rintro ⟨r, hr⟩
  have huniv : minOrder r Set.univ = ({0, 1} : Set (Fin 3)) := by
    rw [hr Set.univ, stableRevisionOp_nonRationalizableDist_univ]
  have heq : ({0, 1} : Set (Fin 3)) = {0} :=
    (minOrder_eq_of_univ_eq huniv).symm.trans
      (by rw [hr {0, 1}, stableRevisionOp_nonRationalizableDist_pair])
  have h1 : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := heq ▸ (by simp)
  norm_num at h1

/-! ### Probabilistically Representable Selection Structures -/

/-- A weight function $\mu : \Omega \to \mathbb{R}$ represents a selection function
$\sigma : \mathcal{P}(\Omega) \to \mathcal{P}(\Omega)$ at threshold $t$ if $\sigma$ coincides
pointwise with $\sigma_{\mu, t}$. -/
@[expose]
def RepresentsSelection {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (t : ℝ)
    (σ : Set Ω → Set Ω) : Prop :=
  ∀ E : Set Ω, σ E = stableRevisionOp μ t E

lemma representsSelection_def {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (t : ℝ)
    (σ : Set Ω → Set Ω) :
    RepresentsSelection μ t σ = ∀ E : Set Ω, σ E = stableRevisionOp μ t E := by
  rfl
lemma representsSelection_iff {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {t : ℝ}
    {σ : Set Ω → Set Ω} : RepresentsSelection μ t σ ↔ ∀ E : Set Ω, σ E = stableRevisionOp μ t E :=
  Iff.rfl

/-- Piecewise characterization of `RepresentsSelection` for any probability distribution $\mu$:
$\sigma(E) = \tau_t(\mu_E)$ when $\mu(E) \ne 0$, and $\sigma(E) = \emptyset$ when $\mu(E) = 0$. -/
theorem representsSelection_iff_of_isProbDist {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
    (hμ : IsProbDist μ) (t : ℝ) (σ : Set Ω → Set Ω) :
    RepresentsSelection μ t σ ↔
      ∀ E : Set Ω, (eventProb μ E ≠ 0 → σ E = tauRule t (condProbDist μ E)) ∧
        (eventProb μ E = 0 → σ E = ∅) := by
  rw [representsSelection_iff]
  refine forall_congr' fun E ↦ ?_
  rcases eq_or_lt_of_le (eventProb_nonneg hμ.nonneg E) with h0 | hpos
  · simp [stableRevisionOp_of_eventProb_le_zero t h0.symm.le, h0.symm]
  · simp [stableRevisionOp_eq_tauRule_condProbDist t hpos, hpos.ne']

/-- Characterization of `RepresentsSelection` for a regular probability distribution $\mu$:
$\sigma(\emptyset) = \emptyset$ and $\sigma(E) = \tau_t(\mu_E)$ for every nonempty event $E$. -/
theorem representsSelection_iff_of_isRegularProbDist {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
    (hμ : IsRegularProbDist μ) (t : ℝ) (σ : Set Ω → Set Ω) :
    RepresentsSelection μ t σ ↔
      σ ∅ = ∅ ∧ ∀ E : Set Ω, E.Nonempty → σ E = tauRule t (condProbDist μ E) := by
  rw [representsSelection_iff]
  refine ⟨fun h ↦ ⟨by rw [h ∅, stableRevisionOp_empty], fun E hE ↦ ?_⟩, fun ⟨h0, hne⟩ E ↦ ?_⟩
  · rw [h E, stableRevisionOp_eq_tauRule_condProbDist t ((eventProb_pos_iff hμ E).mpr hE)]
  · rcases E.eq_empty_or_nonempty with rfl | hEne
    · rw [h0, stableRevisionOp_empty]
    · have hEpos := (eventProb_pos_iff hμ E).mpr hEne
      rw [hne E hEne, stableRevisionOp_eq_tauRule_condProbDist t hEpos]

/-- A selection function $\sigma : \mathcal{P}(\Omega) \to \mathcal{P}(\Omega)$ is
$t$-representable if some probability distribution $\mu$ represents $\sigma$ at threshold $t$. -/
@[expose]
def IsRepresentableSelection {Ω : Type*} [Fintype Ω] (t : ℝ) (σ : Set Ω → Set Ω) : Prop :=
  ∃ μ : Ω → ℝ, IsProbDist μ ∧ RepresentsSelection μ t σ

lemma isRepresentableSelection_def {Ω : Type*} [Fintype Ω] (t : ℝ) (σ : Set Ω → Set Ω) :
    IsRepresentableSelection t σ = ∃ μ : Ω → ℝ, IsProbDist μ ∧ RepresentsSelection μ t σ := by rfl
lemma isRepresentableSelection_iff {Ω : Type*} [Fintype Ω] {t : ℝ} {σ : Set Ω → Set Ω} :
    IsRepresentableSelection t σ ↔ ∃ μ : Ω → ℝ, IsProbDist μ ∧ RepresentsSelection μ t σ := Iff.rfl

/-- A selection function $\sigma : \mathcal{P}(\Omega) \to \mathcal{P}(\Omega)$ is regularly
$t$-representable if some regular probability distribution $\mu$ represents $\sigma$ at threshold
$t$. -/
@[expose]
def IsRegularRepresentableSelection {Ω : Type*} [Fintype Ω] (t : ℝ) (σ : Set Ω → Set Ω) : Prop :=
  ∃ μ : Ω → ℝ, IsRegularProbDist μ ∧ RepresentsSelection μ t σ

lemma isRegularRepresentableSelection_def {Ω : Type*} [Fintype Ω] (t : ℝ) (σ : Set Ω → Set Ω) :
    IsRegularRepresentableSelection t σ =
      ∃ μ : Ω → ℝ, IsRegularProbDist μ ∧ RepresentsSelection μ t σ := by rfl
lemma isRegularRepresentableSelection_iff {Ω : Type*} [Fintype Ω] {t : ℝ} {σ : Set Ω → Set Ω} :
    IsRegularRepresentableSelection t σ ↔
      ∃ μ : Ω → ℝ, IsRegularProbDist μ ∧ RepresentsSelection μ t σ := Iff.rfl

/-- Characterization of regular $t$-representability via $\sigma(\emptyset) = \emptyset$ and
agreement with $\tau_t(\mu_E)$ on all nonempty events $E$. -/
theorem isRegularRepresentableSelection_iff_nonempty {Ω : Type*} [Fintype Ω] (t : ℝ)
    (σ : Set Ω → Set Ω) :
    IsRegularRepresentableSelection t σ ↔
      σ ∅ = ∅ ∧ ∃ μ : Ω → ℝ, IsRegularProbDist μ ∧
        ∀ E : Set Ω, E.Nonempty → σ E = tauRule t (condProbDist μ E) := by
  rw [isRegularRepresentableSelection_iff]
  refine ⟨fun ⟨μ, hμ, hrep⟩ ↦ ?_, fun ⟨h0, μ, hμ, hne⟩ ↦
    ⟨μ, hμ, (representsSelection_iff_of_isRegularProbDist hμ t σ).mpr ⟨h0, hne⟩⟩⟩
  obtain ⟨h0, hne⟩ := (representsSelection_iff_of_isRegularProbDist hμ t σ).mp hrep
  exact ⟨h0, μ, hμ, hne⟩

/-- Every regularly $t$-representable selection function is $t$-representable. -/
theorem IsRegularRepresentableSelection.isRepresentableSelection {Ω : Type*} [Fintype Ω] {t : ℝ}
    {σ : Set Ω → Set Ω} (h : IsRegularRepresentableSelection t σ) :
    IsRepresentableSelection t σ :=
  let ⟨μ, hμ, hrep⟩ := h; ⟨μ, hμ.isProbDist, hrep⟩

end SelectionStructures

end Papers.arxiv_2509_02495
