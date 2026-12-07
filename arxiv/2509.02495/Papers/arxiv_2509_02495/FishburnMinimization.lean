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

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2509_02495.ComparativeCorollaries
public import Papers.arxiv_2509_02495.SelectionOrder

/-!
# Fishburn Selection Structures, Order Minimization, and the Weak `Or` Rule

This module formalizes Sections 4.4 and 4.5 of Krzysztof Mierzewski, *Probabilistically stable
revision and comparative probability: a representation theorem and applications*
(`arXiv:2509.02495v1`), covering selection-induced separation and dominance orders, the Generalised
Fishburn Axiom, Fishburn structures and conditional stability of selected events, order-minimization
characterizations, the weak `Or` rule `(wO)`, the five-species sampling example, and the `(wO)`
reformulation of the $t = 1/2$ representation theorem.

## Main declarations

- `Separates`, `SelDominates`, `eventProb_lt_of_separates`, `eventProb_lt_of_selDominates`:
  selection separation $A \triangleright_D B$, dominance $A \triangleright B$, and soundness for
  $t \in [1/2, 1)$.
- `SatisfiesGFA`, `IsFishburnStructure`, `satisfiesGFA_of_isRegularRepresentableSelection`,
  `isProbStable_condProbDist_of_partiallyRepresents_selDominates`,
  `partiallyRepresentable_and_isProbStable_of_isFishburnStructure`: the Generalised Fishburn Axiom,
  Fishburn structures, and conditional $(\mu_A, 1/2)$-stability of $\sigma(A)$.
- `SelUnionSub`, `SelInterSubUnion`, `exists_minOrder_eq_iff`, `exists_asymm_minOrder_eq_iff`,
  `counterexample_minimop_asymm`, `selInterSubUnion_stableRevisionOp`: general and asymmetric
  order-minimization characterizations and `Fin 2` counterexample.
- `SelWeakOr`, `atypicalStates`, `selWeakOr_stableRevisionOp`, `speciesDist`,
  `tauConseq_speciesDist_oviparous_union_venomous_compl_furry`, `selS4_of_selWeakOr`,
  `isRegularRepresentableSelection_half_iff_weakOr`: `(wO)`, atypical states, the five-species
  example, and the `(wO)` representation theorem at $t = 1/2$.

## Source correspondence

Source file: `main.tex` (`arXiv:2509.02495v1`):

- Section 4.4 (`main.tex:1124-1200`), Observation 34:
  `eventProb_lt_of_sel_union_subset_compl_of_isProbDist`, `eventProb_lt_of_sel_union_subset_compl`,
  `eventProb_lt_of_sel_union_subset_diff`, `Separates`, `eventProb_lt_of_separates`, `SelDominates`,
  `eventProb_lt_of_selDominates`, `selDominates_singleton_of_eq_singleton`, `SatisfiesGFA`,
  `satisfiesGFA_of_isRegularRepresentableSelection`, `IsFishburnStructure`,
  `isFishburnStructure_of_isRegularRepresentableSelection`,
  `partiallyRepresentable_of_isFishburnStructure`,
  `isRegularProbDist_of_partiallyRepresents_selDominates`,
  `isProbStable_condProbDist_of_partiallyRepresents_selDominates`,
  `partiallyRepresentable_and_isProbStable_of_isFishburnStructure`.
- Section 4.5 (`main.tex:1209-1306`), Proposition 35, Observations 36 & 38:
  `SelUnionSub`, `SelInterSubUnion`, `exists_minOrder_eq_iff`, `exists_asymm_minOrder_eq_iff`,
  `counterexample_minimop_asymm`, `selInterSubUnion_stableRevisionOp`, `SelWeakOr`,
  `atypicalStates`, `diff_subset_sel_iff_atypicalStates_subset`, `selWeakOr_two`,
  `selWeakOr_two_of_atypicalStates`, `selWeakOr_stableRevisionOp`,
  `selWeakOr_of_isRepresentableSelection`, `tauConseq_union_of_atypicalStates`, `speciesDist`,
  `oviparous`, `venomous`, `furry`, `isRegularProbDist_speciesDist`,
  `stableRevisionOp_speciesDist_oviparous`, `stableRevisionOp_speciesDist_venomous`,
  `atypicalStates_speciesDist_oviparous`, `atypicalStates_speciesDist_venomous`,
  `tauConseq_speciesDist_oviparous_union_venomous_compl_furry`, `selS4_of_selWeakOr`,
  `isRegularRepresentableSelection_half_iff_weakOr`.

## Formalization Notes

In `arXiv:2509.02495v1`, Proposition 35 (`main.tex:1209-1223`) states that on a
finite state space $\Omega$, `(1)` $\sigma(X) \subseteq X$, `(2)` `SelUnionSub`, and `(3)`
`SelInterSubUnion` are equivalent to $\sigma(X) = \min_R(X)$ for an *asymmetric* relation $R$.
Conditions `(1)`--`(3)` characterize `minOrder R` for an *arbitrary* relation $R$
(`exists_minOrder_eq_iff`), whereas asymmetry of $R$ additionally requires
$\sigma(\{x, y\}) \neq \emptyset$ for all $x, y \in \Omega$ (`exists_asymm_minOrder_eq_iff`): on
`Fin 2`, $\sigma := \mathrm{minOrder}(\cdot \neq \cdot)$ validates `(1)`--`(3)` with
$\sigma(\{0, 1\}) = \emptyset$ and admits no asymmetric representing relation
(`counterexample_minimop_asymm`).
-/

public section

namespace Papers.arxiv_2509_02495

open ProbabilityTheory
open scoped BigOperators

variable {Ω : Type*}

/-! ### Section 4.4: Separation, Dominance, Generalised Fishburn Axiom, and Fishburn Structures -/

/-- If $\mu$ represents $\sigma$ at $t \in [1/2, 1)$ and $\sigma(A \cup B)$ is nonempty and
disjoint from $B$, then $\mu(B) < \mu(A)$. -/
theorem eventProb_lt_of_sel_union_subset_compl_of_isProbDist [Fintype Ω] {μ : Ω → ℝ}
    (hμ : IsProbDist μ) {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) {σ : Set Ω → Set Ω}
    (hrep : RepresentsSelection μ t σ) {A B : Set Ω} (hne : (σ (A ∪ B)).Nonempty)
    (hsub : σ (A ∪ B) ⊆ Bᶜ) : eventProb μ B < eventProb μ A := by
  let S : Set Ω := σ (A ∪ B)
  have hS_eq : stableRevisionOp μ t (A ∪ B) = S := (representsSelection_iff.mp hrep (A ∪ B)).symm
  have hpos := (stableRevisionOp_nonempty_iff hμ ht0 ht1 (A ∪ B)).mp (hS_eq.symm ▸ hne)
  obtain ⟨hSAUB, ⟨ω, hωS⟩, hgt, _⟩ := (stableRevisionOp_eq_iff hμ ht0 ht1 hpos S).mp hS_eq
  have hωA : ω ∈ A := (hSAUB hωS).resolve_right (hsub hωS)
  have hB_diff : B ⊆ (A ∪ B) \ S := fun b hb ↦ ⟨Or.inr hb, fun hbS ↦ hsub hbS hb⟩
  have h1t : 1 ≤ t / (1 - t) := by rw [le_div_iff₀ (sub_pos.mpr ht1)]; linarith
  have hmul : 1 * eventProb μ B ≤ (t / (1 - t)) * eventProb μ ((A ∪ B) \ S) :=
    mul_le_mul h1t (eventProb_mono hμ.nonneg hB_diff) (eventProb_nonneg hμ.nonneg B) (by linarith)
  linarith [hgt ω hωS, single_le_eventProb hμ.nonneg hωA]

/-- Observation (`main.tex:1132`): under regular $\mu$ representing $\sigma$ at $t \in [1/2, 1)$,
$(A \cup B).\mathrm{Nonempty}$ and $\sigma(A \cup B) \subseteq B^c$ entail $\mu(B) < \mu(A)$. -/
theorem eventProb_lt_of_sel_union_subset_compl [Fintype Ω] {μ : Ω → ℝ}
    (hμ : IsRegularProbDist μ) {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) {σ : Set Ω → Set Ω}
    (hrep : RepresentsSelection μ t σ) {A B : Set Ω} (hne : (A ∪ B).Nonempty)
    (hsub : σ (A ∪ B) ⊆ Bᶜ) : eventProb μ B < eventProb μ A := by
  have hσ_ne : (σ (A ∪ B)).Nonempty := by
    rw [representsSelection_iff.mp hrep (A ∪ B)]
    exact (stableRevisionOp_nonempty_iff hμ.isProbDist ht0 ht1 (A ∪ B)).mpr
      ((eventProb_pos_iff hμ (A ∪ B)).mpr hne)
  exact eventProb_lt_of_sel_union_subset_compl_of_isProbDist hμ.isProbDist ht0 ht1 hrep hσ_ne hsub

/-- Observation (`main.tex:1124`): under regular $\mu$ representing $\sigma$ at $t \in [1/2, 1)$,
$(A \cup B).\mathrm{Nonempty}$ and $\sigma(A \cup B) \subseteq A \setminus B$ entail
$\mu(B) < \mu(A)$. -/
theorem eventProb_lt_of_sel_union_subset_diff [Fintype Ω] {μ : Ω → ℝ}
    (hμ : IsRegularProbDist μ) {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) {σ : Set Ω → Set Ω}
    (hrep : RepresentsSelection μ t σ) {A B : Set Ω} (hne : (A ∪ B).Nonempty)
    (hsub : σ (A ∪ B) ⊆ A \ B) : eventProb μ B < eventProb μ A :=
  eventProb_lt_of_sel_union_subset_compl hμ ht0 ht1 hrep hne (hsub.trans fun _ hx ↦ hx.2)

/-- Separation relation $A \triangleright_D B$ (Definition 28, `main.tex:1136`). -/
def Separates (σ : Set Ω → Set Ω) (D A B : Set Ω) : Prop :=
  Disjoint D (A ∪ B) ∧ σ (D ∪ B) ⊆ Bᶜ ∧ ¬ (σ (D ∪ A) ⊆ Aᶜ)
lemma separates_def (σ : Set Ω → Set Ω) (D A B : Set Ω) :
    Separates σ D A B = (Disjoint D (A ∪ B) ∧ σ (D ∪ B) ⊆ Bᶜ ∧ ¬ (σ (D ∪ A) ⊆ Aᶜ)) := by rfl
lemma separates_iff {σ : Set Ω → Set Ω} {D A B : Set Ω} :
    Separates σ D A B ↔ Disjoint D (A ∪ B) ∧ σ (D ∪ B) ⊆ Bᶜ ∧ ¬ (σ (D ∪ A) ⊆ Aᶜ) := Iff.rfl

/-- Proposition (`main.tex:1147`): under regular $\mu$ representing $\sigma$ at $t \in [1/2, 1)$,
$A \triangleright_D B$ implies $\mu(B) < \mu(A)$. -/
theorem eventProb_lt_of_separates [Fintype Ω] {μ : Ω → ℝ} (hμ : IsRegularProbDist μ) {t : ℝ}
    (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) {σ : Set Ω → Set Ω} (hrep : RepresentsSelection μ t σ)
    {D A B : Set Ω} (hsep : Separates σ D A B) : eventProb μ B < eventProb μ A := by
  obtain ⟨hdisj, hDB, hDA⟩ := separates_iff.mp hsep
  have hAne : A.Nonempty := Set.nonempty_iff_ne_empty.mpr fun hA0 ↦
    hDA (by rw [hA0, Set.compl_empty]; exact Set.subset_univ _)
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · rw [eventProb_empty]; exact (eventProb_pos_iff hμ A).mpr hAne
  · have hDA_disj : Disjoint D A := hdisj.mono_right Set.subset_union_left
    have hDB_disj : Disjoint D B := hdisj.mono_right Set.subset_union_right
    have hDB_pos := (eventProb_pos_iff hμ (D ∪ B)).mpr (hBne.mono Set.subset_union_right)
    have hDA_pos := (eventProb_pos_iff hμ (D ∪ A)).mpr (hAne.mono Set.subset_union_right)
    let S : Set Ω := σ (D ∪ B)
    obtain ⟨hS_sub_DB, hSne, hSgt, _⟩ :=
      (stableRevisionOp_eq_iff hμ.isProbDist ht0 ht1 hDB_pos S).mp
        (representsSelection_iff.mp hrep (D ∪ B)).symm
    have hSD : S ⊆ D := fun x hx ↦ (hS_sub_DB hx).resolve_right (hDB hx)
    have hsplit : ∀ X : Set Ω, Disjoint D X →
        eventProb μ ((D ∪ X) \ S) = eventProb μ (D \ S) + eventProb μ X := fun X hDX ↦ by
      have hset : (D ∪ X) \ S = (D \ S) ∪ X := by
        ext x; simp only [Set.mem_sdiff, Set.mem_union]
        exact ⟨fun ⟨hx, hxS⟩ ↦ hx.elim (fun hxD ↦ Or.inl ⟨hxD, hxS⟩) Or.inr,
          fun hx ↦ hx.elim (fun ⟨hxD, hxS⟩ ↦ ⟨Or.inl hxD, hxS⟩)
            fun hxX ↦ ⟨Or.inr hxX, fun hxS ↦ Set.disjoint_left.mp hDX (hSD hxS) hxX⟩⟩
      rw [hset, eventProb_union_disjoint μ (hDX.mono_left Set.sdiff_subset)]
    by_contra! hle
    have hdiff_le : eventProb μ ((D ∪ A) \ S) ≤ eventProb μ ((D ∪ B) \ S) := by
      linarith [hsplit A hDA_disj, hsplit B hDB_disj]
    have hS_stable : IsProbStable (condProbDist μ (D ∪ A)) t S :=
      (isProbStable_condProbDist_iff hμ (by linarith) ht1
        (hAne.mono Set.subset_union_right) (hSD.trans Set.subset_union_left)).mpr
        ⟨hSne, fun ω hωS ↦ lt_of_le_of_lt
          (mul_le_mul_of_nonneg_left hdiff_le (div_nonneg (by linarith) (sub_pos.mpr ht1).le))
          (hSgt ω hωS)⟩
    have hDA_sub_S : σ (D ∪ A) ⊆ S := by
      rw [representsSelection_iff.mp hrep (D ∪ A),
        stableRevisionOp_eq_tauRule_condProbDist t hDA_pos]
      exact tauRule_subset_of_isProbStable hS_stable
    exact hDA (hDA_sub_S.trans (hSD.trans hDA_disj.subset_compl_right))

/-- Selection dominance relation $A \triangleright B$ (Definition 30, `main.tex:1153`). -/
def SelDominates (σ : Set Ω → Set Ω) (A B : Set Ω) : Prop :=
  ((A ∪ B).Nonempty ∧ σ (A ∪ B) ⊆ Bᶜ) ∨ ∃ D : Set Ω, Separates σ D A B
lemma selDominates_def (σ : Set Ω → Set Ω) (A B : Set Ω) :
    SelDominates σ A B =
      (((A ∪ B).Nonempty ∧ σ (A ∪ B) ⊆ Bᶜ) ∨ ∃ D : Set Ω, Separates σ D A B) := by
  rfl
lemma selDominates_iff {σ : Set Ω → Set Ω} {A B : Set Ω} :
    SelDominates σ A B ↔ ((A ∪ B).Nonempty ∧ σ (A ∪ B) ⊆ Bᶜ) ∨ ∃ D : Set Ω, Separates σ D A B :=
  Iff.rfl

/-- Under regular $\mu$ representing $\sigma$ at $t \in [1/2, 1)$, $A \triangleright B$ implies
$\mu(B) < \mu(A)$. -/
theorem eventProb_lt_of_selDominates [Fintype Ω] {μ : Ω → ℝ} (hμ : IsRegularProbDist μ) {t : ℝ}
    (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) {σ : Set Ω → Set Ω} (hrep : RepresentsSelection μ t σ)
    {A B : Set Ω} (hdom : SelDominates σ A B) : eventProb μ B < eventProb μ A := by
  rcases selDominates_iff.mp hdom with ⟨hne, hsub⟩ | ⟨D, hsep⟩
  · exact eventProb_lt_of_sel_union_subset_compl hμ ht0 ht1 hrep hne hsub
  · exact eventProb_lt_of_separates hμ ht0 ht1 hrep hsep

/-- If $\omega \notin B$ and $\sigma(B \cup \{\omega\}) = \{\omega\}$, then
$\{\omega\} \triangleright B$. -/
lemma selDominates_singleton_of_eq_singleton {σ : Set Ω → Set Ω} {ω : Ω} {B : Set Ω}
    (hωB : ω ∉ B) (hσ : σ (B ∪ {ω}) = {ω}) : SelDominates σ {ω} B :=
  Or.inl ⟨⟨ω, Set.mem_union_left B (Set.mem_singleton ω)⟩, by
    rw [Set.union_comm, hσ]; exact Set.singleton_subset_iff.mpr hωB⟩

/-- State dominance $\omega \succ_\sigma B$ implies $\{\omega\} \triangleright B$. -/
lemma selDominates_singleton_of_selStateDom {σ : Set Ω → Set Ω} {ω : Ω} {B : Set Ω}
    (h : SelStateDom σ ω B) : SelDominates σ {ω} B :=
  selDominates_singleton_of_eq_singleton (selStateDom_iff.mp h).1 (selStateDom_iff.mp h).2

/-- Under `(S1)` and `(S2)`, every singleton $\{\omega\}$ dominates $\emptyset$. -/
lemma selDominates_singleton_empty {σ : Set Ω → Set Ω} (h1 : SelS1 σ) (h2 : SelS2 σ) (ω : Ω) :
    SelDominates σ {ω} ∅ :=
  selDominates_singleton_of_selStateDom (selStateDom_empty h1 h2 ω)

/-- The Generalised Fishburn Axiom `(GFA)` (`main.tex:1164`) for $\triangleright$. -/
def SatisfiesGFA (σ : Set Ω → Set Ω) : Prop :=
  SatisfiesFishburn (fun A B ↦ SelDominates σ B A)
lemma satisfiesGFA_def (σ : Set Ω → Set Ω) :
    SatisfiesGFA σ = SatisfiesFishburn (fun A B ↦ SelDominates σ B A) := by rfl
lemma satisfiesGFA_iff {σ : Set Ω → Set Ω} :
    SatisfiesGFA σ ↔ ∀ (m : ℕ) (A B : Fin (m + 1) → Set Ω), SeqDomLe A B →
      (∀ i : Fin (m + 1), i < Fin.last m → SelDominates σ (A i) (B i)) →
        ¬ SelDominates σ (A (Fin.last m)) (B (Fin.last m)) := by
  rw [satisfiesGFA_def, satisfiesFishburn_iff]

/-- Proposition (`main.tex:1173`): regular $t$-representability ($t \in [1/2, 1)$) implies
`(GFA)`. -/
theorem satisfiesGFA_of_isRegularRepresentableSelection [Fintype Ω] {t : ℝ}
    (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) {σ : Set Ω → Set Ω}
    (h : IsRegularRepresentableSelection t σ) : SatisfiesGFA σ := by
  obtain ⟨μ, hμ, hrep⟩ := isRegularRepresentableSelection_iff.mp h
  have _ : Nonempty Ω := hμ.nonempty
  rw [satisfiesGFA_def, ← partiallyRepresentable_iff_satisfiesFishburn]
  exact partiallyRepresentable_iff.mpr ⟨μ, hμ.isProbDist, partiallyRepresents_iff.mpr
    fun B A hdom ↦ eventProb_lt_of_selDominates hμ ht0 ht1 hrep hdom⟩

/-- Fishburn structures (`main.tex:1181`): `(S1)`--`(S4)` together with `(GFA)`. -/
def IsFishburnStructure (σ : Set Ω → Set Ω) : Prop :=
  SelS1 σ ∧ SelS2 σ ∧ SelS3 σ ∧ SelS4 σ ∧ SatisfiesGFA σ
lemma isFishburnStructure_def (σ : Set Ω → Set Ω) :
    IsFishburnStructure σ = (SelS1 σ ∧ SelS2 σ ∧ SelS3 σ ∧ SelS4 σ ∧ SatisfiesGFA σ) := by rfl
lemma isFishburnStructure_iff {σ : Set Ω → Set Ω} :
    IsFishburnStructure σ ↔ SelS1 σ ∧ SelS2 σ ∧ SelS3 σ ∧ SelS4 σ ∧ SatisfiesGFA σ := Iff.rfl

/-- Every regularly $t$-representable selection function ($t \in [1/2, 1)$) is a Fishburn
structure. -/
theorem isFishburnStructure_of_isRegularRepresentableSelection [Fintype Ω] {t : ℝ}
    (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) {σ : Set Ω → Set Ω}
    (h : IsRegularRepresentableSelection t σ) : IsFishburnStructure σ := by
  obtain ⟨μ, hμ, hrep⟩ := isRegularRepresentableSelection_iff.mp h
  have hfun : σ = stableRevisionOp μ t := funext (representsSelection_iff.mp hrep)
  have hGFA := satisfiesGFA_of_isRegularRepresentableSelection ht0 ht1 h
  rw [isFishburnStructure_iff, hfun]
  exact ⟨(selS1_stableRevisionOp_iff_isRegularProbDist hμ.isProbDist ht0 ht1).mpr hμ,
    selS2_stableRevisionOp hμ.isProbDist ht0 ht1, selS3_stableRevisionOp hμ.isProbDist ht0 ht1,
    selS4_stableRevisionOp hμ.isProbDist ht0 ht1, hfun ▸ hGFA⟩

/-- Observation 34 (part a): $\triangleright$ is partially representable for any
Fishburn structure on a finite nonempty state space. -/
theorem partiallyRepresentable_of_isFishburnStructure [Fintype Ω] [Nonempty Ω]
    {σ : Set Ω → Set Ω} (hF : IsFishburnStructure σ) :
    PartiallyRepresentable (fun A B ↦ SelDominates σ B A) :=
  partiallyRepresentable_iff_satisfiesFishburn.mpr (isFishburnStructure_iff.mp hF).2.2.2.2

/-- Under `(S1)` and `(S2)`, any probability distribution partially representing $\triangleright$
is regular. -/
theorem isRegularProbDist_of_partiallyRepresents_selDominates [Fintype Ω] {σ : Set Ω → Set Ω}
    (h1 : SelS1 σ) (h2 : SelS2 σ) {μ : Ω → ℝ} (hμ : IsProbDist μ)
    (hpart : PartiallyRepresents μ (fun A B ↦ SelDominates σ B A)) : IsRegularProbDist μ := by
  rw [isRegularProbDist_iff]
  refine ⟨hμ, fun ω ↦ ?_⟩
  have hlt := partiallyRepresents_iff.mp hpart ∅ {ω} (selDominates_singleton_empty h1 h2 ω)
  rwa [eventProb_empty, eventProb_singleton] at hlt

/-- Observation 34 (part b, without `(S4)`): under `(S1)`--`(S3)`, any probability
distribution $\mu$ partially representing $\triangleright$ makes $\sigma(A)$ $(\mu_A, 1/2)$-stable
for every nonempty $A$. -/
theorem isProbStable_condProbDist_of_partiallyRepresents_selDominates [Fintype Ω]
    {σ : Set Ω → Set Ω} (h1 : SelS1 σ) (h2 : SelS2 σ) (h3 : SelS3 σ) {μ : Ω → ℝ}
    (hμ : IsProbDist μ) (hpart : PartiallyRepresents μ (fun A B ↦ SelDominates σ B A))
    {A : Set Ω} (hA : A.Nonempty) : IsProbStable (condProbDist μ A) (1 / 2) (σ A) := by
  have hreg := isRegularProbDist_of_partiallyRepresents_selDominates h1 h2 hμ hpart
  have hsubA : σ A ⊆ A := selS2_iff.mp h2 A
  rw [isProbStable_condProbDist_iff hreg (by norm_num) (by norm_num) hA hsubA]
  refine ⟨h1.nonempty hA, fun ω hωS ↦ ?_⟩
  let B : Set Ω := (A \ σ A) ∪ {ω}
  have hSB : σ A ∩ B = {ω} := by
    ext x; simp only [B, Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hxS, hxB⟩ ↦ hxB.resolve_left fun h ↦ h.2 hxS, fun hx ↦ ⟨hx ▸ hωS, Or.inr hx⟩⟩
  have hAB : A ∩ B = B := Set.inter_eq_self_of_subset_right
    (Set.union_subset Set.sdiff_subset (Set.singleton_subset_iff.mpr (hsubA hωS)))
  have hσB_sub : σ B ⊆ {ω} := by
    have h := selS3_iff.mp h3 A B (hSB ▸ Set.singleton_nonempty ω)
    rwa [hAB, hSB] at h
  obtain ⟨z, hz⟩ := h1.nonempty (show B.Nonempty from ⟨ω, Set.mem_union_right _ rfl⟩)
  have hzw : z = ω := Set.mem_singleton_iff.mp (hσB_sub hz)
  have hσB_eq : σ B = {ω} := Set.Subset.antisymm hσB_sub
    (Set.singleton_subset_iff.mpr (Eq.subst (motive := fun x ↦ x ∈ σ B) hzw hz))
  have hlt := partiallyRepresents_iff.mp hpart (A \ σ A) {ω}
    (selDominates_singleton_of_eq_singleton (fun h ↦ h.2 hωS) hσB_eq)
  rw [eventProb_singleton] at hlt; linarith

/-- Full Observation 34 (`main.tex:1194`): every Fishburn structure on a finite
nonempty state space admits a partial representation of $\triangleright$, and every partially
representing probability distribution $\mu$ is regular and renders $\sigma(A)$ conditionally
$(\mu_A, 1/2)$-stable for every nonempty $A$. -/
theorem partiallyRepresentable_and_isProbStable_of_isFishburnStructure [Fintype Ω] [Nonempty Ω]
    {σ : Set Ω → Set Ω} (hF : IsFishburnStructure σ) :
    PartiallyRepresentable (fun A B ↦ SelDominates σ B A) ∧
      ∀ μ : Ω → ℝ, IsProbDist μ → PartiallyRepresents μ (fun A B ↦ SelDominates σ B A) →
        IsRegularProbDist μ ∧
          ∀ A : Set Ω, A.Nonempty → IsProbStable (condProbDist μ A) (1 / 2) (σ A) := by
  obtain ⟨h1, h2, h3, _, _⟩ := isFishburnStructure_iff.mp hF
  exact ⟨partiallyRepresentable_of_isFishburnStructure hF, fun μ hμ hpart ↦
    ⟨isRegularProbDist_of_partiallyRepresents_selDominates h1 h2 hμ hpart,
      fun A hA ↦
        isProbStable_condProbDist_of_partiallyRepresents_selDominates h1 h2 h3 hμ hpart hA⟩⟩

/-! ### Section 4.5: Order-Minimization Operators and the Weak `Or` Rule -/

/-- Finite-union selection inclusion `(2)` (`main.tex:1215`). -/
def SelUnionSub (σ : Set Ω → Set Ω) : Prop :=
  ∀ (n : ℕ) (X : Fin (n + 1) → Set Ω), σ (⋃ i, X i) ⊆ ⋃ i, σ (X i)
lemma selUnionSub_def (σ : Set Ω → Set Ω) :
    SelUnionSub σ = ∀ (n : ℕ) (X : Fin (n + 1) → Set Ω), σ (⋃ i, X i) ⊆ ⋃ i, σ (X i) := by rfl
lemma selUnionSub_iff {σ : Set Ω → Set Ω} :
    SelUnionSub σ ↔ ∀ (n : ℕ) (X : Fin (n + 1) → Set Ω), σ (⋃ i, X i) ⊆ ⋃ i, σ (X i) := Iff.rfl

/-- Finite-intersection-to-union selection inclusion `(3)` (`main.tex:1216`). -/
def SelInterSubUnion (σ : Set Ω → Set Ω) : Prop :=
  ∀ (n : ℕ) (X : Fin (n + 1) → Set Ω), (⋂ i, σ (X i)) ⊆ σ (⋃ i, X i)
lemma selInterSubUnion_def (σ : Set Ω → Set Ω) :
    SelInterSubUnion σ = ∀ (n : ℕ) (X : Fin (n + 1) → Set Ω), (⋂ i, σ (X i)) ⊆ σ (⋃ i, X i) := by
  rfl
lemma selInterSubUnion_iff {σ : Set Ω → Set Ω} :
    SelInterSubUnion σ ↔ ∀ (n : ℕ) (X : Fin (n + 1) → Set Ω), (⋂ i, σ (X i)) ⊆ σ (⋃ i, X i) :=
  Iff.rfl

private lemma iUnion_fin_two (A B : Set Ω) : (⋃ i : Fin 2, ![A, B] i) = A ∪ B := by
  ext x; simp [Fin.exists_fin_two]

private lemma selUnionSub_two {σ : Set Ω → Set Ω} (hU : SelUnionSub σ) (A B : Set Ω) :
    σ (A ∪ B) ⊆ σ A ∪ σ B := by
  have h := selUnionSub_iff.mp hU 1 ![A, B]
  rw [iUnion_fin_two] at h; intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h hx)
  fin_cases i <;> [exact Or.inl hi; exact Or.inr hi]

/-- Every `minOrder R` operator satisfies `(S2)`. -/
lemma selS2_minOrder (R : Ω → Ω → Prop) : SelS2 (minOrder R) :=
  selS2_iff.mpr fun X ↦ minOrder_subset R X

/-- Every `minOrder R` operator satisfies `SelUnionSub`. -/
lemma selUnionSub_minOrder (R : Ω → Ω → Prop) : SelUnionSub (minOrder R) := by
  rw [selUnionSub_iff]; intro n X ω hω
  obtain ⟨hmem, hno⟩ := mem_minOrder_iff.mp hω
  obtain ⟨i, hωi⟩ := Set.mem_iUnion.mp hmem
  exact Set.mem_iUnion.mpr ⟨i, mem_minOrder_iff.mpr
    ⟨hωi, fun ⟨v, hv, hrv⟩ ↦ hno ⟨v, Set.mem_iUnion.mpr ⟨i, hv⟩, hrv⟩⟩⟩

/-- Every `minOrder R` operator satisfies `SelInterSubUnion`. -/
lemma selInterSubUnion_minOrder (R : Ω → Ω → Prop) : SelInterSubUnion (minOrder R) := by
  rw [selInterSubUnion_iff]; intro n X ω hω
  have h0 : ω ∈ minOrder R (X 0) := Set.mem_iInter.mp hω 0
  refine mem_minOrder_iff.mpr ⟨Set.mem_iUnion.mpr ⟨0, (mem_minOrder_iff.mp h0).1⟩,
    fun ⟨v, hvU, hrv⟩ ↦ ?_⟩
  obtain ⟨j, hvj⟩ := Set.mem_iUnion.mp hvU
  exact (mem_minOrder_iff.mp (Set.mem_iInter.mp hω j)).2 ⟨v, hvj, hrv⟩

private lemma eq_minOrder_of_s2_union_inter [Finite Ω] {σ : Set Ω → Set Ω}
    (h2 : SelS2 σ) (hU : SelUnionSub σ) (hI : SelInterSubUnion σ) (X : Set Ω) :
    σ X = minOrder (fun v ω ↦ ω ∉ σ {v, ω}) X := by
  classical
  let _ := Fintype.ofFinite Ω
  refine Set.Subset.antisymm (fun ω hω ↦ ?_) (fun ω hω ↦ ?_)
  · have hωX : ω ∈ X := selS2_iff.mp h2 X hω
    refine mem_minOrder_iff.mpr ⟨hωX, fun ⟨v, hvX, hvω⟩ ↦ ?_⟩
    have hdecomp : X = {v, ω} ∪ (X \ {ω}) := by
      ext z; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff]
      exact ⟨fun hz ↦ by by_cases h : z = ω <;> [exact Or.inl (Or.inr h); exact Or.inr ⟨hz, h⟩],
        fun hz ↦ hz.elim (fun h ↦ h.elim (fun hzv ↦ hzv ▸ hvX) (fun hzω ↦ hzω ▸ hωX)) fun h ↦ h.1⟩
    rcases selUnionSub_two hU {v, ω} (X \ {ω}) (hdecomp ▸ hω) with hpair | hdiff
    · exact hvω hpair
    · exact (selS2_iff.mp h2 (X \ {ω}) hdiff).2 rfl
  · obtain ⟨hωX, hno⟩ := mem_minOrder_iff.mp hω
    have hall : ∀ v ∈ X, ω ∈ σ {v, ω} := fun v hvX ↦ by_contra fun hnot ↦ hno ⟨v, hvX, hnot⟩
    have _ : Nonempty X := ⟨⟨ω, hωX⟩⟩
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.mpr (Fintype.card_pos (α := X))
    let e : Fin (n + 1) ≃ X := (finCongr hn).symm.trans (Fintype.equivFin X).symm
    let Y : Fin (n + 1) → Set Ω := fun i ↦ {(e i : Ω), ω}
    have hUY : (⋃ i, Y i) = X := by
      ext z; simp only [Y, Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨i, hi⟩ ↦ hi.elim (fun h ↦ h ▸ (e i).2) (fun h ↦ h ▸ hωX),
        fun hz ↦ ⟨e.symm ⟨z, hz⟩, Or.inl (by simp)⟩⟩
    exact hUY ▸ selInterSubUnion_iff.mp hI n Y (Set.mem_iInter.mpr fun i ↦ hall (e i) (e i).2)

/-- Proposition 35 (general relation): on finite $\Omega$, `(S2)`, `SelUnionSub`,
and `SelInterSubUnion` hold iff $\sigma(X) = \min_R(X)$ for some binary relation $R$. -/
theorem exists_minOrder_eq_iff [Finite Ω] (σ : Set Ω → Set Ω) :
    (SelS2 σ ∧ SelUnionSub σ ∧ SelInterSubUnion σ) ↔
      ∃ R : Ω → Ω → Prop, ∀ X : Set Ω, σ X = minOrder R X := by
  refine ⟨fun ⟨h2, hU, hI⟩ ↦ ⟨_, eq_minOrder_of_s2_union_inter h2 hU hI⟩, fun ⟨R, hR⟩ ↦ ?_⟩
  rw [funext hR]; exact ⟨selS2_minOrder R, selUnionSub_minOrder R, selInterSubUnion_minOrder R⟩

/-- Proposition 35 (asymmetric relation): on finite $\Omega$, $\sigma = \min_R$
for an *asymmetric* $R$ iff `(S2)`, `SelUnionSub`, `SelInterSubUnion`, and all $\sigma(\{x, y\})$
are nonempty. -/
theorem exists_asymm_minOrder_eq_iff [Finite Ω] (σ : Set Ω → Set Ω) :
    (SelS2 σ ∧ SelUnionSub σ ∧ SelInterSubUnion σ ∧ ∀ x y : Ω, (σ {x, y}).Nonempty) ↔
      ∃ R : Ω → Ω → Prop, Std.Asymm R ∧ ∀ X : Set Ω, σ X = minOrder R X := by
  constructor
  · rintro ⟨h2, hU, hI, hpair_ne⟩
    refine ⟨fun v ω ↦ ω ∉ σ {v, ω}, ⟨fun v ω hvω hωv ↦ ?_⟩,
      eq_minOrder_of_s2_union_inter h2 hU hI⟩
    obtain ⟨z, hz⟩ := hpair_ne v ω
    rcases selS2_iff.mp h2 {v, ω} hz with hzv | hzw
    · rw [hzv] at hz; rw [Set.pair_comm] at hωv; exact hωv hz
    · rw [Set.mem_singleton_iff.mp hzw] at hz; exact hvω hz
  · rintro ⟨R, hasym, hR⟩
    obtain ⟨h2, hU, hI⟩ := (exists_minOrder_eq_iff σ).mpr ⟨R, hR⟩
    refine ⟨h2, hU, hI, fun x y ↦ ?_⟩
    rw [hR {x, y}]
    have hirr : ∀ z : Ω, ¬ R z z := fun z hzz ↦ hasym.asymm z z hzz hzz
    by_cases hxy : R x y
    · refine ⟨x, mem_minOrder_iff.mpr ⟨Set.mem_insert x {y}, fun ⟨v, hv, hvx⟩ ↦ ?_⟩⟩
      rcases hv with rfl | hvy <;>
        [exact hirr v hvx; exact hasym.asymm x y hxy ((Set.mem_singleton_iff.mp hvy) ▸ hvx)]
    · refine ⟨y, mem_minOrder_iff.mpr ⟨Set.mem_insert_of_mem x rfl, fun ⟨v, hv, hvy⟩ ↦ ?_⟩⟩
      rcases hv with rfl | hv_eq <;>
        [exact hxy hvy; exact hirr y ((Set.mem_singleton_iff.mp hv_eq) ▸ hvy)]

/-- Witness on `Fin 2` (`σ := minOrder (· ≠ ·)`) satisfying `(S2)`, `SelUnionSub`, and
`SelInterSubUnion` with $\sigma(\{0, 1\}) = \emptyset$ and no asymmetric representing $R$. -/
theorem counterexample_minimop_asymm :
    let σ : Set (Fin 2) → Set (Fin 2) := minOrder (· ≠ ·)
    SelS2 σ ∧ SelUnionSub σ ∧ SelInterSubUnion σ ∧
      σ ∅ = ∅ ∧ σ {0} = {0} ∧ σ {1} = {1} ∧ σ {0, 1} = ∅ ∧
      ¬ ∃ R : Fin 2 → Fin 2 → Prop, Std.Asymm R ∧ ∀ X : Set (Fin 2), σ X = minOrder R X := by
  dsimp only
  let σ : Set (Fin 2) → Set (Fin 2) := minOrder (· ≠ ·)
  have hemp : σ ∅ = ∅ := Set.subset_empty_iff.mp (minOrder_subset _ ∅)
  have h0 : σ {0} = {0} := by ext x; rw [mem_minOrder_iff]; fin_cases x <;> simp
  have h1 : σ {1} = {1} := by ext x; rw [mem_minOrder_iff]; fin_cases x <;> simp
  have h01 : σ {0, 1} = ∅ := by ext x; rw [mem_minOrder_iff]; fin_cases x <;> simp
  exact ⟨selS2_minOrder _, selUnionSub_minOrder _, selInterSubUnion_minOrder _,
    hemp, h0, h1, h01, fun hex ↦ (((exists_asymm_minOrder_eq_iff σ).mpr hex).2.2.2 0 1).ne_empty
      h01⟩

/-- `stableRevisionOp μ t` satisfies `(3)` `SelInterSubUnion` for $t \in [1/2, 1)$
(`main.tex:1225`). -/
theorem selInterSubUnion_stableRevisionOp [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) {t : ℝ}
    (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) : SelInterSubUnion (stableRevisionOp μ t) := by
  rw [selInterSubUnion_iff]; intro n X ω hω
  obtain ⟨hωX0, hωpos⟩ := mem_and_pos_of_mem_stableRevisionOp hμ ht0 ht1 (Set.mem_iInter.mp hω 0)
  let U : Set Ω := ⋃ i, X i
  have hU_pos := lt_of_lt_of_le hωpos (single_le_eventProb hμ.nonneg (Set.mem_iUnion.mpr ⟨0, hωX0⟩))
  obtain ⟨s, hsS⟩ := (stableRevisionOp_nonempty_iff hμ ht0 ht1 U).mpr hU_pos
  obtain ⟨i₀, hsi₀⟩ := Set.mem_iUnion.mp (stableRevisionOp_subset hμ ht0 ht1 U hsS)
  have hS3 := selS3_stableRevisionOp hμ ht0 ht1 U (X i₀) ⟨s, hsS, hsi₀⟩
  rw [Set.inter_eq_self_of_subset_right (Set.subset_iUnion X i₀)] at hS3
  exact (hS3 (Set.mem_iInter.mp hω i₀)).1

/-- Weak disjunctive selection property `(wO)` (Observation 36, Eq. (wO), `main.tex:1231`). -/
def SelWeakOr (σ : Set Ω → Set Ω) : Prop :=
  ∀ (n : ℕ) (X : Fin (n + 1) → Set Ω),
    (∀ i j : Fin (n + 1), i ≠ j → X i \ X j ⊆ σ (X i)) → σ (⋃ i, X i) ⊆ ⋃ i, σ (X i)
lemma selWeakOr_def (σ : Set Ω → Set Ω) :
    SelWeakOr σ = ∀ (n : ℕ) (X : Fin (n + 1) → Set Ω),
      (∀ i j : Fin (n + 1), i ≠ j → X i \ X j ⊆ σ (X i)) → σ (⋃ i, X i) ⊆ ⋃ i, σ (X i) := by rfl
lemma selWeakOr_iff {σ : Set Ω → Set Ω} :
    SelWeakOr σ ↔ ∀ (n : ℕ) (X : Fin (n + 1) → Set Ω),
      (∀ i j : Fin (n + 1), i ≠ j → X i \ X j ⊆ σ (X i)) → σ (⋃ i, X i) ⊆ ⋃ i, σ (X i) := Iff.rfl

/-- Atypical $A$-states $\mathsf{atyp}_\sigma(A) := A \setminus \sigma(A)$ (`main.tex:1253`). -/
def atypicalStates (σ : Set Ω → Set Ω) (A : Set Ω) : Set Ω := A \ σ A
lemma atypicalStates_def (σ : Set Ω → Set Ω) (A : Set Ω) : atypicalStates σ A = A \ σ A := by rfl
lemma mem_atypicalStates_iff {σ : Set Ω → Set Ω} {A : Set Ω} {ω : Ω} :
    ω ∈ atypicalStates σ A ↔ ω ∈ A ∧ ω ∉ σ A := Iff.rfl

/-- Equivalence $A \setminus B \subseteq \sigma(A) \iff \mathsf{atyp}_\sigma(A) \subseteq B$
(`main.tex:1253`). -/
lemma diff_subset_sel_iff_atypicalStates_subset (σ : Set Ω → Set Ω) (A B : Set Ω) :
    A \ B ⊆ σ A ↔ atypicalStates σ A ⊆ B := by
  rw [atypicalStates_def]
  exact ⟨fun h x ⟨hxA, hxS⟩ ↦ by_contra fun hxB ↦ hxS (h ⟨hxA, hxB⟩),
    fun h x ⟨hxA, hxB⟩ ↦ by_contra fun hxS ↦ hxB (h ⟨hxA, hxS⟩)⟩

/-- Two-premise semantic rule `(wO_2)` (`main.tex:1251`) under `SelWeakOr`. -/
theorem selWeakOr_two {σ : Set Ω → Set Ω} (hwO : SelWeakOr σ) {X₁ X₂ C : Set Ω}
    (h12 : X₁ \ X₂ ⊆ σ X₁) (h21 : X₂ \ X₁ ⊆ σ X₂) (hC1 : σ X₁ ⊆ C) (hC2 : σ X₂ ⊆ C) :
    σ (X₁ ∪ X₂) ⊆ C := by
  have hsub := selWeakOr_iff.mp hwO 1 ![X₁, X₂] fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> [exact False.elim (hij rfl); exact h12; exact h21;
      exact False.elim (hij rfl)]
  rw [iUnion_fin_two] at hsub
  refine hsub.trans fun x hx ↦ ?_
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  fin_cases i <;> [exact hC1 hi; exact hC2 hi]

/-- Atypical-state two-premise semantic rule `(wO_2)` (`main.tex:1255`). -/
theorem selWeakOr_two_of_atypicalStates {σ : Set Ω → Set Ω} (hwO : SelWeakOr σ) {A B C : Set Ω}
    (hAB : atypicalStates σ A ⊆ B) (hBA : atypicalStates σ B ⊆ A)
    (hAC : σ A ⊆ C) (hBC : σ B ⊆ C) : σ (A ∪ B) ⊆ C :=
  selWeakOr_two hwO ((diff_subset_sel_iff_atypicalStates_subset σ A B).mpr hAB)
    ((diff_subset_sel_iff_atypicalStates_subset σ B A).mpr hBA) hAC hBC

/-- Observation 36 (`main.tex:1229`) for `stableRevisionOp`. -/
theorem selWeakOr_stableRevisionOp [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) {t : ℝ}
    (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) : SelWeakOr (stableRevisionOp μ t) := by
  rw [selWeakOr_iff]; intro n X hside
  let U : Set Ω := ⋃ i, X i
  let V : Set Ω := ⋃ i, stableRevisionOp μ t (X i)
  have hdiff_inter : U \ V ⊆ ⋂ i, X i := fun z ⟨hzU, hzV⟩ ↦ by
    obtain ⟨i₀, hzi₀⟩ := Set.mem_iUnion.mp hzU
    refine Set.mem_iInter.mpr fun j ↦ ?_
    rcases eq_or_ne i₀ j with rfl | hij
    · exact hzi₀
    · exact by_contra fun hzj ↦ hzV (Set.mem_iUnion.mpr ⟨i₀, hside i₀ j hij ⟨hzi₀, hzj⟩⟩)
  have hdiff_each : ∀ j : Fin (n + 1), U \ V ⊆ X j \ stableRevisionOp μ t (X j) :=
    fun j z hz ↦ ⟨Set.mem_iInter.mp (hdiff_inter hz) j,
      fun hzj ↦ hz.2 (Set.mem_iUnion.mpr ⟨j, hzj⟩)⟩
  rcases eq_or_lt_of_le (eventProb_nonneg hμ.nonneg U) with hU0 | hU_pos
  · rw [stableRevisionOp_of_eventProb_le_zero t hU0.symm.le]; exact Set.empty_subset V
  · have hVU : V ⊆ U := Set.iUnion_mono fun i ↦ stableRevisionOp_subset hμ ht0 ht1 (X i)
    have hV_ne : V.Nonempty := by
      by_contra hV_emp
      have h0 : ∀ i : Fin (n + 1), eventProb μ (X i) = 0 := fun i ↦
        (stableRevisionOp_eq_empty_iff hμ ht0 ht1 (X i)).mp
          (Set.subset_empty_iff.mp ((Set.subset_iUnion _ i).trans
            (Set.not_nonempty_iff_eq_empty.mp hV_emp).subset))
      have hle := eventProb_iUnion_le hμ.nonneg X
      simp only [h0, Finset.sum_const_zero] at hle; linarith
    rw [stableRevisionOp_eq_tauRule_condProbDist t hU_pos]
    refine tauRule_subset_of_isProbStable
      ((isProbStable_condProbDist_iff_of_isProbDist hμ (by linarith) ht1 hU_pos hVU).mpr
        ⟨hV_ne, Or.inr fun ω hωV ↦ ?_⟩)
    obtain ⟨j, hωj⟩ := Set.mem_iUnion.mp hωV
    have hXj_pos := (stableRevisionOp_nonempty_iff hμ ht0 ht1 (X j)).mp ⟨ω, hωj⟩
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (eventProb_mono hμ.nonneg (hdiff_each j)) (div_nonneg (by linarith) (sub_pos.mpr ht1).le))
      (((stableRevisionOp_eq_iff hμ ht0 ht1 hXj_pos _).mp rfl).2.2.1 ω hωj)

/-- Observation 36 (`main.tex:1229`): every $t$-representable selection function
($t \in [1/2, 1)$) satisfies `SelWeakOr`. -/
theorem selWeakOr_of_isRepresentableSelection [Fintype Ω] {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t < 1)
    {σ : Set Ω → Set Ω} (h : IsRepresentableSelection t σ) : SelWeakOr σ := by
  obtain ⟨μ, hμ, hrep⟩ := isRepresentableSelection_iff.mp h
  rw [funext (representsSelection_iff.mp hrep)]; exact selWeakOr_stableRevisionOp hμ ht0 ht1

/-- Two-premise `(wO_2)` rule for $\tau$-consequence (`main.tex:1255`). -/
theorem tauConseq_union_of_atypicalStates [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) {t : ℝ}
    (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) {A B C : Set Ω}
    (hAB : atypicalStates (stableRevisionOp μ t) A ⊆ B)
    (hBA : atypicalStates (stableRevisionOp μ t) B ⊆ A)
    (hAC : tauConseq μ t A C) (hBC : tauConseq μ t B C) :
    tauConseq μ t (A ∪ B) C :=
  (tauConseq_iff μ t (A ∪ B) C).mpr
    (selWeakOr_two_of_atypicalStates (selWeakOr_stableRevisionOp hμ ht0 ht1) hAB hBA
      ((tauConseq_iff μ t A C).mp hAC) ((tauConseq_iff μ t B C).mp hBC))

/-! ### Five-Species Sampling Example (`main.tex:1258-1285`) -/

/-- Sampling distribution $(0.40, 0.20, 0.20, 0.16, 0.04)$ on `Fin 5` (`0 = Sparrow`, `1 = Turtle`,
`2 = PitViper`, `3 = KingCobra`, `4 = Platypus`). -/
noncomputable def speciesDist : Fin 5 → ℝ :=
  ![40 / 100, 20 / 100, 20 / 100, 16 / 100, 4 / 100]
lemma speciesDist_def : speciesDist = ![40 / 100, 20 / 100, 20 / 100, 16 / 100, 4 / 100] := by rfl

/-- Event $\mathsf{Oviparous} = \{0, 1, 3, 4\}$ (`main.tex:1272`). -/
def oviparous : Set (Fin 5) := {0, 1, 3, 4}
lemma oviparous_def : oviparous = ({0, 1, 3, 4} : Set (Fin 5)) := by rfl

/-- Event $\mathsf{Venomous} = \{2, 3, 4\}$ (`main.tex:1273`). -/
def venomous : Set (Fin 5) := {2, 3, 4}
lemma venomous_def : venomous = ({2, 3, 4} : Set (Fin 5)) := by rfl

/-- Event $\mathsf{Furry} = \{4\}$ (`main.tex:1274`). -/
def furry : Set (Fin 5) := {4}
lemma furry_def : furry = ({4} : Set (Fin 5)) := by rfl

/-- `speciesDist` is a regular probability distribution on `Fin 5`. -/
theorem isRegularProbDist_speciesDist : IsRegularProbDist speciesDist := by
  rw [isRegularProbDist_iff, isProbDist_iff, Fin.sum_univ_five]
  refine ⟨⟨fun i ↦ ?_, by norm_num [speciesDist_def]⟩, fun i ↦ ?_⟩ <;>
    fin_cases i <;> norm_num [speciesDist_def]

private lemma speciesDist_le_diff {A S X : Set (Fin 5)} (hSub : S ⊆ A \ X) {ω : Fin 5}
    (hle : speciesDist ω ≤ ((1 / 2 : ℝ) / (1 - 1 / 2)) * eventProb speciesDist S) :
    speciesDist ω ≤ ((1 / 2 : ℝ) / (1 - 1 / 2)) * eventProb speciesDist (A \ X) :=
  hle.trans (mul_le_mul_of_nonneg_left
    (eventProb_mono isRegularProbDist_speciesDist.nonneg hSub) (by norm_num))

/-- At threshold $t = 1/2$, $\sigma(\mathsf{Oviparous}) = \{0, 1, 3\}$ (`main.tex:1278`). -/
theorem stableRevisionOp_speciesDist_oviparous :
    stableRevisionOp speciesDist (1 / 2) oviparous = {0, 1, 3} := by
  have hreg := isRegularProbDist_speciesDist
  have hpos := (eventProb_pos_iff hreg oviparous).mpr ⟨0, by simp [oviparous_def]⟩
  rw [stableRevisionOp_eq_iff hreg.isProbDist le_rfl (by norm_num) hpos {0, 1, 3}]
  have hdiff : oviparous \ {0, 1, 3} = {4} := by ext x; fin_cases x <;> simp [oviparous_def]
  refine ⟨by intro x; fin_cases x <;> simp [oviparous_def], ⟨0, by simp⟩, fun ω hω ↦ ?_,
    fun X hX ⟨x₀, hx₀⟩ ↦ ?_⟩
  · rw [hdiff, eventProb_singleton]; fin_cases ω <;> simp_all [speciesDist_def] <;> norm_num
  · classical
    have h4 : (4 : Fin 5) ∈ oviparous \ X :=
      ⟨by simp [oviparous_def], fun h4X ↦ by have := hX.subset h4X; simp at this⟩
    by_cases h3 : (3 : Fin 5) ∈ X
    · have hnot01 : (0 : Fin 5) ∉ X ∨ (1 : Fin 5) ∉ X := by
        by_contra! hall
        exact hX.not_subset fun y hy ↦ by
          rcases hy with rfl | rfl | hy3 <;>
            [exact hall.1; exact hall.2; exact (Set.mem_singleton_iff.mp hy3) ▸ h3]
      rcases hnot01 with h0 | h1
      · exact ⟨3, h3, speciesDist_le_diff (S := {0, 4})
          (Set.insert_subset ⟨by simp [oviparous_def], h0⟩ (Set.singleton_subset_iff.mpr h4))
          (by rw [eventProb_def, Fin.sum_univ_five]; norm_num [speciesDist_def])⟩
      · exact ⟨3, h3, speciesDist_le_diff (S := {1, 4})
          (Set.insert_subset ⟨by simp [oviparous_def], h1⟩ (Set.singleton_subset_iff.mpr h4))
          (by rw [eventProb_def, Fin.sum_univ_five]; norm_num [speciesDist_def])⟩
    · by_cases h1 : (1 : Fin 5) ∈ X
      · exact ⟨1, h1, speciesDist_le_diff (S := {3, 4})
          (Set.insert_subset ⟨by simp [oviparous_def], h3⟩ (Set.singleton_subset_iff.mpr h4))
          (by rw [eventProb_def, Fin.sum_univ_five]; norm_num [speciesDist_def])⟩
      · have h0X : (0 : Fin 5) ∈ X := by
          rcases hX.subset hx₀ with rfl | rfl | hx3 <;>
            [exact hx₀; exact False.elim (h1 hx₀);
              exact False.elim (h3 ((Set.mem_singleton_iff.mp hx3) ▸ hx₀))]
        exact ⟨0, h0X, speciesDist_le_diff (S := {1, 3, 4})
          (Set.insert_subset ⟨by simp [oviparous_def], h1⟩
            (Set.insert_subset ⟨by simp [oviparous_def], h3⟩ (Set.singleton_subset_iff.mpr h4)))
          (by rw [eventProb_def, Fin.sum_univ_five]; norm_num [speciesDist_def])⟩

/-- At threshold $t = 1/2$, $\sigma(\mathsf{Venomous}) = \{2, 3\}$ (`main.tex:1279`). -/
theorem stableRevisionOp_speciesDist_venomous :
    stableRevisionOp speciesDist (1 / 2) venomous = {2, 3} := by
  have hreg := isRegularProbDist_speciesDist
  have hpos := (eventProb_pos_iff hreg venomous).mpr ⟨2, by simp [venomous_def]⟩
  rw [stableRevisionOp_eq_iff hreg.isProbDist le_rfl (by norm_num) hpos {2, 3}]
  have hdiff : venomous \ {2, 3} = {4} := by ext x; fin_cases x <;> simp [venomous_def]
  refine ⟨by intro x; fin_cases x <;> simp [venomous_def], ⟨2, by simp⟩, fun ω hω ↦ ?_,
    fun X hX ⟨x₀, hx₀⟩ ↦ ?_⟩
  · rw [hdiff, eventProb_singleton]; fin_cases ω <;> simp_all [speciesDist_def] <;> norm_num
  · classical
    have h4 : (4 : Fin 5) ∈ venomous \ X :=
      ⟨by simp [venomous_def], fun h4X ↦ by have := hX.subset h4X; simp at this⟩
    by_cases h3 : (3 : Fin 5) ∈ X
    · have h2 : (2 : Fin 5) ∉ X := fun h2X ↦ hX.not_subset fun y hy ↦ by
        rcases hy with rfl | hy3 <;> [exact h2X; exact (Set.mem_singleton_iff.mp hy3) ▸ h3]
      exact ⟨3, h3, speciesDist_le_diff (S := {2, 4})
        (Set.insert_subset ⟨by simp [venomous_def], h2⟩ (Set.singleton_subset_iff.mpr h4))
        (by rw [eventProb_def, Fin.sum_univ_five]; norm_num [speciesDist_def])⟩
    · have h2X : (2 : Fin 5) ∈ X := by
        rcases hX.subset hx₀ with rfl | hx3 <;>
          [exact hx₀; exact False.elim (h3 ((Set.mem_singleton_iff.mp hx3) ▸ hx₀))]
      exact ⟨2, h2X, speciesDist_le_diff (S := {3, 4})
        (Set.insert_subset ⟨by simp [venomous_def], h3⟩ (Set.singleton_subset_iff.mpr h4))
        (by rw [eventProb_def, Fin.sum_univ_five]; norm_num [speciesDist_def])⟩

/-- The atypical `oviparous` states at $t = 1/2$ consist solely of `Platypus` (`{4}`). -/
theorem atypicalStates_speciesDist_oviparous :
    atypicalStates (stableRevisionOp speciesDist (1 / 2)) oviparous = {4} := by
  rw [atypicalStates_def, stableRevisionOp_speciesDist_oviparous]; ext x
  fin_cases x <;> simp [oviparous_def]

/-- The atypical `venomous` states at $t = 1/2$ consist solely of `Platypus` (`{4}`). -/
theorem atypicalStates_speciesDist_venomous :
    atypicalStates (stableRevisionOp speciesDist (1 / 2)) venomous = {4} := by
  rw [atypicalStates_def, stableRevisionOp_speciesDist_venomous]; ext x
  fin_cases x <;> simp [venomous_def]

/-- Every atypical `oviparous` state is `venomous` (`main.tex:1281`). -/
theorem atypicalStates_speciesDist_oviparous_subset_venomous :
    atypicalStates (stableRevisionOp speciesDist (1 / 2)) oviparous ⊆ venomous := by
  rw [atypicalStates_speciesDist_oviparous, venomous_def]; simp

/-- Every atypical `venomous` state is `oviparous` (`main.tex:1281`). -/
theorem atypicalStates_speciesDist_venomous_subset_oviparous :
    atypicalStates (stableRevisionOp speciesDist (1 / 2)) venomous ⊆ oviparous := by
  rw [atypicalStates_speciesDist_venomous, oviparous_def]; simp

/-- Learning `oviparous` $\tau$-entails $\neg\mathsf{Furry}$ at $t = 1/2$. -/
theorem tauConseq_speciesDist_oviparous_compl_furry :
    tauConseq speciesDist (1 / 2) oviparous furryᶜ := by
  rw [tauConseq_iff, stableRevisionOp_speciesDist_oviparous, furry_def]
  intro x; fin_cases x <;> simp

/-- Learning `venomous` $\tau$-entails $\neg\mathsf{Furry}$ at $t = 1/2$. -/
theorem tauConseq_speciesDist_venomous_compl_furry :
    tauConseq speciesDist (1 / 2) venomous furryᶜ := by
  rw [tauConseq_iff, stableRevisionOp_speciesDist_venomous, furry_def]
  intro x; fin_cases x <;> simp

/-- Five-species `(wO_2)` inference (`main.tex:1283`):
$\mathsf{Oviparous} \cup \mathsf{Venomous} \mathrel{\mid\!\sim_{\mu, 1/2}} \neg\mathsf{Furry}$. -/
theorem tauConseq_speciesDist_oviparous_union_venomous_compl_furry :
    tauConseq speciesDist (1 / 2) (oviparous ∪ venomous) furryᶜ :=
  tauConseq_union_of_atypicalStates isRegularProbDist_speciesDist.isProbDist le_rfl (by norm_num)
    atypicalStates_speciesDist_oviparous_subset_venomous
    atypicalStates_speciesDist_venomous_subset_oviparous
    tauConseq_speciesDist_oviparous_compl_furry tauConseq_speciesDist_venomous_compl_furry

/-! ### Reformulation of the $t = 1/2$ Representation Theorem via `(wO)` -/

/-- Observation 38 (`main.tex:1288`): `SelWeakOr` entails `(S4)`. -/
theorem selS4_of_selWeakOr {σ : Set Ω → Set Ω} (hwO : SelWeakOr σ) : SelS4 σ := by
  rw [selS4_iff]; intro n A X hX
  let D : Fin (n + 1) → Set Ω := fun i ↦ A ∪ X i
  have hside : ∀ i j : Fin (n + 1), i ≠ j → D i \ D j ⊆ σ (D i) := fun i j _ z ⟨hzDi, hzDj⟩ ↦ by
    rw [show σ (D i) = X i from hX i]; exact hzDi.resolve_left fun hzA ↦ hzDj (Or.inl hzA)
  have hsub := selWeakOr_iff.mp hwO n D hside
  have hUD : (⋃ i, D i) = A ∪ ⋃ i, X i := by
    ext z; simp only [D, Set.mem_iUnion, Set.mem_union]
    exact ⟨fun ⟨i, hi⟩ ↦ hi.elim Or.inl fun h ↦ Or.inr ⟨i, h⟩,
      fun hz ↦ hz.elim (fun hzA ↦ ⟨0, Or.inl hzA⟩) fun ⟨i, hi⟩ ↦ ⟨i, Or.inr hi⟩⟩
  rwa [hUD, Set.iUnion_congr fun i ↦ hX i] at hsub

/-- Proposition (`main.tex:1297`): on a finite nonempty state space $\Omega$, regular
representability at $t = 1/2$ is equivalent to `(S1)`, `(S2)`, `(S3)`, `(wO)`, and `(Scott)`. -/
theorem isRegularRepresentableSelection_half_iff_weakOr [Fintype Ω] [Nonempty Ω]
    (σ : Set Ω → Set Ω) :
    IsRegularRepresentableSelection (1 / 2) σ ↔
      SelS1 σ ∧ SelS2 σ ∧ SelS3 σ ∧ SelWeakOr σ ∧ SatisfiesSelScott σ := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3, _, hScott⟩ := (isRegularRepresentableSelection_half_iff σ).mp h
    exact ⟨h1, h2, h3,
      selWeakOr_of_isRepresentableSelection le_rfl (by norm_num) h.isRepresentableSelection,
      hScott⟩
  · rintro ⟨h1, h2, h3, hwO, hScott⟩
    exact (isRegularRepresentableSelection_half_iff σ).mpr
      ⟨h1, h2, h3, selS4_of_selWeakOr hwO, hScott⟩

end Papers.arxiv_2509_02495
