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
public import Papers.arxiv_2509_02495.Defs

/-!
# Geometry of Probabilistically Stable Revision and Selection Axioms

This module formalizes Sections 3.4, 3.5, and the selection state-dominance portion of Section 3.6
of Krzysztof Mierzewski, *Probabilistically stable revision and comparative probability: a
representation theorem and applications* (`arXiv:2509.02495v1`), covering revision equivalence,
fixed-odds characterizations of revised belief sets, fixed-odds hyperplane regions, selection
axioms `(S1)`--`(S5)`, qualitative characterization of selected sets, and state-dominance
$\omega \succ_\sigma X$ with properties `(M1)`--`(M4)`.

## Main declarations

- `Papers.arxiv_2509_02495.RevisionEquiv`, `Papers.arxiv_2509_02495.fixedOddsHyperplane`,
  `Papers.arxiv_2509_02495.SameFixedOddsRegion`, `Papers.arxiv_2509_02495.SameSupport`,
  `Papers.arxiv_2509_02495.revisionEquiv_iff_sameFixedOddsRegion_and_sameSupport`.
- `Papers.arxiv_2509_02495.isProbStable_condProbDist_iff`,
  `Papers.arxiv_2509_02495.tauRule_condProbDist_eq_iff`,
  `Papers.arxiv_2509_02495.stableRevisionOp_eq_iff`.
- `Papers.arxiv_2509_02495.SelS1`--`Papers.arxiv_2509_02495.SelS5`,
  `Papers.arxiv_2509_02495.sel_apply_eq_iff_of_s1_s4`.
- `Papers.arxiv_2509_02495.SelStateDom`, `Papers.arxiv_2509_02495.SelM1`--
  `Papers.arxiv_2509_02495.SelM4`, `Papers.arxiv_2509_02495.SelM4Naive`.

## Source correspondence

Source file: `main.tex` (`arXiv:2509.02495v1`):

- Section 3.4 (`main.tex:456-535`), Footnote 4 (`main.tex:466`), Proposition 14, and
  Observation 16: `sInter_superset_eq`, `selection_conseq_eq_iff`, `RevisionEquiv`,
  `revisionEquiv_iff_tauConseq_eq`, `isProbStable_condProbDist_iff_of_isProbDist`,
  `isProbStable_condProbDist_iff`, `tauRule_condProbDist_eq_iff`, `stableRevisionOp_eq_iff`,
  `counterexample_prop_stab1_not_subset`, `counterexample_prop_stab1_empty`, `fixedOddsHyperplane`,
  `card_fixedOddsHyperplane_index`, `SameFixedOddsRegion`, `SameSupport`,
  `sameSupport_iff_forall_pos`, `revisionEquiv_iff_sameFixedOddsRegion_and_sameSupport`,
  `revisionEquiv_iff_sameFixedOddsRegion_of_isRegularProbDist`,
  `counterexample_sameFixedOddsRegion_not_revisionEquiv`.
- Section 3.5 (`main.tex:616-683`), Proposition 17: `SelS1`, `SelS2`,
  `SelS3`, `SelS4`, `SelS5`, `selS1_stableRevisionOp_iff_isRegularProbDist`,
  `selS2_stableRevisionOp`, `selS3_stableRevisionOp`, `selS4_stableRevisionOp`,
  `selS5_stableRevisionOp`, `sel_apply_eq_iff_of_s1_s4`, `counterexample_prop_stab2_empty`.
- Section 3.6 (`main.tex:686-692, 729-740`) and Section 4.2 (`main.tex:1033, 1042`),
  `(M1)`--`(M4)`: `SelStateDom`, `selStateDom_iff_eq_singleton_diff`,
  `selStateDom_stableRevisionOp_iff`, `SelM1`, `SelM2`, `SelM3`, `SelM4`, `SelM4Naive`,
  `selM1_stableRevisionOp`, `selM2_stableRevisionOp`, `selM3_stableRevisionOp`,
  `selM4_stableRevisionOp`, `counterexample_selM4Naive`.

## Formalization Notes

In `arXiv:2509.02495v1`, implicit side conditions are made explicit with finite-state witnesses:

- Proposition 14 (`main.tex:471-490`): `main.tex:473-477` omits $B \subseteq A$
  (`counterexample_prop_stab1_not_subset`), and `main.tex:473-489` omits $B \neq \emptyset$ and
  $X \neq \emptyset$ in (ii) (`counterexample_prop_stab1_empty`; `tauRule_condProbDist_eq_iff`).
- Observation 16 (`main.tex:504-506, 531-532`): `main.tex:505` requires equal support whereas
  the summary bullet at `main.tex:532` omits it
  (`counterexample_sameFixedOddsRegion_not_revisionEquiv`).
- Proposition 17 (`main.tex:650-656`): omits $A \neq \emptyset \to B \neq \emptyset$ and
  $X \neq \emptyset$ in (ii$'$) (`counterexample_prop_stab2_empty`; `sel_apply_eq_iff_of_s1_s4`).
- Section 3.6 item `(M4)` (`main.tex:737`): omits $v_2 \notin X$ (`counterexample_selM4Naive`;
  repaired in `SelM4` and `selM4_stableRevisionOp`).
-/

public section

namespace Papers.arxiv_2509_02495

open ProbabilityTheory
open scoped BigOperators

variable {Ω : Type*}

/-! ### Section 3.4: Selection Consequence Recovery and Revision Equivalence -/

/-- Intersecting all supersets of $\sigma(X)$ recovers $\sigma(X)$. -/
lemma sInter_superset_eq (σ : Set Ω → Set Ω) (X : Set Ω) : ⋂₀ {Y : Set Ω | σ X ⊆ Y} = σ X :=
  Set.Subset.antisymm (Set.sInter_subset_of_mem Set.Subset.rfl) (Set.subset_sInter fun _ hY ↦ hY)

/-- Two selection functions induce the same consequence relation if and only if they are equal. -/
lemma selection_conseq_eq_iff (σ₁ σ₂ : Set Ω → Set Ω) :
    (∀ A B : Set Ω, (σ₁ A ⊆ B ↔ σ₂ A ⊆ B)) ↔ σ₁ = σ₂ :=
  ⟨fun h ↦ funext fun A ↦ Set.Subset.antisymm ((h A (σ₂ A)).mpr Set.Subset.rfl)
    ((h A (σ₁ A)).mp Set.Subset.rfl), fun h _ _ ↦ h ▸ Iff.rfl⟩

/-- Revision equivalence $\sigma_{\mu, t} = \sigma_{\rho, t}$ at threshold $t$. -/
def RevisionEquiv [Fintype Ω] (t : ℝ) (μ ρ : Ω → ℝ) : Prop :=
  stableRevisionOp μ t = stableRevisionOp ρ t
lemma revisionEquiv_def [Fintype Ω] (t : ℝ) (μ ρ : Ω → ℝ) :
    RevisionEquiv t μ ρ = (stableRevisionOp μ t = stableRevisionOp ρ t) := by rfl
lemma revisionEquiv_iff [Fintype Ω] {t : ℝ} {μ ρ : Ω → ℝ} :
    RevisionEquiv t μ ρ ↔ stableRevisionOp μ t = stableRevisionOp ρ t := Iff.rfl
lemma RevisionEquiv.refl [Fintype Ω] (t : ℝ) (μ : Ω → ℝ) : RevisionEquiv t μ μ := by rfl
lemma RevisionEquiv.symm [Fintype Ω] {t : ℝ} {μ ρ : Ω → ℝ} (h : RevisionEquiv t μ ρ) :
    RevisionEquiv t ρ μ := Eq.symm h
lemma RevisionEquiv.trans [Fintype Ω] {t : ℝ} {μ ρ ν : Ω → ℝ}
    (hμρ : RevisionEquiv t μ ρ) (hρν : RevisionEquiv t ρ ν) : RevisionEquiv t μ ν :=
  Eq.trans hμρ hρν

/-- Revision equivalence at threshold $t$ is an equivalence relation on $\Omega \to \mathbb{R}$. -/
lemma equivalence_revisionEquiv [Fintype Ω] (t : ℝ) : Equivalence (RevisionEquiv (Ω := Ω) t) :=
  ⟨RevisionEquiv.refl t, RevisionEquiv.symm, RevisionEquiv.trans⟩

/-- Revision equivalence is equivalent to equality of induced consequence relations. -/
lemma revisionEquiv_iff_tauConseq_eq [Fintype Ω] (t : ℝ) (μ ρ : Ω → ℝ) :
    RevisionEquiv t μ ρ ↔ tauConseq μ t = tauConseq ρ t := by
  rw [revisionEquiv_iff, ← selection_conseq_eq_iff]
  refine ⟨fun h ↦ funext fun A ↦ funext fun B ↦ propext ?_, fun h A B ↦ ?_⟩
  · simpa only [tauConseq_iff] using h A B
  · simpa only [tauConseq_iff, eq_iff_iff] using congr_fun (congr_fun h A) B

/-! ### Conditional Stability and Fixed-Odds Characterization of Revised Belief Sets -/

/-- Conditional $(\mu_A, t)$-stability for $B \subseteq A$ with $\mu(A) > 0$. -/
lemma isProbStable_condProbDist_iff_of_isProbDist [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) {A B : Set Ω} (hA : 0 < eventProb μ A) (hBA : B ⊆ A) :
    IsProbStable (condProbDist μ A) t B ↔ B.Nonempty ∧
      (eventProb μ (A \ B) = 0 ∨ ∀ ω ∈ B, (t / (1 - t)) * eventProb μ (A \ B) < μ ω) := by
  rw [isProbStable_iff_of_isProbDist (isProbDist_condProbDist hμ hA) ht0 ht1]
  have hev : eventProb (condProbDist μ A) Bᶜ = eventProb μ (A \ B) / eventProb μ A := by
    rw [eventProb_condProbDist, condEventProb_def]; congr 2; ext x; simp [and_comm]
  refine and_congr_right fun _ ↦ or_congr ?_ (forall₂_congr fun ω hωB ↦ ?_)
  · rw [hev, div_eq_zero_iff]; exact ⟨fun h ↦ h.resolve_right hA.ne', Or.inl⟩
  · rw [hev, condProbDist_of_mem μ (hBA hωB), ← mul_div_assoc, div_lt_div_iff_of_pos_right hA]

/-- Conditional $(\mu_A, t)$-stability under regular $\mu$ for $B \subseteq A$ with $A$ nonempty. -/
lemma isProbStable_condProbDist_iff [Fintype Ω] {μ : Ω → ℝ} (hμ : IsRegularProbDist μ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) {A B : Set Ω} (hA : A.Nonempty) (hBA : B ⊆ A) :
    IsProbStable (condProbDist μ A) t B ↔
      B.Nonempty ∧ ∀ ω ∈ B, (t / (1 - t)) * eventProb μ (A \ B) < μ ω := by
  rw [isProbStable_condProbDist_iff_of_isProbDist hμ.isProbDist ht0 ht1
    ((eventProb_pos_iff hμ A).mpr hA) hBA]
  refine and_congr_right fun _ ↦ ⟨fun h ω hωB ↦ h.elim (fun h0 ↦ ?_) fun hgt ↦ hgt ω hωB, Or.inr⟩
  rw [h0, mul_zero]; exact hμ.pos ω

/-- Fixed-odds characterization of $\tau_t(\mu_A) = B$ for $\mu(A) > 0$ and $t \in [1/2, 1)$. -/
theorem tauRule_condProbDist_eq_iff [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) {t : ℝ}
    (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) {A : Set Ω} (hA : 0 < eventProb μ A) (B : Set Ω) :
    tauRule t (condProbDist μ A) = B ↔ B ⊆ A ∧ B.Nonempty ∧
      (∀ ω ∈ B, (t / (1 - t)) * eventProb μ (A \ B) < μ ω) ∧
      (∀ X ⊂ B, X.Nonempty → ∃ ω ∈ X, μ ω ≤ (t / (1 - t)) * eventProb μ (A \ X)) := by
  rw [tauRule_eq_iff (isProbDist_condProbDist hμ hA) ht0 ht1 B]
  have hlt_iff : ∀ {S : Set Ω} {ω : Ω}, ω ∈ A →
      ((t / (1 - t)) * eventProb (condProbDist μ A) Sᶜ < condProbDist μ A ω ↔
        (t / (1 - t)) * eventProb μ (A \ S) < μ ω) := fun {S ω} hωA ↦ by
    have hc : eventProb (condProbDist μ A) Sᶜ = eventProb μ (A \ S) / eventProb μ A := by
      rw [eventProb_condProbDist, condEventProb_def]; congr 2; ext x; simp [and_comm]
    rw [hc, condProbDist_of_mem μ hωA, ← mul_div_assoc, div_lt_div_iff_of_pos_right hA]
  refine ⟨fun ⟨hBne, hgt, hmin⟩ ↦ ?_, fun ⟨hBA, hBne, hgt, hmin⟩ ↦ ?_⟩
  · have hBA : B ⊆ A := fun ω hωB ↦ by
      by_contra hωA
      have hlt := hgt ω hωB; rw [condProbDist_of_not_mem μ hωA] at hlt
      exact not_lt_of_ge (mul_nonneg (div_nonneg (show (0 : ℝ) ≤ t by linarith)
        (sub_pos.mpr ht1).le) (eventProb_nonneg (isProbDist_condProbDist hμ hA).nonneg Bᶜ)) hlt
    refine ⟨hBA, hBne, fun ω hωB ↦ (hlt_iff (hBA hωB)).mp (hgt ω hωB), fun X hXB hXne ↦ ?_⟩
    obtain ⟨ω, hωX, hle⟩ := hmin X hXB hXne
    exact ⟨ω, hωX, not_lt.mp ((hlt_iff (hBA (hXB.subset hωX))).not.mp (not_lt.mpr hle))⟩
  · refine ⟨hBne, fun ω hωB ↦ (hlt_iff (hBA hωB)).mpr (hgt ω hωB), fun X hXB hXne ↦ ?_⟩
    obtain ⟨ω, hωX, hle⟩ := hmin X hXB hXne
    exact ⟨ω, hωX, not_lt.mp ((hlt_iff (hBA (hXB.subset hωX))).not.mpr (not_lt.mpr hle))⟩

/-- Fixed-odds characterization of `stableRevisionOp μ t A = B` on positive-probability events. -/
theorem stableRevisionOp_eq_iff [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) {t : ℝ}
    (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) {A : Set Ω} (hA : 0 < eventProb μ A) (B : Set Ω) :
    stableRevisionOp μ t A = B ↔ B ⊆ A ∧ B.Nonempty ∧
      (∀ ω ∈ B, (t / (1 - t)) * eventProb μ (A \ B) < μ ω) ∧
      (∀ X ⊂ B, X.Nonempty → ∃ ω ∈ X, μ ω ≤ (t / (1 - t)) * eventProb μ (A \ X)) := by
  rw [stableRevisionOp_eq_tauRule_condProbDist t hA, tauRule_condProbDist_eq_iff hμ ht0 ht1 hA]

/-- For $\omega \notin X$, $\sigma_{\mu, t}(X \cup \{\omega\}) = \{\omega\}$ holds iff
$\frac{t}{1 - t} \mu(X) < \mu(\omega)$. -/
lemma stableRevisionOp_union_singleton_eq_singleton_iff [Fintype Ω] {μ : Ω → ℝ}
    (hμ : IsProbDist μ) {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) {ω : Ω} {X : Set Ω}
    (hωX : ω ∉ X) :
    stableRevisionOp μ t (X ∪ {ω}) = {ω} ↔ (t / (1 - t)) * eventProb μ X < μ ω := by
  have hdiff : (X ∪ {ω}) \ {ω} = X := by
    ext x; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
    exact ⟨fun ⟨hx, hne⟩ ↦ hx.resolve_right hne, fun hx ↦ ⟨Or.inl hx, fun h ↦ hωX (h ▸ hx)⟩⟩
  refine ⟨fun h ↦ ?_, fun hlt ↦ ?_⟩
  · have hpos : 0 < eventProb μ (X ∪ {ω}) :=
      (stableRevisionOp_nonempty_iff hμ ht0 ht1 (X ∪ {ω})).mp (h.symm ▸ Set.singleton_nonempty ω)
    simpa only [hdiff] using ((stableRevisionOp_eq_iff hμ ht0 ht1 hpos {ω}).mp h).2.2.1 ω rfl
  · have hnn : 0 ≤ (t / (1 - t)) * eventProb μ X :=
      mul_nonneg (div_nonneg (by linarith) (sub_pos.mpr ht1).le) (eventProb_nonneg hμ.nonneg X)
    have hpos : 0 < eventProb μ (X ∪ {ω}) := lt_of_lt_of_le (lt_of_le_of_lt hnn hlt)
      (single_le_eventProb hμ.nonneg (Set.mem_union_right X rfl))
    rw [stableRevisionOp_eq_iff hμ ht0 ht1 hpos {ω}]
    refine ⟨Set.subset_union_right, Set.singleton_nonempty ω, fun b hb ↦ ?_, fun Y hY ⟨y, hy⟩ ↦ ?_⟩
    · rcases Set.mem_singleton_iff.mp hb with rfl; rwa [hdiff]
    · exact False.elim (hY.not_subset (Set.singleton_subset_iff.mpr ((hY.subset hy) ▸ hy)))

private lemma isRegularProbDist_fin2_one_third :
    IsRegularProbDist (![1 / 3, 2 / 3] : Fin 2 → ℝ) := by
  rw [isRegularProbDist_iff, isProbDist_iff, Fin.sum_univ_two]
  refine ⟨⟨fun ω ↦ ?_, by norm_num⟩, fun ω ↦ ?_⟩ <;> (fin_cases ω <;> norm_num)

private lemma tauRule_condProbDist_singleton [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) {t : ℝ}
    (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) {ω : Ω} (hω : 0 < μ ω) :
    tauRule t (condProbDist μ {ω}) = {ω} := by
  rw [← stableRevisionOp_eq_tauRule_condProbDist t (by simpa using hω)]
  conv_lhs => rw [← Set.empty_union {ω}]
  rwa [stableRevisionOp_union_singleton_eq_singleton_iff hμ ht0 ht1 (Set.notMem_empty ω),
    eventProb_empty, mul_zero]

/-- Witness on $\mathrm{Fin}\,2$ where conditions (i) and (ii) hold while $\neg (B \subseteq A)$. -/
theorem counterexample_prop_stab1_not_subset :
    let μ : Fin 2 → ℝ := ![1 / 3, 2 / 3]; let t : ℝ := 1 / 2
    let A : Set (Fin 2) := {0}; let B : Set (Fin 2) := {1}
    IsRegularProbDist μ ∧ 1 / 2 ≤ t ∧ t < 1 ∧ 0 < eventProb μ A ∧ B.Nonempty ∧
      (∀ ω ∈ B, (t / (1 - t)) * eventProb μ (A \ B) < μ ω) ∧
      (∀ X ⊂ B, X.Nonempty → ∃ ω ∈ X, μ ω ≤ (t / (1 - t)) * eventProb μ (A \ X)) ∧
      ¬ (B ⊆ A) ∧ tauRule t (condProbDist μ A) ≠ B := by
  dsimp only
  have hreg := isRegularProbDist_fin2_one_third
  have hdiff : ({0} : Set (Fin 2)) \ {1} = {0} := by ext x; fin_cases x <;> simp
  refine ⟨hreg, le_rfl, by norm_num, by simp, Set.singleton_nonempty 1, fun ω hω ↦ ?_,
    fun X hXB ⟨x, hx⟩ ↦ ?_, fun hsub ↦ absurd (hsub rfl) (by simp), ?_⟩
  · rcases Set.mem_singleton_iff.mp hω with rfl; rw [hdiff, eventProb_singleton]; norm_num
  · exact False.elim (hXB.not_subset (Set.singleton_subset_iff.mpr ((hXB.subset hx) ▸ hx)))
  · rw [tauRule_condProbDist_singleton hreg.isProbDist le_rfl (by norm_num) (by norm_num)]
    exact fun heq ↦ absurd (heq ▸ rfl : (0 : Fin 2) ∈ ({1} : Set (Fin 2))) (by simp)

/-- Witness on $\mathrm{Fin}\,2$ where $B = \emptyset \subseteq A$ satisfies (i)--(ii) vacuously. -/
theorem counterexample_prop_stab1_empty :
    let μ : Fin 2 → ℝ := ![1 / 3, 2 / 3]; let t : ℝ := 1 / 2
    let A : Set (Fin 2) := {0}; let B : Set (Fin 2) := ∅
    IsRegularProbDist μ ∧ 1 / 2 ≤ t ∧ t < 1 ∧ 0 < eventProb μ A ∧ B ⊆ A ∧
      (∀ ω ∈ B, (t / (1 - t)) * eventProb μ (A \ B) < μ ω) ∧
      (∀ X ⊂ B, ∃ ω ∈ X, μ ω ≤ (t / (1 - t)) * eventProb μ (A \ X)) ∧
      tauRule t (condProbDist μ A) ≠ B := by
  dsimp only
  have hreg := isRegularProbDist_fin2_one_third
  refine ⟨hreg, le_rfl, by norm_num, by simp, Set.empty_subset _, by simp,
    fun _ hX ↦ False.elim (hX.ne (Set.subset_empty_iff.mp hX.subset)), ?_⟩
  rw [tauRule_condProbDist_singleton hreg.isProbDist le_rfl (by norm_num) (by norm_num)]
  exact Set.singleton_ne_empty 0

/-! ### Fixed-Odds Hyperplanes and Geometric Characterization of Revision Equivalence -/

/-- Fixed-odds hyperplane $\{x : \Omega \to \mathbb{R} \mid x(\omega) = \frac{t}{1 - t} x(X)\}$. -/
def fixedOddsHyperplane [Fintype Ω] (t : ℝ) (ω : Ω) (X : Set Ω) : Set (Ω → ℝ) :=
  {x : Ω → ℝ | x ω = (t / (1 - t)) * eventProb x X}
lemma fixedOddsHyperplane_def [Fintype Ω] (t : ℝ) (ω : Ω) (X : Set Ω) :
    fixedOddsHyperplane t ω X = {x : Ω → ℝ | x ω = (t / (1 - t)) * eventProb x X} := by rfl
@[simp] lemma mem_fixedOddsHyperplane_iff [Fintype Ω] {t : ℝ} {ω : Ω} {X : Set Ω} {x : Ω → ℝ} :
    x ∈ fixedOddsHyperplane t ω X ↔ x ω = (t / (1 - t)) * eventProb x X := Iff.rfl

/-- Agreement on all strict fixed-odds inequalities for $\omega \notin X$ with $X$ nonempty. -/
def SameFixedOddsRegion [Fintype Ω] (t : ℝ) (μ ρ : Ω → ℝ) : Prop :=
  ∀ (ω : Ω) (X : Set Ω), ω ∉ X → X.Nonempty →
    ((t / (1 - t)) * eventProb μ X < μ ω ↔ (t / (1 - t)) * eventProb ρ X < ρ ω)
lemma sameFixedOddsRegion_def [Fintype Ω] (t : ℝ) (μ ρ : Ω → ℝ) :
    SameFixedOddsRegion t μ ρ = (∀ (ω : Ω) (X : Set Ω), ω ∉ X → X.Nonempty →
      ((t / (1 - t)) * eventProb μ X < μ ω ↔ (t / (1 - t)) * eventProb ρ X < ρ ω)) := by rfl
lemma sameFixedOddsRegion_iff [Fintype Ω] {t : ℝ} {μ ρ : Ω → ℝ} :
    SameFixedOddsRegion t μ ρ ↔ ∀ (ω : Ω) (X : Set Ω), ω ∉ X → X.Nonempty →
      ((t / (1 - t)) * eventProb μ X < μ ω ↔ (t / (1 - t)) * eventProb ρ X < ρ ω) := Iff.rfl

/-- Equality of zero-probability event ideals under $\mu$ and $\rho$. -/
def SameSupport [Fintype Ω] (μ ρ : Ω → ℝ) : Prop :=
  ∀ A : Set Ω, eventProb μ A = 0 ↔ eventProb ρ A = 0
lemma sameSupport_def [Fintype Ω] (μ ρ : Ω → ℝ) :
    SameSupport μ ρ = (∀ A : Set Ω, eventProb μ A = 0 ↔ eventProb ρ A = 0) := by rfl
lemma sameSupport_iff [Fintype Ω] {μ ρ : Ω → ℝ} :
    SameSupport μ ρ ↔ ∀ A : Set Ω, eventProb μ A = 0 ↔ eventProb ρ A = 0 := Iff.rfl

/-- Two probability distributions have the same support iff they share the same positive states. -/
lemma sameSupport_iff_forall_pos [Fintype Ω] {μ ρ : Ω → ℝ}
    (hμ : IsProbDist μ) (hρ : IsProbDist ρ) :
    SameSupport μ ρ ↔ ∀ ω : Ω, (0 < μ ω ↔ 0 < ρ ω) := by
  rw [sameSupport_iff]
  refine ⟨fun h ω ↦ ?_, fun h A ↦ ?_⟩
  · have hsing := h {ω}; rw [eventProb_singleton, eventProb_singleton] at hsing
    exact ⟨fun hpos ↦ lt_of_le_of_ne (hρ.nonneg ω) (Ne.symm (hsing.not.mp hpos.ne')),
      fun hpos ↦ lt_of_le_of_ne (hμ.nonneg ω) (Ne.symm (hsing.not.mpr hpos.ne'))⟩
  · rw [eventProb_eq_zero_iff hμ.nonneg, eventProb_eq_zero_iff hρ.nonneg]
    exact forall₂_congr fun ω _ ↦
      ⟨fun h0 ↦ le_antisymm (not_lt.mp ((h ω).not.mp (by linarith))) (hρ.nonneg ω),
        fun h0 ↦ le_antisymm (not_lt.mp ((h ω).not.mpr (by linarith))) (hμ.nonneg ω)⟩

private lemma fixedOdds_lt_iff_of_region_and_support [Fintype Ω] {μ ρ : Ω → ℝ}
    (hμ : IsProbDist μ) (hρ : IsProbDist ρ) {t : ℝ}
    (hreg : SameFixedOddsRegion t μ ρ) (hsupp : SameSupport μ ρ) {ω : Ω} {X : Set Ω}
    (hωX : ω ∉ X) :
    (t / (1 - t)) * eventProb μ X < μ ω ↔ (t / (1 - t)) * eventProb ρ X < ρ ω := by
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · simpa only [eventProb_empty, mul_zero] using (sameSupport_iff_forall_pos hμ hρ).mp hsupp ω
  · exact hreg ω X hωX hXne

/-- Revision equivalence at $t \in [1/2, 1)$ holds iff $\mu$ and $\rho$ lie in the same fixed-odds
region and have the same support. -/
theorem revisionEquiv_iff_sameFixedOddsRegion_and_sameSupport [Fintype Ω] {μ ρ : Ω → ℝ}
    (hμ : IsProbDist μ) (hρ : IsProbDist ρ) {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) :
    RevisionEquiv t μ ρ ↔ SameFixedOddsRegion t μ ρ ∧ SameSupport μ ρ := by
  rw [revisionEquiv_iff]
  refine ⟨fun heq ↦ ⟨fun ω X hωX _ ↦ ?_, fun A ↦ ?_⟩, fun ⟨hreg, hsupp⟩ ↦ funext fun A ↦ ?_⟩
  · rw [← stableRevisionOp_union_singleton_eq_singleton_iff hμ ht0 ht1 hωX,
      ← stableRevisionOp_union_singleton_eq_singleton_iff hρ ht0 ht1 hωX, heq]
  · rw [← stableRevisionOp_eq_empty_iff hμ ht0 ht1, ← stableRevisionOp_eq_empty_iff hρ ht0 ht1, heq]
  · rcases eq_or_lt_of_le (eventProb_nonneg hμ.nonneg A) with hA0 | hAμ
    · rw [stableRevisionOp_of_eventProb_le_zero t hA0.symm.le,
        stableRevisionOp_of_eventProb_le_zero t ((hsupp A).mp hA0.symm).le]
    · have hAρ : 0 < eventProb ρ A :=
        lt_of_le_of_ne (eventProb_nonneg hρ.nonneg A) (Ne.symm ((hsupp A).not.mp hAμ.ne'))
      obtain ⟨hBA, hBne, hgt, hmin⟩ :=
        (stableRevisionOp_eq_iff hμ ht0 ht1 hAμ (stableRevisionOp μ t A)).mp rfl
      symm; rw [stableRevisionOp_eq_iff hρ ht0 ht1 hAρ]
      refine ⟨hBA, hBne, fun ω hωB ↦ ?_, fun X hXB hXne ↦ ?_⟩
      · exact (fixedOdds_lt_iff_of_region_and_support hμ hρ hreg hsupp
          (fun (h : ω ∈ A \ _) ↦ h.2 hωB)).mp (hgt ω hωB)
      · obtain ⟨ω, hωX, hle⟩ := hmin X hXB hXne
        exact ⟨ω, hωX, not_lt.mp ((fixedOdds_lt_iff_of_region_and_support hμ hρ hreg hsupp
          (fun (h : ω ∈ A \ X) ↦ h.2 hωX)).not.mp (not_lt.mpr hle))⟩

/-- Regular probability distributions are revision-equivalent at $t \in [1/2, 1)$ iff they lie in
the same fixed-odds hyperplane region. -/
theorem revisionEquiv_iff_sameFixedOddsRegion_of_isRegularProbDist [Fintype Ω] {μ ρ : Ω → ℝ}
    (hμ : IsRegularProbDist μ) (hρ : IsRegularProbDist ρ) {t : ℝ}
    (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) :
    RevisionEquiv t μ ρ ↔ SameFixedOddsRegion t μ ρ := by
  rw [revisionEquiv_iff_sameFixedOddsRegion_and_sameSupport hμ.isProbDist hρ.isProbDist ht0 ht1]
  exact and_iff_left ((sameSupport_iff_forall_pos hμ.isProbDist hρ.isProbDist).mpr
    fun ω ↦ ⟨fun _ ↦ hρ.pos ω, fun _ ↦ hμ.pos ω⟩)

/-- Witness on $\mathrm{Fin}\,3$ of non-regular distributions in the same fixed-odds region with
distinct supports and distinct revision operators. -/
theorem counterexample_sameFixedOddsRegion_not_revisionEquiv :
    let μ : Fin 3 → ℝ := ![2 / 3, 1 / 3, 0]; let ρ : Fin 3 → ℝ := ![4 / 7, 2 / 7, 1 / 7]
    IsProbDist μ ∧ IsProbDist ρ ∧ SameFixedOddsRegion (1 / 2) μ ρ ∧
      ¬ SameSupport μ ρ ∧ ¬ RevisionEquiv (1 / 2) μ ρ := by
  dsimp only
  let μ : Fin 3 → ℝ := ![2 / 3, 1 / 3, 0]; let ρ : Fin 3 → ℝ := ![4 / 7, 2 / 7, 1 / 7]
  have hμ : IsProbDist μ := by
    rw [isProbDist_iff, Fin.sum_univ_three]
    refine ⟨fun ω ↦ ?_, by norm_num [μ]⟩; fin_cases ω <;> norm_num [μ]
  have hρ : IsProbDist ρ := by
    rw [isProbDist_iff, Fin.sum_univ_three]
    refine ⟨fun ω ↦ ?_, by norm_num [ρ]⟩; fin_cases ω <;> norm_num [ρ]
  have hreg : SameFixedOddsRegion (1 / 2) μ ρ := by
    classical
    rw [sameFixedOddsRegion_iff]; intro ω X hωX ⟨x, hxX⟩
    rw [eventProb_def, eventProb_def, Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases ω <;> fin_cases x <;>
      by_cases h0 : (0 : Fin 3) ∈ X <;> by_cases h1 : (1 : Fin 3) ∈ X <;>
        by_cases h2 : (2 : Fin 3) ∈ X <;> simp_all [μ, ρ] <;> norm_num
  have hnsupp : ¬ SameSupport μ ρ := fun hsupp ↦ by
    have h2 := (sameSupport_iff.mp hsupp) {2}
    rw [eventProb_singleton, eventProb_singleton] at h2; norm_num [μ, ρ] at h2
  exact ⟨hμ, hρ, hreg, hnsupp, fun heq ↦ hnsupp
    ((revisionEquiv_iff_sameFixedOddsRegion_and_sameSupport hμ hρ le_rfl (by norm_num)).mp heq).2⟩

/-- **Hyperplane count (`main.tex:531`).** On a finite state space $\Omega$ of cardinality $n$,
there are exactly $n \cdot (2^{n - 1} - 1)$ pairs $(\omega, X)$ with $\omega \notin X$ and
$X$ nonempty, indexing the fixed-odds hyperplanes $\mathcal{H}_n$. -/
theorem card_fixedOddsHyperplane_index [Fintype Ω] :
    Nat.card {p : Ω × Set Ω // p.1 ∉ p.2 ∧ p.2.Nonempty} =
      Fintype.card Ω * (2 ^ (Fintype.card Ω - 1) - 1) := by
  classical
  have heq : {p : Ω × Set Ω // p.1 ∉ p.2 ∧ p.2.Nonempty} ≃
      Σ ω : Ω, {S : Finset {x : Ω // x ≠ ω} // S.Nonempty} :=
    { toFun := fun ⟨⟨ω, X⟩, hωX, hXne⟩ ↦
        ⟨ω, ⟨Finset.univ.filter (fun x : {x : Ω // x ≠ ω} ↦ x.1 ∈ X),
          let ⟨x, hx⟩ := hXne
          ⟨⟨x, fun h ↦ hωX (h ▸ hx)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩⟩⟩
      invFun := fun ⟨ω, ⟨S, hSne⟩⟩ ↦
        ⟨⟨ω, {x : Ω | ∃ hx : x ≠ ω, ⟨x, hx⟩ ∈ S}⟩,
          fun ⟨h, _⟩ ↦ h rfl,
          let ⟨⟨x, hx⟩, hS⟩ := hSne; ⟨x, hx, hS⟩⟩
      left_inv := fun ⟨⟨ω, X⟩, hωX, _⟩ ↦ by
        apply Subtype.ext; apply Prod.ext; · rfl
        · ext x; simp only [Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨fun h ↦ hωX (h ▸ hx), hx⟩⟩
      right_inv := fun ⟨ω, ⟨S, _⟩⟩ ↦ by
        refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
        ext ⟨x, hx⟩; simp [hx] }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfiber : ∀ ω : Ω,
      Fintype.card {S : Finset {x : Ω // x ≠ ω} // S.Nonempty} = 2 ^ (Fintype.card Ω - 1) - 1 := by
    intro ω
    have h1 := Fintype.card_subtype_compl (fun S : Finset {x : Ω // x ≠ ω} ↦ S = ∅)
    have h2 : Fintype.card {S : Finset {x : Ω // x ≠ ω} // S.Nonempty} =
        Fintype.card {S : Finset {x : Ω // x ≠ ω} // ¬ S = ∅} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun S ↦ Finset.nonempty_iff_ne_empty)
    have h3 : Fintype.card {S : Finset {x : Ω // x ≠ ω} // S = ∅} = 1 :=
      Fintype.card_unique
    have h4 : Fintype.card {x : Ω // x = ω} = 1 := Fintype.card_unique
    rw [h2, h1, h3, Fintype.card_finset, Fintype.card_subtype_compl, h4]
  simp [hfiber]

/-! ### Section 3.5: Selection Function Axioms, Soundness, and Qualitative Characterization -/

/-- Selection axiom `(S1)`: $\sigma(X) = \emptyset$ implies $X = \emptyset$. -/
@[expose]
def SelS1 (σ : Set Ω → Set Ω) : Prop := ∀ X : Set Ω, σ X = ∅ → X = ∅
lemma selS1_def (σ : Set Ω → Set Ω) : SelS1 σ = (∀ X : Set Ω, σ X = ∅ → X = ∅) := by rfl
lemma selS1_iff {σ : Set Ω → Set Ω} : SelS1 σ ↔ ∀ X : Set Ω, σ X = ∅ → X = ∅ := Iff.rfl

/-- Under `(S1)`, every nonempty event has a nonempty selected subset. -/
lemma SelS1.nonempty {σ : Set Ω → Set Ω} (h1 : SelS1 σ) {X : Set Ω} (hX : X.Nonempty) :
    (σ X).Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ hX.ne_empty (h1 X h)

/-- Selection axiom `(S2)`: $\sigma(X) \subseteq X$ for every event $X$. -/
@[expose]
def SelS2 (σ : Set Ω → Set Ω) : Prop := ∀ X : Set Ω, σ X ⊆ X
lemma selS2_def (σ : Set Ω → Set Ω) : SelS2 σ = (∀ X : Set Ω, σ X ⊆ X) := by rfl
lemma selS2_iff {σ : Set Ω → Set Ω} : SelS2 σ ↔ ∀ X : Set Ω, σ X ⊆ X := Iff.rfl
lemma SelS2.apply_empty {σ : Set Ω → Set Ω} (h2 : SelS2 σ) : σ ∅ = ∅ :=
  Set.subset_empty_iff.mp (h2 ∅)

/-- Under `(S1)` and `(S2)`, every singleton event is fixed by $\sigma$. -/
lemma SelS1.apply_singleton_eq {σ : Set Ω → Set Ω} (h1 : SelS1 σ) (h2 : SelS2 σ) (ω : Ω) :
    σ {ω} = {ω} := by
  obtain ⟨x, hx⟩ := h1.nonempty (Set.singleton_nonempty ω)
  exact Set.Subset.antisymm (h2 {ω}) (Set.singleton_subset_iff.mpr ((h2 {ω} hx) ▸ hx))

/-- Selection axiom `(S3)`: $\sigma(A) \cap B \neq \emptyset \to \sigma(A \cap B) \subseteq
\sigma(A) \cap B$. -/
@[expose]
def SelS3 (σ : Set Ω → Set Ω) : Prop := ∀ A B : Set Ω, (σ A ∩ B).Nonempty → σ (A ∩ B) ⊆ σ A ∩ B
lemma selS3_def (σ : Set Ω → Set Ω) :
    SelS3 σ = (∀ A B : Set Ω, (σ A ∩ B).Nonempty → σ (A ∩ B) ⊆ σ A ∩ B) := by rfl
lemma selS3_iff {σ : Set Ω → Set Ω} :
    SelS3 σ ↔ ∀ A B : Set Ω, (σ A ∩ B).Nonempty → σ (A ∩ B) ⊆ σ A ∩ B := Iff.rfl

/-- Selection axiom scheme `(S4)` over nonempty finite families indexed by $\mathrm{Fin}(n+1)$. -/
@[expose]
def SelS4 (σ : Set Ω → Set Ω) : Prop :=
  ∀ (n : ℕ) (A : Set Ω) (X : Fin (n + 1) → Set Ω),
    (∀ i, σ (A ∪ X i) = X i) → σ (A ∪ ⋃ i, X i) ⊆ ⋃ i, X i
lemma selS4_def (σ : Set Ω → Set Ω) :
    SelS4 σ = (∀ (n : ℕ) (A : Set Ω) (X : Fin (n + 1) → Set Ω),
      (∀ i, σ (A ∪ X i) = X i) → σ (A ∪ ⋃ i, X i) ⊆ ⋃ i, X i) := by rfl
lemma selS4_iff {σ : Set Ω → Set Ω} :
    SelS4 σ ↔ ∀ (n : ℕ) (A : Set Ω) (X : Fin (n + 1) → Set Ω),
      (∀ i, σ (A ∪ X i) = X i) → σ (A ∪ ⋃ i, X i) ⊆ ⋃ i, X i := Iff.rfl

/-- Selection axiom `(S5)` on pairwise disjoint events $A, B, C$. -/
@[expose]
def SelS5 (σ : Set Ω → Set Ω) : Prop :=
  ∀ A B C : Set Ω, Disjoint A B → Disjoint B C → Disjoint A C →
    σ (A ∪ B) ⊆ A → σ (B ∪ C) ⊆ B → σ (A ∪ C) ⊆ A
lemma selS5_def (σ : Set Ω → Set Ω) :
    SelS5 σ = (∀ A B C : Set Ω, Disjoint A B → Disjoint B C → Disjoint A C →
      σ (A ∪ B) ⊆ A → σ (B ∪ C) ⊆ B → σ (A ∪ C) ⊆ A) := by rfl
lemma selS5_iff {σ : Set Ω → Set Ω} :
    SelS5 σ ↔ ∀ A B C : Set Ω, Disjoint A B → Disjoint B C → Disjoint A C →
      σ (A ∪ B) ⊆ A → σ (B ∪ C) ⊆ B → σ (A ∪ C) ⊆ A := Iff.rfl

/-- `stableRevisionOp μ t` satisfies `(S1)` if and only if $\mu$ is regular. -/
theorem selS1_stableRevisionOp_iff_isRegularProbDist [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ)
    {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) :
    SelS1 (stableRevisionOp μ t) ↔ IsRegularProbDist μ := by
  rw [selS1_iff, isRegularProbDist_iff]
  refine ⟨fun h1 ↦ ⟨hμ, fun ω ↦ ?_⟩, fun ⟨_, hpos⟩ X hX ↦ ?_⟩
  · by_contra hle
    have h0 : eventProb μ {ω} = 0 := by
      rw [eventProb_singleton]; exact le_antisymm (not_lt.mp hle) (hμ.nonneg ω)
    exact Set.singleton_ne_empty ω (h1 {ω} ((stableRevisionOp_eq_empty_iff hμ ht0 ht1 {ω}).mpr h0))
  · have h0 := (eventProb_eq_zero_iff hμ.nonneg X).mp
      ((stableRevisionOp_eq_empty_iff hμ ht0 ht1 X).mp hX)
    exact Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ (hpos ω).ne' (h0 ω hω)

/-- `stableRevisionOp μ t` satisfies `(S2)` for any probability distribution $\mu$. -/
theorem selS2_stableRevisionOp [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) {t : ℝ}
    (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) : SelS2 (stableRevisionOp μ t) :=
  fun X ↦ stableRevisionOp_subset hμ ht0 ht1 X

/-- `stableRevisionOp μ t` satisfies `(S3)` for any probability distribution $\mu$. -/
theorem selS3_stableRevisionOp [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) {t : ℝ}
    (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) : SelS3 (stableRevisionOp μ t) := by
  intro A B ⟨ω₀, hω₀S, hω₀B⟩
  obtain ⟨hω₀A, hω₀pos⟩ := mem_and_pos_of_mem_stableRevisionOp hμ ht0 ht1 hω₀S
  have hposAB : 0 < eventProb μ (A ∩ B) :=
    lt_of_lt_of_le hω₀pos (single_le_eventProb hμ.nonneg ⟨hω₀A, hω₀B⟩)
  have hposA := lt_of_lt_of_le hω₀pos (single_le_eventProb hμ.nonneg hω₀A)
  rw [stableRevisionOp_eq_tauRule_condProbDist t hposAB]
  refine tauRule_subset_of_isProbStable ?_
  rw [isProbStable_condProbDist_iff_of_isProbDist hμ (by linarith) ht1 hposAB
    (Set.inter_subset_inter_left B (stableRevisionOp_subset hμ ht0 ht1 A))]
  refine ⟨⟨ω₀, hω₀S, hω₀B⟩, Or.inr fun ω ⟨hωS, _⟩ ↦ ?_⟩
  have hdiff : eventProb μ ((A ∩ B) \ (stableRevisionOp μ t A ∩ B)) ≤
      eventProb μ (A \ stableRevisionOp μ t A) :=
    eventProb_mono hμ.nonneg fun x ⟨⟨hxA, hxB⟩, hnot⟩ ↦ ⟨hxA, fun hxS ↦ hnot ⟨hxS, hxB⟩⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdiff (div_nonneg (by linarith)
    (sub_pos.mpr ht1).le)) (((stableRevisionOp_eq_iff hμ ht0 ht1 hposA _).mp rfl).2.2.1 ω hωS)

/-- `stableRevisionOp μ t` satisfies `(S4)` for any probability distribution $\mu$. -/
theorem selS4_stableRevisionOp [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) {t : ℝ}
    (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) : SelS4 (stableRevisionOp μ t) := by
  intro n A X hX; let U : Set Ω := ⋃ i, X i
  rcases eq_or_lt_of_le (eventProb_nonneg hμ.nonneg (A ∪ U)) with h0 | hposAU
  · rw [stableRevisionOp_of_eventProb_le_zero t h0.symm.le]; exact Set.empty_subset U
  · rcases U.eq_empty_or_nonempty with hUemp | hUne
    · have hX0 : X 0 = ∅ := Set.subset_empty_iff.mp ((Set.subset_iUnion X 0).trans hUemp.subset)
      have hA0 := (stableRevisionOp_eq_empty_iff hμ ht0 ht1 A).mp (by simpa [hX0] using hX 0)
      have hAU0 : eventProb μ (A ∪ U) = 0 := by simpa [U, hUemp] using hA0
      linarith
    · rw [stableRevisionOp_eq_tauRule_condProbDist t hposAU]
      refine tauRule_subset_of_isProbStable ((isProbStable_condProbDist_iff_of_isProbDist hμ
        (by linarith) ht1 hposAU Set.subset_union_right).mpr ⟨hUne, Or.inr fun ω hωU ↦ ?_⟩)
      obtain ⟨i, hωi⟩ := Set.mem_iUnion.mp hωU
      have hpos_i := (stableRevisionOp_nonempty_iff hμ ht0 ht1 (A ∪ X i)).mp ⟨ω, (hX i).symm ▸ hωi⟩
      have hdiff : eventProb μ ((A ∪ U) \ U) ≤ eventProb μ ((A ∪ X i) \ X i) :=
        eventProb_mono hμ.nonneg fun z ⟨hzAU, hzU⟩ ↦
          ⟨Or.inl (hzAU.resolve_right hzU), fun hzi ↦ hzU (Set.mem_iUnion.mpr ⟨i, hzi⟩)⟩
      have hgt := ((stableRevisionOp_eq_iff hμ ht0 ht1 hpos_i _).mp (hX i)).2.2.1 ω hωi
      exact lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left hdiff (div_nonneg (by linarith) (sub_pos.mpr ht1).le)) hgt

/-- `stableRevisionOp μ t` satisfies `(S5)` for any probability distribution $\mu$. -/
theorem selS5_stableRevisionOp [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) {t : ℝ}
    (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) : SelS5 (stableRevisionOp μ t) := by
  intro A B C hAB hBC hAC h1 h2
  have h1t : 1 ≤ t / (1 - t) := by rw [le_div_iff₀ (sub_pos.mpr ht1)]; linarith
  have hCB : eventProb μ C ≤ eventProb μ B := by
    rcases eq_or_lt_of_le (eventProb_nonneg hμ.nonneg C) with hC0 | hCpos
    · rw [← hC0]; exact eventProb_nonneg hμ.nonneg B
    · have hposBC : 0 < eventProb μ (B ∪ C) :=
        lt_of_lt_of_le hCpos (eventProb_mono hμ.nonneg Set.subset_union_right)
      obtain ⟨_, ⟨b₀, hb₀⟩, hgt, _⟩ := (stableRevisionOp_eq_iff hμ ht0 ht1 hposBC _).mp rfl
      have hle1 : eventProb μ C ≤ eventProb μ ((B ∪ C) \ stableRevisionOp μ t (B ∪ C)) :=
        eventProb_mono hμ.nonneg fun c hc ↦
          ⟨Or.inr hc, fun hcS ↦ Set.disjoint_left.mp hBC (h2 hcS) hc⟩
      linarith [mul_le_mul h1t hle1 hCpos.le (by linarith), hgt b₀ hb₀,
        single_le_eventProb hμ.nonneg (h2 hb₀)]
  rcases eq_or_lt_of_le (eventProb_nonneg hμ.nonneg (A ∪ C)) with h0 | hposAC
  · rw [stableRevisionOp_of_eventProb_le_zero t h0.symm.le]; exact Set.empty_subset A
  · have hposAB : 0 < eventProb μ (A ∪ B) := by
      rw [eventProb_union_disjoint μ hAB]; linarith [eventProb_union_disjoint μ hAC]
    let S₁ : Set Ω := stableRevisionOp μ t (A ∪ B)
    obtain ⟨_, hS₁ne, hgt, _⟩ := (stableRevisionOp_eq_iff hμ ht0 ht1 hposAB S₁).mp rfl
    rw [stableRevisionOp_eq_tauRule_condProbDist t hposAC]
    refine (tauRule_subset_of_isProbStable ((isProbStable_condProbDist_iff_of_isProbDist hμ
      (by linarith) ht1 hposAC (h1.trans Set.subset_union_left)).mpr
      ⟨hS₁ne, Or.inr fun ω hωS₁ ↦ ?_⟩)).trans h1
    have hsplit : ∀ D : Set Ω, Disjoint A D →
        eventProb μ ((A ∪ D) \ S₁) = eventProb μ (A \ S₁) + eventProb μ D := fun D hAD ↦ by
      have hset : (A ∪ D) \ S₁ = (A \ S₁) ∪ D := by
        ext x; simp only [Set.mem_sdiff, Set.mem_union]
        exact ⟨fun ⟨hx, hxS⟩ ↦ hx.elim (fun hxA ↦ Or.inl ⟨hxA, hxS⟩) Or.inr, fun hx ↦ hx.elim
          (fun ⟨hxA, hxS⟩ ↦ ⟨Or.inl hxA, hxS⟩)
          fun hxD ↦ ⟨Or.inr hxD, fun hxS ↦ Set.disjoint_left.mp hAD (h1 hxS) hxD⟩⟩
      rw [hset, eventProb_union_disjoint μ (hAD.mono_left Set.sdiff_subset)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith [hsplit C hAC, hsplit B hAB])
      (by linarith)) (hgt ω hωS₁)

private lemma sel_diff_union_singleton_eq {σ : Set Ω → Set Ω} (h1 : SelS1 σ) (h2 : SelS2 σ)
    (h3 : SelS3 σ) (A : Set Ω) {b : Ω} (hb : b ∈ σ A) : σ ((A \ σ A) ∪ {b}) = {b} := by
  let C : Set Ω := (A \ σ A) ∪ {b}
  have hSC : σ A ∩ C = {b} := by
    ext x; simp only [C, Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hxS, hxC⟩ ↦ hxC.resolve_left fun h ↦ h.2 hxS, fun h ↦ ⟨h ▸ hb, Or.inr h⟩⟩
  have hAC : A ∩ C = C := Set.inter_eq_self_of_subset_right
    (Set.union_subset Set.sdiff_subset (Set.singleton_subset_iff.mpr (h2 A hb)))
  have hsub : σ C ⊆ {b} := by have h := h3 A C (hSC ▸ Set.singleton_nonempty b); rwa [hAC, hSC] at h
  obtain ⟨x, hx⟩ := h1.nonempty (show C.Nonempty from ⟨b, Set.mem_union_right _ rfl⟩)
  exact Set.Subset.antisymm hsub fun y hy ↦
    ((Set.mem_singleton_iff.mp hy).trans (Set.mem_singleton_iff.mp (hsub hx)).symm) ▸ hx

private lemma sel_subset_of_forall_diff_union_singleton_eq [Finite Ω] {σ : Set Ω → Set Ω}
    (h4 : SelS4 σ) {A X : Set Ω} (hXA : X ⊆ A) (hXne : X.Nonempty)
    (hall : ∀ x ∈ X, σ ((A \ X) ∪ {x}) = {x}) : σ A ⊆ X := by
  classical
  let _ := Fintype.ofFinite Ω; have _ : Nonempty X := hXne.to_subtype
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.mpr (Fintype.card_pos (α := X))
  let e : Fin (n + 1) ≃ X := (finCongr hn).symm.trans (Fintype.equivFin X).symm
  let Y : Fin (n + 1) → Set Ω := fun i ↦ {(e i : Ω)}
  have hU : (⋃ i, Y i) = X := by
    ext ω; simp only [Y, Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hω ↦ ⟨e.symm ⟨ω, hω⟩, by simp⟩⟩
  have h := h4 n (A \ X) Y (fun i ↦ hall (e i) (e i).2)
  rwa [hU, Set.sdiff_union_of_subset hXA] at h

/-- Qualitative characterization of $\sigma(A) = B$ under `(S1)`--`(S4)`. -/
theorem sel_apply_eq_iff_of_s1_s4 [Finite Ω] {σ : Set Ω → Set Ω} (h1 : SelS1 σ) (h2 : SelS2 σ)
    (h3 : SelS3 σ) (h4 : SelS4 σ) (A B : Set Ω) :
    σ A = B ↔ B ⊆ A ∧ (A.Nonempty → B.Nonempty) ∧
      (∀ b ∈ B, σ ((A \ B) ∪ {b}) = {b}) ∧
      (∀ X ⊂ B, X.Nonempty → ∃ x ∈ X, σ ((A \ X) ∪ {x}) ≠ {x}) := by
  refine ⟨?_, fun ⟨hBA, hBne, hi, hii⟩ ↦ ?_⟩
  · rintro rfl
    refine ⟨h2 A, h1.nonempty, fun b hb ↦ sel_diff_union_singleton_eq h1 h2 h3 A hb,
      fun X hX hXne ↦ ?_⟩
    by_contra! hall
    exact hX.not_subset
      (sel_subset_of_forall_diff_union_singleton_eq h4 (hX.subset.trans (h2 A)) hXne hall)
  · rcases A.eq_empty_or_nonempty with rfl | hAne
    · rw [h2.apply_empty, Set.subset_empty_iff.mp hBA]
    · have hsub := sel_subset_of_forall_diff_union_singleton_eq h4 hBA (hBne hAne) hi
      by_contra hne
      obtain ⟨a, haS, ha⟩ := hii (σ A) (ssubset_of_subset_of_ne hsub hne) (h1.nonempty hAne)
      exact ha (sel_diff_union_singleton_eq h1 h2 h3 A haS)

/-- Witness on $\mathrm{Fin}\,2$ satisfying `(S1)`--`(S5)` where $B = \emptyset \subseteq A = \{0\}$
satisfies (i$'$)--(ii$'$) vacuously. -/
theorem counterexample_prop_stab2_empty :
    let μ : Fin 2 → ℝ := ![1 / 3, 2 / 3]; let σ := stableRevisionOp μ (1 / 2)
    let A : Set (Fin 2) := {0}; let B : Set (Fin 2) := ∅
    SelS1 σ ∧ SelS2 σ ∧ SelS3 σ ∧ SelS4 σ ∧ SelS5 σ ∧ A.Nonempty ∧ B ⊆ A ∧
      (∀ b ∈ B, σ ((A \ B) ∪ {b}) = {b}) ∧
      (∀ X ⊂ B, ∃ x ∈ X, σ ((A \ X) ∪ {x}) ≠ {x}) ∧ σ A ≠ B := by
  dsimp only
  have hreg := isRegularProbDist_fin2_one_third
  have ht0 : (1 / 2 : ℝ) ≤ 1 / 2 := le_rfl; have ht1 : (1 / 2 : ℝ) < 1 := by norm_num
  have h1 := (selS1_stableRevisionOp_iff_isRegularProbDist hreg.isProbDist ht0 ht1).mpr hreg
  exact ⟨h1, selS2_stableRevisionOp hreg.isProbDist ht0 ht1,
    selS3_stableRevisionOp hreg.isProbDist ht0 ht1, selS4_stableRevisionOp hreg.isProbDist ht0 ht1,
    selS5_stableRevisionOp hreg.isProbDist ht0 ht1, Set.singleton_nonempty 0, Set.empty_subset _,
    by simp, fun _ hX ↦ False.elim (hX.ne (Set.subset_empty_iff.mp hX.subset)),
    (h1.nonempty (Set.singleton_nonempty 0)).ne_empty⟩

/-! ### Section 3.6: State-Dominance Relation and Comparative Properties -/

/-- Selection state-dominance $\omega \succ_\sigma X$: $\omega \notin X$ and $\sigma(X \cup
\{\omega\}) = \{\omega\}$. -/
@[expose]
def SelStateDom (σ : Set Ω → Set Ω) (ω : Ω) (X : Set Ω) : Prop := ω ∉ X ∧ σ (X ∪ {ω}) = {ω}
lemma selStateDom_def (σ : Set Ω → Set Ω) (ω : Ω) (X : Set Ω) :
    SelStateDom σ ω X = (ω ∉ X ∧ σ (X ∪ {ω}) = {ω}) := by rfl
lemma selStateDom_iff {σ : Set Ω → Set Ω} {ω : Ω} {X : Set Ω} :
    SelStateDom σ ω X ↔ ω ∉ X ∧ σ (X ∪ {ω}) = {ω} := Iff.rfl

/-- Under `(S1)`, $\omega \succ_\sigma X$ holds iff
$\sigma(X \cup \{\omega\}) = \{\omega\} \setminus X$. -/
lemma selStateDom_iff_eq_singleton_diff {σ : Set Ω → Set Ω} (h1 : SelS1 σ) (ω : Ω) (X : Set Ω) :
    SelStateDom σ ω X ↔ σ (X ∪ {ω}) = {ω} \ X := by
  rw [selStateDom_iff]
  have hd : ∀ (h : ω ∉ X), ({ω} : Set Ω) \ X = {ω} := fun h ↦ Set.ext fun x ↦
    ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, (Set.mem_singleton_iff.mp hx).symm ▸ h⟩⟩
  refine ⟨fun ⟨hωX, hσ⟩ ↦ hσ.trans (hd hωX).symm, fun hσ ↦ ?_⟩
  have hωX : ω ∉ X := fun hω ↦ (Set.Nonempty.ne_empty ⟨ω, Set.mem_union_right X rfl⟩)
    (h1 (X ∪ {ω}) (hσ.trans (Set.ext fun x ↦ ⟨fun hx ↦ False.elim
      (hx.2 ((Set.mem_singleton_iff.mp hx.1) ▸ hω)), False.elim⟩)))
  exact ⟨hωX, hσ.trans (hd hωX)⟩

/-- Under `(S1)` and `(S2)`, every state dominates $\emptyset$. -/
lemma selStateDom_empty {σ : Set Ω → Set Ω} (h1 : SelS1 σ) (h2 : SelS2 σ) (ω : Ω) :
    SelStateDom σ ω ∅ := by
  rw [selStateDom_iff, Set.empty_union]; exact ⟨Set.notMem_empty ω, h1.apply_singleton_eq h2 ω⟩

/-- Threshold characterization of $\omega \succ_{\sigma_{\mu, t}} X$ for any probability
distribution $\mu$. -/
lemma selStateDom_stableRevisionOp_iff_of_isProbDist [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ)
    {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) (ω : Ω) (X : Set Ω) :
    SelStateDom (stableRevisionOp μ t) ω X ↔ ω ∉ X ∧ (t / (1 - t)) * eventProb μ X < μ ω :=
  and_congr_right fun hωX ↦ stableRevisionOp_union_singleton_eq_singleton_iff hμ ht0 ht1 hωX

/-- Threshold characterization of $\omega \succ_{\sigma_{\mu, t}} X$ for regular $\mu$. -/
theorem selStateDom_stableRevisionOp_iff [Fintype Ω] {μ : Ω → ℝ} (hμ : IsRegularProbDist μ)
    {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) (ω : Ω) (X : Set Ω) :
    SelStateDom (stableRevisionOp μ t) ω X ↔ ω ∉ X ∧ (t / (1 - t)) * eventProb μ X < μ ω :=
  selStateDom_stableRevisionOp_iff_of_isProbDist hμ.isProbDist ht0 ht1 ω X

lemma selStateDom_stableRevisionOp_half_iff [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ)
    (ω : Ω) (X : Set Ω) :
    SelStateDom (stableRevisionOp μ (1 / 2)) ω X ↔ ω ∉ X ∧ eventProb μ X < μ ω := by
  rw [selStateDom_stableRevisionOp_iff_of_isProbDist hμ le_rfl (by norm_num) ω X]; norm_num

/-- Property `(M1)`: downward monotonicity in the dominated event. -/
@[expose]
def SelM1 (σ : Set Ω → Set Ω) : Prop :=
  ∀ (ω : Ω) (X Y : Set Ω), SelStateDom σ ω X → Y ⊆ X → SelStateDom σ ω Y
lemma selM1_def (σ : Set Ω → Set Ω) :
    SelM1 σ = (∀ (ω : Ω) (X Y : Set Ω), SelStateDom σ ω X → Y ⊆ X → SelStateDom σ ω Y) := by rfl
lemma selM1_iff {σ : Set Ω → Set Ω} :
    SelM1 σ ↔ ∀ (ω : Ω) (X Y : Set Ω), SelStateDom σ ω X → Y ⊆ X → SelStateDom σ ω Y := Iff.rfl

/-- Property `(M2)`: replacement of $v \in X$ by an event $Y$ that $v$ dominates. -/
@[expose]
def SelM2 (σ : Set Ω → Set Ω) : Prop :=
  ∀ (ω v : Ω) (X Y : Set Ω),
    SelStateDom σ ω X → v ∈ X → SelStateDom σ v Y → SelStateDom σ ω ((X \ {v}) ∪ Y)
lemma selM2_def (σ : Set Ω → Set Ω) :
    SelM2 σ = (∀ (ω v : Ω) (X Y : Set Ω),
      SelStateDom σ ω X → v ∈ X → SelStateDom σ v Y → SelStateDom σ ω ((X \ {v}) ∪ Y)) := by rfl
lemma selM2_iff {σ : Set Ω → Set Ω} :
    SelM2 σ ↔ ∀ (ω v : Ω) (X Y : Set Ω),
      SelStateDom σ ω X → v ∈ X → SelStateDom σ v Y → SelStateDom σ ω ((X \ {v}) ∪ Y) := Iff.rfl

/-- Property `(M3)` on disjoint $B_1, B_2$ with $\omega_1 \not\succ_\sigma B_1$ and $\omega_2
\not\succ_\sigma B_2$. -/
@[expose]
def SelM3 (σ : Set Ω → Set Ω) : Prop :=
  ∀ (ω₁ ω₂ : Ω) (B₁ B₂ : Set Ω), Disjoint B₁ B₂ → ¬ SelStateDom σ ω₁ B₁ → ¬ SelStateDom σ ω₂ B₂ →
    ∀ ω : Ω, SelStateDom σ ω (B₁ ∪ B₂) → SelStateDom σ ω {ω₁, ω₂}
lemma selM3_def (σ : Set Ω → Set Ω) :
    SelM3 σ = (∀ (ω₁ ω₂ : Ω) (B₁ B₂ : Set Ω), Disjoint B₁ B₂ → ¬ SelStateDom σ ω₁ B₁ →
      ¬ SelStateDom σ ω₂ B₂ → ∀ ω : Ω, SelStateDom σ ω (B₁ ∪ B₂) → SelStateDom σ ω {ω₁, ω₂}) := by
  rfl
lemma selM3_iff {σ : Set Ω → Set Ω} :
    SelM3 σ ↔ ∀ (ω₁ ω₂ : Ω) (B₁ B₂ : Set Ω), Disjoint B₁ B₂ → ¬ SelStateDom σ ω₁ B₁ →
      ¬ SelStateDom σ ω₂ B₂ → ∀ ω : Ω, SelStateDom σ ω (B₁ ∪ B₂) → SelStateDom σ ω {ω₁, ω₂} :=
  Iff.rfl

/-- Property `(M4)` with explicit side condition $v_2 \notin X$. -/
@[expose]
def SelM4 (σ : Set Ω → Set Ω) : Prop :=
  ∀ v₁ v₂ : Ω, (∃ X ω, v₂ ∉ X ∧ ¬ SelStateDom σ ω (X ∪ {v₁}) ∧ SelStateDom σ ω (X ∪ {v₂})) →
    SelStateDom σ v₁ {v₂}
lemma selM4_def (σ : Set Ω → Set Ω) :
    SelM4 σ = (∀ v₁ v₂ : Ω, (∃ X ω, v₂ ∉ X ∧ ¬ SelStateDom σ ω (X ∪ {v₁}) ∧
      SelStateDom σ ω (X ∪ {v₂})) → SelStateDom σ v₁ {v₂}) := by rfl
lemma selM4_iff {σ : Set Ω → Set Ω} :
    SelM4 σ ↔ ∀ v₁ v₂ : Ω, (∃ X ω, v₂ ∉ X ∧ ¬ SelStateDom σ ω (X ∪ {v₁}) ∧
      SelStateDom σ ω (X ∪ {v₂})) → SelStateDom σ v₁ {v₂} := Iff.rfl

/-- Unconditional variant of `(M4)` omitting $v_2 \notin X$. -/
def SelM4Naive (σ : Set Ω → Set Ω) : Prop :=
  ∀ v₁ v₂ : Ω, (∃ X ω, ¬ SelStateDom σ ω (X ∪ {v₁}) ∧ SelStateDom σ ω (X ∪ {v₂})) →
    SelStateDom σ v₁ {v₂}
lemma selM4Naive_def (σ : Set Ω → Set Ω) :
    SelM4Naive σ = (∀ v₁ v₂ : Ω, (∃ X ω, ¬ SelStateDom σ ω (X ∪ {v₁}) ∧
      SelStateDom σ ω (X ∪ {v₂})) → SelStateDom σ v₁ {v₂}) := by rfl
lemma selM4Naive_iff {σ : Set Ω → Set Ω} :
    SelM4Naive σ ↔ ∀ v₁ v₂ : Ω, (∃ X ω, ¬ SelStateDom σ ω (X ∪ {v₁}) ∧
      SelStateDom σ ω (X ∪ {v₂})) → SelStateDom σ v₁ {v₂} := Iff.rfl

/-- Probabilistic soundness of `(M1)` for regular $\mu$ and $t \in [1/2, 1)$. -/
theorem selM1_stableRevisionOp [Fintype Ω] {μ : Ω → ℝ} (hμ : IsRegularProbDist μ) {t : ℝ}
    (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) : SelM1 (stableRevisionOp μ t) := by
  intro ω X Y hωX hYX; rw [selStateDom_stableRevisionOp_iff hμ ht0 ht1] at hωX ⊢
  exact ⟨fun hωY ↦ hωX.1 (hYX hωY), lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (eventProb_mono hμ.nonneg hYX) (div_nonneg (by linarith) (sub_pos.mpr ht1).le)) hωX.2⟩

/-- Probabilistic soundness of `(M2)` for regular $\mu$ and $t \in [1/2, 1)$. -/
theorem selM2_stableRevisionOp [Fintype Ω] {μ : Ω → ℝ} (hμ : IsRegularProbDist μ) {t : ℝ}
    (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) : SelM2 (stableRevisionOp μ t) := by
  intro ω v X Y hωX hvX hvY; rw [selStateDom_stableRevisionOp_iff hμ ht0 ht1] at hωX hvY ⊢
  have h1t : 1 ≤ t / (1 - t) := by rw [le_div_iff₀ (sub_pos.mpr ht1)]; linarith
  have hYv : eventProb μ Y < μ v := by
    linarith [mul_le_mul_of_nonneg_right h1t (eventProb_nonneg hμ.nonneg Y), hvY.2]
  have hωY : ω ∉ Y := fun hmem ↦ by
    linarith [single_le_eventProb hμ.nonneg hmem, single_le_eventProb hμ.nonneg hvX,
      mul_le_mul_of_nonneg_right h1t (eventProb_nonneg hμ.nonneg X), hωX.2]
  refine ⟨fun hmem ↦ hmem.elim (fun h ↦ hωX.1 h.1) hωY, ?_⟩
  have hunion : eventProb μ ((X \ {v}) ∪ Y) ≤ eventProb μ (X \ {v}) + eventProb μ Y := by
    have h := eventProb_union_disjoint μ (disjoint_sdiff_self_right (x := X \ {v}) (y := Y))
    rw [Set.union_sdiff_self] at h
    linarith [eventProb_mono hμ.nonneg (Set.sdiff_subset : Y \ (X \ {v}) ⊆ Y)]
  have hdiff := eventProb_diff μ (Set.singleton_subset_iff.mpr hvX)
  rw [eventProb_singleton] at hdiff
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) hωX.2

private lemma le_eventProb_of_not_selStateDom_half [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ)
    {ω : Ω} {B : Set Ω} (h : ¬ SelStateDom (stableRevisionOp μ (1 / 2)) ω B) :
    μ ω ≤ eventProb μ B := by
  by_cases hωB : ω ∈ B
  · exact single_le_eventProb hμ.nonneg hωB
  · rw [selStateDom_stableRevisionOp_half_iff hμ, not_and] at h; exact not_lt.mp (h hωB)

/-- Probabilistic soundness of `(M3)` for regular $\mu$ at threshold $t = 1 / 2$. -/
theorem selM3_stableRevisionOp [Fintype Ω] {μ : Ω → ℝ} (hμ : IsRegularProbDist μ) :
    SelM3 (stableRevisionOp μ (1 / 2)) := by
  intro ω₁ ω₂ B₁ B₂ hdisj h1 h2 ω hω
  have hle1 := le_eventProb_of_not_selStateDom_half hμ.isProbDist h1
  have hle2 := le_eventProb_of_not_selStateDom_half hμ.isProbDist h2
  rw [selStateDom_stableRevisionOp_half_iff hμ.isProbDist] at hω ⊢
  have hsum := eventProb_union_disjoint μ hdisj
  have hpair : eventProb μ {ω₁, ω₂} ≤ μ ω₁ + μ ω₂ := by
    rcases eq_or_ne ω₁ ω₂ with rfl | hne
    · rw [Set.pair_eq_singleton, eventProb_singleton]; linarith [hμ.nonneg ω₁]
    · rw [eventProb_pair μ hne]
  refine ⟨fun hmem ↦ (Set.mem_insert_iff.mp hmem).elim
    (fun h ↦ by subst h; linarith [eventProb_nonneg hμ.nonneg B₂])
    (fun h ↦ by rw [Set.mem_singleton_iff.mp h] at hω; linarith [eventProb_nonneg hμ.nonneg B₁]),
    by linarith⟩

/-- Probabilistic soundness of `(M4)` (with $v_2 \notin X$) for regular $\mu$ at $t = 1 / 2$. -/
theorem selM4_stableRevisionOp [Fintype Ω] {μ : Ω → ℝ} (hμ : IsRegularProbDist μ) :
    SelM4 (stableRevisionOp μ (1 / 2)) := by
  rintro v₁ v₂ ⟨X, ω, hv₂X, hnot, hdom⟩
  rw [selStateDom_stableRevisionOp_half_iff hμ.isProbDist] at hdom ⊢
  have hadd2 := eventProb_union_singleton μ hv₂X
  have hle1 := le_eventProb_of_not_selStateDom_half hμ.isProbDist hnot
  have hsub1 : eventProb μ (X ∪ {v₁}) ≤ eventProb μ X + μ v₁ := by
    by_cases hv₁X : v₁ ∈ X
    · rw [Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hv₁X)]
      linarith [hμ.nonneg v₁]
    · rw [eventProb_union_singleton μ hv₁X]
  have hlt : μ v₂ < μ v₁ := by linarith
  rw [Set.mem_singleton_iff, eventProb_singleton]
  exact ⟨fun heq ↦ hlt.ne (congrArg μ heq.symm), hlt⟩

/-- Witness on $\mathrm{Fin}\,3$ showing `SelM4Naive` fails for regular $\mu$ at $t = 1 / 2$. -/
theorem counterexample_selM4Naive :
    let μ : Fin 3 → ℝ := ![11 / 23, 2 / 23, 10 / 23]
    let σ := stableRevisionOp μ (1 / 2); let X : Set (Fin 3) := {2}
    IsRegularProbDist μ ∧ ¬ SelStateDom σ 0 (X ∪ {1}) ∧ SelStateDom σ 0 (X ∪ {2}) ∧
      ¬ SelStateDom σ 1 {2} ∧ ¬ SelM4Naive σ := by
  dsimp only
  let μ : Fin 3 → ℝ := ![11 / 23, 2 / 23, 10 / 23]
  have hreg : IsRegularProbDist μ := by
    rw [isRegularProbDist_iff, isProbDist_iff, Fin.sum_univ_three]
    refine ⟨⟨fun ω ↦ ?_, by norm_num [μ]⟩, fun ω ↦ ?_⟩ <;> (fin_cases ω <;> norm_num [μ])
  have hnot0 : ¬ SelStateDom (stableRevisionOp μ (1 / 2)) 0 ({2} ∪ {1}) := by
    rw [selStateDom_stableRevisionOp_half_iff hreg.isProbDist]
    rintro ⟨_, hlt⟩; rw [eventProb_union_singleton μ (by simp), eventProb_singleton] at hlt
    norm_num [μ] at hlt
  have hdom0 : SelStateDom (stableRevisionOp μ (1 / 2)) 0 ({2} ∪ {2}) := by
    rw [Set.union_self, selStateDom_stableRevisionOp_half_iff hreg.isProbDist, eventProb_singleton]
    exact ⟨by simp, by norm_num [μ]⟩
  have hnot12 : ¬ SelStateDom (stableRevisionOp μ (1 / 2)) 1 {2} := by
    rw [selStateDom_stableRevisionOp_half_iff hreg.isProbDist, eventProb_singleton]
    rintro ⟨_, hlt⟩; norm_num [μ] at hlt
  exact ⟨hreg, hnot0, hdom0, hnot12, fun hnaive ↦ hnot12 (hnaive 1 2 ⟨{2}, 0, hnot0, hdom0⟩)⟩

end Papers.arxiv_2509_02495
