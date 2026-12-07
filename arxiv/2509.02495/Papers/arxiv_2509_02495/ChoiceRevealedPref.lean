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

public import Papers.arxiv_2509_02495.SelectionOrder

/-!
# Choice Functions, Revealed Preference, Credal Convexity, and Acceptance Definability

This module formalizes Sections 5.6--5.8 of Krzysztof Mierzewski, *Probabilistically stable
revision and comparative probability: a representation theorem and applications*
(`arXiv:2509.02495v1`), covering choice axioms `(α)`, `(β)`, `(γ)`, and `(Aizerman)`,
set-rationalizability with `(WARP)`, `(WIIA)`, and `(RIIA)`, strong set preference $\gg_\sigma$
and dominance-stability, convexity of representing measures versus non-convexity of unconditional
acceptance zones, and definability characterizations of acceptance rules and revision policies.

## Main declarations

- `ChoiceAlpha`, `ChoiceBeta`, `ChoiceGamma`, `ChoiceAizerman`, `choiceBeta_stableRevisionOp`,
  `choiceAizerman_stableRevisionOp`, `alphaCounterexampleDist_fails_alpha_gamma_riia`.
- `IsSetRationalizable`, `RevealedSetPref`, `SatisfiesWARP`, `SatisfiesWIIA`, `SatisfiesRIIA`,
  `satisfiesWARP_tfae`, `satisfiesWARP_iff_idempotent_of_wiia`.
- `StrongSetPref`, `IsDominanceStable`, `IsBHExternallyStable`,
  `isDominanceStable_stableRevisionOp`, `stableRevisionOp_subset_of_isDominanceStable`,
  `isRegularRepresentableSelection_iff_dominanceStable_singleton_util`,
  `counterexample_strongSetPref_additive_utility`.
- `dominanceGamble`, `expectation_dominanceGamble_pos_iff`, `convex_representingMeasures`,
  `not_convex_unconditionalAcceptanceZone`.
- `isProbStable_iff_linear_inter`, `isProbStable_iff_linear_subset`, `stableAtomClause`,
  `strongestStablePred_iff`, `strongestStablePred_prenex_iff`, `condStableStrongestPred_iff`,
  `condStableBelPred_iff`, `lehrerAccepts`, `IsSelfUndermining`, `douvenAccepts`,
  `douvenAccepts_univ`, `lottery3_isSelfUndermining_and_not_douvenAccepts`,
  `counterexample_douven_literal`.

## Source correspondence

Source file: `main.tex` (`arXiv:2509.02495v1`):

- Section 5.6 (`main.tex:1738-1845`): `ChoiceAlpha`--`ChoiceAizerman`, `SatisfiesWIIA`,
  `choiceBeta_stableRevisionOp`, `choiceAizerman_stableRevisionOp`,
  `alphaCounterexampleDist_fails_alpha_gamma_riia`, `IsSetRationalizable`, `SatisfiesWARP`,
  `SatisfiesRIIA`, `satisfiesWARP_tfae`, `satisfiesWARP_iff_idempotent_of_wiia`, `StrongSetPref`,
  `IsDominanceStable`, `IsBHExternallyStable`, `isDominanceStable_stableRevisionOp`,
  `stableRevisionOp_subset_of_isDominanceStable`,
  `isRegularRepresentableSelection_iff_dominanceStable_singleton_util`,
  `counterexample_strongSetPref_additive_utility`.
- Section 5.7 (`main.tex:1847-1856`): `dominanceGamble`, `expectation_dominanceGamble_pos_iff`,
  `convex_representingMeasures`, `not_convex_unconditionalAcceptanceZone`.
- Section 5.8 (`main.tex:1883-1973`): `lockeanAcceptsPred_iff`, `isProbStable_iff_linear_inter`,
  `isProbStable_iff_linear_subset`, `stableAtomClause`, `strongestStablePred_iff`,
  `strongestStablePred_prenex_iff`, `condStablePred_iff`, `condStableStrongestPred_iff`,
  `condStableBelPred_iff`, `lehrerAccepts_iff_condEventProb`, `IsSelfUndermining`, `douvenAccepts`,
  `douvenAccepts_univ`, `lottery3_isSelfUndermining_and_not_douvenAccepts`,
  `counterexample_douven_literal`.

## Formalization Notes

- Section 5.6 (`main.tex:1797-1799`): `(WARP)` is stated as asymmetry of $R_\sigma$, whereas
  under `(S2)` every selected set satisfies $\sigma(Z) R_\sigma \sigma(Z)$
  (`revealedSetPref_self_of_selS2`, `counterexample_warp_literal_asymm`). Antisymmetry
  (`SatisfiesWARP`) gives the equivalence `satisfiesWARP_tfae`.
- Section 5.6 (`main.tex:1837`): the multi-element additive utility equivalence
  $A \gg_\sigma B \iff \sum_{a \in A} u(a) > \frac{t}{1-t} \sum_{b \in B} u(b)$ fails for general
  subsets $A, B \subseteq \Omega$ under $\sigma = \sigma_{\mu, t}$
  (`counterexample_strongSetPref_additive_utility` on `Fin 3` with $\mu = (3/11, 3/11, 5/11)$ and
  $t = 1/2$, where $\mu(\{0, 1\}) > \mu(\{2\})$ yet $\sigma(\{0, 1, 2\}) = \{0, 1, 2\}$, and no
  nonnegative additive utility represents $\gg_\sigma$ across nonempty disjoint events). Regular
  representability holds via singleton comparisons $\{\omega\} \gg_\sigma B$ together with `(S4)`
  and `(Dominance-Stability)`
  (`isRegularRepresentableSelection_iff_dominanceStable_singleton_util`).
- Section 5.8, Example (`main.tex:1969-1972`, Douven's rule): in a finite algebra
  $\mathcal{P}(\Omega)$, quantifying over $n \in \mathbb{N}$ without requiring a positive-measure
  intersection witness allows $n > \lvert \mathcal{G} \rvert$ to hold vacuously, and writing
  $Y \subseteq \mathcal{G}$ rather than $Y \subseteq \mathcal{G} \setminus \{X\}$ (cf. Douven
  2002, Defs. 4.1 & 5.1) allows $X \in Y$, forcing $\mu(X \mid \bigcap Y) = 1 > t$ on every
  positive-measure intersection for $t < 1$ (`counterexample_douven_literal`). Repaired in
  `IsSelfUndermining` and `douvenAccepts` (`douvenAccepts_univ`,
  `lottery3_isSelfUndermining_and_not_douvenAccepts`).
-/

public section

namespace Papers.arxiv_2509_02495

open ProbabilityTheory
open scoped BigOperators

universe u
variable {Ω : Type*}

/-! ### Section 5.6: Choice Function Axioms `(α)`, `(β)`, `(γ)`, `(Aizerman)`, and `(WIIA)` -/

/-- Sen's contraction consistency axiom `(α)`: $X \subseteq Y \to X \cap \sigma(Y) \subseteq
\sigma(X)$ (`main.tex:1747`). -/
def ChoiceAlpha (σ : Set Ω → Set Ω) : Prop := ∀ X Y : Set Ω, X ⊆ Y → X ∩ σ Y ⊆ σ X

lemma choiceAlpha_iff {σ : Set Ω → Set Ω} :
    ChoiceAlpha σ ↔ ∀ X Y : Set Ω, X ⊆ Y → X ∩ σ Y ⊆ σ X := Iff.rfl

/-- Sen's expansion axiom `(β)` (`main.tex:1748`). -/
def ChoiceBeta (σ : Set Ω → Set Ω) : Prop :=
  ∀ (X Y : Set Ω) (x y : Ω), X ⊆ Y → x ∈ σ X → y ∈ σ X → x ∈ σ Y → y ∈ σ Y

lemma choiceBeta_iff {σ : Set Ω → Set Ω} :
    ChoiceBeta σ ↔ ∀ (X Y : Set Ω) (x y : Ω), X ⊆ Y → x ∈ σ X → y ∈ σ X → x ∈ σ Y → y ∈ σ Y :=
  Iff.rfl

/-- Expansion consistency `(γ)` over nonempty indexed families (`main.tex:1749`). -/
def ChoiceGamma {Ω : Type u} (σ : Set Ω → Set Ω) : Prop :=
  ∀ {I : Type u} [Nonempty I] (X : I → Set Ω), σ (⋂ i, X i) ⊆ σ (⋃ i, X i)

lemma choiceGamma_iff {Ω : Type u} {σ : Set Ω → Set Ω} :
    ChoiceGamma σ ↔ ∀ {I : Type u} [Nonempty I] (X : I → Set Ω), σ (⋂ i, X i) ⊆ σ (⋃ i, X i) :=
  Iff.rfl

/-- Binary specialization of `(γ)`: $\sigma(X \cap Y) \subseteq \sigma(X \cup Y)$. -/
def ChoiceGammaBin (σ : Set Ω → Set Ω) : Prop := ∀ X Y : Set Ω, σ (X ∩ Y) ⊆ σ (X ∪ Y)

lemma choiceGammaBin_iff {σ : Set Ω → Set Ω} :
    ChoiceGammaBin σ ↔ ∀ X Y : Set Ω, σ (X ∩ Y) ⊆ σ (X ∪ Y) := Iff.rfl

lemma ChoiceGamma.choiceGammaBin {Ω : Type u} {σ : Set Ω → Set Ω} (h : ChoiceGamma σ) :
    ChoiceGammaBin σ := fun X Y ↦ by
  let F : ULift.{u} Bool → Set Ω := fun b ↦ if b.down then X else Y
  have hI : (⋂ b, F b) = X ∩ Y := Set.ext fun ω ↦
    ⟨fun hi ↦ ⟨Set.mem_iInter.mp hi ⟨true⟩, Set.mem_iInter.mp hi ⟨false⟩⟩,
      fun ⟨hx, hy⟩ ↦ Set.mem_iInter.mpr fun ⟨b⟩ ↦ by cases b <;> assumption⟩
  have hU : (⋃ b, F b) = X ∪ Y := Set.ext fun ω ↦
    ⟨fun hu ↦ by obtain ⟨⟨b⟩, hb⟩ := Set.mem_iUnion.mp hu; cases b <;> [exact Or.inr hb;
      exact Or.inl hb], fun hxy ↦ Set.mem_iUnion.mpr (hxy.elim (fun hx ↦ ⟨⟨true⟩, hx⟩)
      fun hy ↦ ⟨⟨false⟩, hy⟩)⟩
  simpa only [hI, hU] using h F

/-- The Aizerman axiom (`main.tex:1750`). -/
def ChoiceAizerman (σ : Set Ω → Set Ω) : Prop := ∀ X Y : Set Ω, Y ⊆ X → σ X ⊆ Y → σ Y ⊆ σ X

lemma choiceAizerman_iff {σ : Set Ω → Set Ω} :
    ChoiceAizerman σ ↔ ∀ X Y : Set Ω, Y ⊆ X → σ X ⊆ Y → σ Y ⊆ σ X := Iff.rfl

/-- Weak Irrelevance of Independent Alternatives `(WIIA)` (`main.tex:1801-1802`). -/
def SatisfiesWIIA (σ : Set Ω → Set Ω) : Prop :=
  ∀ X Y : Set Ω, X ⊆ Y → (σ Y ∩ X).Nonempty → σ X ⊆ σ Y

lemma satisfiesWIIA_iff {σ : Set Ω → Set Ω} :
    SatisfiesWIIA σ ↔ ∀ X Y : Set Ω, X ⊆ Y → (σ Y ∩ X).Nonempty → σ X ⊆ σ Y := Iff.rfl

/-- Under `(S2)`, `(WIIA)` implies `(β)` (`main.tex:1759, 1825`). -/
lemma SatisfiesWIIA.choiceBeta {σ : Set Ω → Set Ω} (h2 : SelS2 σ) (hw : SatisfiesWIIA σ) :
    ChoiceBeta σ :=
  fun X Y x _ hXY hxX hyX hxY ↦ hw X Y hXY ⟨x, hxY, h2 X hxX⟩ hyX

/-- Probabilistic soundness of `(WIIA)` for `stableRevisionOp μ t` (`main.tex:1759, 1821`). -/
theorem satisfiesWIIA_stableRevisionOp [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) {t : ℝ}
    (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) : SatisfiesWIIA (stableRevisionOp μ t) := by
  intro X Y hXY hne
  have h := selS3_stableRevisionOp hμ ht0 ht1 Y X hne
  rw [Set.inter_eq_self_of_subset_right hXY] at h
  exact h.trans Set.inter_subset_left

/-- Probabilistic soundness of `(β)` for `stableRevisionOp μ t` (`main.tex:1753`). -/
theorem choiceBeta_stableRevisionOp [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) {t : ℝ}
    (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) : ChoiceBeta (stableRevisionOp μ t) :=
  (satisfiesWIIA_stableRevisionOp hμ ht0 ht1).choiceBeta (selS2_stableRevisionOp hμ ht0 ht1)

/-- Probabilistic soundness of `(Aizerman)` for `stableRevisionOp μ t` (`main.tex:1753, 1763`). -/
theorem choiceAizerman_stableRevisionOp [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) {t : ℝ}
    (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) : ChoiceAizerman (stableRevisionOp μ t) := by
  intro X Y hYX hsub
  rcases eq_or_lt_of_le (eventProb_nonneg hμ.nonneg Y) with hY0 | hYpos
  · rw [stableRevisionOp_of_eventProb_le_zero t hY0.symm.le]; exact Set.empty_subset _
  · obtain ⟨x₀, hx₀⟩ := (stableRevisionOp_nonempty_iff hμ ht0 ht1 X).mpr
      (hYpos.trans_le (eventProb_mono hμ.nonneg hYX))
    exact satisfiesWIIA_stableRevisionOp hμ ht0 ht1 Y X hYX ⟨x₀, hx₀, hsub hx₀⟩

/-- Parametric unnormalized weights `(1, k_t + 1/2, k_t(k_t + 1/2) + 1/2)` (`main.tex:1765`). -/
noncomputable def alphaCounterexampleWeights (t : ℝ) : Fin 3 → ℝ :=
  let k := t / (1 - t); ![1, k + 1 / 2, k * (k + 1 / 2) + 1 / 2]

/-- Normalized distribution on `Fin 3` refuting `(α)`, `(γ)`, and `(RIIA)` (`main.tex:1771`). -/
noncomputable def alphaCounterexampleDist (t : ℝ) : Fin 3 → ℝ :=
  fun i ↦ alphaCounterexampleWeights t i / ∑ j : Fin 3, alphaCounterexampleWeights t j

/-- Restricted Irrelevance of Independent Alternatives `(RIIA)` (`main.tex:1803-1804`). -/
def SatisfiesRIIA (σ : Set Ω → Set Ω) : Prop := ∀ X Y : Set Ω, X ⊆ Y → σ Y ⊆ X → σ X = σ Y

lemma satisfiesRIIA_iff {σ : Set Ω → Set Ω} :
    SatisfiesRIIA σ ↔ ∀ X Y : Set Ω, X ⊆ Y → σ Y ⊆ X → σ X = σ Y := Iff.rfl

/-- For every threshold $t \in [1/2, 1)$, `alphaCounterexampleDist t` is regular and its revision
operator refutes `(α)`, `(γ)`, `(RIIA)`, and idempotence (`main.tex:1754, 1821`). -/
theorem alphaCounterexampleDist_fails_alpha_gamma_riia {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) :
    let μ := alphaCounterexampleDist t; let σ := stableRevisionOp μ t
    IsRegularProbDist μ ∧ σ Set.univ = {1, 2} ∧ σ {1, 2} = {2} ∧
      ¬ ChoiceAlpha σ ∧ ¬ ChoiceGamma σ ∧ ¬ ChoiceGammaBin σ ∧ ¬ SatisfiesRIIA σ ∧
      σ (σ Set.univ) ≠ σ Set.univ := by
  dsimp only
  let k : ℝ := t / (1 - t)
  have hk1 : 1 ≤ k := by dsimp [k]; rw [le_div_iff₀ (sub_pos.mpr ht1)]; linarith
  have hk_sq : 0 ≤ k * (k + 1 / 2) := mul_nonneg (by linarith) (by linarith)
  let m := alphaCounterexampleWeights t
  have hm0 : m 0 = 1 := rfl; have hm1 : m 1 = k + 1 / 2 := rfl
  have hm2 : m 2 = k * (k + 1 / 2) + 1 / 2 := rfl
  have hm_pos : ∀ i : Fin 3, 0 < m i := fun i ↦ by
    fin_cases i
    · norm_num [m, alphaCounterexampleWeights]
    · change 0 < k + 1 / 2; linarith
    · change 0 < k * (k + 1 / 2) + 1 / 2; linarith
  let Z : ℝ := ∑ j : Fin 3, m j
  have hZ_pos : 0 < Z := Finset.sum_pos (fun j _ ↦ hm_pos j) ⟨0, Finset.mem_univ 0⟩
  let μ := alphaCounterexampleDist t
  have hμ_reg : IsRegularProbDist μ := by
    rw [isRegularProbDist_iff, isProbDist_iff]
    refine ⟨⟨fun i ↦ (div_pos (hm_pos i) hZ_pos).le, ?_⟩, fun i ↦ div_pos (hm_pos i) hZ_pos⟩
    simp only [μ, alphaCounterexampleDist, ← Finset.sum_div]; exact div_self hZ_pos.ne'
  have huniv : stableRevisionOp μ t Set.univ = {1, 2} := by
    rw [stableRevisionOp_eq_iff hμ_reg.isProbDist ht0 ht1
      ((eventProb_pos_iff hμ_reg Set.univ).mpr ⟨0, trivial⟩) {1, 2}]
    refine ⟨Set.subset_univ _, ⟨1, by simp⟩, fun ω hω ↦ ?_, fun X hX ⟨x, hx⟩ ↦ ⟨x, hx, ?_⟩⟩
    · have hdiff : (Set.univ : Set (Fin 3)) \ {1, 2} = {0} := by ext z; fin_cases z <;> simp
      rw [hdiff, eventProb_singleton]
      change k * (m 0 / Z) < m ω / Z; rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hZ_pos]
      rcases hω with rfl | h2 <;> [rw [hm0, hm1]; rw [Set.mem_singleton_iff.mp h2, hm0, hm2]] <;>
        nlinarith
    · have hcase : ∀ (i j : Fin 3), x = i → (({1, 2} : Set (Fin 3)) ⊆ {i, j}) → (0 : Fin 3) ≠ j →
          m i ≤ k * (m 0 + m j) → μ x ≤ k * eventProb μ (Set.univ \ X) :=
        fun i j hxi hij h0j hcmp ↦ by
          subst hxi
          have hjnot : j ∉ X := fun hjX ↦ hX.not_subset fun z hz ↦ by
            rcases hij hz with rfl | hzj <;> [exact hx; exact (Set.mem_singleton_iff.mp hzj) ▸ hjX]
          have h0not : (0 : Fin 3) ∉ X := fun h0X ↦ by have := hX.subset h0X; simp at this
          have hle : eventProb μ {0, j} ≤ eventProb μ (Set.univ \ X) :=
            eventProb_mono hμ_reg.nonneg fun z hz ↦ by rcases hz with rfl | hzj <;>
              [exact ⟨trivial, h0not⟩; exact ⟨trivial, (Set.mem_singleton_iff.mp hzj) ▸ hjnot⟩]
          have hpair : eventProb μ {0, j} = (m 0 + m j) / Z := by
            rw [eventProb_pair μ h0j]; change m 0 / Z + m j / Z = _; ring
          have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ k by linarith)
          rw [hpair, ← mul_div_assoc] at hmul
          exact ((div_le_div_iff_of_pos_right hZ_pos).mpr hcmp).trans hmul
      rcases (show x = 1 ∨ x = 2 by simpa using hX.subset hx) with h1 | h2
      · exact hcase 1 2 h1 Set.Subset.rfl (by decide) (by rw [hm0, hm1, hm2]; nlinarith)
      · exact hcase 2 1 h2 (by intro z hz; simpa [or_comm] using hz) (by decide)
          (by rw [hm0, hm1, hm2]; nlinarith)
  have h12 : stableRevisionOp μ t {1, 2} = {2} := by
    have h12_eq : ({1, 2} : Set (Fin 3)) = {1} ∪ {2} := rfl
    rw [h12_eq, stableRevisionOp_union_singleton_eq_singleton_iff hμ_reg.isProbDist ht0 ht1
      (by simp), eventProb_singleton]
    change k * (m 1 / Z) < m 2 / Z
    rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hZ_pos, hm1, hm2]; nlinarith
  have h0 : stableRevisionOp μ t {0} = {0} :=
    ((selS1_stableRevisionOp_iff_isRegularProbDist hμ_reg.isProbDist ht0 ht1).mpr hμ_reg
      ).apply_singleton_eq (selS2_stableRevisionOp hμ_reg.isProbDist ht0 ht1) 0
  have hnα : ¬ ChoiceAlpha (stableRevisionOp μ t) := fun hα ↦ by
    have hsub := hα {1, 2} Set.univ (Set.subset_univ _)
    rw [huniv, Set.inter_self, h12] at hsub
    have : (1 : Fin 3) ∈ ({2} : Set (Fin 3)) := hsub (by simp); norm_num at this
  have hnγb : ¬ ChoiceGammaBin (stableRevisionOp μ t) := fun hγ ↦ by
    have hinter : ({0, 1} : Set (Fin 3)) ∩ {0, 2} = {0} := by ext z; fin_cases z <;> simp
    have hunion : ({0, 1} : Set (Fin 3)) ∪ {0, 2} = Set.univ := by ext z; fin_cases z <;> simp
    have hsub := hγ {0, 1} {0, 2}
    rw [hinter, hunion, h0, huniv] at hsub
    have : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := hsub rfl; simp at this
  have hnidem : stableRevisionOp μ t (stableRevisionOp μ t Set.univ) ≠
      stableRevisionOp μ t Set.univ := by
    rw [huniv, h12]; intro heq
    have : (1 : Fin 3) ∈ ({2} : Set (Fin 3)) := heq ▸ (by simp); norm_num at this
  have hnriia : ¬ SatisfiesRIIA (stableRevisionOp μ t) := fun hr ↦
    hnidem (hr _ Set.univ (Set.subset_univ _) Set.Subset.rfl)
  exact ⟨hμ_reg, huniv, h12, hnα, fun hγ ↦ hnγb hγ.choiceGammaBin, hnγb, hnriia, hnidem⟩

/-! ### Set-Rationalizability, `(WARP)`, and `(RIIA)` (`main.tex:1785-1830`) -/

/-- Set-rationalizability (`main.tex:1789-1792`, Brandt--Harrenstein). -/
def IsSetRationalizable (σ : Set Ω → Set Ω) : Prop :=
  ∃ R : Set Ω → Set Ω → Prop, ∀ X Z : Set Ω,
    σ Z = X ↔ (X ⊆ Z ∧ ¬ ∃ Y ⊆ Z, R Y X ∧ ¬ R X Y)

lemma isSetRationalizable_iff {σ : Set Ω → Set Ω} :
    IsSetRationalizable σ ↔
      ∃ R : Set Ω → Set Ω → Prop, ∀ X Z : Set Ω,
        σ Z = X ↔ (X ⊆ Z ∧ ¬ ∃ Y ⊆ Z, R Y X ∧ ¬ R X Y) := Iff.rfl

/-- Revealed set-preference $X R_\sigma Y$: $\exists Z, Y \subseteq Z \wedge \sigma(Z) = X$
(`main.tex:1799`). -/
def RevealedSetPref (σ : Set Ω → Set Ω) (X Y : Set Ω) : Prop := ∃ Z : Set Ω, Y ⊆ Z ∧ σ Z = X

lemma revealedSetPref_iff {σ : Set Ω → Set Ω} {X Y : Set Ω} :
    RevealedSetPref σ X Y ↔ ∃ Z : Set Ω, Y ⊆ Z ∧ σ Z = X := Iff.rfl

/-- Weak Axiom of Revealed Preference `(WARP)` for set choice (`main.tex:1797-1798`). -/
def SatisfiesWARP (σ : Set Ω → Set Ω) : Prop :=
  ∀ X Y : Set Ω, X ≠ Y → RevealedSetPref σ X Y → ¬ RevealedSetPref σ Y X

lemma satisfiesWARP_iff_antisymm (σ : Set Ω → Set Ω) :
    SatisfiesWARP σ ↔ ∀ X Y : Set Ω, RevealedSetPref σ X Y → RevealedSetPref σ Y X → X = Y :=
  ⟨fun hw X Y hXY hYX ↦ Classical.byContradiction fun hne ↦ hw X Y hne hXY hYX,
    fun ha X Y hne hXY hYX ↦ hne (ha X Y hXY hYX)⟩

/-- Under `(S2)`, every selected set $\sigma(Z)$ satisfies `RevealedSetPref σ (σ Z) (σ Z)`, so
literal asymmetry of $R_\sigma$ (`main.tex:1798`) fails for every selection function satisfying
`(S2)`, including the identity choice function which satisfies `(RIIA)` and is set-rationalizable.
Antisymmetry (`SatisfiesWARP`) yields the equivalence `satisfiesWARP_tfae`. -/
theorem revealedSetPref_self_of_selS2 {σ : Set Ω → Set Ω} (h2 : SelS2 σ) (Z : Set Ω) :
    RevealedSetPref σ (σ Z) (σ Z) := ⟨Z, h2 Z, rfl⟩

/-- Witness on `Fin 2` that the identity choice function satisfies `(S1)`, `(S2)`, `(RIIA)`, and
`IsSetRationalizable` while failing literal asymmetry of `RevealedSetPref` (`main.tex:1798`). -/
theorem counterexample_warp_literal_asymm :
    let σ : Set (Fin 2) → Set (Fin 2) := id
    SelS1 σ ∧ SelS2 σ ∧ SatisfiesRIIA σ ∧ IsSetRationalizable σ ∧
      ¬ (∀ X Y : Set (Fin 2), RevealedSetPref σ X Y → ¬ RevealedSetPref σ Y X) := by
  dsimp only
  have h1 : SelS1 (id : Set (Fin 2) → Set (Fin 2)) := fun _ h ↦ h
  have h2 : SelS2 (id : Set (Fin 2) → Set (Fin 2)) := fun _ ↦ Set.Subset.rfl
  have hriia : SatisfiesRIIA (id : Set (Fin 2) → Set (Fin 2)) :=
    fun X Y hXY hYX ↦ Set.Subset.antisymm hXY hYX
  refine ⟨h1, h2, hriia, ?_, fun hasym ↦ hasym Set.univ Set.univ
    (revealedSetPref_self_of_selS2 h2 Set.univ) (revealedSetPref_self_of_selS2 h2 Set.univ)⟩
  refine ⟨fun X Y ↦ Y ⊆ X, fun X Z ↦ ⟨?_, ?_⟩⟩
  · rintro rfl; refine ⟨Set.Subset.rfl, fun ⟨Y, hYZ, hZY, hnot⟩ ↦ hnot hYZ⟩
  · rintro ⟨hXZ, hno⟩; by_contra hne
    exact hno ⟨Z, Set.Subset.rfl, hXZ, fun hZX ↦ hne (Set.Subset.antisymm hZX hXZ)⟩

/-- **Theorem (Peters--Protopapas / Brandt--Harrenstein, `main.tex:1810`).** Under `SelS2 σ`,
`(WARP)`, `(RIIA)`, and set-rationalizability are equivalent. -/
theorem satisfiesWARP_tfae {σ : Set Ω → Set Ω} (h2 : SelS2 σ) :
    List.TFAE [SatisfiesWARP σ, SatisfiesRIIA σ, IsSetRationalizable σ] := by
  tfae_have 1 → 2 := by
    rw [satisfiesWARP_iff_antisymm]; intro hw X Y hXY hσY
    exact hw (σ X) (σ Y) ⟨X, hσY, rfl⟩ ⟨Y, (h2 X).trans hXY, rfl⟩
  tfae_have 2 → 3 := fun hr ↦ by
    refine ⟨RevealedSetPref σ, fun X Z ↦ ⟨?_, ?_⟩⟩
    · rintro rfl; refine ⟨h2 Z, ?_⟩; rintro ⟨Y, hYZ, _, hnot⟩; exact hnot ⟨Z, hYZ, rfl⟩
    · rintro ⟨hXZ, hno⟩; by_contra hne
      refine hno ⟨σ Z, h2 Z, ⟨Z, hXZ, rfl⟩, ?_⟩
      rintro ⟨W, hWZ, hσW⟩
      have hWX : σ W ⊆ Z ∩ W := Set.subset_inter (hσW.symm ▸ hXZ) (h2 W)
      have eq1 : σ (Z ∩ W) = σ Z := hr (Z ∩ W) Z Set.inter_subset_left
        (Set.subset_inter (h2 Z) hWZ)
      have eq2 : σ (Z ∩ W) = X := (hr (Z ∩ W) W Set.inter_subset_right hWX).trans hσW
      exact hne (eq1.symm.trans eq2)
  tfae_have 3 → 1 := by
    rintro ⟨R, hR⟩; rw [satisfiesWARP_iff_antisymm]
    intro X Y ⟨Z₁, hYZ₁, hZ₁⟩ ⟨Z₂, hXZ₂, hZ₂⟩
    obtain ⟨hXZ₁, hno₁⟩ := (hR X Z₁).mp hZ₁; obtain ⟨hYZ₂, hno₂⟩ := (hR Y Z₂).mp hZ₂
    have eq1 : σ (Z₁ ∩ Z₂) = X := (hR X (Z₁ ∩ Z₂)).mpr
      ⟨Set.subset_inter hXZ₁ hXZ₂, fun ⟨W, hW, hdom⟩ ↦ hno₁ ⟨W, hW.trans Set.inter_subset_left,
        hdom⟩⟩
    have eq2 : σ (Z₁ ∩ Z₂) = Y := (hR Y (Z₁ ∩ Z₂)).mpr
      ⟨Set.subset_inter hYZ₁ hYZ₂, fun ⟨W, hW, hdom⟩ ↦ hno₂ ⟨W, hW.trans Set.inter_subset_right,
        hdom⟩⟩
    exact eq1.symm.trans eq2
  tfae_finish

/-- For choice functions satisfying `(S1)`, `(S2)`, and `(WIIA)`, `(WARP)` is equivalent to
idempotence $\sigma(\sigma(X)) = \sigma(X)$ (`main.tex:1829`). -/
theorem satisfiesWARP_iff_idempotent_of_wiia {σ : Set Ω → Set Ω} (h1 : SelS1 σ) (h2 : SelS2 σ)
    (hw : SatisfiesWIIA σ) :
    SatisfiesWARP σ ↔ ∀ X : Set Ω, σ (σ X) = σ X := by
  have hiff : SatisfiesWARP σ ↔ SatisfiesRIIA σ := (satisfiesWARP_tfae h2).out 1 2
  rw [hiff]
  refine ⟨fun hr X ↦ hr (σ X) X (h2 X) Set.Subset.rfl, fun hidem X Y hXY hσY ↦ ?_⟩
  rcases Y.eq_empty_or_nonempty with rfl | hYne
  · have hX0 : X = ∅ := Set.subset_empty_iff.mp hXY; rw [hX0]
  · have hσY_ne : (σ Y).Nonempty := h1.nonempty hYne
    have hsub1 : σ X ⊆ σ Y := hw X Y hXY (by rwa [Set.inter_eq_self_of_subset_left hσY])
    have hσX_ne : (σ X).Nonempty := h1.nonempty (hσY_ne.mono hσY)
    have hsub2 : σ (σ Y) ⊆ σ X := hw (σ Y) X hσY (by rwa [Set.inter_eq_self_of_subset_left hsub1])
    exact Set.Subset.antisymm hsub1 (hidem Y ▸ hsub2)

/-! ### Strong Set Preference $\gg_\sigma$ and Dominance-Stability (`main.tex:1833-1845`) -/

/-- Strong set preference $A \gg_\sigma B$: $A \cup B \neq \emptyset$ and
$\sigma(A \cup B) \subseteq A \setminus B$ (`main.tex:1833`). -/
def StrongSetPref (σ : Set Ω → Set Ω) (A B : Set Ω) : Prop :=
  (A ∪ B).Nonempty ∧ σ (A ∪ B) ⊆ A \ B

lemma strongSetPref_iff {σ : Set Ω → Set Ω} {A B : Set Ω} :
    StrongSetPref σ A B ↔ (A ∪ B).Nonempty ∧ σ (A ∪ B) ⊆ A \ B := Iff.rfl

/-- Under `(S1)`, $\{\omega\} \gg_\sigma B$ coincides with $\omega \succ_\sigma B$
(`main.tex:1833` fn 25). -/
theorem strongSetPref_singleton_iff_selStateDom {σ : Set Ω → Set Ω} (h1 : SelS1 σ)
    (ω : Ω) (B : Set Ω) :
    StrongSetPref σ {ω} B ↔ SelStateDom σ ω B := by
  rw [StrongSetPref, selStateDom_iff, Set.union_comm]
  refine ⟨fun ⟨hne, hsub⟩ ↦ ?_, fun ⟨hωB, heq⟩ ↦ ⟨⟨ω, Set.mem_union_right B rfl⟩, ?_⟩⟩
  · obtain ⟨x, hx⟩ := h1.nonempty hne
    have hx' := hsub hx
    have hωB : ω ∉ B := (Set.mem_singleton_iff.mp hx'.1) ▸ hx'.2
    exact ⟨hωB, Set.Subset.antisymm (hsub.trans Set.sdiff_subset)
      (Set.singleton_subset_iff.mpr ((Set.mem_singleton_iff.mp hx'.1) ▸ hx))⟩
  · rw [heq]; exact fun x hx ↦ ⟨hx, (Set.mem_singleton_iff.mp hx) ▸ hωB⟩

/-- Dominance-stability of $S \subseteq X$ with respect to $X$ (`main.tex:1833, 1842`). -/
def IsDominanceStable (σ : Set Ω → Set Ω) (X S : Set Ω) : Prop :=
  S ⊆ X ∧ (X.Nonempty → S.Nonempty) ∧
    ∀ A ⊆ S, A.Nonempty → ∀ B ⊆ X \ S, StrongSetPref σ A B

lemma isDominanceStable_iff {σ : Set Ω → Set Ω} {X S : Set Ω} :
    IsDominanceStable σ X S ↔
      S ⊆ X ∧ (X.Nonempty → S.Nonempty) ∧
        ∀ A ⊆ S, A.Nonempty → ∀ B ⊆ X \ S, StrongSetPref σ A B := Iff.rfl

/-- Brandt--Harrenstein external $\sigma$-stability of $S$ in $X$ (`main.tex:1836` fn 26). -/
def IsBHExternallyStable (σ : Set Ω → Set Ω) (X S : Set Ω) : Prop :=
  S ⊆ X ∧ ∀ ω ∈ X \ S, ω ∉ σ (S ∪ {ω})

lemma isBHExternallyStable_iff {σ : Set Ω → Set Ω} {X S : Set Ω} :
    IsBHExternallyStable σ X S ↔ S ⊆ X ∧ ∀ ω ∈ X \ S, ω ∉ σ (S ∪ {ω}) := Iff.rfl

/-- Every dominance-stable set $S \subseteq X$ is Brandt--Harrenstein externally stable in $X$. -/
lemma IsDominanceStable.isBHExternallyStable {σ : Set Ω → Set Ω} {X S : Set Ω}
    (hS : IsDominanceStable σ X S) : IsBHExternallyStable σ X S := by
  refine ⟨hS.1, fun ω hω hmem ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact Set.notMem_empty _ (hS.2.1 ⟨ω, hω.1⟩).some_mem
  · exact ((hS.2.2 S Set.Subset.rfl hSne {ω} (Set.singleton_subset_iff.mpr hω)).2 hmem).2 rfl

/-- Under regular $\mu$ and $t \in [1/2, 1)$, $\sigma_{\mu, t}(X)$ is dominance-stable in $X$. -/
theorem isDominanceStable_stableRevisionOp [Fintype Ω] {μ : Ω → ℝ} (hμ : IsRegularProbDist μ)
    {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) (X : Set Ω) :
    IsDominanceStable (stableRevisionOp μ t) X (stableRevisionOp μ t X) := by
  let σ := stableRevisionOp μ t
  refine ⟨stableRevisionOp_subset hμ.isProbDist ht0 ht1 X, fun hX ↦
    (stableRevisionOp_nonempty_iff hμ.isProbDist ht0 ht1 X).mpr ((eventProb_pos_iff hμ X).mpr hX),
    fun A hAS hAne B hBXS ↦ ?_⟩
  have hAB_ne : (A ∪ B).Nonempty := hAne.mono Set.subset_union_left
  refine ⟨hAB_ne, ?_⟩
  have hXpos : 0 < eventProb μ X := (eventProb_pos_iff hμ X).mpr (hAne.mono
    (hAS.trans (stableRevisionOp_subset hμ.isProbDist ht0 ht1 X)))
  have hgt := ((stableRevisionOp_eq_iff hμ.isProbDist ht0 ht1 hXpos (σ X)).mp rfl).2.2.1
  have hA_diff : A \ B = A := Set.ext fun z ↦
    ⟨fun h ↦ h.1, fun hzA ↦ ⟨hzA, fun hzB ↦ (hBXS hzB).2 (hAS hzA)⟩⟩
  rw [hA_diff, stableRevisionOp_eq_tauRule_condProbDist t ((eventProb_pos_iff hμ _).mpr hAB_ne)]
  refine tauRule_subset_of_isProbStable ?_
  rw [isProbStable_condProbDist_iff hμ (by linarith) ht1 hAB_ne Set.subset_union_left]
  refine ⟨hAne, fun a haA ↦ ?_⟩
  have hsub : (A ∪ B) \ A ⊆ X \ σ X := fun z ⟨hzAB, hzA⟩ ↦ hBXS (hzAB.resolve_left hzA)
  exact (mul_le_mul_of_nonneg_left (eventProb_mono hμ.nonneg hsub)
    (div_nonneg (by linarith) (sub_pos.mpr ht1).le)).trans_lt (hgt a (hAS haA))

/-- Under regular $\mu$ and $t \in [1/2, 1)$, $\sigma_{\mu, t}(X)$ is contained in every
dominance-stable subset of $X$ (`main.tex:1836`). -/
theorem stableRevisionOp_subset_of_isDominanceStable [Fintype Ω] {μ : Ω → ℝ}
    (hμ : IsRegularProbDist μ) {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) {X S : Set Ω}
    (hS : IsDominanceStable (stableRevisionOp μ t) X S) :
    stableRevisionOp μ t X ⊆ S := by
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · rw [stableRevisionOp_empty]; exact Set.empty_subset S
  · have h1 := (selS1_stableRevisionOp_iff_isRegularProbDist hμ.isProbDist ht0 ht1).mpr hμ
    rw [stableRevisionOp_eq_tauRule_condProbDist t ((eventProb_pos_iff hμ X).mpr hXne)]
    refine tauRule_subset_of_isProbStable ?_
    rw [isProbStable_condProbDist_iff hμ (by linarith) ht1 hXne hS.1]
    refine ⟨hS.2.1 hXne, fun s hsS ↦ ?_⟩
    have hpref := hS.2.2 {s} (Set.singleton_subset_iff.mpr hsS) (Set.singleton_nonempty s)
      (X \ S) Set.Subset.rfl
    exact ((selStateDom_stableRevisionOp_iff hμ ht0 ht1 s (X \ S)).mp
      ((strongSetPref_singleton_iff_selStateDom h1 s (X \ S)).mp hpref)).2

/-- Characterization of regular $t$-representability via `(S4)`, `(Dominance-Stability)`, and
positive singleton utility representation (`main.tex:1836-1838`). -/
theorem isRegularRepresentableSelection_iff_dominanceStable_singleton_util [Fintype Ω] [Nonempty Ω]
    {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) (σ : Set Ω → Set Ω) :
    IsRegularRepresentableSelection t σ ↔
      SelS4 σ ∧
      (∀ X : Set Ω, IsDominanceStable σ X (σ X) ∧
        ∀ S : Set Ω, IsDominanceStable σ X S → σ X ⊆ S) ∧
      ∃ u : Ω → ℝ, (∀ ω, 0 < u ω) ∧ ∀ (ω : Ω) (B : Set Ω), ω ∉ B →
        (StrongSetPref σ {ω} B ↔ (t / (1 - t)) * eventProb u B < u ω) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨μ, hμ, hrep⟩
    have hfun : σ = stableRevisionOp μ t := funext (representsSelection_iff.mp hrep)
    subst hfun
    have h1 := (selS1_stableRevisionOp_iff_isRegularProbDist hμ.isProbDist ht0 ht1).mpr hμ
    refine ⟨selS4_stableRevisionOp hμ.isProbDist ht0 ht1, fun X ↦
      ⟨isDominanceStable_stableRevisionOp hμ ht0 ht1 X, fun S hS ↦
        stableRevisionOp_subset_of_isDominanceStable hμ ht0 ht1 hS⟩, μ, hμ.pos, fun ω B hωB ↦ ?_⟩
    rw [strongSetPref_singleton_iff_selStateDom h1, selStateDom_stableRevisionOp_iff hμ ht0 ht1,
      and_iff_right hωB]
  · rintro ⟨h4, hdom, u, hu_pos, hutil⟩
    have h2 : SelS2 σ := fun X ↦ (hdom X).1.1
    have h1 : SelS1 σ := fun X hX0 ↦ by
      by_contra hXne
      exact ((hdom X).1.2.1 (Set.nonempty_iff_ne_empty.mpr hXne)).ne_empty hX0
    let Z : ℝ := ∑ x : Ω, u x
    obtain ⟨ω₀⟩ := ‹Nonempty Ω›
    have hZ_pos : 0 < Z := Finset.sum_pos (fun x _ ↦ hu_pos x) ⟨ω₀, Finset.mem_univ ω₀⟩
    let μ : Ω → ℝ := fun x ↦ u x / Z
    have hμ : IsRegularProbDist μ := by
      rw [isRegularProbDist_iff, isProbDist_iff]
      refine ⟨⟨fun x ↦ (div_pos (hu_pos x) hZ_pos).le, ?_⟩, fun x ↦ div_pos (hu_pos x) hZ_pos⟩
      rw [← Finset.sum_div, div_self hZ_pos.ne']
    have hpair : ∀ (ω : Ω) (B : Set Ω), ω ∉ B →
        (σ (B ∪ {ω}) = {ω} ↔ (t / (1 - t)) * eventProb μ B < μ ω) := fun ω B hωB ↦ by
      have hdom_iff := strongSetPref_singleton_iff_selStateDom h1 ω B
      rw [selStateDom_iff, and_iff_right hωB] at hdom_iff
      rw [← hdom_iff, hutil ω B hωB, eventProb_div_const, ← mul_div_assoc,
        div_lt_div_iff_of_pos_right hZ_pos]
    refine ⟨μ, hμ, representsSelection_iff.mpr fun X ↦ ?_⟩
    rcases X.eq_empty_or_nonempty with rfl | hXne
    · rw [h2.apply_empty, stableRevisionOp_empty]
    · have hXpos := (eventProb_pos_iff hμ X).mpr hXne
      have hsub1 : stableRevisionOp μ t X ⊆ σ X := by
        rw [stableRevisionOp_eq_tauRule_condProbDist t hXpos]
        refine tauRule_subset_of_isProbStable ?_
        rw [isProbStable_condProbDist_iff hμ (by linarith) ht1 hXne (h2 X)]
        refine ⟨h1.nonempty hXne, fun s hs ↦ ?_⟩
        have hp := (hdom X).1.2.2 {s} (Set.singleton_subset_iff.mpr hs)
          (Set.singleton_nonempty s) (X \ σ X) Set.Subset.rfl
        have hsd := (strongSetPref_singleton_iff_selStateDom h1 s (X \ σ X)).mp hp
        exact (hpair s (X \ σ X) (fun h ↦ h.2 hs)).mp (selStateDom_iff.mp hsd).2
      have hsub2 : σ X ⊆ stableRevisionOp μ t X := by
        set T := stableRevisionOp μ t X
        obtain ⟨hTX, ⟨t₀, ht₀⟩, hgt, _⟩ :=
          (stableRevisionOp_eq_iff hμ.isProbDist ht0 ht1 hXpos T).mp rfl
        classical
        have _ : Nonempty T := ⟨⟨t₀, ht₀⟩⟩
        obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.mpr (Fintype.card_pos (α := T))
        let e : Fin (n + 1) ≃ T := (finCongr hn).symm.trans (Fintype.equivFin T).symm
        let Y : Fin (n + 1) → Set Ω := fun i ↦ {(e i : Ω)}
        have hU : (⋃ i, Y i) = T := by
          ext z; simp only [Y, Set.mem_iUnion, Set.mem_singleton_iff]
          exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hz ↦ ⟨e.symm ⟨z, hz⟩, by simp⟩⟩
        have hS4 := h4 n (X \ T) Y fun i ↦ (hpair (e i) (X \ T) fun h ↦ h.2 (e i).2).mpr
          (hgt (e i) (e i).2)
        rwa [hU, Set.sdiff_union_of_subset hTX] at hS4
      exact Set.Subset.antisymm hsub2 hsub1

/-- Counterexample on `Fin 3` (`μ = (3/11, 3/11, 5/11)`, `t = 1/2`) showing that
$\sigma = \sigma_{\mu, 1/2}$ violates $\mu(A) > \mu(B) \Rightarrow A \gg_\sigma B$ at
$A = \{0, 1\}, B = \{2\}$ and admits no nonnegative additive utility $u$ representing $\gg_\sigma$
across nonempty disjoint events (`main.tex:1837`). -/
theorem counterexample_strongSetPref_additive_utility :
    let μ : Fin 3 → ℝ := ![3 / 11, 3 / 11, 5 / 11]; let σ := stableRevisionOp μ (1 / 2)
    IsRegularProbDist μ ∧ eventProb μ ({2} : Set (Fin 3)) < eventProb μ {0, 1} ∧
      ¬ StrongSetPref σ {0, 1} {2} ∧
      ¬ ∃ u : Fin 3 → ℝ, (∀ ω, 0 ≤ u ω) ∧
        ∀ A B : Set (Fin 3), A.Nonempty → B.Nonempty → Disjoint A B →
          (StrongSetPref σ A B ↔ eventProb u B < eventProb u A) := by
  dsimp only
  let μ : Fin 3 → ℝ := ![3 / 11, 3 / 11, 5 / 11]
  have hreg : IsRegularProbDist μ := by
    rw [isRegularProbDist_iff, isProbDist_iff, Fin.sum_univ_three]
    refine ⟨⟨fun i ↦ ?_, by norm_num [μ]⟩, fun i ↦ ?_⟩ <;> fin_cases i <;> norm_num [μ]
  have huniv_eq : stableRevisionOp μ (1 / 2) Set.univ = Set.univ := by
    rw [stableRevisionOp_univ hreg.isProbDist (1 / 2), tauRule_eq_iff hreg.isProbDist le_rfl
      (by norm_num) Set.univ]
    refine ⟨⟨0, trivial⟩, fun ω _ ↦ ?_, fun X hX ⟨x, hx⟩ ↦ ?_⟩
    · rw [Set.compl_univ, eventProb_empty, mul_zero]; exact hreg.pos ω
    · by_cases h2 : (2 : Fin 3) ∈ X
      · by_cases h0 : (0 : Fin 3) ∈ X
        · have h1not : (1 : Fin 3) ∈ Xᶜ := fun h1 ↦ hX.ne (by ext z; fin_cases z <;> simp_all)
          refine ⟨0, h0, ?_⟩
          have hle := single_le_eventProb hreg.nonneg h1not; norm_num [μ] at hle ⊢; linarith
        · by_cases h1 : (1 : Fin 3) ∈ X
          · refine ⟨1, h1, ?_⟩
            have hle := single_le_eventProb hreg.nonneg (show (0 : Fin 3) ∈ Xᶜ from h0)
            norm_num [μ] at hle ⊢; linarith
          · refine ⟨2, h2, ?_⟩
            have hle : eventProb μ {0, 1} ≤ eventProb μ Xᶜ := eventProb_mono hreg.nonneg fun z hz ↦
              by rcases hz with rfl | hz1 <;> [exact h0; exact (Set.mem_singleton_iff.mp hz1) ▸ h1]
            rw [eventProb_pair μ (by decide)] at hle; norm_num [μ] at hle ⊢; linarith
      · refine ⟨x, hx, ?_⟩
        have hle := single_le_eventProb hreg.nonneg (show (2 : Fin 3) ∈ Xᶜ from h2)
        fin_cases x <;> [(norm_num [μ] at hle ⊢; linarith); (norm_num [μ] at hle ⊢; linarith);
          exact False.elim (h2 hx)]
  have hev_lt : eventProb μ ({2} : Set (Fin 3)) < eventProb μ {0, 1} := by
    rw [eventProb_singleton, eventProb_pair μ (by decide)]; norm_num [μ]
  have hnot01_2 : ¬ StrongSetPref (stableRevisionOp μ (1 / 2)) {0, 1} {2} := by
    rintro ⟨_, hsub⟩
    have hun : ({0, 1} : Set (Fin 3)) ∪ {2} = Set.univ := by ext z; fin_cases z <;> simp
    rw [hun, huniv_eq] at hsub; exact (hsub trivial).2 rfl
  have hnot02_1 : ¬ StrongSetPref (stableRevisionOp μ (1 / 2)) {0, 2} {1} := by
    rintro ⟨_, hsub⟩
    have hun : ({0, 2} : Set (Fin 3)) ∪ {1} = Set.univ := by ext z; fin_cases z <;> simp
    rw [hun, huniv_eq] at hsub; exact (hsub trivial).2 rfl
  refine ⟨hreg, hev_lt, hnot01_2, ?_⟩
  rintro ⟨u, hu_nn, hu⟩
  have h1 := (selS1_stableRevisionOp_iff_isRegularProbDist hreg.isProbDist le_rfl
    (by norm_num)).mpr hreg
  have h2_1 : StrongSetPref (stableRevisionOp μ (1 / 2)) {2} {1} := by
    rw [strongSetPref_singleton_iff_selStateDom h1,
      selStateDom_stableRevisionOp_half_iff hreg.isProbDist, eventProb_singleton]
    norm_num [μ]
  have u1_lt_u2 : u 1 < u 2 := by simpa using (hu {2} {1} ⟨2, rfl⟩ ⟨1, rfl⟩ (by simp)).mp h2_1
  have u02_le_1 : u 0 + u 2 ≤ u 1 := by
    have h := not_lt.mp ((hu {0, 2} {1} ⟨0, by simp⟩ ⟨1, rfl⟩ (by simp)).not.mp hnot02_1)
    rwa [eventProb_singleton, eventProb_pair u (by decide)] at h
  linarith [hu_nn 0]

/-! ### Section 5.7: Credal Convexity vs Unconditional Non-Convexity (`main.tex:1847-1856`) -/

/-- The state-dominance gamble $f_{(\omega, X)}$ (`main.tex:1850-1854`). -/
noncomputable def dominanceGamble (t : ℝ) (ω : Ω) (X : Set Ω) (x : Ω) : ℝ := by
  classical exact if x = ω then 1 else if x ∈ X then -(t / (1 - t)) else 0

/-- Expectation of $f_{(\omega, X)}$ is positive iff $\omega \succ_{\sigma_{\mu, t}} X$ for
$\omega \notin X$ (`main.tex:1855`). -/
theorem expectation_dominanceGamble_pos_iff [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) {t : ℝ}
    (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) {ω : Ω} {X : Set Ω} (hωX : ω ∉ X) :
    0 < (∑ x : Ω, μ x * dominanceGamble t ω X x) ↔
      SelStateDom (stableRevisionOp μ t) ω X := by
  classical
  have hexp : (∑ x : Ω, μ x * dominanceGamble t ω X x) =
      μ ω - (t / (1 - t)) * eventProb μ X := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ω), eventProb_def,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ω)]
    simp only [dominanceGamble, ↓reduceIte, mul_one, hωX]
    have hsum : (∑ x ∈ Finset.univ.erase ω,
        μ x * (if x = ω then 1 else if x ∈ X then -(t / (1 - t)) else 0)) =
        -(t / (1 - t)) * ∑ x ∈ Finset.univ.erase ω, if x ∈ X then μ x else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hne : x ≠ ω := (Finset.mem_erase.mp hx).1
      simp only [hne, ↓reduceIte]; split_ifs <;> ring
    rw [hsum]; ring
  rw [hexp, sub_pos, selStateDom_stableRevisionOp_iff_of_isProbDist hμ ht0 ht1, and_iff_right hωX]

/-- For every selection function $\sigma$ and threshold $t \in [1/2, 1)$, the credal set
$\Delta(\sigma) = \{\mu \in \Delta \mid \sigma_{\mu, t} = \sigma\}$ is convex (`main.tex:1849`). -/
theorem convex_representingMeasures [Fintype Ω] {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t < 1)
    (σ : Set Ω → Set Ω) :
    Convex ℝ {μ : Ω → ℝ | IsProbDist μ ∧ stableRevisionOp μ t = σ} := by
  intro μ₁ h1 μ₂ h2 a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; rw [zero_smul, zero_add, hab, one_smul]; exact h2
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [add_zero] at hab; rw [zero_smul, add_zero, hab, one_smul]; exact h1
  have hν_prob : IsProbDist (a • μ₁ + b • μ₂) := by
    rw [isProbDist_iff]
    refine ⟨fun x ↦ add_nonneg (mul_nonneg ha (h1.1.nonneg x)) (mul_nonneg hb (h2.1.nonneg x)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      h1.1.sum_eq_one, h2.1.sum_eq_one, mul_one, hab]
  refine ⟨hν_prob, ?_⟩
  obtain ⟨hreg12, hsupp12⟩ := (revisionEquiv_iff_sameFixedOddsRegion_and_sameSupport h1.1 h2.1
    ht0 ht1).mp (revisionEquiv_iff.mpr (h1.2.trans h2.2.symm))
  have hev_lin : ∀ A : Set Ω,
      eventProb (a • μ₁ + b • μ₂) A = a * eventProb μ₁ A + b * eventProb μ₂ A := fun A ↦ by
    change eventProb (fun x ↦ a * μ₁ x + b * μ₂ x) A = _
    rw [eventProb_add_distrib, eventProb_smul, eventProb_smul]
  have hsupp : SameSupport μ₁ (a • μ₁ + b • μ₂) := by
    rw [sameSupport_iff_forall_pos h1.1 hν_prob]; intro ω
    have hpos12 := (sameSupport_iff_forall_pos h1.1 h2.1).mp hsupp12 ω
    change 0 < μ₁ ω ↔ 0 < a * μ₁ ω + b * μ₂ ω
    exact ⟨fun hp ↦ add_pos_of_pos_of_nonneg (mul_pos ha_pos hp) (mul_nonneg hb (h2.1.nonneg ω)),
      fun hp ↦ Classical.byContradiction fun hn ↦ by
        nlinarith [not_lt.mp hn, not_lt.mp (hpos12.not.mp hn)]⟩
  have hreg : SameFixedOddsRegion t μ₁ (a • μ₁ + b • μ₂) := by
    rw [sameFixedOddsRegion_iff]; intro ω X hωX hXne
    have hr := sameFixedOddsRegion_iff.mp hreg12 ω X hωX hXne
    rw [hev_lin]; change (t / (1 - t)) * eventProb μ₁ X < μ₁ ω ↔
      (t / (1 - t)) * (a * eventProb μ₁ X + b * eventProb μ₂ X) < a * μ₁ ω + b * μ₂ ω
    refine ⟨fun hlt1 ↦ ?_, fun hltν ↦ ?_⟩
    · linarith [mul_lt_mul_of_pos_left hlt1 ha_pos, mul_lt_mul_of_pos_left (hr.mp hlt1) hb_pos]
    · by_contra hn1
      linarith [mul_le_mul_of_nonneg_left (not_lt.mp hn1) ha,
        mul_le_mul_of_nonneg_left (not_lt.mp (hr.not.mp hn1)) hb]
  have heq : stableRevisionOp μ₁ t = stableRevisionOp (a • μ₁ + b • μ₂) t :=
    revisionEquiv_iff.mp ((revisionEquiv_iff_sameFixedOddsRegion_and_sameSupport h1.1 hν_prob
      ht0 ht1).mpr ⟨hreg, hsupp⟩)
  exact heq.symm.trans h1.2

private lemma tauRule_two_thirds_eq_univ_of_perm (μ : Fin 3 → ℝ) (hμ : IsProbDist μ)
    (hpos : ∀ i, 0 < μ i) (i₀ i₁ i₂ : Fin 3) (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (hi₀ : μ i₀ = 9 / 14) (hi₁ : μ i₁ = 3 / 14) (hi₂ : μ i₂ = 2 / 14) :
    tauRule (2 / 3) μ = Set.univ := by
  rw [tauRule_eq_iff hμ (by norm_num) (by norm_num) Set.univ]
  have huniv : ∀ z : Fin 3, z = i₀ ∨ z = i₁ ∨ z = i₂ := fun z ↦ by
    fin_cases z <;> fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;> simp_all
  refine ⟨⟨0, trivial⟩, fun ω _ ↦ ?_, fun X hX ⟨x, hx⟩ ↦ ?_⟩
  · rw [Set.compl_univ, eventProb_empty, mul_zero]; exact hpos ω
  · by_cases h0 : i₀ ∈ X
    · by_cases h1 : i₁ ∈ X
      · have h2not : i₂ ∈ Xᶜ := fun h2 ↦ hX.ne (Set.ext fun z ↦ by
          rcases huniv z with rfl | rfl | rfl <;> simp [h0, h1, h2])
        refine ⟨i₁, h1, ?_⟩
        have hle := single_le_eventProb hμ.nonneg h2not; rw [hi₁, hi₂] at *; norm_num; linarith
      · by_cases h2 : i₂ ∈ X
        · refine ⟨i₂, h2, ?_⟩
          have hle := single_le_eventProb hμ.nonneg (show i₁ ∈ Xᶜ from h1)
          rw [hi₁, hi₂] at *; norm_num; linarith
        · refine ⟨i₀, h0, ?_⟩
          have hle : eventProb μ {i₁, i₂} ≤ eventProb μ Xᶜ := eventProb_mono hμ.nonneg fun z hz ↦
            by rcases hz with rfl | hz2 <;> [exact h1; exact (Set.mem_singleton_iff.mp hz2) ▸ h2]
          rw [eventProb_pair μ h12, hi₀, hi₁, hi₂] at *; norm_num; linarith
    · refine ⟨x, hx, ?_⟩
      have hle := single_le_eventProb hμ.nonneg (show i₀ ∈ Xᶜ from h0)
      rcases huniv x with rfl | rfl | rfl
      · exact False.elim (h0 hx)
      · rw [hi₀, hi₁] at *; norm_num; linarith
      · rw [hi₀, hi₂] at *; norm_num; linarith

/-- Non-convexity of the unconditional acceptance zone $\{\mu \in \Delta \mid \tau_{2/3}(\mu) =
\Omega\}$ on `Fin 3` (`main.tex:1855`). -/
theorem not_convex_unconditionalAcceptanceZone :
    ¬ Convex ℝ {μ : Fin 3 → ℝ | IsProbDist μ ∧ tauRule (2 / 3) μ = Set.univ} := by
  intro hconv
  let μ₁ : Fin 3 → ℝ := ![9 / 14, 3 / 14, 2 / 14]; let μ₂ : Fin 3 → ℝ := ![3 / 14, 9 / 14, 2 / 14]
  have hμ₁ : IsProbDist μ₁ := by
    rw [isProbDist_iff, Fin.sum_univ_three]
    refine ⟨fun i ↦ ?_, by norm_num [μ₁]⟩; fin_cases i <;> norm_num [μ₁]
  have hμ₂ : IsProbDist μ₂ := by
    rw [isProbDist_iff, Fin.sum_univ_three]
    refine ⟨fun i ↦ ?_, by norm_num [μ₂]⟩; fin_cases i <;> norm_num [μ₂]
  have htau1 : tauRule (2 / 3) μ₁ = Set.univ := tauRule_two_thirds_eq_univ_of_perm μ₁ hμ₁
    (fun i ↦ by fin_cases i <;> norm_num [μ₁]) 0 1 2 (by decide) (by decide) (by decide)
    rfl rfl rfl
  have htau2 : tauRule (2 / 3) μ₂ = Set.univ := tauRule_two_thirds_eq_univ_of_perm μ₂ hμ₂
    (fun i ↦ by fin_cases i <;> norm_num [μ₂]) 1 0 2 (by decide) (by decide) (by decide)
    rfl rfl rfl
  have hmid := hconv ⟨hμ₁, htau1⟩ ⟨hμ₂, htau2⟩ (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  let ν : Fin 3 → ℝ := (1 / 2 : ℝ) • μ₁ + (1 / 2 : ℝ) • μ₂
  have h01_stab : IsProbStable ν (2 / 3) {0, 1} := by
    refine isProbStable_of_forall_mem_gt hmid.1 (by norm_num) (by norm_num) ⟨0, by simp⟩
      fun ω hω ↦ ?_
    have hc : ({0, 1} : Set (Fin 3))ᶜ = {2} := by ext z; fin_cases z <;> simp
    rw [hc, eventProb_singleton]
    rcases hω with rfl | h1 <;> [skip; rw [Set.mem_singleton_iff.mp h1]] <;>
      norm_num [ν, μ₁, μ₂]
  have hsub := tauRule_subset_of_isProbStable h01_stab
  rw [hmid.2] at hsub
  have : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := hsub trivial; simp at this

/-! ### Section 5.8: Definitional Complexity of Probabilistic Acceptance Rules -/

/-- Atomic Lockean acceptance formula $B^\lambda(x) \iff \mu(x) \ge q$ (`main.tex:1886`). -/
theorem lockeanAcceptsPred_iff [Fintype Ω] (μ : Ω → ℝ) (q : ℝ) (x : Set Ω) :
    (q ≤ eventProb μ x) ↔ ¬ (eventProb μ x < q) := not_lt.symm

/-- Linear universal characterization $\mathsf{S}(y)$ via intersections (`main.tex:1898`). -/
theorem isProbStable_iff_linear_inter [Fintype Ω] {μ : Ω → ℝ} (hμ : IsRegularProbDist μ) {q : ℝ}
    (y : Set Ω) :
    IsProbStable μ q y ↔
      y.Nonempty ∧ ∀ z : Set Ω, (y ∩ z).Nonempty → q * eventProb μ z < eventProb μ (y ∩ z) := by
  rw [isProbStable_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun z ↦ ⟨fun h hyz ↦ ?_, fun h hyz hzpos ↦ ?_⟩
  · have hzpos : 0 < eventProb μ z := (eventProb_pos_iff hμ z).mpr (hyz.mono Set.inter_subset_right)
    exact (lt_div_iff₀ hzpos).mp (h hyz hzpos)
  · rw [condEventProb_def, lt_div_iff₀ hzpos]; exact h hyz

/-- Linear subset characterization $\mathsf{S}(y)$ of `IsProbStable` (`main.tex:1900`). -/
theorem isProbStable_iff_linear_subset [Fintype Ω] {μ : Ω → ℝ} (hμ : IsRegularProbDist μ) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (y : Set Ω) :
    IsProbStable μ q y ↔
      y.Nonempty ∧ ∀ z : Set Ω, z.Nonempty → z ⊆ y →
        q * (1 - eventProb μ y) < (1 - q) * eventProb μ z := by
  rw [isProbStable_iff_forall_mem_gt hμ hq0 hq1, eventProb_compl hμ.isProbDist]
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  refine and_congr_right fun _ ↦ ⟨fun h z ⟨ω, hωz⟩ hzy ↦ ?_, fun h ω hωy ↦ ?_⟩
  · have hω := h ω (hzy hωz); rw [div_mul_eq_mul_div, div_lt_iff₀ h1q] at hω
    linarith [mul_le_mul_of_nonneg_left (single_le_eventProb hμ.nonneg hωz) h1q.le]
  · have hz := h {ω} (Set.singleton_nonempty ω) (Set.singleton_subset_iff.mpr hωy)
    rw [eventProb_singleton] at hz; rw [div_mul_eq_mul_div, div_lt_iff₀ h1q]; linarith

/-- Strongest-stable predicate $\mathsf{SS}(x)$ (`main.tex:1902`). -/
theorem strongestStablePred_iff [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) {q : ℝ}
    (hq0 : 1 / 2 ≤ q) (hq1 : q < 1) (x : Set Ω) :
    tauRule q μ = x ↔ IsProbStable μ q x ∧ ∀ y : Set Ω, IsProbStable μ q y → x ⊆ y :=
  ⟨fun h ↦ h ▸ ⟨isProbStable_tauRule hμ hq0 hq1, fun _ hy ↦ tauRule_subset_of_isProbStable hy⟩,
    fun ⟨hx, hmin⟩ ↦ Set.Subset.antisymm (tauRule_subset_of_isProbStable hx)
      (hmin _ (isProbStable_tauRule hμ hq0 hq1))⟩

/-- Quantifier-free stability matrix $\psi(y, z)$ (`main.tex:1905`, with routine nonemptiness
$y \neq \emptyset$ matching `isProbStable_iff_linear_inter`). -/
def stableAtomClause [Fintype Ω] (μ : Ω → ℝ) (q : ℝ) (y z : Set Ω) : Prop :=
  y.Nonempty ∧ ((y ∩ z).Nonempty → q * eventProb μ z < eventProb μ (y ∩ z))

lemma stableAtomClause_def [Fintype Ω] (μ : Ω → ℝ) (q : ℝ) (y z : Set Ω) :
    stableAtomClause μ q y z =
      (y.Nonempty ∧ ((y ∩ z).Nonempty → q * eventProb μ z < eventProb μ (y ∩ z))) := by rfl

lemma stableAtomClause_iff [Fintype Ω] {μ : Ω → ℝ} {q : ℝ} {y z : Set Ω} :
    stableAtomClause μ q y z ↔
      y.Nonempty ∧ ((y ∩ z).Nonempty → q * eventProb μ z < eventProb μ (y ∩ z)) := Iff.rfl

/-- Prenex $\forall\exists$-characterization of the strongest-stable proposition $\mathsf{SS}(x)$
(`main.tex:1903-1905`). -/
theorem strongestStablePred_prenex_iff [Fintype Ω] {μ : Ω → ℝ} (hμ : IsRegularProbDist μ) {q : ℝ}
    (hq0 : 1 / 2 ≤ q) (hq1 : q < 1) (x : Set Ω) :
    tauRule q μ = x ↔
      ∀ w y : Set Ω, ∃ z : Set Ω,
        stableAtomClause μ q x w ∧ (stableAtomClause μ q y z → x ⊆ y) := by
  have hstab : ∀ u : Set Ω, IsProbStable μ q u ↔ ∀ v : Set Ω, stableAtomClause μ q u v := fun u ↦ by
    rw [isProbStable_iff_linear_inter hμ u]
    exact ⟨fun ⟨hne, hall⟩ v ↦ ⟨hne, hall v⟩, fun hall ↦ ⟨(hall ∅).1, fun v ↦ (hall v).2⟩⟩
  rw [strongestStablePred_iff hμ.isProbDist hq0 hq1 x, hstab x]
  refine ⟨fun ⟨hx, hmin⟩ w y ↦ ?_, fun hall ↦ ⟨fun w ↦ ?_, fun y hy ↦ ?_⟩⟩
  · by_cases hy : ∀ z : Set Ω, stableAtomClause μ q y z
    · exact ⟨∅, hx w, fun _ ↦ hmin y ((hstab y).mpr hy)⟩
    · push Not at hy
      obtain ⟨z, hnz⟩ := hy
      exact ⟨z, hx w, fun hz ↦ False.elim (hnz hz)⟩
  · obtain ⟨_, hxw, _⟩ := hall w ∅; exact hxw
  · obtain ⟨z, _, himp⟩ := hall ∅ y
    exact himp ((hstab y).mp hy z)

/-- Conditional stability formula $\mathsf{S}(x, y)$ in $\mathcal{L}$ (`main.tex:1924`). -/
def condStablePred [Fintype Ω] (μ : Ω → ℝ) (q : ℝ) (x y : Set Ω) : Prop :=
  x.Nonempty ∧ x ⊆ y ∧ ∀ z : Set Ω, z.Nonempty → z ⊆ x →
    q * eventProb μ (y \ x) < (1 - q) * eventProb μ z

/-- Conditional strongest-accepted formula $\varphi(x, y)$ (`main.tex:1925`). -/
def condStableStrongestPred [Fintype Ω] (μ : Ω → ℝ) (q : ℝ) (x y : Set Ω) : Prop :=
  condStablePred μ q x y ∧ ∀ z : Set Ω, condStablePred μ q z y → x ⊆ z

/-- Conditional belief formula $B^\tau(x, y)$ (`main.tex:1926`). -/
def condStableBelPred [Fintype Ω] (μ : Ω → ℝ) (q : ℝ) (x y : Set Ω) : Prop :=
  ∃ z : Set Ω, condStablePred μ q z y ∧ z ⊆ x

/-- Equivalence of $\mathsf{S}(x, y)$ with $(\mu_y, q)$-stability of $x \subseteq y$
(`main.tex:1928`). -/
theorem condStablePred_iff [Fintype Ω] {μ : Ω → ℝ} (hμ : IsRegularProbDist μ) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) {x y : Set Ω} (hy : y.Nonempty) :
    condStablePred μ q x y ↔ x ⊆ y ∧ IsProbStable (condProbDist μ y) q x := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  refine ⟨fun ⟨hxne, hxy, hall⟩ ↦ ⟨hxy, ?_⟩, fun ⟨hxy, hstab⟩ ↦ ?_⟩
  · rw [isProbStable_condProbDist_iff hμ hq0 hq1 hy hxy]
    refine ⟨hxne, fun ω hωx ↦ ?_⟩
    have hz := hall {ω} (Set.singleton_nonempty ω) (Set.singleton_subset_iff.mpr hωx)
    rw [eventProb_singleton] at hz; rw [div_mul_eq_mul_div, div_lt_iff₀ h1q]; linarith
  · obtain ⟨hxne, hgt⟩ := (isProbStable_condProbDist_iff hμ hq0 hq1 hy hxy).mp hstab
    refine ⟨hxne, hxy, fun z ⟨ω, hωz⟩ hzx ↦ ?_⟩
    have hω := hgt ω (hzx hωz); rw [div_mul_eq_mul_div, div_lt_iff₀ h1q] at hω
    linarith [mul_le_mul_of_nonneg_left (single_le_eventProb hμ.nonneg hωz) h1q.le]

/-- Equivalence of $\varphi(x, y)$ with `stableRevisionOp μ q y = x` (`main.tex:1928`). -/
theorem condStableStrongestPred_iff [Fintype Ω] {μ : Ω → ℝ} (hμ : IsRegularProbDist μ) {q : ℝ}
    (hq0 : 1 / 2 ≤ q) (hq1 : q < 1) {x y : Set Ω} (hy : y.Nonempty) :
    condStableStrongestPred μ q x y ↔ stableRevisionOp μ q y = x := by
  have hypos := (eventProb_pos_iff hμ y).mpr hy
  have hT_sub : tauRule q (condProbDist μ y) ⊆ y :=
    stableRevisionOp_eq_tauRule_condProbDist q hypos ▸
      stableRevisionOp_subset hμ.isProbDist hq0 hq1 y
  have hT_pred : condStablePred μ q (tauRule q (condProbDist μ y)) y :=
    (condStablePred_iff hμ (by linarith) hq1 hy).mpr
      ⟨hT_sub, isProbStable_tauRule (isProbDist_condProbDist hμ.isProbDist hypos) hq0 hq1⟩
  rw [stableRevisionOp_eq_tauRule_condProbDist q hypos]
  refine ⟨fun ⟨hx, hmin⟩ ↦ Set.Subset.antisymm ?_ (hmin _ hT_pred), fun h ↦ h ▸ ⟨hT_pred, ?_⟩⟩
  · exact tauRule_subset_of_isProbStable ((condStablePred_iff hμ (by linarith) hq1 hy).mp hx).2
  · exact fun z hz ↦ tauRule_subset_of_isProbStable
      ((condStablePred_iff hμ (by linarith) hq1 hy).mp hz).2

/-- Equivalence of $B^\tau(x, y)$ with `tauConseq μ q y x` on nonempty $y$ (`main.tex:1928`). -/
theorem condStableBelPred_iff [Fintype Ω] {μ : Ω → ℝ} (hμ : IsRegularProbDist μ) {q : ℝ}
    (hq0 : 1 / 2 ≤ q) (hq1 : q < 1) {x y : Set Ω} (hy : y.Nonempty) :
    condStableBelPred μ q x y ↔ tauConseq μ q y x := by
  rw [tauConseq_iff]
  refine ⟨fun ⟨z, hz, hzx⟩ ↦ ?_, fun hsub ↦ ⟨stableRevisionOp μ q y,
    ((condStableStrongestPred_iff hμ hq0 hq1 hy).mpr rfl).1, hsub⟩⟩
  rw [stableRevisionOp_eq_tauRule_condProbDist q ((eventProb_pos_iff hμ y).mpr hy)]
  exact (tauRule_subset_of_isProbStable
    ((condStablePred_iff hμ (by linarith) hq1 hy).mp hz).2).trans hzx

/-- Lehrer's confirmation-based acceptance rule $B^L(x)$ (`main.tex:1911`). -/
def lehrerAccepts [Fintype Ω] (μ : Ω → ℝ) (q : ℝ) (x : Set Ω) : Prop :=
  q ≤ eventProb μ x ∧
    ¬ ∃ y : Set Ω, eventProb μ x ≤ eventProb μ y ∧
      eventProb μ (x ∩ y) < eventProb μ x * eventProb μ y

/-- Equivalence of Lehrer's rule with $\mu(x \mid y) \ge \mu(x)$ when $q > 0$ (`main.tex:1935`). -/
theorem lehrerAccepts_iff_condEventProb [Fintype Ω] {μ : Ω → ℝ} {q : ℝ} (hq : 0 < q) (x : Set Ω) :
    lehrerAccepts μ q x ↔ q ≤ eventProb μ x ∧
      ∀ y : Set Ω, eventProb μ x ≤ eventProb μ y → eventProb μ x ≤ condEventProb μ x y := by
  simp only [lehrerAccepts, not_exists, not_and, not_lt]
  refine and_congr_right fun hqx ↦ forall_congr' fun y ↦ imp_congr_right fun hxy ↦ ?_
  rw [condEventProb_def, le_div_iff₀ (hq.trans_le (hqx.trans hxy))]

/-- Probabilistically self-undermining family $\mathcal{G} \subseteq \mathcal{P}(\Omega)$ at
threshold $t$ (`main.tex:1971`; repaired per Douven 2002, Defs. 4.1 & 5.1 with $Y \subseteq
\mathcal{G} \setminus \{X\}$, $n \ge 1$, and positive-measure intersection guards). -/
def IsSelfUndermining [Fintype Ω] (μ : Ω → ℝ) (t : ℝ) (G : Set (Set Ω)) : Prop :=
  ∀ X ∈ G, t < eventProb μ X ∧
    ∃ n : ℕ, 1 ≤ n ∧
      (∃ Y₀ : Finset (Set Ω), (↑Y₀ : Set (Set Ω)) ⊆ G \ {X} ∧ n ≤ Y₀.card ∧
        0 < eventProb μ (⋂ A ∈ Y₀, A)) ∧
      ∀ Y : Finset (Set Ω), (↑Y : Set (Set Ω)) ⊆ G \ {X} → n ≤ Y.card →
        0 < eventProb μ (⋂ A ∈ Y, A) → condEventProb μ X (⋂ A ∈ Y, A) ≤ t

lemma isSelfUndermining_def [Fintype Ω] (μ : Ω → ℝ) (t : ℝ) (G : Set (Set Ω)) :
    IsSelfUndermining μ t G = ∀ X ∈ G, t < eventProb μ X ∧
      ∃ n : ℕ, 1 ≤ n ∧
        (∃ Y₀ : Finset (Set Ω), (↑Y₀ : Set (Set Ω)) ⊆ G \ {X} ∧ n ≤ Y₀.card ∧
          0 < eventProb μ (⋂ A ∈ Y₀, A)) ∧
        ∀ Y : Finset (Set Ω), (↑Y : Set (Set Ω)) ⊆ G \ {X} → n ≤ Y.card →
          0 < eventProb μ (⋂ A ∈ Y, A) → condEventProb μ X (⋂ A ∈ Y, A) ≤ t := by rfl

lemma isSelfUndermining_iff [Fintype Ω] {μ : Ω → ℝ} {t : ℝ} {G : Set (Set Ω)} :
    IsSelfUndermining μ t G ↔ ∀ X ∈ G, t < eventProb μ X ∧
      ∃ n : ℕ, 1 ≤ n ∧
        (∃ Y₀ : Finset (Set Ω), (↑Y₀ : Set (Set Ω)) ⊆ G \ {X} ∧ n ≤ Y₀.card ∧
          0 < eventProb μ (⋂ A ∈ Y₀, A)) ∧
        ∀ Y : Finset (Set Ω), (↑Y : Set (Set Ω)) ⊆ G \ {X} → n ≤ Y.card →
          0 < eventProb μ (⋂ A ∈ Y, A) → condEventProb μ X (⋂ A ∈ Y, A) ≤ t := Iff.rfl

/-- Douven's acceptance rule (`main.tex:1971`). -/
def douvenAccepts [Fintype Ω] (μ : Ω → ℝ) (t : ℝ) (H : Set Ω) : Prop :=
  t < eventProb μ H ∧ ¬ ∃ G : Set (Set Ω), IsSelfUndermining μ t G ∧ H ∈ G

lemma douvenAccepts_def [Fintype Ω] (μ : Ω → ℝ) (t : ℝ) (H : Set Ω) :
    douvenAccepts μ t H =
      (t < eventProb μ H ∧ ¬ ∃ G : Set (Set Ω), IsSelfUndermining μ t G ∧ H ∈ G) := by rfl

lemma douvenAccepts_iff [Fintype Ω] {μ : Ω → ℝ} {t : ℝ} {H : Set Ω} :
    douvenAccepts μ t H ↔
      t < eventProb μ H ∧ ¬ ∃ G : Set (Set Ω), IsSelfUndermining μ t G ∧ H ∈ G := Iff.rfl

/-- Under any probability distribution $\mu$ and threshold $t < 1$, Douven's rule accepts the
tautological event $\Omega$. -/
theorem douvenAccepts_univ [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) {t : ℝ} (ht1 : t < 1) :
    douvenAccepts μ t Set.univ := by
  refine ⟨by rwa [eventProb_univ hμ], ?_⟩
  rintro ⟨G, hG, huniv⟩
  obtain ⟨_, n, _, ⟨Y₀, hY₀sub, hnY₀, hpos⟩, hall⟩ := hG Set.univ huniv
  have hle := hall Y₀ hY₀sub hnY₀ hpos
  rw [condEventProb_def, Set.univ_inter, div_self hpos.ne'] at hle
  linarith

/-- On uniform `Fin 3` at threshold $t = 3/5$, the 3-ticket lottery family
$\mathcal{G} = \{\{c\}^c \mid c \in \mathrm{Fin}\,3\}$ is probabilistically self-undermining, so
Douven's rule rejects each losing-ticket proposition despite $\mu(\{c\}^c) = 2/3 > 3/5$. -/
theorem lottery3_isSelfUndermining_and_not_douvenAccepts :
    let μ : Fin 3 → ℝ := fun _ ↦ 1 / 3
    let G : Set (Set (Fin 3)) := Set.range fun c : Fin 3 ↦ ({c}ᶜ : Set (Fin 3))
    IsRegularProbDist μ ∧ 3 / 5 < eventProb μ ({2}ᶜ : Set (Fin 3)) ∧
      IsSelfUndermining μ (3 / 5) G ∧ ¬ douvenAccepts μ (3 / 5) ({2}ᶜ : Set (Fin 3)) := by
  dsimp only
  let μ : Fin 3 → ℝ := fun _ ↦ 1 / 3
  let G : Set (Set (Fin 3)) := Set.range fun c : Fin 3 ↦ ({c}ᶜ : Set (Fin 3))
  have hμ : IsRegularProbDist μ := by
    rw [isRegularProbDist_iff, isProbDist_iff, Fin.sum_univ_three]
    exact ⟨⟨fun _ ↦ by norm_num [μ], by norm_num [μ]⟩, fun _ ↦ by norm_num [μ]⟩
  have hprob_compl : ∀ c : Fin 3, eventProb μ ({c}ᶜ : Set (Fin 3)) = 2 / 3 := fun c ↦ by
    rw [eventProb_compl hμ.isProbDist, eventProb_singleton]; norm_num [μ]
  have hG : IsSelfUndermining μ (3 / 5) G := by
    rintro X ⟨c, rfl⟩
    refine ⟨by rw [hprob_compl]; norm_num, 1, le_rfl, ?_, fun Y hYsub hnY hpos ↦ ?_⟩
    · let d : Fin 3 := c + 1
      have hdc : d ≠ c := by fin_cases c <;> decide
      refine ⟨{({d}ᶜ : Set (Fin 3))}, ?_, by simp, ?_⟩
      · intro A hA
        rw [Finset.mem_coe, Finset.mem_singleton] at hA; subst hA
        refine ⟨⟨d, rfl⟩, fun heq ↦ hdc ?_⟩
        have hmem : c ∈ ({d}ᶜ : Set (Fin 3)) := by simp [hdc.symm]
        rw [Set.mem_singleton_iff.mp heq] at hmem; simp at hmem
      · rw [Finset.set_biInter_singleton, hprob_compl]; norm_num
    · obtain ⟨A₀, hA₀Y⟩ := Finset.card_pos.mp hnY
      obtain ⟨⟨d, rfl⟩, hneX⟩ := hYsub hA₀Y
      have hdc : d ≠ c := fun h ↦ hneX (by simp [h])
      have hcI : c ∈ ⋂ A ∈ Y, A := Set.mem_iInter₂.mpr fun A hAY ↦ by
        obtain ⟨⟨e, rfl⟩, hne⟩ := hYsub hAY
        have hec : c ≠ e := fun h ↦ hne (by simp [h])
        simp [hec]
      have hdI : d ∉ ⋂ A ∈ Y, A := fun hd ↦ by
        have := Set.mem_iInter₂.mp hd ({d}ᶜ) hA₀Y; simp at this
      let I : Set (Fin 3) := ⋂ A ∈ Y, A
      rcases (({c}ᶜ : Set (Fin 3)) ∩ I).eq_empty_or_nonempty with hemp | ⟨x, hxc, hxI⟩
      · rw [condEventProb_def, hemp, eventProb_empty, zero_div]; norm_num
      · have hsub : ({c}ᶜ : Set (Fin 3)) ∩ I ⊆ {x} := fun y ⟨hyc, hyI⟩ ↦ by
          have hxd : x ≠ d := fun h ↦ hdI (h ▸ hxI)
          have hyd : y ≠ d := fun h ↦ hdI (h ▸ hyI)
          have hyc_ne : y ≠ c := by simpa using hyc
          have hxc_ne : x ≠ c := by simpa using hxc
          fin_cases c <;> fin_cases d <;> fin_cases x <;> fin_cases y <;> simp_all
        have hnum : eventProb μ (({c}ᶜ : Set (Fin 3)) ∩ I) ≤ 1 / 3 :=
          (eventProb_mono hμ.nonneg hsub).trans (by rw [eventProb_singleton])
        have hxc_ne : x ≠ c := by simpa using hxc
        have hpair : ({x, c} : Set (Fin 3)) ⊆ I := fun z hz ↦ by
          rcases hz with rfl | hzc <;> [exact hxI; exact (Set.mem_singleton_iff.mp hzc) ▸ hcI]
        have hden : 2 / 3 ≤ eventProb μ I := by
          have := eventProb_mono hμ.nonneg hpair
          rw [eventProb_pair μ hxc_ne] at this; norm_num [μ] at this; linarith
        rw [condEventProb_def, div_le_iff₀ hpos]; linarith
  exact ⟨hμ, by rw [hprob_compl]; norm_num, hG, fun ⟨_, hno⟩ ↦ hno ⟨G, hG, ⟨2, rfl⟩⟩⟩

/-- Literal unguarded version of `IsSelfUndermining` from `main.tex:1971` (allowing $n > \lvert
\mathcal{G} \rvert$ without a consistent witness and allowing $X \in Y$ via $Y \subseteq
\mathcal{G}$). -/
def IsSelfUnderminingLiteral [Fintype Ω] (μ : Ω → ℝ) (t : ℝ) (G : Set (Set Ω)) : Prop :=
  ∀ X ∈ G, t < eventProb μ X ∧
    ∃ n : ℕ, ∀ Y : Finset (Set Ω), (↑Y : Set (Set Ω)) ⊆ G → n ≤ Y.card →
      condEventProb μ X (⋂ A ∈ Y, A) ≤ t

lemma isSelfUnderminingLiteral_iff [Fintype Ω] {μ : Ω → ℝ} {t : ℝ} {G : Set (Set Ω)} :
    IsSelfUnderminingLiteral μ t G ↔
      ∀ X ∈ G, t < eventProb μ X ∧
        ∃ n : ℕ, ∀ Y : Finset (Set Ω), (↑Y : Set (Set Ω)) ⊆ G → n ≤ Y.card →
          condEventProb μ X (⋂ A ∈ Y, A) ≤ t := Iff.rfl

/-- Counterexamples for the literal formulation in `main.tex:1971`: (1) without a consistent
intersection witness, $n = 2^{\lvert \Omega \rvert} + 1$ makes `{H}` trivially satisfy
`IsSelfUnderminingLiteral` whenever $\mu(H) > t$; and (2) even with a positive-measure witness
$Y_0 \subseteq \mathcal{G}$, allowing $X \in Y$ prevents the 3-ticket lottery family on uniform
`Fin 3` ($t = 3/5$) from being self-undermining. -/
theorem counterexample_douven_literal :
    (∀ (μ : Fin 3 → ℝ) (t : ℝ) (H : Set (Fin 3)),
      t < eventProb μ H → IsSelfUnderminingLiteral μ t {H}) ∧
    (let μ : Fin 3 → ℝ := fun _ ↦ 1 / 3
     let G : Set (Set (Fin 3)) := Set.range fun c : Fin 3 ↦ ({c}ᶜ : Set (Fin 3))
     let X : Set (Fin 3) := {2}ᶜ
     ¬ ∃ n : ℕ, 1 ≤ n ∧
       (∃ Y₀ : Finset (Set (Fin 3)), (↑Y₀ : Set (Set (Fin 3))) ⊆ G ∧ n ≤ Y₀.card ∧
         0 < eventProb μ (⋂ A ∈ Y₀, A)) ∧
       ∀ Y : Finset (Set (Fin 3)), (↑Y : Set (Set (Fin 3))) ⊆ G → n ≤ Y.card →
         0 < eventProb μ (⋂ A ∈ Y, A) → condEventProb μ X (⋂ A ∈ Y, A) ≤ 3 / 5) := by
  classical
  refine ⟨fun μ t H hH X hXH ↦ ?_, ?_⟩
  · rw [Set.mem_singleton_iff.mp hXH]
    refine ⟨hH, Fintype.card (Set (Fin 3)) + 1, fun Y _ hn ↦ ?_⟩
    exact False.elim (Nat.not_lt.mpr hn (Nat.lt_succ_of_le (Finset.card_le_univ Y)))
  · dsimp only
    let μ : Fin 3 → ℝ := fun _ ↦ 1 / 3
    let G : Set (Set (Fin 3)) := Set.range fun c : Fin 3 ↦ ({c}ᶜ : Set (Fin 3))
    let X : Set (Fin 3) := {2}ᶜ
    rintro ⟨n, hn1, ⟨Y₀, hY₀G, hnY₀, hpos₀⟩, hall⟩
    have hnot_all : ¬ ((({0}ᶜ : Set (Fin 3)) ∈ Y₀ ∧ ({1}ᶜ : Set (Fin 3)) ∈ Y₀) ∧ X ∈ Y₀) := by
      rintro ⟨⟨h0, h1⟩, h2⟩
      have hemp : (⋂ A ∈ Y₀, A) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
        fin_cases z
        · exact (Set.mem_iInter₂.mp hz ({0}ᶜ) h0) rfl
        · exact (Set.mem_iInter₂.mp hz ({1}ᶜ) h1) rfl
        · exact (Set.mem_iInter₂.mp hz X h2) rfl
      rw [hemp, eventProb_empty] at hpos₀; exact lt_irrefl 0 hpos₀
    have hcard_le : Y₀.card ≤ 2 := by
      have hsub : Y₀ ⊆ {({0}ᶜ : Set (Fin 3)), ({1}ᶜ : Set (Fin 3)), X} := fun A hA ↦ by
        obtain ⟨c, rfl⟩ := hY₀G hA; fin_cases c <;> simp [X]
      by_contra hgt
      have hge3 : 3 ≤ Y₀.card := by omega
      have hle3 : ({({0}ᶜ : Set (Fin 3)), ({1}ᶜ : Set (Fin 3)), X} : Finset _).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
          (by simp)))
      have heq := Finset.eq_of_subset_of_card_le hsub (hle3.trans hge3)
      exact hnot_all ⟨⟨heq ▸ by simp, heq ▸ by simp⟩, heq ▸ by simp⟩
    rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl
    · have hXpos : 0 < eventProb μ (⋂ A ∈ ({X} : Finset (Set (Fin 3))), A) := by
        rw [Finset.set_biInter_singleton, eventProb_def, Fin.sum_univ_three]; norm_num [X, μ]
      have hXG : (↑({X} : Finset (Set (Fin 3))) : Set (Set (Fin 3))) ⊆ G := by
        intro A hA
        rw [Finset.mem_coe, Finset.mem_singleton] at hA
        exact hA ▸ ⟨2, rfl⟩
      have hle := hall {X} hXG (by simp) hXpos
      rw [Finset.set_biInter_singleton, condEventProb_def, Set.inter_self,
        div_self (by rw [Finset.set_biInter_singleton] at hXpos; exact hXpos.ne')] at hle
      linarith
    · let Y₂ : Finset (Set (Fin 3)) := {X, ({1}ᶜ : Set (Fin 3))}
      have hneX1 : X ≠ ({1}ᶜ : Set (Fin 3)) := fun h ↦ by
        have := (Set.ext_iff.mp h 1).mp (by simp [X]); simp at this
      have hI₂ : (⋂ A ∈ Y₂, A) = {0} := by
        ext z; simp only [Y₂, Finset.mem_insert, Finset.mem_singleton, Set.mem_iInter,
          Set.mem_singleton_iff]
        fin_cases z <;> simp [X]
      have hpos₂ : 0 < eventProb μ (⋂ A ∈ Y₂, A) := by
        rw [hI₂, eventProb_singleton]; norm_num [μ]
      have hY₂G : (↑Y₂ : Set (Set (Fin 3))) ⊆ G := by
        intro A hA; simp only [Y₂, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl <;> [exact ⟨2, rfl⟩; exact ⟨1, rfl⟩]
      have hle := hall Y₂ hY₂G (by simp [Y₂, hneX1]) hpos₂
      have hXI₂ : X ∩ (⋂ A ∈ Y₂, A) = {0} := by rw [hI₂]; ext z; fin_cases z <;> simp [X]
      rw [condEventProb_def, hXI₂, hI₂, div_self (by rw [eventProb_singleton]; norm_num [μ])] at hle
      linarith

end Papers.arxiv_2509_02495
