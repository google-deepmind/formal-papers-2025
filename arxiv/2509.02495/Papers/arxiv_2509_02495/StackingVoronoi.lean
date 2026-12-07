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

public import PaperLib.InformationTheory.KullbackLeibler.ExtendedDiscrete
public import PaperLib.InformationTheory.Entropy.Tsallis
public import Papers.arxiv_2509_02495.SelectionGeometry

/-!
# Safe Stacking Interpretation and Voronoi Acceptance Rules

This module formalizes Section 5.5 (safe stacking interpretation, `main.tex:1734-1737`) and
Section 5.8, Example 58 (Voronoi acceptance rules induced by statistical divergences, Shannon
entropy, and Kullback--Leibler divergence, `main.tex:1944-1965`) of Krzysztof Mierzewski,
*Probabilistically stable revision and comparative probability: a representation theorem and
applications* (`arXiv:2509.02495v1`).

## Main declarations

- Section 5.5: `IsSafeBottomLayer`, `isSafeBottomLayer_iff_isProbStable_half`,
  `isSafeBottomLayer_stableRevisionOp_half`, `stableRevisionOp_half_subset_of_isSafeBottomLayer`,
  `IsSafeStacking`, `isSafeBottomLayer_head_of_isSafeStacking`,
  `stableRevisionOp_half_subset_head_of_isSafeStacking`,
  `exists_finestSafeStacking_head_eq_stableRevisionOp_half`.
- Section 5.8 (Example 58): `voronoiClosestPred`, `voronoiAcceptanceZone`, `klVoronoiClosestPred`,
  `voronoiClosestPred_rep_self`, `klVoronoiClosestPred_rep_self`, `IsMaxEntRepresentative`,
  `maxEntEventDist`, `maxEntEventDist_of_mem`, `maxEntEventDist_of_notMem`,
  `isMaxEntRepresentative_uniform_of_le`, `isMaxEntRepresentative_univ`,
  `isMaxEntRepresentative_maxEntEventDist`.

## Source correspondence

- Section 5.5 (`main.tex:1734-1737`): safe bottom layers, safe stackings, and characterization of
  $\sigma_{\mu, 1/2}(X)$ as the unique smallest bottom layer of the finest safe stacking of $X$.
- Section 5.8, Example 58 (`main.tex:1944-1965`): Voronoi acceptance zones, canonical
  maximum-entropy representatives (`InformationTheory.finiteShannonEntropy`), and extended
  Kullback--Leibler Voronoi cells (`InformationTheory.klDivWithTop`).
-/

public section

namespace Papers.arxiv_2509_02495

open ProbabilityTheory InformationTheory
open scoped BigOperators

variable {Ω : Type*}

/-! ### Section 5.5: Safe Stacking Interpretation (`main.tex:1734-1737`) -/

/-- A subset $L \subseteq X$ is a *safe bottom layer* for mass function $\mu$ on $X$ if every item
$\omega \in L$ strictly outweighs the total mass of all items $X \setminus L$ stacked above it
(`main.tex:1736`). -/
def IsSafeBottomLayer [Fintype Ω] (μ : Ω → ℝ) (X L : Set Ω) : Prop :=
  L ⊆ X ∧ (X.Nonempty → L.Nonempty) ∧ ∀ ω ∈ L, eventProb μ (X \ L) < μ ω

lemma isSafeBottomLayer_def [Fintype Ω] (μ : Ω → ℝ) (X L : Set Ω) :
    IsSafeBottomLayer μ X L =
      (L ⊆ X ∧ (X.Nonempty → L.Nonempty) ∧ ∀ ω ∈ L, eventProb μ (X \ L) < μ ω) := by rfl

lemma isSafeBottomLayer_iff [Fintype Ω] {μ : Ω → ℝ} {X L : Set Ω} :
    IsSafeBottomLayer μ X L ↔
      L ⊆ X ∧ (X.Nonempty → L.Nonempty) ∧ ∀ ω ∈ L, eventProb μ (X \ L) < μ ω := by rfl

/-- For a regular probability distribution $\mu$ and nonempty $X$, being a safe bottom layer of $X$
is equivalent to being $(\mu_X, 1/2)$-stable (`main.tex:1736`). -/
theorem isSafeBottomLayer_iff_isProbStable_half [Fintype Ω] {μ : Ω → ℝ} (hμ : IsRegularProbDist μ)
    {X L : Set Ω} (hX : X.Nonempty) :
    IsSafeBottomLayer μ X L ↔ L ⊆ X ∧ IsProbStable (condProbDist μ X) (1 / 2) L := by
  rw [isSafeBottomLayer_iff]
  have h1 : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
  refine ⟨fun ⟨hLX, hne, hgt⟩ ↦ ⟨hLX, ?_⟩, fun ⟨hLX, hstab⟩ ↦ ?_⟩
  · rw [isProbStable_condProbDist_iff hμ (by norm_num) (by norm_num) hX hLX]
    refine ⟨hne hX, fun ω hω ↦ ?_⟩
    rw [h1, one_mul]; exact hgt ω hω
  · rw [isProbStable_condProbDist_iff hμ (by norm_num) (by norm_num) hX hLX] at hstab
    refine ⟨hLX, fun _ ↦ hstab.1, fun ω hω ↦ ?_⟩
    have h := hstab.2 ω hω; rwa [h1, one_mul] at h

/-- Under regular $\mu$, $\sigma_{\mu, 1/2}(X)$ is a safe bottom layer of $X$. -/
theorem isSafeBottomLayer_stableRevisionOp_half [Fintype Ω] {μ : Ω → ℝ} (hμ : IsRegularProbDist μ)
    (X : Set Ω) : IsSafeBottomLayer μ X (stableRevisionOp μ (1 / 2) X) := by
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · rw [stableRevisionOp_empty, isSafeBottomLayer_iff]
    exact ⟨Set.Subset.rfl, fun h ↦ h, fun _ h ↦ False.elim h⟩
  · rw [isSafeBottomLayer_iff_isProbStable_half hμ hXne]
    refine ⟨stableRevisionOp_subset hμ.isProbDist le_rfl (by norm_num) X, ?_⟩
    rw [stableRevisionOp_eq_tauRule_condProbDist (1 / 2) ((eventProb_pos_iff hμ X).mpr hXne)]
    exact isProbStable_tauRule (isProbDist_condProbDist hμ.isProbDist
      ((eventProb_pos_iff hμ X).mpr hXne)) le_rfl (by norm_num)

/-- Under regular $\mu$, $\sigma_{\mu, 1/2}(X)$ is contained in every safe bottom layer of $X$. -/
theorem stableRevisionOp_half_subset_of_isSafeBottomLayer [Fintype Ω] {μ : Ω → ℝ}
    (hμ : IsRegularProbDist μ) {X L : Set Ω} (hL : IsSafeBottomLayer μ X L) :
    stableRevisionOp μ (1 / 2) X ⊆ L := by
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · rw [stableRevisionOp_empty]; exact Set.empty_subset L
  · rw [stableRevisionOp_eq_tauRule_condProbDist (1 / 2) ((eventProb_pos_iff hμ X).mpr hXne)]
    exact tauRule_subset_of_isProbStable
      ((isSafeBottomLayer_iff_isProbStable_half hμ hXne).mp hL).2

/-- A *safe stacking* of a collection of items $X$ is an ordered list of pairwise disjoint nonempty
layers (from bottom to top) whose union is $X$, such that every item in layer $i$ strictly
outweighs the combined mass of all items in strictly higher layers (`main.tex:1736`). -/
def IsSafeStacking [Fintype Ω] (μ : Ω → ℝ) (X : Set Ω) (layers : List (Set Ω)) : Prop :=
  (⋃ i : Fin layers.length, layers[i]) = X ∧
  layers.Pairwise Disjoint ∧
  (∀ i : Fin layers.length, layers[i].Nonempty) ∧
  ∀ i : Fin layers.length, ∀ ω ∈ layers[i],
    eventProb μ (⋃ (j : Fin layers.length) (_ : i < j), layers[j]) < μ ω

lemma isSafeStacking_def [Fintype Ω] (μ : Ω → ℝ) (X : Set Ω) (layers : List (Set Ω)) :
    IsSafeStacking μ X layers =
      ((⋃ i : Fin layers.length, layers[i]) = X ∧
       layers.Pairwise Disjoint ∧
       (∀ i : Fin layers.length, layers[i].Nonempty) ∧
       ∀ i : Fin layers.length, ∀ ω ∈ layers[i],
         eventProb μ (⋃ (j : Fin layers.length) (_ : i < j), layers[j]) < μ ω) := by rfl

lemma isSafeStacking_iff [Fintype Ω] {μ : Ω → ℝ} {X : Set Ω} {layers : List (Set Ω)} :
    IsSafeStacking μ X layers ↔
      (⋃ i : Fin layers.length, layers[i]) = X ∧
      layers.Pairwise Disjoint ∧
      (∀ i : Fin layers.length, layers[i].Nonempty) ∧
      ∀ i : Fin layers.length, ∀ ω ∈ layers[i],
        eventProb μ (⋃ (j : Fin layers.length) (_ : i < j), layers[j]) < μ ω := by rfl

/-- The bottom layer of any nonempty safe stacking of $X$ is a safe bottom layer of $X$. -/
theorem isSafeBottomLayer_head_of_isSafeStacking [Fintype Ω] {μ : Ω → ℝ} {X L : Set Ω}
    {rest : List (Set Ω)} (hs : IsSafeStacking μ X (L :: rest)) :
    IsSafeBottomLayer μ X L := by
  obtain ⟨hU, hpw, hne, hsafe⟩ := isSafeStacking_iff.mp hs
  have hLX : L ⊆ X := by
    rw [← hU]; exact Set.subset_iUnion (fun i : Fin (L :: rest).length ↦ (L :: rest)[i]) 0
  have hdiff : X \ L = ⋃ (j : Fin (L :: rest).length) (_ : (0 : Fin (L :: rest).length) < j),
      (L :: rest)[j] := by
    ext x; simp only [Set.mem_sdiff, ← hU, Set.mem_iUnion]
    refine ⟨fun ⟨⟨j, hj⟩, hxL⟩ ↦ ?_, fun ⟨j, hjpos, hxj⟩ ↦ ⟨⟨j, hxj⟩, fun hxL ↦ ?_⟩⟩
    · have hj0 : (0 : Fin (L :: rest).length) < j := by
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
        · exact False.elim (hxL hj)
        · exact Fin.succ_pos k
      exact ⟨j, hj0, hj⟩
    · exact Set.disjoint_left.mp (List.pairwise_iff_getElem.mp hpw 0 j.1 (by simp) j.2 hjpos)
        hxL hxj
  refine isSafeBottomLayer_iff.mpr ⟨hLX, fun _ ↦ hne 0, fun ω hω ↦ ?_⟩
  rw [hdiff]; exact hsafe 0 ω hω

/-- In every safe stacking of $X$, the bottom layer contains $\sigma_{\mu, 1/2}(X)$. -/
theorem stableRevisionOp_half_subset_head_of_isSafeStacking [Fintype Ω] {μ : Ω → ℝ}
    (hμ : IsRegularProbDist μ) {X L : Set Ω} {rest : List (Set Ω)}
    (hs : IsSafeStacking μ X (L :: rest)) :
    stableRevisionOp μ (1 / 2) X ⊆ L :=
  stableRevisionOp_half_subset_of_isSafeBottomLayer hμ (isSafeBottomLayer_head_of_isSafeStacking hs)

/-- **Section 5.5 (`main.tex:1736-1737`).** Every nonempty set $X$ admits a safe stacking whose
bottom layer is exactly $\sigma_{\mu, 1/2}(X)$, making $\sigma_{\mu, 1/2}(X)$ the unique
smallest bottom layer across all safe stackings of $X$. -/
theorem exists_finestSafeStacking_head_eq_stableRevisionOp_half [Fintype Ω] {μ : Ω → ℝ}
    (hμ : IsRegularProbDist μ) :
    ∀ X : Set Ω, X.Nonempty → ∃ rest : List (Set Ω),
      IsSafeStacking μ X (stableRevisionOp μ (1 / 2) X :: rest) := by
  classical
  have hind : ∀ n : ℕ, ∀ X : Set Ω, Nat.card X = n → X.Nonempty →
      ∃ rest : List (Set Ω), IsSafeStacking μ X (stableRevisionOp μ (1 / 2) X :: rest) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro X hcard hXne
      set L := stableRevisionOp μ (1 / 2) X
      have hL_safe := isSafeBottomLayer_stableRevisionOp_half hμ X
      obtain ⟨hLX, hLne_imp, hLgt⟩ := isSafeBottomLayer_iff.mp hL_safe
      have hLne : L.Nonempty := hLne_imp hXne
      rcases (X \ L).eq_empty_or_nonempty with hrem | hrem_ne
      · have hLX_eq : L = X := Set.Subset.antisymm hLX fun x hx ↦
          Classical.byContradiction fun hxL ↦ Set.notMem_empty x (hrem ▸ ⟨hx, hxL⟩)
        refine ⟨[], isSafeStacking_iff.mpr ⟨?_, List.pairwise_singleton _ _, fun i ↦ ?_,
          fun i ω _ ↦ ?_⟩⟩
        · ext x; simp [hLX_eq]
        · fin_cases i; exact hLne
        · have hemp : (⋃ (j : Fin ([L] : List (Set Ω)).length) (_ : i < j),
              ([L] : List (Set Ω))[j]) = ∅ := by
            ext x; simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
            intro j hj
            have hi1 : i.1 < 1 := i.2
            have hj1 : j.1 < 1 := j.2
            exact absurd hj (not_lt.mpr (by omega))
          rw [hemp, eventProb_empty]; exact hμ.pos ω
      · have hlt : Nat.card (X \ L : Set Ω) < n := by
          rw [← hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
            ← Set.toFinset_card, ← Set.toFinset_card]
          refine Finset.card_lt_card (Set.toFinset_ssubset_toFinset.mpr ?_)
          exact ssubset_of_subset_of_ne Set.sdiff_subset fun heq ↦
            let ⟨ω, hωL⟩ := hLne; (heq ▸ hLX hωL).2 hωL
        obtain ⟨rest0, hrest⟩ := ih (Nat.card (X \ L : Set Ω)) hlt (X \ L) rfl hrem_ne
        set tail := stableRevisionOp μ (1 / 2) (X \ L) :: rest0
        obtain ⟨hUr, hpwr, hner, hsafer⟩ := isSafeStacking_iff.mp hrest
        refine ⟨tail, isSafeStacking_iff.mpr ⟨?_, ?_, ?_, ?_⟩⟩
        · ext x; simp only [Set.mem_iUnion]
          refine ⟨fun ⟨i, hxi⟩ ↦ ?_, fun hxX ↦ ?_⟩
          · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
            · exact hLX hxi
            · exact (hUr ▸ Set.mem_iUnion.mpr ⟨k, hxi⟩).1
          · by_cases hxL : x ∈ L
            · exact ⟨0, hxL⟩
            · have hxrem : x ∈ ⋃ i : Fin tail.length, tail[i] := by rw [hUr]; exact ⟨hxX, hxL⟩
              obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hxrem
              exact ⟨k.succ, hxk⟩
        · refine List.pairwise_cons.mpr ⟨fun S hS ↦ ?_, hpwr⟩
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hS
          refine Set.disjoint_left.mpr fun x hxL hxS ↦ ?_
          have hxrem : x ∈ X \ L := by
            rw [← hUr]; exact Set.mem_iUnion.mpr ⟨(⟨i, hi⟩ : Fin tail.length), hxS⟩
          exact hxrem.2 hxL
        · intro i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
          · exact hLne
          · exact hner k
        · intro i ω hω; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
          · have htop : (⋃ (j : Fin (L :: tail).length) (_ : (0 : Fin (L :: tail).length) < j),
                (L :: tail)[j]) = X \ L := by
              ext x; rw [← hUr]; simp only [Set.mem_iUnion]
              refine ⟨fun ⟨j, hj, hxj⟩ ↦ ?_, fun ⟨k, hxk⟩ ↦ ⟨k.succ, Fin.succ_pos k, hxk⟩⟩
              rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
              · exact False.elim (lt_irrefl 0 hj)
              · exact ⟨k, hxj⟩
            rw [htop]; exact hLgt ω hω
          · have htop : (⋃ (j : Fin (L :: tail).length) (_ : k.succ < j), (L :: tail)[j]) =
                ⋃ (j : Fin tail.length) (_ : k < j), tail[j] := by
              ext x; simp only [Set.mem_iUnion]
              refine ⟨fun ⟨j, hj, hxj⟩ ↦ ?_,
                fun ⟨m, hm, hxm⟩ ↦ ⟨m.succ, Fin.succ_lt_succ_iff.mpr hm, hxm⟩⟩
              rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨m, rfl⟩
              · exact False.elim (not_lt_of_ge (Fin.zero_le _) hj)
              · exact ⟨m, Fin.succ_lt_succ_iff.mp hj, hxj⟩
            rw [htop]; exact hsafer k ω hω
  exact fun X hX ↦ hind (Nat.card X) X rfl hX

/-! ### Section 5.8, Example 58: Voronoi Acceptance Rules, Entropy, and KL Divergence -/

/-- Universal Voronoi minimization predicate $B^\alpha(x) := \forall y, D(\rho^x, \mu) \le
D(\rho^y, \mu)$ over consistent (nonempty) propositions, for an extended statistical divergence
$D : \Delta \times \Delta \to \alpha$ (`main.tex:1945, 1953, 1962`). -/
def voronoiClosestPred {α : Type*} [LE α] (D : (Ω → ℝ) → (Ω → ℝ) → α)
    (ρ : Set Ω → (Ω → ℝ)) (μ : Ω → ℝ) (X : Set Ω) : Prop :=
  X.Nonempty ∧ ∀ Y : Set Ω, Y.Nonempty → D (ρ X) μ ≤ D (ρ Y) μ

lemma voronoiClosestPred_def {α : Type*} [LE α] (D : (Ω → ℝ) → (Ω → ℝ) → α)
    (ρ : Set Ω → (Ω → ℝ)) (μ : Ω → ℝ) (X : Set Ω) :
    voronoiClosestPred D ρ μ X =
      (X.Nonempty ∧ ∀ Y : Set Ω, Y.Nonempty → D (ρ X) μ ≤ D (ρ Y) μ) := by rfl

lemma voronoiClosestPred_iff {α : Type*} [LE α] {D : (Ω → ℝ) → (Ω → ℝ) → α}
    {ρ : Set Ω → (Ω → ℝ)} {μ : Ω → ℝ} {X : Set Ω} :
    voronoiClosestPred D ρ μ X ↔
      X.Nonempty ∧ ∀ Y : Set Ω, Y.Nonempty → D (ρ X) μ ≤ D (ρ Y) μ := by rfl

/-- Voronoi acceptance zone $[X] = \{\mu \in \Delta \mid \text{`voronoiClosestPred D ρ μ X`}\}$
(`main.tex:1945`). -/
def voronoiAcceptanceZone [Fintype Ω] {α : Type*} [LE α] (D : (Ω → ℝ) → (Ω → ℝ) → α)
    (ρ : Set Ω → (Ω → ℝ)) (X : Set Ω) : Set (Ω → ℝ) :=
  {μ : Ω → ℝ | IsProbDist μ ∧ voronoiClosestPred D ρ μ X}

lemma mem_voronoiAcceptanceZone_iff [Fintype Ω] {α : Type*} [LE α] {D : (Ω → ℝ) → (Ω → ℝ) → α}
    {ρ : Set Ω → (Ω → ℝ)} {X : Set Ω} {μ : Ω → ℝ} :
    μ ∈ voronoiAcceptanceZone D ρ X ↔ IsProbDist μ ∧ voronoiClosestPred D ρ μ X := by rfl

/-- If $D$ is nonnegative and vanishes on the diagonal, then every representative measure $\rho^X$
belongs to its own Voronoi cell (`main.tex:1945`). -/
theorem voronoiClosestPred_rep_self {α : Type*} [Preorder α] [Zero α]
    {D : (Ω → ℝ) → (Ω → ℝ) → α} {ρ : Set Ω → (Ω → ℝ)} {X : Set Ω}
    (hX : X.Nonempty) (hzero : D (ρ X) (ρ X) = 0)
    (hnn : ∀ Y : Set Ω, Y.Nonempty → 0 ≤ D (ρ Y) (ρ X)) :
    voronoiClosestPred D ρ (ρ X) X :=
  voronoiClosestPred_iff.mpr ⟨hX, fun Y hY ↦ hzero.le.trans (hnn Y hY)⟩

/-- Kullback--Leibler Voronoi acceptance predicate using extended divergence
`InformationTheory.klDivWithTop` (taking `⊤` whenever $\mathrm{supp}(\rho^X) \not\subseteq
\mathrm{supp}(\mu)$, matching `main.tex:1945, 1953-1956`). -/
def klVoronoiClosestPred [Fintype Ω] (ρ : Set Ω → (Ω → ℝ)) (μ : Ω → ℝ) (X : Set Ω) : Prop :=
  voronoiClosestPred InformationTheory.klDivWithTop ρ μ X

lemma klVoronoiClosestPred_iff [Fintype Ω] {ρ : Set Ω → (Ω → ℝ)} {μ : Ω → ℝ} {X : Set Ω} :
    klVoronoiClosestPred ρ μ X ↔
      X.Nonempty ∧ ∀ Y : Set Ω, Y.Nonempty →
        InformationTheory.klDivWithTop (ρ X) μ ≤ InformationTheory.klDivWithTop (ρ Y) μ := by
  rfl

/-- For any family of representative probability distributions, every representative $\rho^X$
minimizes extended Kullback--Leibler divergence in its own Voronoi cell (`main.tex:1945, 1956`). -/
theorem klVoronoiClosestPred_rep_self [Fintype Ω] {ρ : Set Ω → (Ω → ℝ)}
    (hprob : ∀ Y : Set Ω, Y.Nonempty → IsProbDist (ρ Y)) {X : Set Ω} (hX : X.Nonempty) :
    klVoronoiClosestPred ρ (ρ X) X :=
  voronoiClosestPred_rep_self hX (InformationTheory.klDivWithTop_self (ρ X)) fun Y hY ↦
    InformationTheory.klDivWithTop_nonneg_of_sum_le (hprob Y hY).nonneg (hprob X hX).nonneg
      (by rw [(hprob Y hY).sum_eq_one, (hprob X hX).sum_eq_one])

/-- Maximum-entropy representative condition $\rho^X \in \mathrm{argmax}_{\mu(X) \ge t}
H(\mu)$ using canonical `InformationTheory.finiteShannonEntropy` (`main.tex:1949-1951`). -/
def IsMaxEntRepresentative [Fintype Ω] (t : ℝ) (X : Set Ω) (ρ : Ω → ℝ) : Prop :=
  IsProbDist ρ ∧ t ≤ eventProb ρ X ∧
    ∀ ν : Ω → ℝ, IsProbDist ν → t ≤ eventProb ν X →
      InformationTheory.finiteShannonEntropy ν ≤ InformationTheory.finiteShannonEntropy ρ

lemma isMaxEntRepresentative_def [Fintype Ω] (t : ℝ) (X : Set Ω) (ρ : Ω → ℝ) :
    IsMaxEntRepresentative t X ρ = (IsProbDist ρ ∧ t ≤ eventProb ρ X ∧
      ∀ ν : Ω → ℝ, IsProbDist ν → t ≤ eventProb ν X →
        InformationTheory.finiteShannonEntropy ν ≤ InformationTheory.finiteShannonEntropy ρ) := by
  rfl

lemma isMaxEntRepresentative_iff [Fintype Ω] {t : ℝ} {X : Set Ω} {ρ : Ω → ℝ} :
    IsMaxEntRepresentative t X ρ ↔ IsProbDist ρ ∧ t ≤ eventProb ρ X ∧
      ∀ ν : Ω → ℝ, IsProbDist ν → t ≤ eventProb ν X →
        InformationTheory.finiteShannonEntropy ν ≤ InformationTheory.finiteShannonEntropy ρ := by
  rfl

/-- When the uniform distribution already assigns mass at least $t$ to $X$, it is a maximum-entropy
representative for $(X, t)$ (`main.tex:1949`). -/
theorem isMaxEntRepresentative_uniform_of_le [Fintype Ω] [Nonempty Ω] {t : ℝ} {X : Set Ω}
    (ht : t ≤ (Nat.card X : ℝ) / Fintype.card Ω) :
    IsMaxEntRepresentative t X (fun _ : Ω ↦ (Fintype.card Ω : ℝ)⁻¹) := by
  classical
  have hN : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have hunif : IsProbDist (fun _ : Ω ↦ (Fintype.card Ω : ℝ)⁻¹) := by
    rw [isProbDist_iff]
    exact ⟨fun _ ↦ inv_nonneg.mpr hN.le, by simp [Finset.sum_const, nsmul_eq_mul]⟩
  have hcard : Nat.card X = (Finset.univ.filter (· ∈ X)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hev : eventProb (fun _ : Ω ↦ (Fintype.card Ω : ℝ)⁻¹) X =
      (Nat.card X : ℝ) / Fintype.card Ω := by
    rw [eventProb_def, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, hcard]
  refine isMaxEntRepresentative_iff.mpr ⟨hunif, hev ▸ ht, fun ν hν _ ↦ ?_⟩
  have hmax := InformationTheory.finiteShannonEntropy_le_log_card hν
  have heq := (InformationTheory.finiteShannonEntropy_eq_log_card_iff hunif).mpr fun _ ↦ rfl
  exact heq ▸ hmax

/-- For every threshold $t \le 1$, the uniform distribution is a maximum-entropy representative of
the tautological event $\Omega$. -/
theorem isMaxEntRepresentative_univ [Fintype Ω] [Nonempty Ω] {t : ℝ} (ht : t ≤ 1) :
    IsMaxEntRepresentative t Set.univ (fun _ : Ω ↦ (Fintype.card Ω : ℝ)⁻¹) := by
  have hN : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  refine isMaxEntRepresentative_uniform_of_le ?_
  have hcard : Nat.card (Set.univ : Set Ω) = Fintype.card Ω := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr (Equiv.Set.univ Ω)]
  simpa [hcard, div_self hN.ne'] using ht

/-- Closed-form two-level maximum-entropy distribution assigning mass $t / |X|$ to each state in
$X$ and $(1 - t) / |X^c|$ to each state outside $X$ (`main.tex:1949`). -/
@[expose] noncomputable def maxEntEventDist (t : ℝ) (X : Set Ω) (ω : Ω) : ℝ := by
  classical
  exact if ω ∈ X then t / (Nat.card X : ℝ) else (1 - t) / (Nat.card (Xᶜ : Set Ω) : ℝ)

/-- Evaluation of `maxEntEventDist` at a state inside `X`. -/
lemma maxEntEventDist_of_mem {t : ℝ} {X : Set Ω} {ω : Ω} (hω : ω ∈ X) :
    maxEntEventDist t X ω = t / (Nat.card X : ℝ) := by
  classical
  unfold maxEntEventDist; simp [hω]

/-- Evaluation of `maxEntEventDist` at a state outside `X`. -/
lemma maxEntEventDist_of_notMem {t : ℝ} {X : Set Ω} {ω : Ω} (hω : ω ∉ X) :
    maxEntEventDist t X ω = (1 - t) / (Nat.card (Xᶜ : Set Ω) : ℝ) := by
  classical
  unfold maxEntEventDist; simp [hω]

/-- **Exact maximum-entropy representative (`main.tex:1949`).** For any proper nonempty event $X$
and threshold $t \in (0, 1)$ at least as large as the uniform mass $|X| / |\Omega|$, the two-level
distribution `maxEntEventDist t X` is regular and maximizes `InformationTheory.finiteShannonEntropy`
over all probability distributions satisfying $\nu(X) \ge t$. -/
theorem isMaxEntRepresentative_maxEntEventDist [Fintype Ω] {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {X : Set Ω} (hXne : X.Nonempty) (hXcne : Xᶜ.Nonempty)
    (ht : (Nat.card X : ℝ) / Fintype.card Ω ≤ t) :
    IsRegularProbDist (maxEntEventDist t X) ∧
      IsMaxEntRepresentative t X (maxEntEventDist t X) := by
  classical
  let k : ℝ := Nat.card X
  let m : ℝ := Nat.card (Xᶜ : Set Ω)
  have hcardX : (Finset.univ.filter (· ∈ X)).card = Nat.card X := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcardXc : (Finset.univ.filter (· ∉ X)).card = Nat.card (Xᶜ : Set Ω) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
  have hk_pos : 0 < k := by
    dsimp only [k]; rw [← hcardX]
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr
      (let ⟨x, hx⟩ := hXne; ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩))
  have hm_pos : 0 < m := by
    dsimp only [m]; rw [← hcardXc]
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr
      (let ⟨x, hx⟩ := hXcne; ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩))
  have hkm : k + m = Fintype.card Ω := by
    have hsum := Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ X) (fun _ : Ω ↦ (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at hsum
    rw [hcardX, hcardXc] at hsum; exact hsum
  have hp_pos : ∀ ω : Ω, 0 < maxEntEventDist t X ω := fun ω ↦ by
    by_cases hω : ω ∈ X
    · rw [maxEntEventDist_of_mem hω]; exact div_pos ht0 hk_pos
    · rw [maxEntEventDist_of_notMem hω]; exact div_pos (sub_pos.mpr ht1) hm_pos
  have hev_p : eventProb (maxEntEventDist t X) X = t := by
    rw [eventProb_def, ← Finset.sum_filter]
    have hcongr : (∑ x ∈ Finset.univ.filter (· ∈ X), maxEntEventDist t X x) =
        ∑ _ ∈ Finset.univ.filter (· ∈ X), t / k :=
      Finset.sum_congr rfl fun x hx ↦ maxEntEventDist_of_mem (Finset.mem_filter.mp hx).2
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcardX, mul_div_cancel₀ t hk_pos.ne']
  have hev_pc : eventProb (maxEntEventDist t X) Xᶜ = 1 - t := by
    rw [eventProb_def, ← Finset.sum_filter]
    have hcongr : (∑ x ∈ Finset.univ.filter (· ∈ Xᶜ), maxEntEventDist t X x) =
        ∑ _ ∈ Finset.univ.filter (· ∉ X), (1 - t) / m :=
      Finset.sum_congr (by ext x; simp) fun x hx ↦
        maxEntEventDist_of_notMem (Finset.mem_filter.mp hx).2
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcardXc, mul_div_cancel₀ (1 - t) hm_pos.ne']
  have hsum_p : (∑ ω : Ω, maxEntEventDist t X ω) = 1 := by
    have hsplit := eventProb_inter_add_diff (maxEntEventDist t X) Set.univ X
    rw [eventProb_univ_eq_sum, Set.univ_inter, ← Set.compl_eq_univ_sdiff, hev_p, hev_pc] at hsplit
    linarith
  have hreg : IsRegularProbDist (maxEntEventDist t X) :=
    isRegularProbDist_iff.mpr ⟨isProbDist_iff.mpr ⟨fun ω ↦ (hp_pos ω).le, hsum_p⟩, hp_pos⟩
  refine ⟨hreg, isMaxEntRepresentative_iff.mpr ⟨hreg.isProbDist, hev_p.ge, fun ν hν hνX ↦ ?_⟩⟩
  have hkl := InformationTheory.discreteKLDiv_nonneg hν.nonneg hreg.nonneg hν.sum_eq_one hsum_p
    fun ω h0 ↦ absurd h0 (hp_pos ω).ne'
  have hkl_expand : InformationTheory.discreteKLDiv ν (maxEntEventDist t X) =
      -InformationTheory.finiteShannonEntropy ν -
        (eventProb ν X * Real.log (t / k) + (1 - eventProb ν X) * Real.log ((1 - t) / m)) := by
    rw [InformationTheory.discreteKLDiv_eq_sum, InformationTheory.finiteShannonEntropy_def, neg_neg]
    have hlog : ∀ ω : Ω, ν ω * Real.log (ν ω / maxEntEventDist t X ω) =
        ν ω * Real.log (ν ω) - ν ω * Real.log (maxEntEventDist t X ω) := fun ω ↦ by
      rcases eq_or_lt_of_le (hν.nonneg ω) with h0 | hpos
      · simp [← h0]
      · rw [Real.log_div hpos.ne' (hp_pos ω).ne']; ring
    simp_rw [hlog, Finset.sum_sub_distrib]
    congr 1
    have hsplit : (∑ ω : Ω, ν ω * Real.log (maxEntEventDist t X ω)) =
        (∑ ω ∈ Finset.univ.filter (· ∈ X), ν ω * Real.log (t / k)) +
        (∑ ω ∈ Finset.univ.filter (· ∉ X), ν ω * Real.log ((1 - t) / m)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ X)]
      congr 1
      · exact Finset.sum_congr rfl fun ω hω ↦ by
          rw [maxEntEventDist_of_mem (Finset.mem_filter.mp hω).2]
      · exact Finset.sum_congr rfl fun ω hω ↦ by
          rw [maxEntEventDist_of_notMem (Finset.mem_filter.mp hω).2]
    rw [hsplit, ← Finset.sum_mul, ← Finset.sum_mul]
    have h1 : (∑ ω ∈ Finset.univ.filter (· ∈ X), ν ω) = eventProb ν X := by
      rw [eventProb_def, Finset.sum_filter]
    have h2 : (∑ ω ∈ Finset.univ.filter (· ∉ X), ν ω) = 1 - eventProb ν X := by
      have htot := Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ X) ν
      rw [h1, hν.sum_eq_one] at htot; linarith
    rw [h1, h2]
  have hHp : InformationTheory.finiteShannonEntropy (maxEntEventDist t X) =
      -(t * Real.log (t / k) + (1 - t) * Real.log ((1 - t) / m)) := by
    rw [InformationTheory.finiteShannonEntropy_def]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ X)]
    have h1 : (∑ ω ∈ Finset.univ.filter (· ∈ X),
        maxEntEventDist t X ω * Real.log (maxEntEventDist t X ω)) = t * Real.log (t / k) := by
      have hcongr : (∑ ω ∈ Finset.univ.filter (· ∈ X),
          maxEntEventDist t X ω * Real.log (maxEntEventDist t X ω)) =
          ∑ _ ∈ Finset.univ.filter (· ∈ X), (t / k) * Real.log (t / k) :=
        Finset.sum_congr rfl fun ω hω ↦ by rw [maxEntEventDist_of_mem (Finset.mem_filter.mp hω).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcardX, ← mul_assoc,
        mul_div_cancel₀ t hk_pos.ne']
    have h2 : (∑ ω ∈ Finset.univ.filter (· ∉ X),
        maxEntEventDist t X ω * Real.log (maxEntEventDist t X ω)) =
        (1 - t) * Real.log ((1 - t) / m) := by
      have hcongr : (∑ ω ∈ Finset.univ.filter (· ∉ X),
          maxEntEventDist t X ω * Real.log (maxEntEventDist t X ω)) =
          ∑ _ ∈ Finset.univ.filter (· ∉ X), ((1 - t) / m) * Real.log ((1 - t) / m) :=
        Finset.sum_congr rfl fun ω hω ↦ by
          rw [maxEntEventDist_of_notMem (Finset.mem_filter.mp hω).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcardXc, ← mul_assoc,
        mul_div_cancel₀ (1 - t) hm_pos.ne']
    rw [h1, h2]
  have hlog_ge : Real.log ((1 - t) / m) ≤ Real.log (t / k) := by
    refine Real.log_le_log (div_pos (sub_pos.mpr ht1) hm_pos) ?_
    rw [div_le_div_iff₀ hm_pos hk_pos]
    have hN : (0 : ℝ) < Fintype.card Ω := by linarith
    have hkt : k ≤ t * Fintype.card Ω := (div_le_iff₀ hN).mp ht
    rw [← hkm] at hkt; nlinarith
  have hterm : 0 ≤ (eventProb ν X - t) * (Real.log (t / k) - Real.log ((1 - t) / m)) :=
    mul_nonneg (sub_nonneg.mpr hνX) (sub_nonneg.mpr hlog_ge)
  linarith [hkl_expand]

end Papers.arxiv_2509_02495
