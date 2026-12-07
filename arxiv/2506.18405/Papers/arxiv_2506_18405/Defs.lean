module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, Anshoo Tandon,
   "$(\ell,δ)$-Diversity: Linkage-Robustness via a Composition Theorem", arXiv:2506.18405 (v2),
   https://arxiv.org/abs/2506.18405. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Partition.Finpartition
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Order.Partition.Finpartition

/-!
# Core Deterministic Definitions for $\ell$-Diversity and Dataset Linkage

This module defines raw and generalized (anonymized) microdata datasets, both the threshold
and exact-level formulations of $\ell$-diversity, common-user participation across $t$
datasets, and adversarial linkage and post-linkage datasets for `arXiv:2506.18405v2`.

## Main declarations

* `Papers.«arxiv-2506.18405».cyclicMod1`: one-indexed modular reduction $(a)_n$.
* `Papers.«arxiv-2506.18405».RawDataset`: raw $N$-record microdata table with injective user IDs.
* `Papers.«arxiv-2506.18405».HasCommonUserAt`, `Papers.«arxiv-2506.18405».HasCommonUser`:
  common-user participation condition across $t$ datasets.
* `Papers.«arxiv-2506.18405».AnonymizedDataset`: generalized dataset over a `Finpartition` of
  quasi-identifiers.
* `Papers.«arxiv-2506.18405».AnonymizedDataset.IsLDiverse`,
  `Papers.«arxiv-2506.18405».AnonymizedDataset.HasExactLDiversity`: threshold and exact-parameter
  $\ell$-diversity predicates.
* `Papers.«arxiv-2506.18405».postLinkageCount`, `Papers.«arxiv-2506.18405».linkageSet`,
  `Papers.«arxiv-2506.18405».targetPostLinkageDataset`,
  `Papers.«arxiv-2506.18405».overallPostLinkage`: adversarial linkage and post-linkage datasets.

## Source correspondence

* `prelim.tex` (`sec:prelim`, `sec:background`, `def:l-div`, `sec:problem`) in
  `arXiv:2506.18405v2`.
* `approx-anon.tex` (`lem:linkage-l-div` overall post-linkage union definition) in
  `arXiv:2506.18405v2`.
-/

public section

namespace Papers.arxiv_2506_18405

open scoped BigOperators

/-! ### One-indexed modular reduction -/

/-- One-indexed modular reduction $(a)_n := ((a - 1) \bmod n) + 1$ for positive natural numbers. -/
def cyclicMod1 (a n : ℕ) : ℕ :=
  (a - 1) % n + 1

lemma cyclicMod1_def (a n : ℕ) : cyclicMod1 a n = (a - 1) % n + 1 := by
  rfl

@[simp]
lemma cyclicMod1_pos (a n : ℕ) : 0 < cyclicMod1 a n := by
  rw [cyclicMod1_def]
  omega

lemma one_le_cyclicMod1 (a n : ℕ) : 1 ≤ cyclicMod1 a n :=
  cyclicMod1_pos a n

lemma cyclicMod1_le (a : ℕ) {n : ℕ} (hn : 0 < n) : cyclicMod1 a n ≤ n := by
  rw [cyclicMod1_def]
  have hlt : (a - 1) % n < n := Nat.mod_lt _ hn
  omega

/-! ### Raw datasets, sample tables, and common-user participation -/

/-- A raw microdata dataset of $N$ records, where each record stores a distinct user identity in
`U`, a quasi-identifier in `Q`, and a sensitive attribute in `S`. -/
@[ext]
structure RawDataset (U Q S : Type*) (N : ℕ) where
  /-- User identity of the $k$-th record. -/
  user : Fin N → U
  /-- Distinct rows correspond to distinct users in the dataset. -/
  user_injective : Function.Injective user
  /-- Quasi-identifier of the $k$-th record. -/
  quasiId : Fin N → Q
  /-- Sensitive attribute of the $k$-th record. -/
  sensitive : Fin N → S

/-- Project a raw dataset to its underlying sequence of `(quasiId, sensitive)` sample pairs. -/
def RawDataset.toSamples {U Q S : Type*} {N : ℕ} (D : RawDataset U Q S N) : Fin N → Q × S :=
  fun k ↦ (D.quasiId k, D.sensitive k)

lemma RawDataset.toSamples_def {U Q S : Type*} {N : ℕ} (D : RawDataset U Q S N) :
    D.toSamples = fun k ↦ (D.quasiId k, D.sensitive k) := by
  rfl

@[simp]
lemma RawDataset.toSamples_apply {U Q S : Type*} {N : ℕ} (D : RawDataset U Q S N) (k : Fin N) :
    D.toSamples k = (D.quasiId k, D.sensitive k) := by
  rfl

/-- View an $N$-sample sequence in `Q × S` as a raw dataset indexed by `Fin N`. -/
def RawDataset.ofSamples {Q S : Type*} {N : ℕ} (X : Fin N → Q × S) :
    RawDataset (Fin N) Q S N where
  user := id
  user_injective := Function.injective_id
  quasiId k := (X k).1
  sensitive k := (X k).2

@[simp]
lemma RawDataset.ofSamples_user {Q S : Type*} {N : ℕ} (X : Fin N → Q × S) (k : Fin N) :
    (RawDataset.ofSamples X).user k = k := by
  rfl

@[simp]
lemma RawDataset.ofSamples_quasiId {Q S : Type*} {N : ℕ} (X : Fin N → Q × S) (k : Fin N) :
    (RawDataset.ofSamples X).quasiId k = (X k).1 := by
  rfl

@[simp]
lemma RawDataset.ofSamples_sensitive {Q S : Type*} {N : ℕ} (X : Fin N → Q × S) (k : Fin N) :
    (RawDataset.ofSamples X).sensitive k = (X k).2 := by
  rfl

@[simp]
lemma RawDataset.toSamples_ofSamples {Q S : Type*} {N : ℕ} (X : Fin N → Q × S) :
    (RawDataset.ofSamples X).toSamples = X := by
  ext k <;> rfl

/-- Number of occurrences of quasi-identifier `q` and sensitive attribute `s` in a sample table. -/
noncomputable def sampleCount {Q S : Type*} {N : ℕ} (X : Fin N → Q × S) (q : Q) (s : S) : ℕ :=
  (@Finset.filter (Fin N) (fun k ↦ (X k).1 = q ∧ (X k).2 = s) (Classical.decPred _)
    Finset.univ).card

lemma sampleCount_def {Q S : Type*} {N : ℕ} (X : Fin N → Q × S) (q : Q) (s : S) :
    sampleCount X q s =
      (@Finset.filter (Fin N) (fun k ↦ (X k).1 = q ∧ (X k).2 = s) (Classical.decPred _)
        Finset.univ).card := by
  rfl

/-- Number of records $n^{(\mathbf{q})}(s)$ in a raw dataset having quasi-identifier `q` and
sensitive attribute `s`. -/
noncomputable def rawCount {U Q S : Type*} {N : ℕ} (D : RawDataset U Q S N) (q : Q) (s : S) : ℕ :=
  sampleCount D.toSamples q s

lemma rawCount_def {U Q S : Type*} {N : ℕ} (D : RawDataset U Q S N) (q : Q) (s : S) :
    rawCount D q s = sampleCount D.toSamples q s := by
  rfl

@[simp]
lemma rawCount_ofSamples {Q S : Type*} {N : ℕ} (X : Fin N → Q × S) (q : Q) (s : S) :
    rawCount (RawDataset.ofSamples X) q s = sampleCount X q s := by
  rw [rawCount_def, RawDataset.toSamples_ofSamples]

lemma rawCount_pos_iff {U Q S : Type*} {N : ℕ} (D : RawDataset U Q S N) (q : Q) (s : S) :
    0 < rawCount D q s ↔ ∃ k : Fin N, D.quasiId k = q ∧ D.sensitive k = s := by
  rw [rawCount_def, sampleCount_def, Finset.card_pos, Finset.Nonempty]
  simp

/-- Predicate stating that user `u` participates in every dataset `D j` with identical record
`(q, s)`. -/
def HasCommonUserAt {U Q S : Type*} {N t : ℕ} (D : Fin t → RawDataset U Q S N)
    (u : U) (q : Q) (s : S) : Prop :=
  ∀ j : Fin t, ∃ k : Fin N, (D j).user k = u ∧ (D j).quasiId k = q ∧ (D j).sensitive k = s

lemma hasCommonUserAt_def {U Q S : Type*} {N t : ℕ} (D : Fin t → RawDataset U Q S N)
    (u : U) (q : Q) (s : S) :
    HasCommonUserAt D u q s =
      ∀ j : Fin t, ∃ k : Fin N, (D j).user k = u ∧ (D j).quasiId k = q ∧ (D j).sensitive k = s := by
  rfl

/-- Standing assumption across $t$ datasets that at least one user contributes a common record
`(q, s)` to every dataset in `{D j : j ∈ Fin t}`. -/
def HasCommonUser {U Q S : Type*} {N t : ℕ} (D : Fin t → RawDataset U Q S N) : Prop :=
  ∃ u : U, ∃ q : Q, ∃ s : S, HasCommonUserAt D u q s

lemma hasCommonUser_def {U Q S : Type*} {N t : ℕ} (D : Fin t → RawDataset U Q S N) :
    HasCommonUser D = ∃ u : U, ∃ q : Q, ∃ s : S, HasCommonUserAt D u q s := by
  rfl

lemma HasCommonUserAt.rawCount_pos {U Q S : Type*} {N t : ℕ} {D : Fin t → RawDataset U Q S N}
    {u : U} {q : Q} {s : S} (h : HasCommonUserAt D u q s) (j : Fin t) :
    0 < rawCount (D j) q s := by
  rw [rawCount_pos_iff]
  obtain ⟨k, _, hq, hs⟩ := h j
  exact ⟨k, hq, hs⟩

/-! ### Anonymized datasets via generalization partitions -/

/-- An anonymized dataset over a finite quasi-identifier alphabet `Q` and sensitive-attribute
alphabet `S`, represented by a partition `classes` of `Q` into pairwise disjoint nonempty
equivalence classes together with sensitive-attribute multiplicity counts on each class. -/
@[ext]
structure AnonymizedDataset (Q S : Type*) [Fintype Q] [DecidableEq Q] where
  /-- Partition $\overline{\mathcal{Q}}$ of the quasi-identifier alphabet into equivalence
  classes. -/
  classes : Finpartition (Finset.univ : Finset Q)
  /-- Count $n^{(\overline{\mathbf{q}})}(s)$ of sensitive attribute `s` in equivalence class
  `qbar`. -/
  count : Finset Q → S → ℕ
  /-- Subsets outside `classes.parts` carry zero count. -/
  count_eq_zero_of_notMem : ∀ qbar ∉ classes.parts, ∀ s, count qbar s = 0

/-- Number of samples in `X` whose quasi-identifier lies in `qbar` and whose sensitive attribute
equals `s`. -/
noncomputable def sampleClassCount {Q S : Type*} {N : ℕ} (X : Fin N → Q × S)
    (qbar : Finset Q) (s : S) : ℕ :=
  (@Finset.filter (Fin N) (fun k ↦ (X k).1 ∈ qbar ∧ (X k).2 = s) (Classical.decPred _)
    Finset.univ).card

lemma sampleClassCount_def {Q S : Type*} {N : ℕ} (X : Fin N → Q × S)
    (qbar : Finset Q) (s : S) :
    sampleClassCount X qbar s =
      (@Finset.filter (Fin N) (fun k ↦ (X k).1 ∈ qbar ∧ (X k).2 = s) (Classical.decPred _)
        Finset.univ).card := by
  rfl

lemma sampleClassCount_eq_sum_sampleCount {Q S : Type*} {N : ℕ}
    (X : Fin N → Q × S) (qbar : Finset Q) (s : S) :
    sampleClassCount X qbar s = ∑ q ∈ qbar, sampleCount X q s := by
  classical
  simp only [sampleClassCount_def, sampleCount_def]
  have hfilter :
      (@Finset.filter (Fin N) (fun k ↦ (X k).1 ∈ qbar ∧ (X k).2 = s) (Classical.decPred _)
        Finset.univ) =
        qbar.biUnion (fun q ↦
          @Finset.filter (Fin N) (fun k ↦ (X k).1 = q ∧ (X k).2 = s) (Classical.decPred _)
            Finset.univ) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun ⟨hq, hs⟩ ↦ ⟨(X k).1, hq, rfl, hs⟩, fun ⟨q, hq, hqk, hs⟩ ↦ ⟨hqk ▸ hq, hs⟩⟩
  rw [hfilter, Finset.card_biUnion]
  intro q₁ _ q₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro k hk₁ hk₂
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
  exact hne (hk₁.1.symm.trans hk₂.1)

lemma sampleClassCount_eq_zero_iff {Q S : Type*} {N : ℕ} (X : Fin N → Q × S)
    (qbar : Finset Q) (s : S) :
    sampleClassCount X qbar s = 0 ↔ ∀ k : Fin N, ¬ ((X k).1 ∈ qbar ∧ (X k).2 = s) := by
  rw [sampleClassCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp

lemma sampleClassCount_pos_iff {Q S : Type*} {N : ℕ} (X : Fin N → Q × S)
    (qbar : Finset Q) (s : S) :
    0 < sampleClassCount X qbar s ↔ ∃ k : Fin N, (X k).1 ∈ qbar ∧ (X k).2 = s := by
  rw [Nat.pos_iff_ne_zero, Ne, sampleClassCount_eq_zero_iff]
  push Not
  rfl

/-- Anonymize an $N$-sample sequence `X` by aggregating counts over each equivalence class in
`Qbar`. -/
noncomputable def anonymizeSamples {Q S : Type*} [Fintype Q] [DecidableEq Q] {N : ℕ}
    (X : Fin N → Q × S) (Qbar : Finpartition (Finset.univ : Finset Q)) :
    AnonymizedDataset Q S where
  classes := Qbar
  count qbar s := if qbar ∈ Qbar.parts then ∑ q ∈ qbar, sampleCount X q s else 0
  count_eq_zero_of_notMem qbar hq s := by simp [hq]

@[simp]
lemma anonymizeSamples_classes {Q S : Type*} [Fintype Q] [DecidableEq Q] {N : ℕ}
    (X : Fin N → Q × S) (Qbar : Finpartition (Finset.univ : Finset Q)) :
    (anonymizeSamples X Qbar).classes = Qbar := by
  rfl

lemma anonymizeSamples_count_of_mem {Q S : Type*} [Fintype Q] [DecidableEq Q] {N : ℕ}
    (X : Fin N → Q × S) {Qbar : Finpartition (Finset.univ : Finset Q)} {qbar : Finset Q}
    (hq : qbar ∈ Qbar.parts) (s : S) :
    (anonymizeSamples X Qbar).count qbar s = ∑ q ∈ qbar, sampleCount X q s := by
  simp [anonymizeSamples, hq]

lemma anonymizeSamples_count_eq_sampleClassCount {Q S : Type*} [Fintype Q] [DecidableEq Q]
    {N : ℕ} (X : Fin N → Q × S) {Qbar : Finpartition (Finset.univ : Finset Q)} {qbar : Finset Q}
    (hq : qbar ∈ Qbar.parts) (s : S) :
    (anonymizeSamples X Qbar).count qbar s = sampleClassCount X qbar s := by
  rw [anonymizeSamples_count_of_mem X hq, sampleClassCount_eq_sum_sampleCount]

/-- Anonymize a raw dataset `D` by dropping user identities and summing `rawCount D` over each
equivalence class in `Qbar`. -/
noncomputable def RawDataset.anonymize {U Q S : Type*} [Fintype Q] [DecidableEq Q] {N : ℕ}
    (D : RawDataset U Q S N) (Qbar : Finpartition (Finset.univ : Finset Q)) :
    AnonymizedDataset Q S :=
  anonymizeSamples D.toSamples Qbar

lemma RawDataset.anonymize_def {U Q S : Type*} [Fintype Q] [DecidableEq Q] {N : ℕ}
    (D : RawDataset U Q S N) (Qbar : Finpartition (Finset.univ : Finset Q)) :
    D.anonymize Qbar = anonymizeSamples D.toSamples Qbar := by
  rfl

@[simp]
lemma RawDataset.anonymize_classes {U Q S : Type*} [Fintype Q] [DecidableEq Q] {N : ℕ}
    (D : RawDataset U Q S N) (Qbar : Finpartition (Finset.univ : Finset Q)) :
    (D.anonymize Qbar).classes = Qbar := by
  rfl

lemma RawDataset.anonymize_count_of_mem {U Q S : Type*} [Fintype Q] [DecidableEq Q] {N : ℕ}
    (D : RawDataset U Q S N) {Qbar : Finpartition (Finset.univ : Finset Q)} {qbar : Finset Q}
    (hq : qbar ∈ Qbar.parts) (s : S) :
    (D.anonymize Qbar).count qbar s = ∑ q ∈ qbar, rawCount D q s := by
  rw [RawDataset.anonymize_def, anonymizeSamples_count_of_mem D.toSamples hq]
  rfl

@[simp]
lemma RawDataset.anonymize_ofSamples {Q S : Type*} [Fintype Q] [DecidableEq Q] {N : ℕ}
    (X : Fin N → Q × S) (Qbar : Finpartition (Finset.univ : Finset Q)) :
    (RawDataset.ofSamples X).anonymize Qbar = anonymizeSamples X Qbar := by
  rw [RawDataset.anonymize_def, RawDataset.toSamples_ofSamples]

/-! ### Distinct sensitive attributes and $\ell$-diversity -/

/-- Set of sensitive attributes occurring with positive count in `cnt`. -/
def distinctSensAttrs {S : Type*} [Fintype S] (cnt : S → ℕ) : Finset S :=
  Finset.univ.filter fun s ↦ 0 < cnt s

lemma distinctSensAttrs_def {S : Type*} [Fintype S] (cnt : S → ℕ) :
    distinctSensAttrs cnt = Finset.univ.filter fun s ↦ 0 < cnt s := by
  rfl

@[simp]
lemma mem_distinctSensAttrs_iff {S : Type*} [Fintype S] (cnt : S → ℕ) (s : S) :
    s ∈ distinctSensAttrs cnt ↔ 0 < cnt s := by
  simp [distinctSensAttrs_def]

/-- Number $|\{s \in \mathcal{S} : \mathrm{cnt}(s) > 0\}|$ of distinct sensitive attributes with
positive count. -/
def distinctSensCount {S : Type*} [Fintype S] (cnt : S → ℕ) : ℕ :=
  (distinctSensAttrs cnt).card

lemma distinctSensCount_def {S : Type*} [Fintype S] (cnt : S → ℕ) :
    distinctSensCount cnt = (distinctSensAttrs cnt).card := by
  rfl

lemma distinctSensCount_le_card {S : Type*} [Fintype S] (cnt : S → ℕ) :
    distinctSensCount cnt ≤ Fintype.card S := by
  rw [distinctSensCount_def]
  exact Finset.card_filter_le _ _

lemma sum_pos_iff_exists_pos {S : Type*} [Fintype S] (cnt : S → ℕ) :
    0 < ∑ s : S, cnt s ↔ ∃ s : S, 0 < cnt s := by
  rw [Finset.sum_pos_iff]
  simp

lemma one_le_distinctSensCount_of_sum_pos {S : Type*} [Fintype S] {cnt : S → ℕ}
    (hpos : 0 < ∑ s : S, cnt s) : 1 ≤ distinctSensCount cnt := by
  obtain ⟨s, hs⟩ := (sum_pos_iff_exists_pos cnt).mp hpos
  rw [distinctSensCount_def, Finset.one_le_card]
  exact ⟨s, (mem_distinctSensAttrs_iff cnt s).mpr hs⟩

/-- Threshold $\ell$-diversity on a raw dataset: $\ell \in \{1, \dots, |\mathcal{S}|\}$ and every
quasi-identifier with positive record count has at least $\ell$ distinct sensitive attributes. -/
def RawDataset.IsLDiverse {U Q S : Type*} [Fintype S] {N : ℕ}
    (D : RawDataset U Q S N) (l : ℕ) : Prop :=
  1 ≤ l ∧ l ≤ Fintype.card S ∧
    ∀ q : Q, 0 < (∑ s : S, rawCount D q s) → l ≤ distinctSensCount (rawCount D q)

lemma RawDataset.isLDiverse_def {U Q S : Type*} [Fintype S] {N : ℕ}
    (D : RawDataset U Q S N) (l : ℕ) :
    D.IsLDiverse l =
      (1 ≤ l ∧ l ≤ Fintype.card S ∧
        ∀ q : Q, 0 < (∑ s : S, rawCount D q s) → l ≤ distinctSensCount (rawCount D q)) := by
  rfl

/-- Exact $\ell$-diversity level of a raw dataset: $\ell$ is the greatest integer for which
`D.IsLDiverse l` holds. -/
def RawDataset.HasExactLDiversity {U Q S : Type*} [Fintype S] {N : ℕ}
    (D : RawDataset U Q S N) (l : ℕ) : Prop :=
  IsGreatest {l' : ℕ | D.IsLDiverse l'} l

lemma RawDataset.hasExactLDiversity_def {U Q S : Type*} [Fintype S] {N : ℕ}
    (D : RawDataset U Q S N) (l : ℕ) :
    D.HasExactLDiversity l = IsGreatest {l' : ℕ | D.IsLDiverse l'} l := by
  rfl

/-- Threshold $\ell$-diversity on an anonymized dataset: $\ell \in \{1, \dots, |\mathcal{S}|\}$
and every occupied equivalence class $\overline{\mathbf{q}} \in \overline{\mathcal{Q}}$ contains
at least $\ell$ distinct sensitive attributes. -/
def AnonymizedDataset.IsLDiverse {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S]
    (Dbar : AnonymizedDataset Q S) (l : ℕ) : Prop :=
  1 ≤ l ∧ l ≤ Fintype.card S ∧
    ∀ qbar ∈ Dbar.classes.parts,
      0 < (∑ s : S, Dbar.count qbar s) → l ≤ distinctSensCount (Dbar.count qbar)

lemma AnonymizedDataset.isLDiverse_def {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S]
    (Dbar : AnonymizedDataset Q S) (l : ℕ) :
    Dbar.IsLDiverse l =
      (1 ≤ l ∧ l ≤ Fintype.card S ∧
        ∀ qbar ∈ Dbar.classes.parts,
          0 < (∑ s : S, Dbar.count qbar s) → l ≤ distinctSensCount (Dbar.count qbar)) := by
  rfl

/-- Exact $\ell$-diversity parameter of an anonymized dataset: $\ell$ is the largest integer in
$\{1, \dots, |\mathcal{S}|\}$ such that every occupied equivalence class contains at least $\ell$
distinct sensitive attributes. -/
def AnonymizedDataset.HasExactLDiversity {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S]
    (Dbar : AnonymizedDataset Q S) (l : ℕ) : Prop :=
  IsGreatest {l' : ℕ | Dbar.IsLDiverse l'} l

lemma AnonymizedDataset.hasExactLDiversity_def {Q S : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype S] (Dbar : AnonymizedDataset Q S) (l : ℕ) :
    Dbar.HasExactLDiversity l = IsGreatest {l' : ℕ | Dbar.IsLDiverse l'} l := by
  rfl

lemma AnonymizedDataset.HasExactLDiversity.isLDiverse {Q S : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype S] {Dbar : AnonymizedDataset Q S} {l : ℕ} (h : Dbar.HasExactLDiversity l) :
    Dbar.IsLDiverse l :=
  h.1

lemma AnonymizedDataset.IsLDiverse.anti {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S]
    {Dbar : AnonymizedDataset Q S} {l₁ l₂ : ℕ} (h : Dbar.IsLDiverse l₂) (hl₁ : 1 ≤ l₁)
    (hle : l₁ ≤ l₂) : Dbar.IsLDiverse l₁ :=
  ⟨hl₁, hle.trans h.2.1, fun qbar hq hpos ↦ hle.trans (h.2.2 qbar hq hpos)⟩

/-- Ungeneralized raw $\ell$-diversity coincides with anonymized $\ell$-diversity under the
singleton partition `⊥ : Finpartition Finset.univ`. -/
theorem RawDataset.isLDiverse_iff_anonymize_bot {U Q S : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype S] {N : ℕ} (D : RawDataset U Q S N) (l : ℕ) :
    D.IsLDiverse l ↔ (D.anonymize (⊥ : Finpartition (Finset.univ : Finset Q))).IsLDiverse l := by
  simp only [RawDataset.isLDiverse_def, AnonymizedDataset.isLDiverse_def,
    RawDataset.anonymize_classes]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h qbar hqbar
    obtain ⟨q, -, rfl⟩ := Finpartition.mem_bot_iff.mp hqbar
    have hcnt : (D.anonymize ⊥).count {q} = rawCount D q := by
      ext s
      rw [RawDataset.anonymize_count_of_mem D hqbar, Finset.sum_singleton]
    rw [hcnt]
    exact h q
  · intro h q
    have hmem : ({q} : Finset Q) ∈ (⊥ : Finpartition (Finset.univ : Finset Q)).parts :=
      Finpartition.mem_bot_iff.mpr ⟨q, Finset.mem_univ q, rfl⟩
    have hcnt : (D.anonymize ⊥).count {q} = rawCount D q := by
      ext s
      rw [RawDataset.anonymize_count_of_mem D hmem, Finset.sum_singleton]
    have hq := h {q} hmem
    rwa [hcnt] at hq

/-! ### Adversarial linkage and post-linkage datasets -/

/-- Post-linkage count $n_{[t]}^{(\mathbf{q})}(s)$ defined as the minimum of
$n_j^{(\overline{\mathbf{q}}_j)}(s)$ across the $t$ anonymized datasets. -/
def postLinkageCount {Q S : Type*} [Fintype Q] [DecidableEq Q] {t : ℕ} [NeZero t]
    (Dbar : Fin t → AnonymizedDataset Q S) (q : Q) (s : S) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty fun j : Fin t ↦
    (Dbar j).count ((Dbar j).classes.part q) s

lemma postLinkageCount_def {Q S : Type*} [Fintype Q] [DecidableEq Q] {t : ℕ} [NeZero t]
    (Dbar : Fin t → AnonymizedDataset Q S) (q : Q) (s : S) :
    postLinkageCount Dbar q s =
      Finset.univ.inf' Finset.univ_nonempty fun j : Fin t ↦
        (Dbar j).count ((Dbar j).classes.part q) s := by
  rfl

lemma postLinkageCount_le {Q S : Type*} [Fintype Q] [DecidableEq Q] {t : ℕ} [NeZero t]
    (Dbar : Fin t → AnonymizedDataset Q S) (q : Q) (s : S) (j : Fin t) :
    postLinkageCount Dbar q s ≤ (Dbar j).count ((Dbar j).classes.part q) s :=
  Finset.inf'_le _ (Finset.mem_univ j)

@[simp]
lemma le_postLinkageCount_iff {Q S : Type*} [Fintype Q] [DecidableEq Q] {t : ℕ} [NeZero t]
    (Dbar : Fin t → AnonymizedDataset Q S) (q : Q) (s : S) (c : ℕ) :
    c ≤ postLinkageCount Dbar q s ↔
      ∀ j : Fin t, c ≤ (Dbar j).count ((Dbar j).classes.part q) s := by
  rw [postLinkageCount_def, Finset.le_inf'_iff]
  simp

@[simp]
lemma postLinkageCount_pos_iff {Q S : Type*} [Fintype Q] [DecidableEq Q] {t : ℕ} [NeZero t]
    (Dbar : Fin t → AnonymizedDataset Q S) (q : Q) (s : S) :
    0 < postLinkageCount Dbar q s ↔
      ∀ j : Fin t, 0 < (Dbar j).count ((Dbar j).classes.part q) s :=
  le_postLinkageCount_iff Dbar q s 1

/-- Adversarial linkage $\mathcal{L}_{[t]}^{(\mathbf{q})} := \{(s, n_{[t]}^{(\mathbf{q})}(s)) :
n_{[t]}^{(\mathbf{q})}(s) > 0\}$. -/
def linkageSet {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S] {t : ℕ} [NeZero t]
    (Dbar : Fin t → AnonymizedDataset Q S) (q : Q) : Finset (S × ℕ) :=
  (distinctSensAttrs (postLinkageCount Dbar q)).map
    ⟨fun s ↦ (s, postLinkageCount Dbar q s), fun _ _ h ↦ (Prod.mk.inj h).1⟩

lemma linkageSet_def {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S] {t : ℕ} [NeZero t]
    (Dbar : Fin t → AnonymizedDataset Q S) (q : Q) :
    linkageSet Dbar q =
      (distinctSensAttrs (postLinkageCount Dbar q)).map
        ⟨fun s ↦ (s, postLinkageCount Dbar q s), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
  rfl

@[simp]
lemma card_linkageSet {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S] {t : ℕ} [NeZero t]
    (Dbar : Fin t → AnonymizedDataset Q S) (q : Q) :
    (linkageSet Dbar q).card = distinctSensCount (postLinkageCount Dbar q) := by
  rw [linkageSet_def, Finset.card_map, distinctSensCount_def]

/-- Post-linkage equivalence class $\bigcap_{j=1}^t \overline{\mathbf{q}}_j$ containing target
quasi-identifier `q`. -/
def postLinkageClass {Q S : Type*} [Fintype Q] [DecidableEq Q] {t : ℕ} [NeZero t]
    (Dbar : Fin t → AnonymizedDataset Q S) (q : Q) : Finset Q :=
  Finset.univ.inf' Finset.univ_nonempty fun j : Fin t ↦ (Dbar j).classes.part q

lemma postLinkageClass_def {Q S : Type*} [Fintype Q] [DecidableEq Q] {t : ℕ} [NeZero t]
    (Dbar : Fin t → AnonymizedDataset Q S) (q : Q) :
    postLinkageClass Dbar q =
      Finset.univ.inf' Finset.univ_nonempty fun j : Fin t ↦ (Dbar j).classes.part q := by
  rfl

@[simp]
lemma mem_postLinkageClass_iff {Q S : Type*} [Fintype Q] [DecidableEq Q] {t : ℕ} [NeZero t]
    (Dbar : Fin t → AnonymizedDataset Q S) (q x : Q) :
    x ∈ postLinkageClass Dbar q ↔ ∀ j : Fin t, x ∈ (Dbar j).classes.part q := by
  rw [postLinkageClass_def, Finset.mem_inf']
  simp

lemma self_mem_postLinkageClass {Q S : Type*} [Fintype Q] [DecidableEq Q] {t : ℕ} [NeZero t]
    (Dbar : Fin t → AnonymizedDataset Q S) (q : Q) :
    q ∈ postLinkageClass Dbar q := by
  rw [mem_postLinkageClass_iff]
  intro j
  exact ((Dbar j).classes.mem_part_self).mpr (Finset.mem_univ q)

lemma postLinkageClass_nonempty {Q S : Type*} [Fintype Q] [DecidableEq Q] {t : ℕ} [NeZero t]
    (Dbar : Fin t → AnonymizedDataset Q S) (q : Q) :
    (postLinkageClass Dbar q).Nonempty :=
  ⟨q, self_mem_postLinkageClass Dbar q⟩

/-- Number $M_{[t]}^{(\mathbf{q})}$ of distinct sensitive attributes appearing in the target
post-linkage dataset at quasi-identifier `q`. -/
def postLinkageAttrCount {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S] {t : ℕ} [NeZero t]
    (Dbar : Fin t → AnonymizedDataset Q S) (q : Q) : ℕ :=
  distinctSensCount (postLinkageCount Dbar q)

lemma postLinkageAttrCount_def {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S] {t : ℕ}
    [NeZero t] (Dbar : Fin t → AnonymizedDataset Q S) (q : Q) :
    postLinkageAttrCount Dbar q = distinctSensCount (postLinkageCount Dbar q) := by
  rfl

/-- Partition of `Q` isolating a nonempty target subset `c` (and its complement `univ \ c` when
nonempty), used to package the single-equivalence-class target post-linkage dataset
$\overline{\mathcal{D}}_{[t]}^{(\mathbf{q})}$. -/
private def singleTargetPartition {Q : Type*} [Fintype Q] [DecidableEq Q] (c : Finset Q)
    (hc : c.Nonempty) : Finpartition (Finset.univ : Finset Q) :=
  (Finpartition.indiscrete (Finset.Nonempty.ne_empty hc)).extendOfLE (Finset.subset_univ c)

private lemma mem_singleTargetPartition {Q : Type*} [Fintype Q] [DecidableEq Q] {c : Finset Q}
    (hc : c.Nonempty) : c ∈ (singleTargetPartition c hc).parts := by
  unfold singleTargetPartition
  apply (Finpartition.indiscrete (Finset.Nonempty.ne_empty hc)).parts_subset_extendOfLE
    (Finset.subset_univ c)
  simp [Finpartition.indiscrete]

/-- Target post-linkage dataset $\overline{\mathcal{D}}_{[t]}^{(\mathbf{q})}$, carrying
multiplicity `postLinkageCount Dbar q s` on `postLinkageClass Dbar q` and zero elsewhere. -/
def targetPostLinkageDataset {Q S : Type*} [Fintype Q] [DecidableEq Q] {t : ℕ} [NeZero t]
    (Dbar : Fin t → AnonymizedDataset Q S) (q : Q) : AnonymizedDataset Q S where
  classes := singleTargetPartition (postLinkageClass Dbar q) (postLinkageClass_nonempty Dbar q)
  count c s := if c = postLinkageClass Dbar q then postLinkageCount Dbar q s else 0
  count_eq_zero_of_notMem c hc s := by
    split_ifs with h
    · exact False.elim (hc (h ▸ mem_singleTargetPartition (postLinkageClass_nonempty Dbar q)))
    · rfl

@[simp]
lemma targetPostLinkageDataset_count_self {Q S : Type*} [Fintype Q] [DecidableEq Q] {t : ℕ}
    [NeZero t] (Dbar : Fin t → AnonymizedDataset Q S) (q : Q) (s : S) :
    (targetPostLinkageDataset Dbar q).count (postLinkageClass Dbar q) s =
      postLinkageCount Dbar q s := by
  simp [targetPostLinkageDataset]

lemma targetPostLinkageDataset_isLDiverse_iff {Q S : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype S] {t : ℕ} [NeZero t] (Dbar : Fin t → AnonymizedDataset Q S) (q : Q)
    (hpos : ∃ s : S, 0 < postLinkageCount Dbar q s) (l : ℕ) :
    (targetPostLinkageDataset Dbar q).IsLDiverse l ↔
      1 ≤ l ∧ l ≤ postLinkageAttrCount Dbar q := by
  have hcnt :
      (targetPostLinkageDataset Dbar q).count (postLinkageClass Dbar q) =
        postLinkageCount Dbar q := by
    ext s
    exact targetPostLinkageDataset_count_self Dbar q s
  constructor
  · rintro ⟨hl₁, _, hclasses⟩
    have hmem := mem_singleTargetPartition (postLinkageClass_nonempty Dbar q)
    have hsum :
        0 < ∑ s : S, (targetPostLinkageDataset Dbar q).count (postLinkageClass Dbar q) s := by
      rw [hcnt]
      exact (sum_pos_iff_exists_pos _).mpr hpos
    have hle := hclasses (postLinkageClass Dbar q) hmem hsum
    rw [hcnt, ← postLinkageAttrCount_def] at hle
    exact ⟨hl₁, hle⟩
  · rintro ⟨hl₁, hle⟩
    refine ⟨hl₁, hle.trans (distinctSensCount_le_card _), fun c _ hsum ↦ ?_⟩
    by_cases hc : c = postLinkageClass Dbar q
    · subst hc
      rwa [hcnt, ← postLinkageAttrCount_def]
    · have hzero : ∀ s : S, (targetPostLinkageDataset Dbar q).count c s = 0 := by
        intro s
        simp [targetPostLinkageDataset, hc]
      simp [hzero] at hsum

lemma targetPostLinkageDataset_hasExactLDiversity_iff {Q S : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype S] {t : ℕ} [NeZero t] (Dbar : Fin t → AnonymizedDataset Q S) (q : Q)
    (hpos : ∃ s : S, 0 < postLinkageCount Dbar q s) (l : ℕ) :
    (targetPostLinkageDataset Dbar q).HasExactLDiversity l ↔
      l = postLinkageAttrCount Dbar q := by
  have h1 : 1 ≤ postLinkageAttrCount Dbar q :=
    one_le_distinctSensCount_of_sum_pos ((sum_pos_iff_exists_pos _).mpr hpos)
  rw [AnonymizedDataset.hasExactLDiversity_def]
  constructor
  · rintro ⟨hl_mem, hl_max⟩
    have hl_le := ((targetPostLinkageDataset_isLDiverse_iff Dbar q hpos l).mp hl_mem).2
    have hmax_mem : (targetPostLinkageDataset Dbar q).IsLDiverse (postLinkageAttrCount Dbar q) :=
      (targetPostLinkageDataset_isLDiverse_iff Dbar q hpos _).mpr ⟨h1, le_rfl⟩
    exact le_antisymm hl_le (hl_max hmax_mem)
  · rintro rfl
    refine ⟨(targetPostLinkageDataset_isLDiverse_iff Dbar q hpos _).mpr ⟨h1, le_rfl⟩, ?_⟩
    intro l' hl'
    exact ((targetPostLinkageDataset_isLDiverse_iff Dbar q hpos l').mp hl').2

/-- A common user at `(q, s)` guarantees positive post-linkage count at `(q, s)` across any tuple
of generalization partitions. -/
lemma HasCommonUserAt.postLinkageCount_pos {U Q S : Type*} [Fintype Q] [DecidableEq Q]
    {N t : ℕ} [NeZero t] {D : Fin t → RawDataset U Q S N} {u : U} {q : Q} {s : S}
    (h : HasCommonUserAt D u q s) (Qbar : Fin t → Finpartition (Finset.univ : Finset Q)) :
    0 < postLinkageCount (fun j ↦ (D j).anonymize (Qbar j)) q s := by
  rw [postLinkageCount_pos_iff]
  intro j
  have hpart_mem : (Qbar j).part q ∈ (Qbar j).parts :=
    ((Qbar j).part_mem).mpr (Finset.mem_univ q)
  have hq_mem : q ∈ (Qbar j).part q :=
    ((Qbar j).mem_part_self).mpr (Finset.mem_univ q)
  simp only [RawDataset.anonymize_classes]
  rw [RawDataset.anonymize_count_of_mem (D j) hpart_mem]
  exact lt_of_lt_of_le (h.rawCount_pos j)
    (Finset.single_le_sum (f := fun x ↦ rawCount (D j) x s) (fun _ _ ↦ Nat.zero_le _) hq_mem)

/-- Meet partition $\bigwedge_{j \in [t]} \overline{\mathcal{Q}}_j$ of $t$ partitions of `Q`. -/
def meetPartition {Q : Type*} [Fintype Q] [DecidableEq Q] {t : ℕ} [NeZero t]
    (Qbar : Fin t → Finpartition (Finset.univ : Finset Q)) :
    Finpartition (Finset.univ : Finset Q) :=
  Finset.univ.inf' Finset.univ_nonempty Qbar

lemma meetPartition_def {Q : Type*} [Fintype Q] [DecidableEq Q] {t : ℕ} [NeZero t]
    (Qbar : Fin t → Finpartition (Finset.univ : Finset Q)) :
    meetPartition Qbar = Finset.univ.inf' Finset.univ_nonempty Qbar := by
  rfl

@[simp]
lemma meetPartition_const {Q : Type*} [Fintype Q] [DecidableEq Q] {t : ℕ} [NeZero t]
    (P : Finpartition (Finset.univ : Finset Q)) :
    meetPartition (fun _ : Fin t ↦ P) = P := by
  rw [meetPartition_def]
  exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0))
    (Finset.le_inf' _ _ fun _ _ ↦ le_rfl)

lemma part_eq_of_mem_meetPartition {Q : Type*} [Fintype Q] [DecidableEq Q] {t : ℕ} [NeZero t]
    {Qbar : Fin t → Finpartition (Finset.univ : Finset Q)} {c : Finset Q}
    (hc : c ∈ (meetPartition Qbar).parts) {q₁ q₂ : Q} (hq₁ : q₁ ∈ c) (hq₂ : q₂ ∈ c)
    (j : Fin t) : (Qbar j).part q₁ = (Qbar j).part q₂ := by
  have hle : meetPartition Qbar ≤ Qbar j := Finset.inf'_le _ (Finset.mem_univ j)
  obtain ⟨d, hd_mem, hcd⟩ := hle hc
  have h₁ : (Qbar j).part q₁ = d :=
    (Qbar j).eq_of_mem_parts ((Qbar j).part_mem.mpr (Finset.mem_univ q₁)) hd_mem
      ((Qbar j).mem_part_self.mpr (Finset.mem_univ q₁)) (hcd hq₁)
  have h₂ : (Qbar j).part q₂ = d :=
    (Qbar j).eq_of_mem_parts ((Qbar j).part_mem.mpr (Finset.mem_univ q₂)) hd_mem
      ((Qbar j).mem_part_self.mpr (Finset.mem_univ q₂)) (hcd hq₂)
  exact h₁.trans h₂.symm

lemma postLinkageCount_eq_of_same_parts {Q S : Type*} [Fintype Q] [DecidableEq Q] {t : ℕ}
    [NeZero t] (Dbar : Fin t → AnonymizedDataset Q S) {q₁ q₂ : Q}
    (hparts : ∀ j : Fin t, (Dbar j).classes.part q₁ = (Dbar j).classes.part q₂) (s : S) :
    postLinkageCount Dbar q₁ s = postLinkageCount Dbar q₂ s := by
  simp only [postLinkageCount_def, hparts]

/-- Overall post-linkage dataset formed as the union across all $\mathbf{q} \in \mathcal{Q}$ of
the per-class post-linkage datasets over the meet partition of the $t$ anonymized datasets. -/
noncomputable def overallPostLinkage {Q S : Type*} [Fintype Q] [DecidableEq Q] {t : ℕ} [NeZero t]
    (Dbar : Fin t → AnonymizedDataset Q S) : AnonymizedDataset Q S where
  classes := meetPartition fun j ↦ (Dbar j).classes
  count c s :=
    if hc : c ∈ (meetPartition fun j ↦ (Dbar j).classes).parts then
      c.inf' ((meetPartition fun j ↦ (Dbar j).classes).nonempty_of_mem_parts hc)
        (fun q ↦ postLinkageCount Dbar q s)
    else 0
  count_eq_zero_of_notMem c hc s := by simp [hc]

@[simp]
lemma overallPostLinkage_classes {Q S : Type*} [Fintype Q] [DecidableEq Q] {t : ℕ} [NeZero t]
    (Dbar : Fin t → AnonymizedDataset Q S) :
    (overallPostLinkage Dbar).classes = meetPartition fun j ↦ (Dbar j).classes := by
  rfl

lemma overallPostLinkage_count_of_mem {Q S : Type*} [Fintype Q] [DecidableEq Q] {t : ℕ}
    [NeZero t] (Dbar : Fin t → AnonymizedDataset Q S) {c : Finset Q}
    (hc : c ∈ (overallPostLinkage Dbar).classes.parts) {q : Q} (hq : q ∈ c) (s : S) :
    (overallPostLinkage Dbar).count c s = postLinkageCount Dbar q s := by
  have hc' : c ∈ (meetPartition fun j ↦ (Dbar j).classes).parts := hc
  unfold overallPostLinkage
  simp only [hc', ↓reduceDIte]
  apply le_antisymm
  · exact Finset.inf'_le _ hq
  · refine Finset.le_inf' _ _ fun q' hq' ↦ le_of_eq ?_
    exact postLinkageCount_eq_of_same_parts Dbar
      (part_eq_of_mem_meetPartition hc' hq hq') s

/-- Every equivalence class `(overallPostLinkage Dbar).classes.part q` equals the per-target
post-linkage intersection class `postLinkageClass Dbar q`, realizing
$\overline{\mathcal{D}}_{[t]} = \bigcup_{\mathbf{q} \in \mathcal{Q}}
\overline{\mathcal{D}}_{[t]}^{(\mathbf{q})}$. -/
theorem overallPostLinkage_part_eq_postLinkageClass {Q S : Type*} [Fintype Q] [DecidableEq Q]
    {t : ℕ} [NeZero t] (Dbar : Fin t → AnonymizedDataset Q S) (q : Q) :
    (overallPostLinkage Dbar).classes.part q = postLinkageClass Dbar q := by
  rw [overallPostLinkage_classes, meetPartition_def, postLinkageClass_def]
  have hgen : ∀ (s : Finset (Fin t)) (hs : s.Nonempty),
      (s.inf' hs fun j ↦ (Dbar j).classes).part q =
        s.inf' hs fun j ↦ (Dbar j).classes.part q := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton j => simp
    | cons j s hjs hs ih =>
      rw [Finset.inf'_cons hs, Finset.inf'_cons hs, Finpartition.part_inf, ih]
  exact hgen Finset.univ Finset.univ_nonempty

/-- Evaluating `overallPostLinkage Dbar` on the equivalence class of `q` yields
`postLinkageCount Dbar q s`. -/
theorem overallPostLinkage_count_part {Q S : Type*} [Fintype Q] [DecidableEq Q] {t : ℕ}
    [NeZero t] (Dbar : Fin t → AnonymizedDataset Q S) (q : Q) (s : S) :
    (overallPostLinkage Dbar).count ((overallPostLinkage Dbar).classes.part q) s =
      postLinkageCount Dbar q s :=
  overallPostLinkage_count_of_mem Dbar
    ((overallPostLinkage Dbar).classes.part_mem.mpr (Finset.mem_univ q))
    ((overallPostLinkage Dbar).classes.mem_part_self.mpr (Finset.mem_univ q)) s

/-- Evaluating `overallPostLinkage Dbar` on `postLinkageClass Dbar q` yields
`postLinkageCount Dbar q s`. -/
@[simp]
theorem overallPostLinkage_count_postLinkageClass {Q S : Type*} [Fintype Q] [DecidableEq Q]
    {t : ℕ} [NeZero t] (Dbar : Fin t → AnonymizedDataset Q S) (q : Q) (s : S) :
    (overallPostLinkage Dbar).count (postLinkageClass Dbar q) s = postLinkageCount Dbar q s := by
  rw [← overallPostLinkage_part_eq_postLinkageClass]
  exact overallPostLinkage_count_part Dbar q s

end Papers.arxiv_2506_18405
