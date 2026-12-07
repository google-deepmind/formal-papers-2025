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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2506_18405.Defs
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Probabilistic $(\ell,\delta)$-Diversity and Mechanism Definitions

This module defines approximate $(\ell,\delta)$-diversity for distributions over raw,
anonymized, and multi-party collections of datasets, together with the sorted marginal
probabilities $p_1 \ge \dots \ge p_{|\mathcal{S}|}$, aggregated equivalence-class probabilities
$P(\overline{\mathbf{q}}, s)$, admissible partitions, and sample-size parameters of the
central-agency generalization mechanism for `arXiv:2506.18405v2`.

## Main declarations

* `Papers.«arxiv-2506.18405».sortedMarginalTuple`,
  `Papers.«arxiv-2506.18405».sortedMarginalProb`: non-increasing marginal probabilities $p_i$.
* `Papers.«arxiv-2506.18405».classJointProb`, `Papers.«arxiv-2506.18405».heavySensAttrs`:
  equivalence-class mass $P(\overline{\mathbf{q}}, s)$ and heavy-attribute set
  $\mathcal{S}_{\overline{\mathbf{q}}}$.
* `Papers.«arxiv-2506.18405».IsAdmissiblePartition`: admissibility condition
  $|\mathcal{S}_{\overline{\mathbf{q}}}| \ge \ell$ for all $\overline{\mathbf{q}} \in
  \overline{\mathcal{Q}}$.
* `Papers.«arxiv-2506.18405».mechClassBound`, `Papers.«arxiv-2506.18405».mechSampleThreshold`,
  `Papers.«arxiv-2506.18405».mechSampleSize`: parameters $m$ and $N$ of the central-agency
  mechanism.
* `Papers.«arxiv-2506.18405».IsApproxLDiverse`,
  `Papers.«arxiv-2506.18405».HasExactApproxLDiversity`,
  `Papers.«arxiv-2506.18405».IsApproxRawLDiverse`,
  `Papers.«arxiv-2506.18405».IsApproxCollectionLDiverse`: approximate $(\ell,\delta)$-diversity
  predicates.

## Source correspondence

* `approx-anon.tex` (`sec:approx`, `def:l-delta`, `alg:l-delta-div`, `step:1`, `step:2`) in
  `arXiv:2506.18405v2`.
-/

public section

namespace Papers.arxiv_2506_18405

open scoped BigOperators ENNReal

/-- Non-increasing rearrangement $(p_1, \dots, p_{|\mathcal{S}|})$ of the marginal distribution
$P_S$ on `Fin (Fintype.card S)`. -/
noncomputable def sortedMarginalTuple {Q S : Type*} [Fintype S]
    (P : PMF (Q × S)) : Fin (Fintype.card S) → ℝ :=
  let e := Fintype.equivFin S
  let f : Fin (Fintype.card S) → ℝ := fun i ↦ ((P.map Prod.snd) (e.symm i)).toReal
  f ∘ Tuple.sortDesc f

/-- Canonical bijection `Fin (Fintype.card S) ≃ S` ordering `S` in non-increasing order of
marginal probability $P_S(s)$. -/
noncomputable def sortedMarginalEquiv {Q S : Type*} [Fintype S]
    (P : PMF (Q × S)) : Fin (Fintype.card S) ≃ S :=
  let e := Fintype.equivFin S
  let f : Fin (Fintype.card S) → ℝ := fun i ↦ ((P.map Prod.snd) (e.symm i)).toReal
  (Tuple.sortDesc f).trans e.symm

@[simp]
lemma sortedMarginalTuple_apply_eq_equiv {Q S : Type*} [Fintype S]
    (P : PMF (Q × S)) (i : Fin (Fintype.card S)) :
    sortedMarginalTuple P i = ((P.map Prod.snd) (sortedMarginalEquiv P i)).toReal := by
  rfl

lemma sortedMarginalTuple_antitone {Q S : Type*} [Fintype S] (P : PMF (Q × S)) :
    Antitone (sortedMarginalTuple P) := by
  unfold sortedMarginalTuple
  exact Tuple.antitone_sortDesc _

lemma sortedMarginalTuple_eq_of_antitone {Q S : Type*} [Fintype S]
    (P : PMF (Q × S)) (τ : Fin (Fintype.card S) ≃ S)
    (hτ : Antitone (fun i ↦ ((P.map Prod.snd) (τ i)).toReal)) :
    sortedMarginalTuple P = fun i ↦ ((P.map Prod.snd) (τ i)).toReal := by
  let g : Fin (Fintype.card S) → ℝ := sortedMarginalTuple P
  let σ : Equiv.Perm (Fin (Fintype.card S)) := τ.trans (sortedMarginalEquiv P).symm
  have h₁ : g ∘ (1 : Equiv.Perm (Fin (Fintype.card S))) = g := rfl
  have hcomp : (fun i ↦ ((P.map Prod.snd) (τ i)).toReal) = g ∘ σ := by
    ext i
    simp [g, σ, sortedMarginalTuple_apply_eq_equiv]
  have hanti₁ : Antitone (g ∘ (1 : Equiv.Perm (Fin (Fintype.card S)))) :=
    sortedMarginalTuple_antitone P
  have hanti₂ : Antitone (g ∘ σ) := hcomp ▸ hτ
  rw [hcomp, ← h₁]
  exact Tuple.unique_antitone hanti₁ hanti₂

/-- One-indexed $i$-th largest value $p_i$ of $\{P_S(s) : s \in \mathcal{S}\}$ for
$i \in \{1, \dots, |\mathcal{S}|\}$ (and `0` outside that range). -/
noncomputable def sortedMarginalProb {Q S : Type*} [Fintype S]
    (P : PMF (Q × S)) (i : ℕ) : ℝ :=
  if h : 1 ≤ i ∧ i ≤ Fintype.card S then
    sortedMarginalTuple P ⟨i - 1, by omega⟩
  else 0

lemma sortedMarginalProb_def {Q S : Type*} [Fintype S]
    (P : PMF (Q × S)) (i : ℕ) :
    sortedMarginalProb P i =
      if h : 1 ≤ i ∧ i ≤ Fintype.card S then
        sortedMarginalTuple P ⟨i - 1, by omega⟩
      else 0 := by
  rfl

lemma sortedMarginalProb_of_mem {Q S : Type*} [Fintype S]
    (P : PMF (Q × S)) {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ Fintype.card S) :
    sortedMarginalProb P i = sortedMarginalTuple P ⟨i - 1, by omega⟩ := by
  rw [sortedMarginalProb_def]
  simp [hi₁, hi₂]

lemma sortedMarginalProb_nonneg {Q S : Type*} [Fintype S]
    (P : PMF (Q × S)) (i : ℕ) : 0 ≤ sortedMarginalProb P i := by
  rw [sortedMarginalProb_def]
  split_ifs with h
  · rw [sortedMarginalTuple_apply_eq_equiv]
    exact ENNReal.toReal_nonneg
  · exact le_rfl

lemma sortedMarginalProb_antitoneOn {Q S : Type*} [Fintype S]
    (P : PMF (Q × S)) {i j : ℕ} (hi₁ : 1 ≤ i) (hj₂ : j ≤ Fintype.card S) (hij : i ≤ j) :
    sortedMarginalProb P j ≤ sortedMarginalProb P i := by
  rw [sortedMarginalProb_of_mem P (hi₁.trans hij) hj₂,
    sortedMarginalProb_of_mem P hi₁ (hij.trans hj₂)]
  exact sortedMarginalTuple_antitone P (Fin.mk_le_mk.mpr (by omega))

lemma sum_sortedMarginalTuple_eq_one {Q S : Type*} [Fintype S]
    (P : PMF (Q × S)) : ∑ i : Fin (Fintype.card S), sortedMarginalTuple P i = 1 := by
  simp only [sortedMarginalTuple_apply_eq_equiv]
  rw [Equiv.sum_comp (sortedMarginalEquiv P) (fun s ↦ ((P.map Prod.snd) s).toReal)]
  exact PMF.sum_toReal_eq_one (P.map Prod.snd)

/-- Aggregated probability $P(\overline{\mathbf{q}}, s)$ defined by summing $P(\mathbf{q}, s)$
over all $\mathbf{q} \in \overline{\mathbf{q}}$. -/
noncomputable def classJointProb {Q S : Type*}
    (P : PMF (Q × S)) (qbar : Finset Q) (s : S) : ℝ :=
  ∑ q ∈ qbar, (P (q, s)).toReal

lemma classJointProb_def {Q S : Type*}
    (P : PMF (Q × S)) (qbar : Finset Q) (s : S) :
    classJointProb P qbar s = ∑ q ∈ qbar, (P (q, s)).toReal := by
  rfl

@[simp]
lemma classJointProb_empty {Q S : Type*}
    (P : PMF (Q × S)) (s : S) : classJointProb P ∅ s = 0 := by
  simp [classJointProb_def]

@[simp]
lemma classJointProb_univ {Q S : Type*} [Fintype Q]
    (P : PMF (Q × S)) (s : S) :
    classJointProb P Finset.univ s = ((P.map Prod.snd) s).toReal := by
  rw [classJointProb_def, PMF.map_snd_apply_fintype,
    ENNReal.toReal_sum (fun q _ ↦ PMF.apply_ne_top P (q, s))]

lemma classJointProb_nonneg {Q S : Type*}
    (P : PMF (Q × S)) (qbar : Finset Q) (s : S) : 0 ≤ classJointProb P qbar s :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

lemma classJointProb_mono {Q S : Type*}
    (P : PMF (Q × S)) {qbar₁ qbar₂ : Finset Q} (h : qbar₁ ⊆ qbar₂) (s : S) :
    classJointProb P qbar₁ s ≤ classJointProb P qbar₂ s :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ ENNReal.toReal_nonneg

/-- Subset $\mathcal{S}_{\overline{\mathbf{q}}} := \{s \in \mathcal{S} : P(\overline{\mathbf{q}}, s)
\ge p\}$ of sensitive attributes having mass at least `p` on equivalence class `qbar`. -/
noncomputable def heavySensAttrs {Q S : Type*} [Fintype S]
    (P : PMF (Q × S)) (p : ℝ) (qbar : Finset Q) : Finset S :=
  Finset.univ.filter fun s ↦ p ≤ classJointProb P qbar s

lemma heavySensAttrs_def {Q S : Type*} [Fintype S]
    (P : PMF (Q × S)) (p : ℝ) (qbar : Finset Q) :
    heavySensAttrs P p qbar = Finset.univ.filter fun s ↦ p ≤ classJointProb P qbar s := by
  rfl

@[simp]
lemma mem_heavySensAttrs_iff {Q S : Type*} [Fintype S]
    (P : PMF (Q × S)) (p : ℝ) (qbar : Finset Q) (s : S) :
    s ∈ heavySensAttrs P p qbar ↔ p ≤ classJointProb P qbar s := by
  simp [heavySensAttrs_def]

lemma heavySensAttrs_mono {Q S : Type*} [Fintype S]
    (P : PMF (Q × S)) (p : ℝ) {qbar₁ qbar₂ : Finset Q} (h : qbar₁ ⊆ qbar₂) :
    heavySensAttrs P p qbar₁ ⊆ heavySensAttrs P p qbar₂ := by
  intro s hs
  rw [mem_heavySensAttrs_iff] at hs ⊢
  exact hs.trans (classJointProb_mono P h s)

/-- Admissibility condition for an equivalence-class partition $\overline{\mathcal{Q}}$: every
equivalence class $\overline{\mathbf{q}} \in \overline{\mathcal{Q}}$ satisfies
$|\mathcal{S}_{\overline{\mathbf{q}}}| \ge \ell$. -/
def IsAdmissiblePartition {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S]
    (P : PMF (Q × S)) (l : ℕ) (p : ℝ) (Qbar : Finpartition (Finset.univ : Finset Q)) : Prop :=
  ∀ qbar ∈ Qbar.parts, l ≤ (heavySensAttrs P p qbar).card

lemma isAdmissiblePartition_def {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S]
    (P : PMF (Q × S)) (l : ℕ) (p : ℝ) (Qbar : Finpartition (Finset.univ : Finset Q)) :
    IsAdmissiblePartition P l p Qbar =
      ∀ qbar ∈ Qbar.parts, l ≤ (heavySensAttrs P p qbar).card := by
  rfl

@[simp]
lemma isAdmissiblePartition_iff {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S]
    {P : PMF (Q × S)} {l : ℕ} {p : ℝ} {Qbar : Finpartition (Finset.univ : Finset Q)} :
    IsAdmissiblePartition P l p Qbar ↔
      ∀ qbar ∈ Qbar.parts, l ≤ (heavySensAttrs P p qbar).card := by
  rfl

/-- Upper-bound parameter $m := \min\left\{|\mathcal{Q}|, \frac{1}{\ell p},
\frac{\sum_{i=\ell}^{|\mathcal{S}|} p_i}{p}\right\}$ on the number of equivalence classes in the
central-agency mechanism. -/
noncomputable def mechClassBound {Q S : Type*} [Fintype Q] [Fintype S]
    (P : PMF (Q × S)) (l : ℕ) (p : ℝ) : ℝ :=
  min (Fintype.card Q : ℝ)
    (min (1 / ((l : ℝ) * p))
      ((∑ i ∈ Finset.Icc l (Fintype.card S), sortedMarginalProb P i) / p))

lemma mechClassBound_def {Q S : Type*} [Fintype Q] [Fintype S]
    (P : PMF (Q × S)) (l : ℕ) (p : ℝ) :
    mechClassBound P l p =
      min (Fintype.card Q : ℝ)
        (min (1 / ((l : ℝ) * p))
          ((∑ i ∈ Finset.Icc l (Fintype.card S), sortedMarginalProb P i) / p)) := by
  rfl

/-- Sample-size threshold $\frac{\ln(m \ell / \delta)}{\ln(1 / (1 - p))}$ broadcast by the
central agency. -/
noncomputable def mechSampleThreshold {Q S : Type*} [Fintype Q] [Fintype S]
    (P : PMF (Q × S)) (l : ℕ) (p δ : ℝ) : ℝ :=
  Real.log (mechClassBound P l p * l / δ) / Real.log (1 / (1 - p))

lemma mechSampleThreshold_def {Q S : Type*} [Fintype Q] [Fintype S]
    (P : PMF (Q × S)) (l : ℕ) (p δ : ℝ) :
    mechSampleThreshold P l p δ =
      Real.log (mechClassBound P l p * l / δ) / Real.log (1 / (1 - p)) := by
  rfl

/-- Integer sample count $\left\lceil \frac{\ln(m \ell / \delta)}{\ln(1 / (1 - p))} \right\rceil$
realizing the central-agency sample threshold. -/
noncomputable def mechSampleSize {Q S : Type*} [Fintype Q] [Fintype S]
    (P : PMF (Q × S)) (l : ℕ) (p δ : ℝ) : ℕ :=
  Nat.ceil (mechSampleThreshold P l p δ)

lemma mechSampleSize_def {Q S : Type*} [Fintype Q] [Fintype S]
    (P : PMF (Q × S)) (l : ℕ) (p δ : ℝ) :
    mechSampleSize P l p δ = Nat.ceil (mechSampleThreshold P l p δ) := by
  rfl

/-- Approximate $(\ell,\delta)$-diversity for a distribution `μ` over anonymized datasets
(without assuming i.i.d. sampling): the dataset obeys threshold $\ell$-diversity with probability
at least $1 - \delta$ (`δ : ℝ` is left unconstrained in the predicate so linear composition
`(t : ℝ) * δ` remains well-formed for all $t \ge 1$ and $\delta \in (0, 1)$). -/
def IsApproxLDiverse {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S]
    (μ : PMF (AnonymizedDataset Q S)) (l : ℕ) (δ : ℝ) : Prop :=
  1 - δ ≤ (μ.toOuterMeasure {Dbar : AnonymizedDataset Q S | Dbar.IsLDiverse l}).toReal

lemma isApproxLDiverse_def {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S]
    (μ : PMF (AnonymizedDataset Q S)) (l : ℕ) (δ : ℝ) :
    IsApproxLDiverse μ l δ =
      (1 - δ ≤ (μ.toOuterMeasure {Dbar : AnonymizedDataset Q S | Dbar.IsLDiverse l}).toReal) := by
  rfl

@[simp]
lemma isApproxLDiverse_iff {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S]
    {μ : PMF (AnonymizedDataset Q S)} {l : ℕ} {δ : ℝ} :
    IsApproxLDiverse μ l δ ↔
      1 - δ ≤ (μ.toOuterMeasure {Dbar : AnonymizedDataset Q S | Dbar.IsLDiverse l}).toReal := by
  rfl

/-- Literal exact-level counterpart of $(\ell,\delta)$-diversity requiring the realized dataset
to have `HasExactLDiversity` equal to `l` with probability at least $1 - \delta$. -/
def HasExactApproxLDiversity {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S]
    (μ : PMF (AnonymizedDataset Q S)) (l : ℕ) (δ : ℝ) : Prop :=
  1 - δ ≤ (μ.toOuterMeasure {Dbar : AnonymizedDataset Q S | Dbar.HasExactLDiversity l}).toReal

lemma hasExactApproxLDiversity_def {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S]
    (μ : PMF (AnonymizedDataset Q S)) (l : ℕ) (δ : ℝ) :
    HasExactApproxLDiversity μ l δ =
      (1 - δ ≤
        (μ.toOuterMeasure {Dbar : AnonymizedDataset Q S | Dbar.HasExactLDiversity l}).toReal) := by
  rfl

/-- Approximate $(\ell,\delta)$-diversity for a distribution `μ` over raw datasets of size $N$. -/
def IsApproxRawLDiverse {U Q S : Type*} [Fintype S] {N : ℕ}
    (μ : PMF (RawDataset U Q S N)) (l : ℕ) (δ : ℝ) : Prop :=
  1 - δ ≤ (μ.toOuterMeasure {D : RawDataset U Q S N | D.IsLDiverse l}).toReal

lemma isApproxRawLDiverse_def {U Q S : Type*} [Fintype S] {N : ℕ}
    (μ : PMF (RawDataset U Q S N)) (l : ℕ) (δ : ℝ) :
    IsApproxRawLDiverse μ l δ =
      (1 - δ ≤ (μ.toOuterMeasure {D : RawDataset U Q S N | D.IsLDiverse l}).toReal) := by
  rfl

/-- Approximate $(\ell,\delta)$-diversity for a joint distribution over a finite collection of
anonymized datasets: the event that any dataset in the collection fails $\ell$-diversity has
probability at most $\delta$ (equivalently, all datasets obey $\ell$-diversity simultaneously
with probability at least $1 - \delta$). -/
def IsApproxCollectionLDiverse {ι Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S]
    (μ : PMF (ι → AnonymizedDataset Q S)) (l : ℕ) (δ : ℝ) : Prop :=
  1 - δ ≤
    (μ.toOuterMeasure {Dbar : ι → AnonymizedDataset Q S | ∀ i : ι, (Dbar i).IsLDiverse l}).toReal

lemma isApproxCollectionLDiverse_def {ι Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S]
    (μ : PMF (ι → AnonymizedDataset Q S)) (l : ℕ) (δ : ℝ) :
    IsApproxCollectionLDiverse μ l δ =
      (1 - δ ≤
        (μ.toOuterMeasure
          {Dbar : ι → AnonymizedDataset Q S | ∀ i : ι, (Dbar i).IsLDiverse l}).toReal) := by
  rfl

end Papers.arxiv_2506_18405
