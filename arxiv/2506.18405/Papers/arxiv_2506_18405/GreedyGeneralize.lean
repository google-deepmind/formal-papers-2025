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

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.OrdConnected
public import Papers.arxiv_2506_18405.ApproxDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Order.Partition.Finpartition
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Contiguous Quasi-Identifier Generalization and Greedy Optimality

This module formalizes order-contiguous quasi-identifier partitions, equal-block contiguous
partitions, and the greedy contiguous generalization algorithm (`Greedy-Generalize`) for
approximate $(\ell,\delta)$-diversity in `arXiv:2506.18405v2` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2506.18405».IsContiguousPartition`,
  `Papers.«arxiv-2506.18405».eq_Icc_min'_max'_of_ordConnected`: contiguity predicate and interval
  characterization of nonempty order-connected finite subsets.
* `Papers.«arxiv-2506.18405».topLSensAttrs`, `Papers.«arxiv-2506.18405».isAdmissiblePartition_top`,
  `Papers.«arxiv-2506.18405».heavySensAttrs_anti_threshold`,
  `Papers.«arxiv-2506.18405».IsAdmissiblePartition.of_le`: top-$\ell$ marginal attributes,
  admissibility of `⊤`, and threshold antitonicity.
* `Papers.«arxiv-2506.18405».equalBlockPartition`,
  `Papers.«arxiv-2506.18405».equalBlockPartition_spec`: contiguous equal-with-remainder block
  partition along the linear order on `Q`.
* `Papers.«arxiv-2506.18405».greedyGeneralize`,
  `Papers.«arxiv-2506.18405».greedyGeneralize_isContiguous`,
  `Papers.«arxiv-2506.18405».greedyGeneralize_isAdmissible`,
  `Papers.«arxiv-2506.18405».prop_greedy_optimal`,
  `Papers.«arxiv-2506.18405».greedyGeneralize_parts_card_anti`,
  `Papers.«arxiv-2506.18405».exists_classJointProb_threshold_eq_greedyGeneralize`: greedy
  contiguous generalization, optimality, threshold antitonicity, and finite-grid reduction.
* `Papers.«arxiv-2506.18405».literalGreedyRun`,
  `Papers.«arxiv-2506.18405».literalGreedyOuterBound_counterexample`: literal 1-indexed pseudocode
  loop and full-support `Fin 2 × Fin 3` counterexample.

## Source correspondence

* `approx-anon.tex` (`sec:utility`, `alg:greedy`, `prop:greedy`, and the finite-grid threshold
  remark on $p' = P(\overline{\mathbf{q}}, s)$ in `sec:utility`, lines 289–290) in
  `arXiv:2506.18405v2`.
-/

public section

namespace Papers.arxiv_2506_18405

open scoped BigOperators ENNReal

/-! ### Contiguous generalization partitions -/

/-- A generalization partition `Qbar` of a linearly ordered finite quasi-identifier alphabet `Q`
is contiguous if every equivalence class `qbar ∈ Qbar.parts` is order-connected. -/
def IsContiguousPartition {Q : Type*} [Fintype Q] [LinearOrder Q]
    (Qbar : Finpartition (Finset.univ : Finset Q)) : Prop :=
  ∀ qbar ∈ Qbar.parts, (qbar : Set Q).OrdConnected

/-- Definitional expansion of `IsContiguousPartition`. -/
lemma isContiguousPartition_def {Q : Type*} [Fintype Q] [LinearOrder Q]
    (Qbar : Finpartition (Finset.univ : Finset Q)) :
    IsContiguousPartition Qbar = ∀ qbar ∈ Qbar.parts, (qbar : Set Q).OrdConnected := by rfl

/-- Equivalence characterization of `IsContiguousPartition`. -/
@[simp]
lemma isContiguousPartition_iff {Q : Type*} [Fintype Q] [LinearOrder Q]
    {Qbar : Finpartition (Finset.univ : Finset Q)} :
    IsContiguousPartition Qbar ↔ ∀ qbar ∈ Qbar.parts, (qbar : Set Q).OrdConnected := by rfl

/-- The indiscrete single-class partition `⊤` is contiguous. -/
theorem isContiguousPartition_top (Q : Type*) [Fintype Q] [LinearOrder Q] :
    IsContiguousPartition (⊤ : Finpartition (Finset.univ : Finset Q)) := by
  intro qbar hqbar
  obtain rfl := Finset.mem_singleton.mp (Finpartition.parts_top_subset Finset.univ hqbar)
  simpa using Set.ordConnected_univ

/-- The discrete singleton partition `⊥` is contiguous. -/
theorem isContiguousPartition_bot (Q : Type*) [Fintype Q] [LinearOrder Q] :
    IsContiguousPartition (⊥ : Finpartition (Finset.univ : Finset Q)) := by
  intro qbar hqbar; obtain ⟨q, -, rfl⟩ := Finpartition.mem_bot_iff.mp hqbar
  simpa using Set.ordConnected_singleton

/-- Every nonempty order-connected finite subset of a locally finite linear order equals the
closed interval between its minimum and maximum elements. -/
theorem eq_Icc_min'_max'_of_ordConnected {Q : Type*} [LinearOrder Q] [LocallyFiniteOrder Q]
    {qbar : Finset Q} (hne : qbar.Nonempty) (hord : (qbar : Set Q).OrdConnected) :
    qbar = Finset.Icc (qbar.min' hne) (qbar.max' hne) := by
  ext x; rw [Finset.mem_Icc]
  exact ⟨fun hx ↦ ⟨qbar.min'_le x hx, qbar.le_max' x hx⟩,
    fun hx ↦ hord.out (qbar.min'_mem hne) (qbar.max'_mem hne) hx⟩

/-! ### Top-$\ell$ sensitive attributes and threshold monotonicity -/

/-- Canonical subset of `l` sensitive attributes having the largest marginal probabilities under
$P_S$. -/
noncomputable def topLSensAttrs {Q S : Type*} [Fintype S] (P : PMF (Q × S)) (l : ℕ)
    (hl₂ : l ≤ Fintype.card S) : Finset S :=
  Finset.univ.map ((Fin.castLEEmb hl₂).trans (sortedMarginalEquiv P).toEmbedding)

/-- Definitional expansion of `topLSensAttrs`. -/
lemma topLSensAttrs_def {Q S : Type*} [Fintype S] (P : PMF (Q × S)) (l : ℕ)
    (hl₂ : l ≤ Fintype.card S) :
    topLSensAttrs P l hl₂ =
      Finset.univ.map ((Fin.castLEEmb hl₂).trans (sortedMarginalEquiv P).toEmbedding) := by rfl

/-- `topLSensAttrs P l hl₂` has cardinality `l`. -/
@[simp]
lemma card_topLSensAttrs {Q S : Type*} [Fintype S] (P : PMF (Q × S)) (l : ℕ)
    (hl₂ : l ≤ Fintype.card S) : (topLSensAttrs P l hl₂).card = l := by simp [topLSensAttrs_def]

/-- Every attribute in `topLSensAttrs P l hl₂` has marginal probability at least $p_\ell$. -/
lemma sortedMarginalProb_le_of_mem_topLSensAttrs {Q S : Type*} [Fintype S]
    (P : PMF (Q × S)) {l : ℕ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ Fintype.card S) {s : S}
    (hs : s ∈ topLSensAttrs P l hl₂) :
    sortedMarginalProb P l ≤ ((P.map Prod.snd) s).toReal := by
  simp only [topLSensAttrs_def, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Fin.castLEEmb_apply] at hs
  obtain ⟨k, rfl⟩ := hs
  rw [sortedMarginalProb_of_mem P hl₁ hl₂, ← sortedMarginalTuple_apply_eq_equiv]
  exact sortedMarginalTuple_antitone P (Fin.mk_le_mk.mpr (by omega))

private lemma card_heavySensAttrs_univ_ge {Q S : Type*} [Fintype Q] [Fintype S]
    (P : PMF (Q × S)) {l : ℕ} {p : ℝ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ Fintype.card S)
    (hp₁ : p ≤ sortedMarginalProb P l) :
    l ≤ (heavySensAttrs P p (Finset.univ : Finset Q)).card := by
  rw [← card_topLSensAttrs P l hl₂]; refine Finset.card_le_card fun s hs ↦ ?_
  rw [mem_heavySensAttrs_iff, classJointProb_univ]
  exact hp₁.trans (sortedMarginalProb_le_of_mem_topLSensAttrs P hl₁ hl₂ hs)

/-- The indiscrete partition `⊤` is admissible whenever $1 \le \ell \le |\mathcal{S}|$ and
$p \le p_\ell$. -/
theorem isAdmissiblePartition_top {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S]
    (P : PMF (Q × S)) {l : ℕ} {p : ℝ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ Fintype.card S)
    (hp₁ : p ≤ sortedMarginalProb P l) :
    IsAdmissiblePartition P l p (⊤ : Finpartition (Finset.univ : Finset Q)) := by
  rw [isAdmissiblePartition_iff]; intro qbar hqbar
  obtain rfl := Finset.mem_singleton.mp (Finpartition.parts_top_subset Finset.univ hqbar)
  exact card_heavySensAttrs_univ_ge P hl₁ hl₂ hp₁

/-- Lowering the probability threshold from `p₂` to `p₁ ≤ p₂` enlarges `heavySensAttrs`. -/
lemma heavySensAttrs_anti_threshold {Q S : Type*} [Fintype S] (P : PMF (Q × S))
    {p₁ p₂ : ℝ} (hp : p₁ ≤ p₂) (qbar : Finset Q) :
    heavySensAttrs P p₂ qbar ⊆ heavySensAttrs P p₁ qbar := by
  intro s hs; rw [mem_heavySensAttrs_iff] at hs ⊢; exact hp.trans hs

/-- Admissibility at threshold `p₂` implies admissibility at any smaller threshold `p₁ ≤ p₂`. -/
lemma IsAdmissiblePartition.of_le {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S]
    {P : PMF (Q × S)} {l : ℕ} {p₁ p₂ : ℝ} {Qbar : Finpartition (Finset.univ : Finset Q)}
    (hadm : IsAdmissiblePartition P l p₂ Qbar) (hp : p₁ ≤ p₂) :
    IsAdmissiblePartition P l p₁ Qbar := by
  rw [isAdmissiblePartition_iff] at hadm ⊢
  exact fun qbar hqbar ↦
    (hadm qbar hqbar).trans (Finset.card_le_card (heavySensAttrs_anti_threshold P hp qbar))

/-! ### Index-slice and equal-block contiguous partitions -/

private def quasiSlice (Q : Type*) [Fintype Q] [LinearOrder Q] (a b : ℕ) : Finset Q :=
  (Finset.univ.filter fun i : Fin (Fintype.card Q) ↦ a ≤ i.val ∧ i.val < b).map
    (Fintype.orderIsoFinOfCardEq Q rfl).toEquiv.toEmbedding

private lemma mem_quasiSlice_iff {Q : Type*} [Fintype Q] [LinearOrder Q] {a b : ℕ} {q : Q} :
    q ∈ quasiSlice Q a b ↔
      a ≤ ((Fintype.orderIsoFinOfCardEq Q rfl).symm q).val ∧
        ((Fintype.orderIsoFinOfCardEq Q rfl).symm q).val < b := by
  simp only [quasiSlice, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.toEmbedding_apply, OrderIso.coe_toEquiv]
  exact ⟨fun ⟨i, hi, hq⟩ ↦ hq ▸ by simpa using hi,
    fun hq ↦ ⟨(Fintype.orderIsoFinOfCardEq Q rfl).symm q, hq, by simp⟩⟩

private lemma quasiSlice_zero_card (Q : Type*) [Fintype Q] [LinearOrder Q] :
    quasiSlice Q 0 (Fintype.card Q) = Finset.univ := by
  ext q; rw [mem_quasiSlice_iff]; simp [Fin.is_lt]

private lemma quasiSlice_disjoint {Q : Type*} [Fintype Q] [LinearOrder Q] {a₁ b₁ a₂ b₂ : ℕ}
    (h : b₁ ≤ a₂) : Disjoint (quasiSlice Q a₁ b₁) (quasiSlice Q a₂ b₂) := by
  rw [Finset.disjoint_left]; intro q hq₁ hq₂; rw [mem_quasiSlice_iff] at hq₁ hq₂; omega

private lemma quasiSlice_nonempty {Q : Type*} [Fintype Q] [LinearOrder Q] {a b : ℕ}
    (hab : a < b) (hb : b ≤ Fintype.card Q) : (quasiSlice Q a b).Nonempty :=
  ⟨Fintype.orderIsoFinOfCardEq Q rfl ⟨a, lt_of_lt_of_le hab hb⟩,
    mem_quasiSlice_iff.mpr (by simp [hab])⟩

private lemma card_quasiSlice {Q : Type*} [Fintype Q] [LinearOrder Q] {a b : ℕ}
    (hb : b ≤ Fintype.card Q) : (quasiSlice Q a b).card = b - a := by
  simp only [quasiSlice, Finset.card_map]
  rw [show (Finset.univ.filter fun i : Fin (Fintype.card Q) ↦ a ≤ i.val ∧ i.val < b).card =
      (Finset.Ico a b).card from Finset.card_bij (fun i _ ↦ i.val)
    (fun _ hi ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hb⟩,
      by simp [(Finset.mem_Ico.mp hk).1, (Finset.mem_Ico.mp hk).2], rfl⟩), Nat.card_Ico]

private lemma quasiSlice_ordConnected (Q : Type*) [Fintype Q] [LinearOrder Q] (a b : ℕ) :
    (quasiSlice Q a b : Set Q).OrdConnected := ⟨fun x hx z hz y hy ↦ by
  simp only [Finset.mem_coe, mem_quasiSlice_iff] at hx hz ⊢
  let eQ := Fintype.orderIsoFinOfCardEq Q rfl
  exact ⟨hx.1.trans (Fin.le_def.mp (eQ.symm.monotone hy.1)),
    lt_of_le_of_lt (Fin.le_def.mp (eQ.symm.monotone hy.2)) hz.2⟩⟩

private def stepIntervalsAux (M : ℕ) (step : ℕ → ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | fuel + 1, b => if b < M then (b, step b) :: stepIntervalsAux M step fuel (step b) else []

private lemma stepIntervalsAux_ge {M : ℕ} {step : ℕ → ℕ} :
    ∀ fuel {b : ℕ}, M ≤ b → stepIntervalsAux M step fuel b = []
  | 0, _, _ => rfl
  | _ + 1, _, hb => by simp [stepIntervalsAux, not_lt.mpr hb]

private lemma mem_stepIntervalsAux_bounds {M : ℕ} {step : ℕ → ℕ}
    (hstep : ∀ b < M, b < step b ∧ step b ≤ M) :
    ∀ fuel b p, p ∈ stepIntervalsAux M step fuel b → b ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ M
  | 0, _, _, hp => by simp [stepIntervalsAux] at hp
  | fuel + 1, b, p, hp => by
    simp only [stepIntervalsAux] at hp; split_ifs at hp with hb
    · rcases List.mem_cons.mp hp with rfl | htail
      · exact ⟨le_rfl, (hstep b hb).1, (hstep b hb).2⟩
      · have hr := mem_stepIntervalsAux_bounds hstep fuel (step b) p htail
        exact ⟨(le_of_lt (hstep b hb).1).trans hr.1, hr.2⟩
    · simp at hp

private lemma pairwise_map_stepIntervalsAux {Q : Type*} [Fintype Q] [LinearOrder Q]
    {step : ℕ → ℕ} (hstep : ∀ b < Fintype.card Q, b < step b ∧ step b ≤ Fintype.card Q) :
    ∀ fuel b, List.Pairwise (fun s t : Finset Q ↦ Disjoint s t ∧ s ≠ t)
      ((stepIntervalsAux (Fintype.card Q) step fuel b).map fun p ↦ quasiSlice Q p.1 p.2)
  | 0, _ => List.Pairwise.nil
  | fuel + 1, b => by
    simp only [stepIntervalsAux]; split_ifs with hb
    · simp only [List.map_cons, List.pairwise_cons, List.mem_map]
      refine ⟨?_, pairwise_map_stepIntervalsAux hstep fuel (step b)⟩
      rintro _ ⟨q, hq, rfl⟩
      have hd := quasiSlice_disjoint (Q := Q) (a₁ := b) (b₂ := q.2)
        (mem_stepIntervalsAux_bounds hstep fuel (step b) q hq).1
      refine ⟨hd, fun heq ↦ (quasiSlice_nonempty (hstep b hb).1 (hstep b hb).2).ne_empty ?_⟩
      rwa [← heq, disjoint_self, Finset.bot_eq_empty] at hd
    · exact List.Pairwise.nil

private lemma exists_mem_stepIntervalsAux {M : ℕ} {step : ℕ → ℕ}
    (hstep : ∀ b < M, b < step b ∧ step b ≤ M) :
    ∀ fuel b i, b ≤ i → i < M → M - b ≤ fuel →
      ∃ d ∈ stepIntervalsAux M step fuel b, d.1 ≤ i ∧ i < d.2
  | 0, _, _, hbi, hiM, hfuel => by omega
  | fuel + 1, b, i, hbi, hiM, hfuel => by
    have hb : b < M := lt_of_le_of_lt hbi hiM
    simp only [stepIntervalsAux, hb, ↓reduceIte, List.mem_cons]
    by_cases his : i < step b
    · exact ⟨(b, step b), Or.inl rfl, hbi, his⟩
    · have hlt := (hstep b hb).1
      obtain ⟨d, hd, hdi⟩ := exists_mem_stepIntervalsAux hstep fuel (step b) i
        (not_lt.mp his) hiM (by omega)
      exact ⟨d, Or.inr hd, hdi⟩

private lemma pairwise_forall_ne {α : Type*} {R : α → α → Prop} (hsym : ∀ a b, R a b → R b a) :
    ∀ {L : List α}, L.Pairwise R → ∀ a ∈ L, ∀ b ∈ L, a ≠ b → R a b
  | [], _, _, ha, _, _, _ => by simp at ha
  | _ :: _, hpw, a, ha, b, hb, hne => by
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact False.elim (hne rfl)
    · exact hhead b hb'
    · exact hsym b a (hhead a ha')
    · exact pairwise_forall_ne hsym htail a ha' b hb' hne

private def stepPartition {Q : Type*} [Fintype Q] [LinearOrder Q] (step : ℕ → ℕ)
    (hstep : ∀ b < Fintype.card Q, b < step b ∧ step b ≤ Fintype.card Q) :
    Finpartition (Finset.univ : Finset Q) where
  parts := ((stepIntervalsAux (Fintype.card Q) step (Fintype.card Q) 0).map
    fun p ↦ quasiSlice Q p.1 p.2).toFinset
  supIndep := by
    refine Set.PairwiseDisjoint.supIndep fun s hs t ht hne ↦ ?_
    simp only [Finset.mem_coe, List.mem_toFinset] at hs ht
    exact pairwise_forall_ne (fun _ _ hd ↦ Disjoint.symm hd)
      ((pairwise_map_stepIntervalsAux hstep (Fintype.card Q) 0).imp fun h ↦ h.1) s hs t ht hne
  sup_parts := by
    ext q; simp only [Finset.mem_sup, id_eq, List.mem_toFinset, List.mem_map, Finset.mem_univ,
      iff_true]
    let idx := (Fintype.orderIsoFinOfCardEq Q rfl).symm q
    obtain ⟨d, hd, hdi⟩ := exists_mem_stepIntervalsAux hstep (Fintype.card Q) 0 idx.val
      (Nat.zero_le _) idx.isLt (by omega)
    exact ⟨quasiSlice Q d.1 d.2, ⟨d, hd, rfl⟩, mem_quasiSlice_iff.mpr hdi⟩
  bot_notMem := by
    rw [Finset.bot_eq_empty, List.mem_toFinset, List.mem_map]; rintro ⟨d, hd, heq⟩
    have hbd := mem_stepIntervalsAux_bounds hstep (Fintype.card Q) 0 d hd
    exact (quasiSlice_nonempty hbd.2.1 hbd.2.2).ne_empty heq

private lemma card_parts_stepPartition {Q : Type*} [Fintype Q] [LinearOrder Q] (step : ℕ → ℕ)
    (hstep : ∀ b < Fintype.card Q, b < step b ∧ step b ≤ Fintype.card Q) :
    (stepPartition (Q := Q) step hstep).parts.card =
      (stepIntervalsAux (Fintype.card Q) step (Fintype.card Q) 0).length := by
  dsimp [stepPartition]
  rw [List.toFinset_card_of_nodup
    ((pairwise_map_stepIntervalsAux hstep (Fintype.card Q) 0).imp fun h ↦ h.2), List.length_map]

private lemma isContiguous_stepPartition {Q : Type*} [Fintype Q] [LinearOrder Q] (step : ℕ → ℕ)
    (hstep : ∀ b < Fintype.card Q, b < step b ∧ step b ≤ Fintype.card Q) :
    IsContiguousPartition (stepPartition (Q := Q) step hstep) := by
  intro qbar hqbar; simp only [stepPartition, List.mem_toFinset, List.mem_map] at hqbar
  obtain ⟨d, -, rfl⟩ := hqbar; exact quasiSlice_ordConnected Q d.1 d.2

private def blockStep (M T b : ℕ) : ℕ := if b + 2 * T ≤ M then b + T else M

private lemma blockStep_bounds {M T : ℕ} (hT₁ : 1 ≤ T) :
    ∀ b < M, b < blockStep M T b ∧ blockStep M T b ≤ M := by
  intro b hb; dsimp [blockStep]; split_ifs <;> omega

private lemma stepIntervalsAux_blockStep_spec {M T : ℕ} (hT₁ : 1 ≤ T) :
    ∀ r fuel b, 1 ≤ r → b + r * T ≤ M → M < b + (r + 1) * T → M - b ≤ fuel →
      (stepIntervalsAux M (blockStep M T) fuel b).length = r ∧
        ∀ d ∈ stepIntervalsAux M (blockStep M T) fuel b,
          T ≤ d.2 - d.1 ∧ (M = b + r * T → d.2 - d.1 = T)
  | 0, _, _, hr, _, _, _ => by omega
  | 1, 0, _, _, _, _, _ => by omega
  | 1, fuel + 1, b, _, hle, hlt, _ => by
    simp only [stepIntervalsAux, show b < M by omega, ↓reduceIte, blockStep,
      show ¬ (b + 2 * T ≤ M) by omega, stepIntervalsAux_ge fuel le_rfl,
      List.length_singleton, true_and, List.mem_singleton]
    rintro d rfl; omega
  | r + 2, 0, _, _, _, _, _ => by
    have := Nat.mul_le_mul_right T (show 2 ≤ r + 2 by omega); omega
  | r + 2, fuel + 1, b, _, hle, hlt, _ => by
    have h2 := Nat.mul_le_mul_right T (show 2 ≤ r + 2 by omega)
    have hrec := stepIntervalsAux_blockStep_spec hT₁ (r + 1) fuel (b + T) (by omega)
      (by calc (b + T) + (r + 1) * T = b + (r + 2) * T := by ring
            _ ≤ M := hle)
      (by calc M < b + (r + 3) * T := hlt
            _ = (b + T) + (r + 2) * T := by ring) (by omega)
    simp only [stepIntervalsAux, show b < M by omega, ↓reduceIte, blockStep,
      show b + 2 * T ≤ M by omega, List.length_cons, hrec.1]
    refine ⟨trivial, fun d hd ↦ ?_⟩
    rcases List.mem_cons.mp hd with rfl | htail
    · exact ⟨by omega, fun _ ↦ by omega⟩
    · refine ⟨(hrec.2 d htail).1, fun hMeq ↦ (hrec.2 d htail).2 ?_⟩
      calc M = b + (r + 2) * T := hMeq
        _ = (b + T) + (r + 1) * T := by ring

/-- Contiguous equal-with-remainder block partition of `Q` along its linear order with base block
size `T ≥ 1`, merging any trailing remainder of size `< T` into the final block. -/
def equalBlockPartition (Q : Type*) [Fintype Q] [LinearOrder Q] (T : ℕ) (hT₁ : 1 ≤ T) :
    Finpartition (Finset.univ : Finset Q) :=
  stepPartition (blockStep (Fintype.card Q) T) (blockStep_bounds hT₁)

/-- For `1 ≤ T ≤ Fintype.card Q`, `equalBlockPartition Q T hT₁` is contiguous, has
`Fintype.card Q / T` classes, and every class has cardinality `≥ T` (`= T` when `T ∣ |Q|`). -/
theorem equalBlockPartition_spec {Q : Type*} [Fintype Q] [LinearOrder Q] {T : ℕ}
    (hT₁ : 1 ≤ T) (hTM : T ≤ Fintype.card Q) :
    IsContiguousPartition (equalBlockPartition Q T hT₁) ∧
      (equalBlockPartition Q T hT₁).parts.card = Fintype.card Q / T ∧
      ∀ qbar ∈ (equalBlockPartition Q T hT₁).parts,
        T ≤ qbar.card ∧ (Fintype.card Q = (Fintype.card Q / T) * T → qbar.card = T) := by
  have hdm := Nat.div_add_mod (Fintype.card Q) T
  have hmod := Nat.mod_lt (Fintype.card Q) hT₁
  have hlt : Fintype.card Q < 0 + (Fintype.card Q / T + 1) * T := by
    calc Fintype.card Q = T * (Fintype.card Q / T) + Fintype.card Q % T := hdm.symm
      _ < T * (Fintype.card Q / T) + T := by omega
      _ = 0 + (Fintype.card Q / T + 1) * T := by ring
  have hspec := stepIntervalsAux_blockStep_spec hT₁ (Fintype.card Q / T) (Fintype.card Q) 0
    (Nat.div_pos hTM hT₁) (by simpa using Nat.div_mul_le_self (Fintype.card Q) T) hlt le_rfl
  refine ⟨isContiguous_stepPartition _ _, ?_, fun qbar hqbar ↦ ?_⟩
  · dsimp [equalBlockPartition]; rw [card_parts_stepPartition]; exact hspec.1
  · simp only [equalBlockPartition, stepPartition, List.mem_toFinset, List.mem_map] at hqbar
    obtain ⟨d, hd, rfl⟩ := hqbar
    rw [card_quasiSlice (mem_stepIntervalsAux_bounds (blockStep_bounds hT₁) _ 0 d hd).2.2]
    exact ⟨(hspec.2 d hd).1, fun hMeq ↦ (hspec.2 d hd).2 (by simpa using hMeq)⟩

/-! ### Greedy contiguous generalization and optimality -/

private def IsValidGreedyEnd {Q : Type*} [Fintype Q] [LinearOrder Q] (count : Finset Q → ℕ)
    (l b e : ℕ) : Prop := b < e ∧ e ≤ Fintype.card Q ∧ l ≤ count (quasiSlice Q b e)

private noncomputable def greedyMinEnd {Q : Type*} [Fintype Q] [LinearOrder Q]
    (count : Finset Q → ℕ) (l : ℕ) {b : ℕ} (hb : b < Fintype.card Q)
    (hinv : l ≤ count (quasiSlice Q b (Fintype.card Q))) : ℕ :=
  @Nat.find (IsValidGreedyEnd count l b) (Classical.decPred _) ⟨Fintype.card Q, hb, le_rfl, hinv⟩

private lemma greedyMinEnd_spec {Q : Type*} [Fintype Q] [LinearOrder Q] (count : Finset Q → ℕ)
    (l : ℕ) {b : ℕ} (hb : b < Fintype.card Q)
    (hinv : l ≤ count (quasiSlice Q b (Fintype.card Q))) :
    IsValidGreedyEnd count l b (greedyMinEnd count l hb hinv) :=
  @Nat.find_spec (IsValidGreedyEnd count l b) (Classical.decPred _) ⟨_, hb, le_rfl, hinv⟩

private lemma greedyMinEnd_le {Q : Type*} [Fintype Q] [LinearOrder Q] (count : Finset Q → ℕ)
    (l : ℕ) {b e' : ℕ} (hb : b < Fintype.card Q)
    (hinv : l ≤ count (quasiSlice Q b (Fintype.card Q)))
    (he' : IsValidGreedyEnd count l b e') : greedyMinEnd count l hb hinv ≤ e' :=
  @Nat.find_min' (IsValidGreedyEnd count l b) (Classical.decPred _) ⟨_, hb, le_rfl, hinv⟩ e' he'

private noncomputable def greedyStep {Q : Type*} [Fintype Q] [LinearOrder Q]
    (count : Finset Q → ℕ) (l b : ℕ) : ℕ :=
  if h : b < Fintype.card Q ∧ l ≤ count (quasiSlice Q b (Fintype.card Q)) then
    let e := greedyMinEnd count l h.1 h.2
    if l ≤ count (quasiSlice Q e (Fintype.card Q)) then e else Fintype.card Q
  else Fintype.card Q

private lemma greedyStep_bounds {Q : Type*} [Fintype Q] [LinearOrder Q] (count : Finset Q → ℕ)
    (l : ℕ) :
    ∀ b < Fintype.card Q, b < greedyStep count l b ∧ greedyStep count l b ≤ Fintype.card Q := by
  intro b hb; dsimp [greedyStep]; split_ifs with h
  · exact ⟨(greedyMinEnd_spec count l h.1 h.2).1, (greedyMinEnd_spec count l h.1 h.2).2.1⟩
  · exact ⟨hb, le_rfl⟩
  · exact ⟨hb, le_rfl⟩

private lemma greedyStep_admissible {Q : Type*} [Fintype Q] [LinearOrder Q]
    (count : Finset Q → ℕ) {l : ℕ} :
    ∀ fuel b, (b < Fintype.card Q → l ≤ count (quasiSlice Q b (Fintype.card Q))) →
      ∀ d ∈ stepIntervalsAux (Fintype.card Q) (greedyStep count l) fuel b,
        l ≤ count (quasiSlice Q d.1 d.2)
  | 0, _, _, _, hd => by simp [stepIntervalsAux] at hd
  | fuel + 1, b, hinv, d, hd => by
    simp only [stepIntervalsAux] at hd; split_ifs at hd with hb
    · have hinvb := hinv hb
      have hstep_eq : greedyStep count l b =
          if l ≤ count (quasiSlice Q (greedyMinEnd count l hb hinvb) (Fintype.card Q)) then
            greedyMinEnd count l hb hinvb else Fintype.card Q := by
        simp only [greedyStep, hb, hinvb, and_self, ↓reduceDIte]
      rcases List.mem_cons.mp hd with rfl | htail
      · rw [hstep_eq]; split_ifs with hrem
        · exact (greedyMinEnd_spec count l hb hinvb).2.2
        · exact hinvb
      · refine greedyStep_admissible count fuel (greedyStep count l b) ?_ d htail
        intro hnext; rw [hstep_eq] at hnext ⊢; split_ifs at hnext ⊢ with hrem
        · exact hrem
        · exact False.elim ((lt_irrefl _) hnext)
    · simp at hd

/-- Greedy contiguous generalization algorithm partitioning `Q` along its linear order by
iteratively selecting the minimal right endpoint whose interval contains at least `l` sensitive
attributes of probability mass `≥ p`, merging any `< l`-attribute suffix into the final class. -/
noncomputable def greedyGeneralize {Q S : Type*} [Fintype Q] [LinearOrder Q]
    [Fintype S] (P : PMF (Q × S)) (l : ℕ) (p : ℝ) : Finpartition (Finset.univ : Finset Q) :=
  stepPartition (greedyStep (fun qbar ↦ (heavySensAttrs P p qbar).card) l)
    (greedyStep_bounds (fun qbar ↦ (heavySensAttrs P p qbar).card) l)

/-- `greedyGeneralize` constructs a contiguous generalization partition. -/
theorem greedyGeneralize_isContiguous {Q S : Type*} [Fintype Q] [LinearOrder Q]
    [Fintype S] (P : PMF (Q × S)) (l : ℕ) (p : ℝ) :
    IsContiguousPartition (greedyGeneralize P l p) :=
  isContiguous_stepPartition (Q := Q) _ _

/-- `greedyGeneralize` constructs an admissible generalization partition whenever
$1 \le \ell \le |\mathcal{S}|$ and $p \le p_\ell$. -/
theorem greedyGeneralize_isAdmissible {Q S : Type*} [Fintype Q] [LinearOrder Q]
    [Fintype S] (P : PMF (Q × S)) (l : ℕ) (p : ℝ) (hl₁ : 1 ≤ l) (hl₂ : l ≤ Fintype.card S)
    (hp₁ : p ≤ sortedMarginalProb P l) :
    IsAdmissiblePartition P l p (greedyGeneralize P l p) := by
  rw [isAdmissiblePartition_iff]; intro qbar hqbar
  simp only [greedyGeneralize, stepPartition, List.mem_toFinset, List.mem_map] at hqbar
  obtain ⟨d, hd, rfl⟩ := hqbar
  refine greedyStep_admissible (fun qbar ↦ (heavySensAttrs P p qbar).card)
    (Fintype.card Q) 0 ?_ d hd
  intro _; rw [quasiSlice_zero_card]; exact card_heavySensAttrs_univ_ge P hl₁ hl₂ hp₁

private def remParts {Q : Type*} [Fintype Q] [LinearOrder Q]
    (Qbar' : Finpartition (Finset.univ : Finset Q)) (b : ℕ) : Finset (Finset Q) :=
  Qbar'.parts.filter fun c ↦ c ⊆ quasiSlice Q b (Fintype.card Q)

private lemma exited_remParts_absurd {Q S : Type*} [Fintype Q] [LinearOrder Q] [Fintype S]
    (P : PMF (Q × S)) {l : ℕ} {p : ℝ} {Qbar' : Finpartition (Finset.univ : Finset Q)}
    (hadm : IsAdmissiblePartition P l p Qbar') (hcont : IsContiguousPartition Qbar')
    {b : ℕ} (hb : b < Fintype.card Q)
    (hinv : l ≤ (heavySensAttrs P p (quasiSlice Q b (Fintype.card Q))).card)
    {c₁ c₂ : Finset Q} (hc₁ : c₁ ∈ Qbar'.parts) (hc₂ : c₂ ∈ Qbar'.parts) (hne : c₁ ≠ c₂)
    (hb₁ : c₁ ⊆ quasiSlice Q b (Fintype.card Q)) (hb₂ : c₂ ⊆ quasiSlice Q b (Fintype.card Q))
    (hne₂ : ¬ (c₂ ⊆ quasiSlice Q
      (greedyMinEnd (fun q ↦ (heavySensAttrs P p q).card) l hb hinv) (Fintype.card Q)))
    (hmax : c₁.max' (Qbar'.nonempty_of_mem_parts hc₁) ≤
      c₂.max' (Qbar'.nonempty_of_mem_parts hc₂)) : False := by
  let cnt : Finset Q → ℕ := fun q ↦ (heavySensAttrs P p q).card
  let e := greedyMinEnd cnt l hb hinv
  let eQ := Fintype.orderIsoFinOfCardEq Q rfl
  let u₁ := c₁.max' (Qbar'.nonempty_of_mem_parts hc₁)
  obtain ⟨x₂, hx₂, hx₂_not⟩ := Finset.not_subset.mp hne₂
  have hx₂_b := mem_quasiSlice_iff.mp (hb₂ hx₂)
  have hx₂_lt : (eQ.symm x₂).val < e := by
    rw [mem_quasiSlice_iff] at hx₂_not; dsimp only [eQ, e, cnt] at hx₂_not ⊢; omega
  have hu₁_lt : u₁ < x₂ := by_contra fun hge ↦
    hne (Qbar'.eq_of_mem_parts hc₁ hc₂ (c₁.max'_mem _)
      ((hcont c₂ hc₂).out hx₂ (c₂.max'_mem _) ⟨not_lt.mp hge, hmax⟩))
  have hidx_lt : (eQ.symm u₁).val < (eQ.symm x₂).val := Fin.lt_def.mp (eQ.symm.strictMono hu₁_lt)
  have hb_u₁ : b ≤ (eQ.symm u₁).val := (mem_quasiSlice_iff.mp (hb₁ (c₁.max'_mem _))).1
  have hc₁_sub : c₁ ⊆ quasiSlice Q b ((eQ.symm u₁).val + 1) := fun y hy ↦
    mem_quasiSlice_iff.mpr ⟨(mem_quasiSlice_iff.mp (hb₁ hy)).1,
      Nat.lt_succ_of_le (Fin.le_def.mp (eQ.symm.monotone (c₁.le_max' y hy)))⟩
  have he_le : e ≤ (eQ.symm u₁).val + 1 := greedyMinEnd_le cnt l hb hinv
    ⟨by omega, Nat.succ_le_of_lt (eQ.symm u₁).isLt,
      (isAdmissiblePartition_iff.mp hadm c₁ hc₁).trans
        (Finset.card_le_card (heavySensAttrs_mono P p hc₁_sub))⟩
  omega

private lemma remParts_eq_empty_of_ge {Q : Type*} [Fintype Q] [LinearOrder Q]
    (Qbar' : Finpartition (Finset.univ : Finset Q)) {b : ℕ} (hb : Fintype.card Q ≤ b) :
    remParts Qbar' b = ∅ := by
  ext c; simp only [remParts, Finset.mem_filter, Finset.notMem_empty, iff_false]
  rintro ⟨hc, hsub⟩; obtain ⟨x, hx⟩ := Qbar'.nonempty_of_mem_parts hc
  have hx' := mem_quasiSlice_iff.mp (hsub hx); omega

private lemma card_remParts_le_greedy {Q S : Type*} [Fintype Q] [LinearOrder Q] [Fintype S]
    (P : PMF (Q × S)) {l : ℕ} {p : ℝ} {Qbar' : Finpartition (Finset.univ : Finset Q)}
    (hadm : IsAdmissiblePartition P l p Qbar') (hcont : IsContiguousPartition Qbar') :
    ∀ fuel b, Fintype.card Q - b ≤ fuel →
      (b < Fintype.card Q → l ≤ (heavySensAttrs P p (quasiSlice Q b (Fintype.card Q))).card) →
      (remParts Qbar' b).card ≤
        (stepIntervalsAux (Fintype.card Q)
          (greedyStep (fun q ↦ (heavySensAttrs P p q).card) l) fuel b).length
  | 0, b, hfuel, _ => by rw [remParts_eq_empty_of_ge Qbar' (by omega)]; simp
  | fuel + 1, b, hfuel, hinv => by
    by_cases hb : b < Fintype.card Q
    · let cnt : Finset Q → ℕ := fun q ↦ (heavySensAttrs P p q).card
      let e := greedyMinEnd cnt l hb (hinv hb)
      let D := (remParts Qbar' b).filter fun c ↦ ¬ (c ⊆ quasiSlice Q e (Fintype.card Q))
      have hD : D.card ≤ 1 := Finset.card_le_one.mpr fun c₁ hc₁ c₂ hc₂ ↦ by
        by_contra hne; simp only [D, remParts, Finset.mem_filter] at hc₁ hc₂
        rcases le_total (c₁.max' (Qbar'.nonempty_of_mem_parts hc₁.1.1))
            (c₂.max' (Qbar'.nonempty_of_mem_parts hc₂.1.1)) with hle | hle
        · exact exited_remParts_absurd P hadm hcont hb (hinv hb) hc₁.1.1 hc₂.1.1 hne
            hc₁.1.2 hc₂.1.2 hc₂.2 hle
        · exact exited_remParts_absurd P hadm hcont hb (hinv hb) hc₂.1.1 hc₁.1.1 (Ne.symm hne)
            hc₂.1.2 hc₁.1.2 hc₁.2 hle
      simp only [stepIntervalsAux, hb, ↓reduceIte, List.length_cons]
      have hstep_eq : greedyStep cnt l b =
          if l ≤ cnt (quasiSlice Q e (Fintype.card Q)) then e else Fintype.card Q := by
        simp only [greedyStep, cnt, e, hb, hinv hb, and_self, ↓reduceDIte]
      rw [hstep_eq]; split_ifs with hrem
      · have hsub : remParts Qbar' b ⊆ D ∪ remParts Qbar' e := fun c hc ↦ by
          by_cases hce : c ⊆ quasiSlice Q e (Fintype.card Q)
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1, hce⟩)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hc, hce⟩)
        have he_gt := (greedyMinEnd_spec cnt l hb (hinv hb)).1
        have hrec := card_remParts_le_greedy P hadm hcont fuel e (by omega) fun _ ↦ hrem
        calc (remParts Qbar' b).card ≤ (D ∪ remParts Qbar' e).card := Finset.card_le_card hsub
          _ ≤ D.card + (remParts Qbar' e).card := Finset.card_union_le _ _
          _ ≤ (stepIntervalsAux (Fintype.card Q) (greedyStep cnt l) fuel e).length + 1 := by
            dsimp only [cnt] at hrec ⊢; omega
      · rw [stepIntervalsAux_ge fuel le_rfl]
        have hsub : remParts Qbar' b ⊆ D := fun c hc ↦ Finset.mem_filter.mpr ⟨hc, fun hce ↦
          hrem ((isAdmissiblePartition_iff.mp hadm c (Finset.mem_filter.mp hc).1).trans
            (Finset.card_le_card (heavySensAttrs_mono P p hce)))⟩
        exact (Finset.card_le_card hsub).trans hD
    · simp [remParts_eq_empty_of_ge Qbar' (not_lt.mp hb)]

/-- `greedyGeneralize` maximizes the number of equivalence classes among all admissible,
contiguous generalization partitions of `Q`. -/
theorem prop_greedy_optimal {Q S : Type*} [Fintype Q] [LinearOrder Q]
    [Fintype S] (P : PMF (Q × S)) (l : ℕ) (p : ℝ) (hl₁ : 1 ≤ l) (hl₂ : l ≤ Fintype.card S)
    (hp₁ : p ≤ sortedMarginalProb P l) (Qbar' : Finpartition (Finset.univ : Finset Q))
    (hadm : IsAdmissiblePartition P l p Qbar') (hcont : IsContiguousPartition Qbar') :
    Qbar'.parts.card ≤ (greedyGeneralize P l p).parts.card := by
  have h0 : remParts Qbar' 0 = Qbar'.parts := by ext c; simp [remParts, quasiSlice_zero_card]
  rw [← h0, greedyGeneralize, card_parts_stepPartition]
  refine card_remParts_le_greedy P hadm hcont (Fintype.card Q) 0 le_rfl fun _ ↦ ?_
  rw [quasiSlice_zero_card]; exact card_heavySensAttrs_univ_ge P hl₁ hl₂ hp₁

/-- Decreasing the probability threshold from `p₂` to `p₁ ≤ p₂` weakly increases the optimal
number of contiguous equivalence classes returned by `greedyGeneralize`. -/
theorem greedyGeneralize_parts_card_anti {Q S : Type*} [Fintype Q] [LinearOrder Q]
    [Fintype S] (P : PMF (Q × S)) (l : ℕ) {p₁ p₂ : ℝ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ Fintype.card S)
    (hp₁₂ : p₁ ≤ p₂) (hp₂ : p₂ ≤ sortedMarginalProb P l) :
    (greedyGeneralize P l p₂).parts.card ≤ (greedyGeneralize P l p₁).parts.card :=
  prop_greedy_optimal P l p₁ hl₁ hl₂ (hp₁₂.trans hp₂) (greedyGeneralize P l p₂)
    ((greedyGeneralize_isAdmissible P l p₂ hl₁ hl₂ hp₂).of_le hp₁₂)
    (greedyGeneralize_isContiguous P l p₂)

/-- Finite-grid threshold reduction: for any threshold $p \in (0, p_\ell]$, there exist
$\overline{\mathbf{q}} \subseteq \mathcal{Q}$ and $s \in \mathcal{S}$ such that
$p' = P(\overline{\mathbf{q}}, s) \in [p, p_\ell]$ induces the identical admissibility predicate
and the identical `greedyGeneralize` partition as `p`. -/
theorem exists_classJointProb_threshold_eq_greedyGeneralize {Q S : Type*} [Fintype Q]
    [LinearOrder Q] [Fintype S] (P : PMF (Q × S)) (l : ℕ) (p : ℝ)
    (hl₁ : 1 ≤ l) (hl₂ : l ≤ Fintype.card S) (hp₀ : 0 < p) (hp₁ : p ≤ sortedMarginalProb P l) :
    ∃ (qbar₀ : Finset Q) (s₀ : S),
      let p' := classJointProb P qbar₀ s₀
      0 < p' ∧ p' ≤ sortedMarginalProb P l ∧ p ≤ p' ∧
        (∀ Qbar : Finpartition (Finset.univ : Finset Q),
          IsAdmissiblePartition P l p' Qbar ↔ IsAdmissiblePartition P l p Qbar) ∧
        greedyGeneralize P l p' = greedyGeneralize P l p := by
  let sl : S := sortedMarginalEquiv P ⟨l - 1, by omega⟩
  let cand : Finset (Finset Q × S) := Finset.univ.filter fun qs ↦ p ≤ classJointProb P qs.1 qs.2
  have hsl_eq : classJointProb P Finset.univ sl = sortedMarginalProb P l := by
    rw [classJointProb_univ, ← sortedMarginalTuple_apply_eq_equiv,
      sortedMarginalProb_of_mem P hl₁ hl₂]
  have hsl_mem : (Finset.univ, sl) ∈ cand :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsl_eq ▸ hp₁⟩
  obtain ⟨⟨qbar₀, s₀⟩, hmem₀, hmin₀⟩ :=
    Finset.exists_min_image cand (fun qs ↦ classJointProb P qs.1 qs.2) ⟨_, hsl_mem⟩
  have hp_le : p ≤ classJointProb P qbar₀ s₀ := (Finset.mem_filter.mp hmem₀).2
  have hp'_le : classJointProb P qbar₀ s₀ ≤ sortedMarginalProb P l :=
    hsl_eq ▸ hmin₀ (Finset.univ, sl) hsl_mem
  have hheavy : heavySensAttrs P (classJointProb P qbar₀ s₀) = heavySensAttrs P p := by
    ext qbar s; simp only [mem_heavySensAttrs_iff]
    exact ⟨hp_le.trans, fun h ↦ hmin₀ (qbar, s) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
  exact ⟨qbar₀, s₀, lt_of_lt_of_le hp₀ hp_le, hp'_le, hp_le,
    fun Qbar ↦ by simp only [isAdmissiblePartition_iff, hheavy],
    by dsimp only [greedyGeneralize]; simp_rw [hheavy]⟩

/-! ### Literal greedy pseudocode loop and outer-bound counterexample -/

/-- Inner `while |S_{qbar_j}| < l` loop of the literal 1-indexed greedy pseudocode. -/
noncomputable def literalGreedyInner {Q S : Type*} [Fintype Q] [LinearOrder Q] [Fintype S]
    (P : PMF (Q × S)) (l : ℕ) (p : ℝ) (j i : ℕ) (classes : ℕ → Finset Q) :
    ℕ × (ℕ → Finset Q) :=
  if hi : 1 ≤ i ∧ i ≤ Fintype.card Q then
    if (heavySensAttrs P p (classes j)).card < l then
      let qi := Fintype.orderIsoFinOfCardEq Q rfl ⟨i - 1, by omega⟩
      let classes' := Function.update classes j (insert qi (classes j))
      if i + 1 = Fintype.card Q + 1 then (i + 1, classes')
      else literalGreedyInner P l p j (i + 1) classes'
    else (i, classes)
  else (i, classes)
termination_by Fintype.card Q + 1 - i

/-- Outer `while i < |Q|` loop of the literal 1-indexed greedy pseudocode with unconditional
`j <- j + 1` at the end of each pass. -/
noncomputable def literalGreedyOuter {Q S : Type*} [Fintype Q] [LinearOrder Q] [Fintype S]
    (P : PMF (Q × S)) (l : ℕ) (p : ℝ) (i j : ℕ) (classes : ℕ → Finset Q) :
    ℕ × ℕ × (ℕ → Finset Q) :=
  if hi : 1 ≤ i ∧ i < Fintype.card Q then
    let res := literalGreedyInner P l p j i classes
    if hprog : i < res.1 then literalGreedyOuter P l p res.1 (j + 1) res.2
    else (res.1, j + 1, res.2)
  else (i, j, classes)
termination_by Fintype.card Q - i
decreasing_by exact Nat.sub_lt_sub_left hi.2 hprog

/-- Full execution `(finalIndex, numClasses, classes)` of the literal 1-indexed greedy pseudocode
from `i = 1, j = 1` and empty initial classes, followed by the trailing-class check on `qbar_j`. -/
noncomputable def literalGreedyRun {Q S : Type*} [Fintype Q] [LinearOrder Q] [Fintype S]
    (P : PMF (Q × S)) (l : ℕ) (p : ℝ) : ℕ × ℕ × (ℕ → Finset Q) :=
  let (iend, jend, cend) := literalGreedyOuter P l p 1 1 (fun _ ↦ ∅)
  if (heavySensAttrs P p (cend jend)).card < l then
    (iend, jend - 1, Function.update cend (jend - 1) (cend (jend - 1) ∪ cend jend))
  else (iend, jend, cend)

/-- Definitional expansion of `literalGreedyRun`. -/
lemma literalGreedyRun_def {Q S : Type*} [Fintype Q] [LinearOrder Q] [Fintype S]
    (P : PMF (Q × S)) (l : ℕ) (p : ℝ) :
    literalGreedyRun P l p =
      let (iend, jend, cend) := literalGreedyOuter P l p 1 1 (fun _ ↦ ∅)
      if (heavySensAttrs P p (cend jend)).card < l then
        (iend, jend - 1, Function.update cend (jend - 1) (cend (jend - 1) ∪ cend jend))
      else (iend, jend, cend) := by rfl

/-- Concrete full-support counterexample on `Q = Fin 2, S = Fin 3` ($|\mathcal{S}| = 3 \ge 3$)
under `PMF.uniformFintype (Fin 2 × Fin 3)` with `l = 2` and `p = 1 / 6`: the literal outer loop
(`while i < |Q|` with unconditional `j <- j + 1`) exits at `i = 2` after one pass without
covering `(1 : Fin 2)` and outputs `R = 1`, whereas `⊥` (`{{0}, {1}}`) is an admissible
contiguous partition of size `2`. -/
theorem literalGreedyOuterBound_counterexample :
    let P := PMF.uniformFintype (Fin 2 × Fin 3)
    let run := literalGreedyRun P 2 (1 / 6 : ℝ)
    (∀ q : Fin 2, q ∈ (P.map Prod.fst).support) ∧
      (∀ s : Fin 3, s ∈ (P.map Prod.snd).support) ∧
      0 < (1 / 6 : ℝ) ∧ (1 / 6 : ℝ) ≤ sortedMarginalProb P 2 ∧
      run.1 = 2 ∧ run.2.1 = 1 ∧
      (1 : Fin 2) ∉ (Finset.Icc 1 run.2.1).biUnion run.2.2 ∧
      IsAdmissiblePartition P 2 (1 / 6 : ℝ) (⊥ : Finpartition (Finset.univ : Finset (Fin 2))) ∧
      IsContiguousPartition (⊥ : Finpartition (Finset.univ : Finset (Fin 2))) ∧
      (⊥ : Finpartition (Finset.univ : Finset (Fin 2))).parts.card = 2 := by
  intro P run
  have hfst : ∀ q : Fin 2, ((P.map Prod.fst) q).toReal = 1 / 2 := fun q ↦ by
    rw [PMF.map_fst_apply_fintype, ENNReal.toReal_sum fun _ _ ↦ PMF.apply_ne_top P _]
    simp [P, ENNReal.toReal_inv]; norm_num
  have hsnd : ∀ s : Fin 3, ((P.map Prod.snd) s).toReal = 1 / 3 := fun s ↦ by
    rw [PMF.map_snd_apply_fintype, ENNReal.toReal_sum fun _ _ ↦ PMF.apply_ne_top P _]
    simp [P, ENNReal.toReal_inv]; norm_num
  have hsupp_fst : ∀ q : Fin 2, q ∈ (P.map Prod.fst).support := fun q ↦ by
    rw [PMF.mem_support_iff]; intro h0; have h := hfst q; rw [h0] at h; norm_num at h
  have hsupp_snd : ∀ s : Fin 3, s ∈ (P.map Prod.snd).support := fun s ↦ by
    rw [PMF.mem_support_iff]; intro h0; have h := hsnd s; rw [h0] at h; norm_num at h
  have hpl : sortedMarginalProb P 2 = 1 / 3 := by
    rw [sortedMarginalProb_of_mem P (by decide) (by decide),
      sortedMarginalTuple_eq_of_antitone P (Fintype.equivFin (Fin 3)).symm
        fun _ _ _ ↦ by dsimp only; simp only [hsnd, le_rfl]]
    exact hsnd _
  have hsingle : ∀ q : Fin 2, (heavySensAttrs P (1 / 6 : ℝ) {q}).card = 3 := fun q ↦ by
    rw [show heavySensAttrs P (1 / 6 : ℝ) {q} = Finset.univ by
      ext s; rw [mem_heavySensAttrs_iff, classJointProb_def, Finset.sum_singleton]
      simp [P, ENNReal.toReal_inv]]; rfl
  have hempty : (heavySensAttrs P (1 / 6 : ℝ) (∅ : Finset (Fin 2))).card = 0 := by
    rw [show heavySensAttrs P (1 / 6 : ℝ) (∅ : Finset (Fin 2)) = ∅ by
      ext s; simp [mem_heavySensAttrs_iff]]; rfl
  have hq0 : Fintype.orderIsoFinOfCardEq (Fin 2) rfl ⟨0, by decide⟩ = (0 : Fin 2) := by
    have h01 := (Fintype.orderIsoFinOfCardEq (Fin 2) rfl).strictMono
      (show (⟨0, by decide⟩ : Fin (Fintype.card (Fin 2))) < ⟨1, by decide⟩ by decide)
    generalize Fintype.orderIsoFinOfCardEq (Fin 2) rfl ⟨0, by decide⟩ = x at h01 ⊢
    fin_cases x <;> first | rfl | omega
  have hinner1 : literalGreedyInner P 2 (1 / 6 : ℝ) 1 1 (fun _ ↦ ∅) =
      (2, Function.update (fun _ ↦ (∅ : Finset (Fin 2))) 1 {(0 : Fin 2)}) := by
    conv_lhs => unfold literalGreedyInner
    simp only [show (1 : ℕ) ≤ 1 from le_rfl, show 1 ≤ Fintype.card (Fin 2) by decide, and_self,
      ↓reduceDIte, hempty, show (0 : ℕ) < 2 by decide, ↓reduceIte, hq0,
      show insert (0 : Fin 2) (∅ : Finset (Fin 2)) = {(0 : Fin 2)} by ext; simp,
      show ¬ (1 + 1 = Fintype.card (Fin 2) + 1) by decide]
    conv_lhs => unfold literalGreedyInner
    simp only [show (1 : ℕ) ≤ 2 by decide, show 2 ≤ Fintype.card (Fin 2) by decide, and_self,
      ↓reduceDIte, Function.update_self, hsingle 0, show ¬ (3 < 2) by decide, ↓reduceIte]
  have houter : literalGreedyOuter P 2 (1 / 6 : ℝ) 1 1 (fun _ ↦ ∅) =
      (2, 2, Function.update (fun _ ↦ (∅ : Finset (Fin 2))) 1 {(0 : Fin 2)}) := by
    conv_lhs => unfold literalGreedyOuter
    simp only [show (1 : ℕ) ≤ 1 from le_rfl, show 1 < Fintype.card (Fin 2) by decide, and_self,
      ↓reduceDIte, hinner1, show 1 < 2 by decide]
    conv_lhs => unfold literalGreedyOuter
    simp only [show ¬ (1 ≤ 2 ∧ 2 < Fintype.card (Fin 2)) by decide, ↓reduceDIte]
  let cfinal : ℕ → Finset (Fin 2) := Function.update
    (Function.update (fun _ ↦ (∅ : Finset (Fin 2))) 1 {(0 : Fin 2)}) 1 {(0 : Fin 2)}
  have hrun : run = (2, 1, cfinal) := by
    dsimp only [run, literalGreedyRun]; rw [houter]; dsimp only
    have hc2 : Function.update (fun _ ↦ (∅ : Finset (Fin 2))) 1 {(0 : Fin 2)} 2 = ∅ := by simp
    split_ifs with hlt2
    · simp [cfinal]
    · rw [hc2, hempty] at hlt2; omega
  refine ⟨hsupp_fst, hsupp_snd, by norm_num, by rw [hpl]; norm_num,
    by rw [hrun], by rw [hrun], by rw [hrun]; simp [cfinal], ?_,
    isContiguousPartition_bot (Fin 2), by simp [Finpartition.parts_bot]⟩
  rw [isAdmissiblePartition_iff]; intro qbar hqbar
  obtain ⟨q, -, rfl⟩ := Finpartition.mem_bot_iff.mp hqbar; rw [hsingle q]; decide

end Papers.arxiv_2506_18405
