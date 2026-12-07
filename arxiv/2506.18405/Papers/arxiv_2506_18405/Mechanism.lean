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
public import PaperLib.Probability.ProbabilityMassFunction.Subdistribution
public import Papers.arxiv_2506_18405.ApproxDefs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Central-Agency Generalization Mechanism for $(\ell,\delta)$-Diversity

This module formalizes the central-agency generalization mechanism for achieving approximate
$(\ell,\delta)$-diversity under i.i.d. sampling in `arXiv:2506.18405v2`, together with the
uniform-marginal equivalence-class bound identity and the exact-level $\ell$-diversity
counterexample. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2506.18405».sortedMarginalProb_le_inv`,
  `Papers.«arxiv-2506.18405».sortedMarginalProb_pos_of_support`,
  `Papers.«arxiv-2506.18405».sortedMarginalProb_lt_one_of_nontrivial`: bounds on $p_\ell$.
* `Papers.«arxiv-2506.18405».lem_constraint_top`, `Papers.«arxiv-2506.18405».lem_constraint`:
  admissible partition existence for $p \le p_\ell$.
* `Papers.«arxiv-2506.18405».lem_help_hp_l_div`, `Papers.«arxiv-2506.18405».one_le_mechClassBound`,
  `Papers.«arxiv-2506.18405».remark_mechClassBound_incomparable`,
  `Papers.«arxiv-2506.18405».mechClassBound_uniform_snd`: bound $|\overline{\mathcal{Q}}| \le m$,
  incomparability of its terms, and closed-form $m = 1 / (\ell p)$ for uniform $P_S$.
* `Papers.«arxiv-2506.18405».mechAnonymizedPMF`, `Papers.«arxiv-2506.18405».topHeavySensAttrs`,
  `Papers.«arxiv-2506.18405».prob_exists_missing_topHeavy_le`,
  `Papers.«arxiv-2506.18405».isLDiverse_anonymizeSamples_of_topHeavy`,
  `Papers.«arxiv-2506.18405».thm_mech_l_delta_diverse`,
  `Papers.«arxiv-2506.18405».not_hasExactApproxLDiversity_counterexample`.

## Source correspondence

* `approx-anon.tex` (`sec:approx`, `lem:constraint`, `alg:l-delta-div`, `lem:help-hp-l-div`,
  Remark 1 at lines 123–125, `eq:l-div-1`, `lem:hp-l-div`, Remark 2 at lines 192–195, and
  `sec:numerics`) in `arXiv:2506.18405v2`.
-/

public section

namespace Papers.arxiv_2506_18405

open scoped BigOperators NNReal ENNReal

/-! ### Marginal probability bounds -/

private lemma card_filter_lt_eq {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 < k).card = k := by
  let emb : Fin k ↪ Fin n := ⟨fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 hk⟩,
    fun _ _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h)⟩
  have hset : (Finset.univ.filter fun i : Fin n ↦ i.1 < k) = Finset.univ.map emb := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [hset, Finset.card_map, Finset.card_fin]

/-- The $\ell$-th largest marginal sensitive probability $p_\ell$ satisfies $p_\ell \le 1 / \ell$
for every $\ell \in \{1, \dots, |\mathcal{S}|\}$. -/
theorem sortedMarginalProb_le_inv {Q S : Type*} [Fintype S] (P : PMF (Q × S)) {l : ℕ}
    (hl₁ : 1 ≤ l) (hl₂ : l ≤ Fintype.card S) : sortedMarginalProb P l ≤ 1 / (l : ℝ) := by
  let idx : Fin (Fintype.card S) := ⟨l - 1, by omega⟩
  have hsum_le : (l : ℝ) * sortedMarginalTuple P idx ≤ 1 := by
    rw [← nsmul_eq_mul, ← card_filter_lt_eq hl₂, ← Finset.sum_const]
    refine (Finset.sum_le_sum fun i hi ↦ ?_).trans ((Finset.sum_le_univ_sum_of_nonneg fun i ↦
      by rw [sortedMarginalTuple_apply_eq_equiv]; exact ENNReal.toReal_nonneg).trans_eq
      (sum_sortedMarginalTuple_eq_one P))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact sortedMarginalTuple_antitone P (Fin.mk_le_mk.mpr (by omega))
  rw [sortedMarginalProb_of_mem P hl₁ hl₂, le_div_iff₀ (by positivity), mul_comm]; exact hsum_le

/-- Full marginal support on `S` implies $p_\ell > 0$ for $\ell \in \{1, \dots, |\mathcal{S}|\}$. -/
theorem sortedMarginalProb_pos_of_support {Q S : Type*} [Fintype S] (P : PMF (Q × S))
    (hsupp : ∀ s : S, s ∈ (P.map Prod.snd).support) {l : ℕ}
    (hl₁ : 1 ≤ l) (hl₂ : l ≤ Fintype.card S) : 0 < sortedMarginalProb P l := by
  rw [sortedMarginalProb_of_mem P hl₁ hl₂, sortedMarginalTuple_apply_eq_equiv]
  let s := sortedMarginalEquiv P ⟨l - 1, by omega⟩
  exact ENNReal.toReal_pos ((PMF.mem_support_iff _ s).mp (hsupp s)) (PMF.apply_ne_top _ s)

/-- On a nontrivial `S` with full marginal support, $p_\ell < 1$ for
$\ell \in \{1, \dots, |\mathcal{S}|\}$. -/
theorem sortedMarginalProb_lt_one_of_nontrivial {Q S : Type*} [Fintype S] [Nontrivial S]
    (P : PMF (Q × S)) (hsupp : ∀ s : S, s ∈ (P.map Prod.snd).support) {l : ℕ}
    (hl₁ : 1 ≤ l) (hl₂ : l ≤ Fintype.card S) : sortedMarginalProb P l < 1 := by
  have hcard : 1 < Fintype.card S := Fintype.one_lt_card
  let i₀ : Fin (Fintype.card S) := ⟨l - 1, by omega⟩
  let i₁ : Fin (Fintype.card S) := if l = 1 then ⟨1, hcard⟩ else ⟨0, by omega⟩
  have hne : i₀ ≠ i₁ := by
    intro h; have hv := congr_arg Fin.val h; by_cases hl : l = 1 <;> simp [i₀, i₁, hl] at hv; omega
  have hi₁_pos : 0 < sortedMarginalTuple P i₁ := by
    rw [sortedMarginalTuple_apply_eq_equiv]
    exact ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp (hsupp _)) (PMF.apply_ne_top _ _)
  have hpair : sortedMarginalTuple P i₀ + sortedMarginalTuple P i₁ ≤ 1 := by
    classical
    refine (Finset.sum_pair hne).symm.trans_le ((Finset.sum_le_univ_sum_of_nonneg fun i ↦ ?_).trans
      (sum_sortedMarginalTuple_eq_one P).le)
    rw [sortedMarginalTuple_apply_eq_equiv]; exact ENNReal.toReal_nonneg
  rw [sortedMarginalProb_of_mem P hl₁ hl₂]; linarith

/-! ### Constraint feasibility -/

private lemma parts_top_univ {Q : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q] :
    (⊤ : Finpartition (Finset.univ : Finset Q)).parts = {Finset.univ} := by
  refine Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨?_, fun _ hc ↦
    Finset.mem_singleton.mp (Finpartition.parts_top_subset _ hc)⟩
  by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
  have hsup := (⊤ : Finpartition (Finset.univ : Finset Q)).sup_parts
  rw [h, Finset.sup_empty] at hsup; exact Finset.univ_nonempty.ne_empty hsup.symm

/-- The indiscrete partition `⊤` merging all quasi-identifiers into one class is admissible
whenever $\ell \in \{1, \dots, |\mathcal{S}|\}$ and $p \le p_\ell$. -/
theorem lem_constraint_top {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S]
    (P : PMF (Q × S)) {l : ℕ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ Fintype.card S) {p : ℝ}
    (hp : p ≤ sortedMarginalProb P l) :
    IsAdmissiblePartition P l p (⊤ : Finpartition (Finset.univ : Finset Q)) := by
  rw [isAdmissiblePartition_iff]; intro qbar hqbar
  have hq : qbar = Finset.univ := Finset.mem_singleton.mp (Finpartition.parts_top_subset _ hqbar)
  subst hq
  let emb : Fin l ↪ S := ⟨fun j ↦ sortedMarginalEquiv P ⟨j.1, lt_of_lt_of_le j.2 hl₂⟩,
    fun _ _ h ↦ Fin.ext (by simpa using congr_arg Fin.val ((sortedMarginalEquiv P).injective h))⟩
  refine (by simp : l = (Finset.univ.map emb).card).trans_le (Finset.card_le_card fun s hs ↦ ?_)
  obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hs
  rw [mem_heavySensAttrs_iff, classJointProb_univ]
  change p ≤ ((P.map Prod.snd) (sortedMarginalEquiv P ⟨j.1, lt_of_lt_of_le j.2 hl₂⟩)).toReal
  rw [← sortedMarginalTuple_apply_eq_equiv]
  exact hp.trans ((sortedMarginalProb_of_mem P hl₁ hl₂).trans_le
    (sortedMarginalTuple_antitone P (Fin.mk_le_mk.mpr (by omega))))

/-- Over a nonempty quasi-identifier alphabet `Q`, an admissible nonempty partition exists
whenever $\ell \in \{1, \dots, |\mathcal{S}|\}$ and $p \le p_\ell$. -/
theorem lem_constraint {Q S : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype S]
    (P : PMF (Q × S)) {l : ℕ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ Fintype.card S) {p : ℝ}
    (hp : p ≤ sortedMarginalProb P l) :
    ∃ Qbar : Finpartition (Finset.univ : Finset Q),
      Qbar.parts.Nonempty ∧ IsAdmissiblePartition P l p Qbar :=
  ⟨⊤, by rw [parts_top_univ]; exact Finset.singleton_nonempty _, lem_constraint_top P hl₁ hl₂ hp⟩

/-! ### Equivalence-class cardinality bound, incomparability, and uniform marginals -/

private lemma sum_parts_classJointProb {Q S : Type*} [Fintype Q] [DecidableEq Q]
    (P : PMF (Q × S)) (Qbar : Finpartition (Finset.univ : Finset Q)) (s : S) :
    ∑ qbar ∈ Qbar.parts, classJointProb P qbar s = ((P.map Prod.snd) s).toReal := by
  simp only [classJointProb_def]
  have hbi : ∑ qbar ∈ Qbar.parts, ∑ q ∈ qbar, (P (q, s)).toReal =
      ∑ q ∈ Qbar.parts.biUnion id, (P (q, s)).toReal := (Finset.sum_biUnion Qbar.disjoint).symm
  rw [hbi, ← Finset.sup_eq_biUnion, Qbar.sup_parts, ← classJointProb_def, classJointProb_univ]

private lemma card_parts_le_tail_sum_div_prob {Q S : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype S] (P : PMF (Q × S)) {l : ℕ} (hl₁ : 1 ≤ l) {p : ℝ} (hp₀ : 0 < p)
    {Qbar : Finpartition (Finset.univ : Finset Q)} (hQbar : IsAdmissiblePartition P l p Qbar) :
    (Qbar.parts.card : ℝ) ≤
      (∑ i ∈ Finset.Icc l (Fintype.card S), sortedMarginalProb P i) / p := by
  let e := sortedMarginalEquiv P
  let T : Finset (Fin (Fintype.card S)) := Finset.univ.filter fun j ↦ l - 1 ≤ j.1
  have hper_part : ∀ qbar ∈ Qbar.parts, p ≤ ∑ j ∈ T, classJointProb P qbar (e j) := fun qbar hq ↦ by
    let I : Finset (Fin (Fintype.card S)) := (heavySensAttrs P p qbar).map e.symm.toEmbedding
    have hI_card : l ≤ I.card := by
      rw [Finset.card_map]; exact isAdmissiblePartition_iff.mp hQbar qbar hq
    have hl₂ : l ≤ Fintype.card S :=
      hI_card.trans ((Finset.card_le_univ I).trans_eq (Fintype.card_fin _))
    have hI_ne : I.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by omega) hI_card)
    let jmax := I.max' hI_ne
    have hjmax_ge : l - 1 ≤ jmax.1 := by
      by_contra hlt; push Not at hlt
      have hsub : I ⊆ Finset.univ.filter (fun j : Fin (Fintype.card S) ↦ j.1 < l - 1) :=
        fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lt_of_le_of_lt (Fin.le_def.mp (Finset.le_max' I j hj)) hlt⟩
      have hle := (Finset.card_le_card hsub).trans (le_of_eq (card_filter_lt_eq (by omega)))
      omega
    obtain ⟨s, hs, hs_eq⟩ := Finset.mem_map.mp (Finset.max'_mem I hI_ne)
    have he_mem : e jmax ∈ heavySensAttrs P p qbar :=
      (show e jmax = s by simpa [jmax] using congr_arg e hs_eq.symm) ▸ hs
    exact ((mem_heavySensAttrs_iff P p qbar (e jmax)).mp he_mem).trans
      (Finset.single_le_sum (fun j _ ↦ classJointProb_nonneg P qbar (e j))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjmax_ge⟩))
  have htail_eq : ∑ j ∈ T, sortedMarginalTuple P j =
      ∑ i ∈ Finset.Icc l (Fintype.card S), sortedMarginalProb P i := by
    refine Finset.sum_nbij (fun j ↦ j.1 + 1) ?_
      (fun _ _ _ _ h ↦ Fin.ext (by dsimp at h; omega)) ?_ ?_
    · intro j hj; have := j.2; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i hi; obtain ⟨hi₁, hi₂⟩ := Finset.mem_Icc.mp hi
      exact ⟨⟨i - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        by dsimp; omega⟩
    · intro j hj; have := j.2; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [sortedMarginalProb_of_mem P (by omega) (by omega)]; congr 1
  rw [le_div_iff₀ hp₀, ← nsmul_eq_mul, ← Finset.sum_const]
  refine (Finset.sum_le_sum hper_part).trans_eq ?_
  rw [Finset.sum_comm, ← htail_eq]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [sum_parts_classJointProb P Qbar (e j), sortedMarginalTuple_apply_eq_equiv]

/-- Any admissible partition $\overline{\mathcal{Q}}$ of `Q` with $\ell \ge 1$ and $p > 0$ has
at most `mechClassBound P l p` equivalence classes, respecting $|\mathcal{Q}|$, $1 / (\ell p)$,
and $(\sum_{i=\ell}^{|\mathcal{S}|} p_i) / p$. -/
theorem lem_help_hp_l_div {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S]
    (P : PMF (Q × S)) {l : ℕ} (hl₁ : 1 ≤ l) {p : ℝ} (hp₀ : 0 < p)
    {Qbar : Finpartition (Finset.univ : Finset Q)} (hQbar : IsAdmissiblePartition P l p Qbar) :
    (Qbar.parts.card : ℝ) ≤ mechClassBound P l p := by
  have hcard_Q : (Qbar.parts.card : ℝ) ≤ Fintype.card Q := by
    have hbi : ∑ qbar ∈ Qbar.parts, qbar.card = (Qbar.parts.biUnion id).card :=
      (Finset.card_biUnion Qbar.disjoint).symm
    exact_mod_cast (calc Qbar.parts.card = ∑ _qbar ∈ Qbar.parts, 1 := by simp
      _ ≤ ∑ qbar ∈ Qbar.parts, qbar.card :=
        Finset.sum_le_sum fun qbar hq ↦ Finset.card_pos.mpr (Qbar.nonempty_of_mem_parts hq)
      _ = Fintype.card Q := by rw [hbi, ← Finset.sup_eq_biUnion, Qbar.sup_parts, Finset.card_univ])
  have hcard_inv : (Qbar.parts.card : ℝ) ≤ 1 / ((l : ℝ) * p) := by
    rw [le_div_iff₀ (by positivity), ← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum (g := fun qbar ↦ ∑ s : S, classJointProb P qbar s)
      fun qbar hq ↦ ?_).trans_eq ?_
    · have hc : (l : ℝ) ≤ (heavySensAttrs P p qbar).card := by
        exact_mod_cast isAdmissiblePartition_iff.mp hQbar qbar hq
      refine (mul_le_mul_of_nonneg_right hc hp₀.le).trans ?_
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact (Finset.sum_le_sum fun s hs ↦ (mem_heavySensAttrs_iff P p qbar s).mp hs).trans
        (Finset.sum_le_univ_sum_of_nonneg fun s ↦ classJointProb_nonneg P qbar s)
    · rw [Finset.sum_comm, Finset.sum_congr rfl fun s _ ↦ sum_parts_classJointProb P Qbar s,
        PMF.sum_toReal_eq_one (P.map Prod.snd)]
  rw [mechClassBound_def]
  exact le_min hcard_Q (le_min hcard_inv (card_parts_le_tail_sum_div_prob P hl₁ hp₀ hQbar))

/-- Over a nonempty `Q`, `1 ≤ mechClassBound P l p` for $\ell \in \{1, \dots, |\mathcal{S}|\}$
and $0 < p \le p_\ell$. -/
theorem one_le_mechClassBound {Q S : Type*} [Fintype Q] [Nonempty Q] [Fintype S]
    (P : PMF (Q × S)) {l : ℕ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ Fintype.card S) {p : ℝ}
    (hp₀ : 0 < p) (hp : p ≤ sortedMarginalProb P l) : 1 ≤ mechClassBound P l p := by
  classical
  simpa [parts_top_univ] using lem_help_hp_l_div P hl₁ hp₀ (lem_constraint_top P hl₁ hl₂ hp)

/-- Decreasing $p$ preserves partition admissibility and increases `mechClassBound`. -/
theorem isAdmissiblePartition_and_mechClassBound_anti {Q S : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype S] (P : PMF (Q × S)) (l : ℕ) {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hle : p₁ ≤ p₂)
    {Qbar : Finpartition (Finset.univ : Finset Q)} :
    (IsAdmissiblePartition P l p₂ Qbar → IsAdmissiblePartition P l p₁ Qbar) ∧
      mechClassBound P l p₂ ≤ mechClassBound P l p₁ := by
  refine ⟨fun hQbar ↦ isAdmissiblePartition_iff.mpr fun qbar hq ↦
    (isAdmissiblePartition_iff.mp hQbar qbar hq).trans (Finset.card_le_card fun s hs ↦ ?_), ?_⟩
  · rw [mem_heavySensAttrs_iff] at hs ⊢; exact hle.trans hs
  · rw [mechClassBound_def, mechClassBound_def]
    refine min_le_min_left _ (min_le_min ?_ (div_le_div_of_nonneg_left
      (Finset.sum_nonneg fun i _ ↦ sortedMarginalProb_nonneg P i) hp₁ hle))
    by_cases hl : l = 0
    · simp [hl]
    · have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hl)
      exact one_div_le_one_div_of_le (mul_pos hl_pos hp₁) (mul_le_mul_of_nonneg_left hle hl_pos.le)

/-- Decreasing $p \in (0, p_\ell]$ with $p < 1$ and $\delta \in (0, 1]$ monotonically increases
both `mechSampleThreshold` and `mechSampleSize`. -/
theorem mechSampleThreshold_and_size_anti {Q S : Type*} [Fintype Q] [Nonempty Q] [Fintype S]
    (P : PMF (Q × S)) {l : ℕ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ Fintype.card S) {δ p₁ p₂ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hp₁ : 0 < p₁) (hle : p₁ ≤ p₂)
    (hp₂ : p₂ ≤ sortedMarginalProb P l) (hp₂_lt : p₂ < 1) :
    mechSampleThreshold P l p₂ δ ≤ mechSampleThreshold P l p₁ δ ∧
      mechSampleSize P l p₂ δ ≤ mechSampleSize P l p₁ δ := by
  classical
  have hm₂ := one_le_mechClassBound P hl₁ hl₂ (lt_of_lt_of_le hp₁ hle) hp₂
  have hm_anti := (isAdmissiblePartition_and_mechClassBound_anti (Qbar := ⊤) P l hp₁ hle).2
  have hl_ge : (1 : ℝ) ≤ l := by exact_mod_cast hl₁
  have hq_ge : 1 ≤ mechClassBound P l p₂ * l / δ := (one_le_div hδ₀).mpr (hδ₁.trans (by nlinarith))
  have hnum := Real.log_le_log (lt_of_lt_of_le zero_lt_one hq_ge)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm_anti (Nat.cast_nonneg l)) hδ₀.le)
  have hden₁ : 0 < Real.log (1 / (1 - p₁)) :=
    Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith))
  have hden : Real.log (1 / (1 - p₁)) ≤ Real.log (1 / (1 - p₂)) :=
    Real.log_le_log (div_pos zero_lt_one (by linarith))
      (one_div_le_one_div_of_le (by linarith) (by linarith))
  have hth : mechSampleThreshold P l p₂ δ ≤ mechSampleThreshold P l p₁ δ := by
    rw [mechSampleThreshold_def, mechSampleThreshold_def]
    exact (div_le_div_of_nonneg_left (Real.log_nonneg hq_ge) hden₁ hden).trans
      (div_le_div_of_nonneg_right hnum hden₁.le)
  exact ⟨hth, by rw [mechSampleSize_def, mechSampleSize_def]; exact Nat.ceil_mono hth⟩

private lemma sortedMarginalProb_eq_of_const_snd {Q S : Type*} [Fintype S] (P : PMF (Q × S))
    {c : ℝ} (hc : ∀ s : S, ((P.map Prod.snd) s).toReal = c) {i : ℕ}
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ Fintype.card S) : sortedMarginalProb P i = c := by
  rw [sortedMarginalProb_of_mem P hi₁ hi₂, sortedMarginalTuple_apply_eq_equiv, hc]

/-- Explicit `Fin 3` distributions showing neither $1 / (\ell p)$ nor
$(\sum_{i=\ell}^{|\mathcal{S}|} p_i) / p$ uniformly dominates the other: $(1/3, 1/3, 1/3)$ at
$\ell = 2$ gives $1 / (2p) < (\sum_{i=2}^3 p_i) / p$, while $(990/1000, 9/1000, 1/1000)$ at
$\ell = 3$ gives $(\sum_{i=3}^3 p_i) / p < 1 / (3p)$. -/
theorem remark_mechClassBound_incomparable {Q : Type*} [Nonempty Q] :
    ∃ P₁ P₂ : PMF (Q × Fin 3),
      (∀ i ∈ ({1, 2, 3} : Finset ℕ), sortedMarginalProb P₁ i = 1 / 3) ∧
      sortedMarginalProb P₂ 1 = 990 / 1000 ∧ sortedMarginalProb P₂ 2 = 9 / 1000 ∧
      sortedMarginalProb P₂ 3 = 1 / 1000 ∧
      (∀ p : ℝ, 0 < p →
        1 / (2 * p) < (∑ i ∈ Finset.Icc 2 (Fintype.card (Fin 3)), sortedMarginalProb P₁ i) / p ∧
        (∑ i ∈ Finset.Icc 3 (Fintype.card (Fin 3)), sortedMarginalProb P₂ i) / p <
          1 / (3 * p)) := by
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  let w₂ : Fin 3 → ℝ≥0 := ![(990 : ℝ≥0) / 1000, (9 : ℝ≥0) / 1000, (1 : ℝ≥0) / 1000]
  have hw₂ : ∑ i : Fin 3, (w₂ i : ℝ≥0∞) = 1 := by
    rw [Fin.sum_univ_three, ← ENNReal.coe_add, ← ENNReal.coe_add]
    norm_cast; ext; simp [w₂]; norm_num
  let P₁ : PMF (Q × Fin 3) := (PMF.uniformFintype (Fin 3)).map fun s ↦ (q₀, s)
  let P₂ : PMF (Q × Fin 3) := (PMF.ofFintype (fun i ↦ (w₂ i : ℝ≥0∞)) hw₂).map fun s ↦ (q₀, s)
  have hmap₁ : P₁.map Prod.snd = PMF.uniformFintype (Fin 3) := by
    dsimp [P₁]; rw [PMF.map_comp]; exact PMF.map_id _
  have hmap₂ : P₂.map Prod.snd = PMF.ofFintype (fun i ↦ (w₂ i : ℝ≥0∞)) hw₂ := by
    dsimp [P₂]; rw [PMF.map_comp]; exact PMF.map_id _
  have hν₁_val : ∀ s : Fin 3, ((P₁.map Prod.snd) s).toReal = 1 / 3 := fun s ↦ by
    rw [hmap₁, PMF.uniformFintype_apply, Fintype.card_fin]; norm_num
  have hp₁ : ∀ i ∈ ({1, 2, 3} : Finset ℕ), sortedMarginalProb P₁ i = 1 / 3 := fun i hi ↦ by
    fin_cases hi <;> exact sortedMarginalProb_eq_of_const_snd P₁ hν₁_val (by decide) (by simp)
  let τ : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := finCongr (Fintype.card_fin 3)
  have hval₂ : ∀ s : Fin 3, ((P₂.map Prod.snd) s).toReal = (w₂ s : ℝ) := fun s ↦ by rw [hmap₂]; simp
  have htuple₂ : sortedMarginalTuple P₂ = fun i ↦ (w₂ (τ i) : ℝ) := by
    have h := sortedMarginalTuple_eq_of_antitone P₂ τ fun a b hab ↦ by
      dsimp only; rw [hval₂, hval₂]; have hab' : a.1 ≤ b.1 := Fin.le_def.mp hab
      fin_cases a <;> fin_cases b <;> simp [τ, finCongr, Fin.cast, w₂] at hab' ⊢ <;> norm_num
    ext i; rw [h]; exact hval₂ (τ i)
  have hp₂3 : sortedMarginalProb P₂ 3 = 1 / 1000 := by
    rw [sortedMarginalProb_of_mem P₂ (by decide) (by simp), htuple₂]; simp [τ, w₂]
  refine ⟨P₁, P₂, hp₁,
    by rw [sortedMarginalProb_of_mem P₂ (by decide) (by simp), htuple₂]; simp [τ, w₂],
    by rw [sortedMarginalProb_of_mem P₂ (by decide) (by simp), htuple₂]; simp [τ, w₂],
    hp₂3, fun p hp ↦ ?_⟩
  have hIcc23 : Finset.Icc 2 (Fintype.card (Fin 3)) = {2, 3} := by rw [Fintype.card_fin]; decide
  have hIcc33 : Finset.Icc 3 (Fintype.card (Fin 3)) = {3} := by rw [Fintype.card_fin]; decide
  exact ⟨by rw [hIcc23, Finset.sum_pair (by decide), hp₁ 2 (by decide), hp₁ 3 (by decide),
      show 1 / (2 * p) = (1 / 2 : ℝ) / p by ring]; exact div_lt_div_of_pos_right (by norm_num) hp,
    by rw [hIcc33, Finset.sum_singleton, hp₂3, show 1 / (3 * p) = (1 / 3 : ℝ) / p by ring]
       exact div_lt_div_of_pos_right (by norm_num) hp⟩

/-- Under a uniform sensitive-attribute marginal `P.map Prod.snd = PMF.uniformFintype S`, for
every $\ell \in \{1, \dots, |\mathcal{S}|\}$ and $p > 0$, the tail-sum bound equals
$(|\mathcal{S}| - \ell + 1) / (|\mathcal{S}| p)$, dominates $1 / (\ell p)$, and whenever
$1 / (\ell p) \le |\mathcal{Q}|$, forces `mechClassBound P l p = 1 / (l * p)` and
`mechClassBound P l p * l = 1 / p` independently of $\ell$. -/
theorem mechClassBound_uniform_snd {Q S : Type*} [Fintype Q] [Fintype S] [Nonempty S]
    (P : PMF (Q × S)) (hP : P.map Prod.snd = PMF.uniformFintype S) {l : ℕ}
    (hl₁ : 1 ≤ l) (hl₂ : l ≤ Fintype.card S) {p : ℝ} (hp₀ : 0 < p) :
    (∑ i ∈ Finset.Icc l (Fintype.card S), sortedMarginalProb P i) / p =
        ((Fintype.card S - l + 1 : ℕ) : ℝ) / ((Fintype.card S : ℝ) * p) ∧
      1 / ((l : ℝ) * p) ≤ (∑ i ∈ Finset.Icc l (Fintype.card S), sortedMarginalProb P i) / p ∧
      (1 / ((l : ℝ) * p) ≤ (Fintype.card Q : ℝ) →
        mechClassBound P l p = 1 / ((l : ℝ) * p) ∧ mechClassBound P l p * (l : ℝ) = 1 / p ∧
          ∀ δ : ℝ, mechSampleThreshold P l p δ =
            Real.log (1 / (p * δ)) / Real.log (1 / (1 - p))) := by
  have hcard_pos : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr (by omega)
  have hconst : ∀ s : S, ((P.map Prod.snd) s).toReal = (Fintype.card S : ℝ)⁻¹ := fun s ↦ by
    rw [hP, PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have ha : (∑ i ∈ Finset.Icc l (Fintype.card S), sortedMarginalProb P i) / p =
      ((Fintype.card S - l + 1 : ℕ) : ℝ) / ((Fintype.card S : ℝ) * p) := by
    rw [Finset.sum_congr rfl fun i hi ↦ sortedMarginalProb_eq_of_const_snd P hconst
      (hl₁.trans (Finset.mem_Icc.mp hi).1) (Finset.mem_Icc.mp hi).2,
      Finset.sum_const, Nat.card_Icc, show Fintype.card S + 1 - l = Fintype.card S - l + 1 by omega,
      nsmul_eq_mul, ← div_eq_mul_inv, div_div]
  have hmul : (Fintype.card S : ℝ) ≤ (l : ℝ) * ((Fintype.card S - l + 1 : ℕ) : ℝ) := by
    have hl_ge : (1 : ℝ) ≤ l := by exact_mod_cast hl₁
    have hl_le : (l : ℝ) ≤ Fintype.card S := by exact_mod_cast hl₂
    rw [Nat.cast_add, Nat.cast_sub hl₂, Nat.cast_one]; nlinarith
  have hb : 1 / ((l : ℝ) * p) ≤
      (∑ i ∈ Finset.Icc l (Fintype.card S), sortedMarginalProb P i) / p := by
    rw [ha, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  refine ⟨ha, hb, fun hQ ↦ ?_⟩
  have hm : mechClassBound P l p = 1 / ((l : ℝ) * p) := by
    rw [mechClassBound_def, min_eq_left hb, min_eq_right hQ]
  have hml : mechClassBound P l p * (l : ℝ) = 1 / p := by
    rw [hm, div_mul_eq_mul_div, mul_comm (l : ℝ) p, mul_div_mul_right 1 p hl_pos.ne']
  exact ⟨hm, hml, fun δ ↦ by rw [mechSampleThreshold_def, hml, div_div]⟩

/-! ### Missing-attribute tail bound and mechanism anonymity -/

/-- Distribution over anonymized datasets produced by drawing $N$ independent samples from `P`
and aggregating counts over the equivalence classes of `Qbar`. -/
noncomputable def mechAnonymizedPMF {Q S : Type*} [Fintype Q] [DecidableEq Q]
    (P : PMF (Q × S)) (Qbar : Finpartition (Finset.univ : Finset Q)) (N : ℕ) :
    PMF (AnonymizedDataset Q S) :=
  (PMF.iidPMF N P).map fun X ↦ anonymizeSamples X Qbar

lemma mechAnonymizedPMF_def {Q S : Type*} [Fintype Q] [DecidableEq Q]
    (P : PMF (Q × S)) (Qbar : Finpartition (Finset.univ : Finset Q)) (N : ℕ) :
    mechAnonymizedPMF P Qbar N = (PMF.iidPMF N P).map fun X ↦ anonymizeSamples X Qbar := by rfl

/-- Exact probability $(1 - P(\overline{\mathbf{q}}, s))^N$ that an equivalence class `qbar`
receives zero occurrences of sensitive attribute `s` across $N$ i.i.d. draws from `P`. -/
theorem prob_sampleClassCount_eq_zero_eq {Q S : Type*} [Finite Q] [Finite S]
    (P : PMF (Q × S)) (N : ℕ) (qbar : Finset Q) (s : S) :
    ((PMF.iidPMF N P).toOuterMeasure
      {X : Fin N → Q × S | sampleClassCount X qbar s = 0}).toReal =
      (1 - classJointProb P qbar s) ^ N := by
  classical
  cases nonempty_fintype Q; cases nonempty_fintype S
  let E : Set (Fin N → Q × S) := {X | sampleClassCount X qbar s = 0}
  let B : Set (Q × S) := {x | ¬ (x.1 ∈ qbar ∧ x.2 = s)}
  let g : Q × S → ℝ := B.indicator fun x ↦ (P x).toReal
  have htoReal : ((PMF.iidPMF N P).toOuterMeasure E).toReal =
      ∑ X : Fin N → Q × S, E.indicator (fun X ↦ (PMF.iidPMF N P X).toReal) X := by
    rw [PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum fun X _ ↦
      ne_top_of_le_ne_top (PMF.apply_ne_top _ X) (Set.indicator_le_self _ _ X)]
    refine Finset.sum_congr rfl fun X _ ↦ ?_; by_cases hX : X ∈ E <;> simp [hX]
  have hfactor : ∀ X : Fin N → Q × S,
      E.indicator (fun X ↦ (PMF.iidPMF N P X).toReal) X = ∏ k : Fin N, g (X k) := fun X ↦ by
    have hmem : X ∈ E ↔ ∀ k : Fin N, X k ∈ B := by simp [E, B, sampleClassCount_eq_zero_iff]
    by_cases hX : X ∈ E
    · rw [Set.indicator_of_mem hX, PMF.iidPMF_apply, ENNReal.toReal_prod]
      exact Finset.prod_congr rfl fun k _ ↦
        (Set.indicator_of_mem (hmem.mp hX k) (fun x : Q × S ↦ (P x).toReal)).symm
    · rw [Set.indicator_of_notMem hX]
      obtain ⟨k₀, hk₀⟩ : ∃ k : Fin N, X k ∉ B := by
        by_contra hall; push Not at hall; exact hX (hmem.mpr hall)
      exact (Finset.prod_eq_zero (Finset.mem_univ k₀) (Set.indicator_of_notMem hk₀ _)).symm
  have hsum_g : ∑ x : Q × S, g x = 1 - classJointProb P qbar s := by
    have hcompl : (∑ x : Q × S, g x) + ∑ x : Q × S, Bᶜ.indicator (fun x ↦ (P x).toReal) x = 1 := by
      rw [← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl fun x _ ↦
        congr_fun (Set.indicator_self_add_compl B _) x).trans (PMF.sum_toReal_eq_one P)
    have hhit : ∑ x : Q × S, Bᶜ.indicator (fun x ↦ (P x).toReal) x = classJointProb P qbar s := by
      rw [Fintype.sum_prod_type]
      have hrow : ∀ q : Q, (∑ s' : S, Bᶜ.indicator (fun x : Q × S ↦ (P x).toReal) (q, s')) =
          if q ∈ qbar then (P (q, s)).toReal else 0 := fun q ↦ by
        by_cases hq : q ∈ qbar
        · simp only [hq, ↓reduceIte]
          exact (Finset.sum_eq_single s (fun s' _ hs' ↦ by simp [B, hq, hs'])
            (fun hs ↦ False.elim (hs (Finset.mem_univ s)))).trans (by simp [B, hq])
        · simp only [hq, ↓reduceIte]; exact Finset.sum_eq_zero fun s' _ ↦ by simp [B, hq]
      simp_rw [hrow]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, classJointProb_def]
    linarith
  change ((PMF.iidPMF N P).toOuterMeasure E).toReal = _
  rw [htoReal]; simp_rw [hfactor]
  rw [← Fintype.prod_sum, Finset.prod_const, Finset.card_fin, hsum_g]

/-- For any heavy sensitive attribute $s \in \mathcal{S}_{\overline{\mathbf{q}}}$, the
probability of missing `s` in `qbar` across $N$ i.i.d. samples is at most $(1 - p)^N$. -/
theorem prob_sampleClassCount_eq_zero_le {Q S : Type*} [Finite Q] [Fintype S]
    (P : PMF (Q × S)) (N : ℕ) {p : ℝ} {qbar : Finset Q} {s : S}
    (hs : s ∈ heavySensAttrs P p qbar) :
    ((PMF.iidPMF N P).toOuterMeasure
      {X : Fin N → Q × S | sampleClassCount X qbar s = 0}).toReal ≤ (1 - p) ^ N := by
  cases nonempty_fintype Q; rw [prob_sampleClassCount_eq_zero_eq]
  have hp_le : p ≤ classJointProb P qbar s := (mem_heavySensAttrs_iff P p qbar s).mp hs
  have hprob_le_one : classJointProb P qbar s ≤ 1 :=
    (classJointProb_mono P (Finset.subset_univ qbar) s).trans
      ((classJointProb_univ P s).trans_le
        ((Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ s)).trans_eq
          (PMF.sum_toReal_eq_one (P.map Prod.snd))))
  exact pow_le_pow_left₀ (by linarith) (by linarith) N

/-- Subset $\mathcal{S}_{\overline{\mathbf{q}}}\big|_\ell$ consisting of the $\ell$ elements of
`heavySensAttrs P p qbar` with the largest equivalence-class probability
$P(\overline{\mathbf{q}}, s)$ (or all of `heavySensAttrs P p qbar` if its cardinality is smaller
than $\ell$). -/
noncomputable def topHeavySensAttrs {Q S : Type*} [Fintype S]
    (P : PMF (Q × S)) (p : ℝ) (qbar : Finset Q) (l : ℕ) : Finset S :=
  let H := heavySensAttrs P p qbar
  let e₀ : Fin H.card ≃ ↥H := (Fintype.equivFinOfCardEq (Fintype.card_coe H)).symm
  let f : Fin H.card → ℝ := fun i ↦ classJointProb P qbar (e₀ i).1
  let σ : Equiv.Perm (Fin H.card) := Tuple.sortDesc f
  (Finset.univ.filter fun i : Fin H.card ↦ i.1 < l).map
    ⟨fun i ↦ (e₀ (σ i)).1, fun _ _ h ↦ σ.injective (e₀.injective (Subtype.ext h))⟩

/-- Every element of `topHeavySensAttrs P p qbar l` belongs to `heavySensAttrs P p qbar`. -/
lemma topHeavySensAttrs_subset {Q S : Type*} [Fintype S]
    (P : PMF (Q × S)) (p : ℝ) (qbar : Finset Q) (l : ℕ) :
    topHeavySensAttrs P p qbar l ⊆ heavySensAttrs P p qbar := by
  intro s hs; simp only [topHeavySensAttrs, Finset.mem_map, Finset.mem_filter,
    Finset.mem_univ, true_and] at hs
  obtain ⟨_, -, rfl⟩ := hs
  exact ((Fintype.equivFinOfCardEq (Fintype.card_coe (heavySensAttrs P p qbar))).symm _).2

/-- Whenever `heavySensAttrs P p qbar` has at least $\ell$ elements, `topHeavySensAttrs` has
exact cardinality $\ell$. -/
lemma card_topHeavySensAttrs_of_le {Q S : Type*} [Fintype S]
    (P : PMF (Q × S)) (p : ℝ) (qbar : Finset Q) {l : ℕ}
    (hl : l ≤ (heavySensAttrs P p qbar).card) : (topHeavySensAttrs P p qbar l).card = l := by
  simp only [topHeavySensAttrs, Finset.card_map]; exact card_filter_lt_eq hl

/-- Every attribute in `topHeavySensAttrs P p qbar l` has equivalence-class mass at least as
large as any heavy attribute outside `topHeavySensAttrs P p qbar l`. -/
theorem classJointProb_le_of_mem_topHeavySensAttrs {Q S : Type*} [Fintype S]
    (P : PMF (Q × S)) (p : ℝ) (qbar : Finset Q) (l : ℕ) {s s' : S}
    (hs : s ∈ topHeavySensAttrs P p qbar l) (hs'_heavy : s' ∈ heavySensAttrs P p qbar)
    (hs'_notMem : s' ∉ topHeavySensAttrs P p qbar l) :
    classJointProb P qbar s' ≤ classJointProb P qbar s := by
  let H := heavySensAttrs P p qbar
  let e₀ : Fin H.card ≃ ↥H := (Fintype.equivFinOfCardEq (Fintype.card_coe H)).symm
  let f : Fin H.card → ℝ := fun i ↦ classJointProb P qbar (e₀ i).1
  let σ : Equiv.Perm (Fin H.card) := Tuple.sortDesc f
  obtain ⟨i, hi, hi_eq⟩ := Finset.mem_map.mp hs
  have hi_eq' : (e₀ (σ i)).1 = s := hi_eq
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  let j : Fin H.card := σ.symm (e₀.symm ⟨s', hs'_heavy⟩)
  have hj_eq : (e₀ (σ j)).1 = s' := by simp [j]
  have hj_ge : l ≤ j.1 := by
    by_contra hlt; push Not at hlt
    exact hs'_notMem (Finset.mem_map.mpr ⟨j, by simp [hlt], hj_eq⟩)
  have hanti : classJointProb P qbar (e₀ (σ j)).1 ≤ classJointProb P qbar (e₀ (σ i)).1 :=
    Tuple.antitone_sortDesc f (Fin.le_def.mpr (hi.le.trans hj_ge))
  rwa [hi_eq', hj_eq] at hanti

private lemma toOuterMeasure_ne_top {α : Type*} (μ : PMF α) (E : Set α) :
    μ.toOuterMeasure E ≠ ⊤ := by
  rw [PMF.toOuterMeasure_apply]; exact PMF.tsum_indicator_ne_top μ E

private lemma toOuterMeasure_compl_toReal {α : Type*} (μ : PMF α) (E : Set α) :
    (μ.toOuterMeasure E).toReal = 1 - (μ.toOuterMeasure Eᶜ).toReal := by
  have hsum : μ.toOuterMeasure E + μ.toOuterMeasure Eᶜ = 1 := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
      ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
    have hpt : ∀ x, E.indicator μ x + Eᶜ.indicator μ x = μ x :=
      fun x ↦ congr_fun (Set.indicator_self_add_compl E μ) x
    simp_rw [hpt]; exact PMF.tsum_coe μ
  have hreal := congr_arg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (toOuterMeasure_ne_top μ E) (toOuterMeasure_ne_top μ Eᶜ),
    ENNReal.toReal_one] at hreal
  linarith

private lemma toOuterMeasure_mono_toReal {α : Type*} (μ : PMF α) {E₁ E₂ : Set α} (h : E₁ ⊆ E₂) :
    (μ.toOuterMeasure E₁).toReal ≤ (μ.toOuterMeasure E₂).toReal :=
  ENNReal.toReal_mono (toOuterMeasure_ne_top μ E₂) (μ.toOuterMeasure.mono h)

private lemma toOuterMeasure_biUnion_finset_toReal_le {α ι : Type*} (μ : PMF α)
    (s : Finset ι) (E : ι → Set α) :
    (μ.toOuterMeasure (⋃ i ∈ s, E i)).toReal ≤ ∑ i ∈ s, (μ.toOuterMeasure (E i)).toReal := by
  have htop : (∑ i ∈ s, μ.toOuterMeasure (E i)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ toOuterMeasure_ne_top μ (E i)
  exact (ENNReal.toReal_mono htop
    (MeasureTheory.measure_biUnion_finset_le (μ := μ.toOuterMeasure) s E)).trans_eq
    (ENNReal.toReal_sum fun i _ ↦ toOuterMeasure_ne_top μ (E i))

/-- Under an admissible partition `Qbar` and sample size $N$ at least
`mechSampleThreshold P l p δ`, the probability that any equivalence class
$\overline{\mathbf{q}} \in \overline{\mathcal{Q}}$ misses at least one of its top-$\ell$ heavy
sensitive attributes is at most $\delta$. -/
theorem prob_exists_missing_topHeavy_le {Q S : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    [Fintype S] (P : PMF (Q × S)) {l : ℕ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ Fintype.card S)
    {δ : ℝ} (hδ₀ : 0 < δ) {p : ℝ} (hp₀ : 0 < p) (hp : p ≤ sortedMarginalProb P l)
    (hp₁ : p < 1) {Qbar : Finpartition (Finset.univ : Finset Q)}
    (hQbar : IsAdmissiblePartition P l p Qbar) {N : ℕ}
    (hN : mechSampleThreshold P l p δ ≤ (N : ℝ)) :
    ((PMF.iidPMF N P).toOuterMeasure
      {X : Fin N → Q × S | ∃ qbar ∈ Qbar.parts, ∃ s ∈ topHeavySensAttrs P p qbar l,
        sampleClassCount X qbar s = 0}).toReal ≤ δ := by
  let μ := PMF.iidPMF N P
  let E (qbar : Finset Q) (s : S) : Set (Fin N → Q × S) := {X | sampleClassCount X qbar s = 0}
  have hset : {X : Fin N → Q × S | ∃ qbar ∈ Qbar.parts, ∃ s ∈ topHeavySensAttrs P p qbar l,
      sampleClassCount X qbar s = 0} =
      ⋃ qbar ∈ Qbar.parts, ⋃ s ∈ topHeavySensAttrs P p qbar l, E qbar s := by ext X; simp [E]
  have hunion₁ : (μ.toOuterMeasure
      (⋃ qbar ∈ Qbar.parts, ⋃ s ∈ topHeavySensAttrs P p qbar l, E qbar s)).toReal ≤
      (Qbar.parts.card : ℝ) * ((l : ℝ) * (1 - p) ^ N) := by
    refine (toOuterMeasure_biUnion_finset_toReal_le μ Qbar.parts _).trans
      ((Finset.sum_le_sum fun qbar hq ↦ ?_).trans (by rw [Finset.sum_const, nsmul_eq_mul]))
    have hcard := card_topHeavySensAttrs_of_le P p qbar (isAdmissiblePartition_iff.mp hQbar qbar hq)
    refine (toOuterMeasure_biUnion_finset_toReal_le μ (topHeavySensAttrs P p qbar l) _).trans
      ((Finset.sum_le_sum fun s hs ↦
        prob_sampleClassCount_eq_zero_le P N (topHeavySensAttrs_subset P p qbar l hs)).trans ?_)
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have hm_ge : 1 ≤ mechClassBound P l p := one_le_mechClassBound P hl₁ hl₂ hp₀ hp
  have hm_le : (Qbar.parts.card : ℝ) ≤ mechClassBound P l p := lem_help_hp_l_div P hl₁ hp₀ hQbar
  have h1mp_pos : 0 < 1 - p := by linarith
  have hlog_pos : 0 < Real.log (1 / (1 - p)) :=
    Real.log_pos ((one_lt_div h1mp_pos).mpr (by linarith))
  have hN_log :
      Real.log (mechClassBound P l p * (l : ℝ) / δ) ≤ (N : ℝ) * Real.log (1 / (1 - p)) := by
    rwa [mechSampleThreshold_def, div_le_iff₀ hlog_pos] at hN
  have hexp_le : (mechClassBound P l p * (l : ℝ) / δ) * (1 - p) ^ N ≤ 1 := by
    rw [one_div, Real.log_inv] at hN_log
    have hexp := Real.exp_le_one_iff.mpr (by linarith :
      Real.log (mechClassBound P l p * (l : ℝ) / δ) + (N : ℝ) * Real.log (1 - p) ≤ 0)
    rwa [Real.exp_add, Real.exp_log (by positivity), Real.exp_nat_mul,
      Real.exp_log h1mp_pos] at hexp
  have hm_delta : mechClassBound P l p * ((l : ℝ) * (1 - p) ^ N) ≤ δ := by
    have hmul := mul_le_mul_of_nonneg_right hexp_le hδ₀.le
    have hrew : (mechClassBound P l p * (l : ℝ) / δ) * (1 - p) ^ N * δ =
        mechClassBound P l p * ((l : ℝ) * (1 - p) ^ N) := by field_simp [hδ₀.ne']
    linarith
  rw [hset]; exact hunion₁.trans ((mul_le_mul_of_nonneg_right hm_le (by positivity)).trans hm_delta)

/-- For $\delta \in (0, 1)$, $0 < p \le p_\ell$, and $p < 1$ on a nonempty quasi-identifier
alphabet, the sample threshold is strictly positive and the integer sample size is at least
$1$. -/
theorem mechSampleThreshold_pos_and_one_le_sampleSize {Q S : Type*} [Fintype Q] [Nonempty Q]
    [Fintype S] (P : PMF (Q × S)) {l : ℕ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ Fintype.card S)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) {p : ℝ} (hp₀ : 0 < p)
    (hp : p ≤ sortedMarginalProb P l) (hp₁ : p < 1) :
    0 < mechSampleThreshold P l p δ ∧ 1 ≤ mechSampleSize P l p δ := by
  have hm_ge : 1 ≤ mechClassBound P l p := one_le_mechClassBound P hl₁ hl₂ hp₀ hp
  have hl_ge : (1 : ℝ) ≤ l := by exact_mod_cast hl₁
  have hquot_gt : 1 < mechClassBound P l p * (l : ℝ) / δ :=
    (one_lt_div hδ₀).mpr (lt_of_lt_of_le hδ₁ (by nlinarith))
  have hden_pos : 0 < Real.log (1 / (1 - p)) :=
    Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith))
  have hthresh_pos : 0 < mechSampleThreshold P l p δ := by
    rw [mechSampleThreshold_def]; exact div_pos (Real.log_pos hquot_gt) hden_pos
  exact ⟨hthresh_pos, by
    rw [mechSampleSize_def]; exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hthresh_pos).ne'⟩

/-- If a sample tuple `Y` hits every attribute in `topHeavySensAttrs P p qbar l` for every
equivalence class `qbar` of an admissible partition `Qbar`, then `anonymizeSamples Y Qbar`
satisfies deterministic $\ell$-diversity. -/
theorem isLDiverse_anonymizeSamples_of_topHeavy {Q S : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype S] {N : ℕ} (P : PMF (Q × S)) {l : ℕ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ Fintype.card S)
    {p : ℝ} {Qbar : Finpartition (Finset.univ : Finset Q)}
    (hQbar : IsAdmissiblePartition P l p Qbar) {Y : Fin N → Q × S}
    (hY : ∀ qbar ∈ Qbar.parts, ∀ s ∈ topHeavySensAttrs P p qbar l,
      sampleClassCount Y qbar s ≠ 0) :
    (anonymizeSamples Y Qbar).IsLDiverse l := by
  rw [AnonymizedDataset.isLDiverse_def]; refine ⟨hl₁, hl₂, fun qbar hq _ ↦ ?_⟩
  rw [anonymizeSamples_classes] at hq
  rw [distinctSensCount_def,
    ← card_topHeavySensAttrs_of_le P p qbar (isAdmissiblePartition_iff.mp hQbar qbar hq)]
  refine Finset.card_le_card fun s hs ↦ ?_
  rw [mem_distinctSensAttrs_iff, anonymizeSamples_count_eq_sampleClassCount Y hq]
  exact Nat.pos_of_ne_zero (hY qbar hq s hs)

/-- Any dataset anonymized via the central-agency mechanism with an admissible partition `Qbar`
and sample count `(N : ℝ) ≥ mechSampleThreshold P l p δ` obeys approximate
$(\ell,\delta)$-diversity. -/
theorem thm_mech_l_delta_diverse {Q S : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    [Fintype S] (P : PMF (Q × S)) {l : ℕ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ Fintype.card S)
    {δ : ℝ} (hδ₀ : 0 < δ) {p : ℝ} (hp₀ : 0 < p) (hp : p ≤ sortedMarginalProb P l)
    (hp₁ : p < 1) {Qbar : Finpartition (Finset.univ : Finset Q)}
    (hQbar : IsAdmissiblePartition P l p Qbar) {N : ℕ}
    (hN : mechSampleThreshold P l p δ ≤ (N : ℝ)) :
    IsApproxLDiverse (mechAnonymizedPMF P Qbar N) l δ := by
  rw [isApproxLDiverse_iff, mechAnonymizedPMF_def, PMF.toOuterMeasure_map_apply]
  change 1 - δ ≤
    ((PMF.iidPMF N P).toOuterMeasure {X | (anonymizeSamples X Qbar).IsLDiverse l}).toReal
  rw [toOuterMeasure_compl_toReal]
  have hsub : ({X : Fin N → Q × S | (anonymizeSamples X Qbar).IsLDiverse l})ᶜ ⊆
      {X | ∃ qbar ∈ Qbar.parts, ∃ s ∈ topHeavySensAttrs P p qbar l,
        sampleClassCount X qbar s = 0} := by
    intro X hX; by_contra hno_miss
    change ¬ ∃ qbar ∈ Qbar.parts, ∃ s ∈ topHeavySensAttrs P p qbar l,
      sampleClassCount X qbar s = 0 at hno_miss
    push Not at hno_miss
    exact hX (isLDiverse_anonymizeSamples_of_topHeavy P hl₁ hl₂ hQbar hno_miss)
  have hfail := (toOuterMeasure_mono_toReal (PMF.iidPMF N P) hsub).trans
    (prob_exists_missing_topHeavy_le P hl₁ hl₂ hδ₀ hp₀ hp hp₁ hQbar hN)
  linarith

/-- Specialization of the mechanism anonymity guarantee to the concrete integer sample size
`mechSampleSize P l p δ` for $\delta \in (0, 1)$, proving both positive sample count and
$(\ell,\delta)$-diversity. -/
theorem thm_mech_l_delta_diverse_sampleSize {Q S : Type*} [Fintype Q] [DecidableEq Q]
    [Nonempty Q] [Fintype S] (P : PMF (Q × S)) {l : ℕ} (hl₁ : 1 ≤ l)
    (hl₂ : l ≤ Fintype.card S) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) {p : ℝ}
    (hp₀ : 0 < p) (hp : p ≤ sortedMarginalProb P l) (hp₁ : p < 1)
    {Qbar : Finpartition (Finset.univ : Finset Q)} (hQbar : IsAdmissiblePartition P l p Qbar) :
    1 ≤ mechSampleSize P l p δ ∧
      IsApproxLDiverse (mechAnonymizedPMF P Qbar (mechSampleSize P l p δ)) l δ :=
  ⟨(mechSampleThreshold_pos_and_one_le_sampleSize P hl₁ hl₂ hδ₀ hδ₁ hp₀ hp hp₁).2,
    thm_mech_l_delta_diverse P hl₁ hl₂ hδ₀ hp₀ hp hp₁ hQbar
      (by rw [mechSampleSize_def]; exact Nat.le_ceil _)⟩

/-- On a nontrivial sensitive-attribute alphabet `S` with full marginal support, $p < 1$ holds
automatically from $p \le p_\ell$, so the mechanism achieves $(\ell,\delta)$-diversity without
assuming $p < 1$ separately. -/
theorem thm_mech_l_delta_diverse_of_nontrivial {Q S : Type*} [Fintype Q] [DecidableEq Q]
    [Nonempty Q] [Fintype S] [Nontrivial S] (P : PMF (Q × S))
    (hsupp : ∀ s : S, s ∈ (P.map Prod.snd).support) {l : ℕ} (hl₁ : 1 ≤ l)
    (hl₂ : l ≤ Fintype.card S) {δ : ℝ} (hδ₀ : 0 < δ) {p : ℝ} (hp₀ : 0 < p)
    (hp : p ≤ sortedMarginalProb P l) {Qbar : Finpartition (Finset.univ : Finset Q)}
    (hQbar : IsAdmissiblePartition P l p Qbar) {N : ℕ}
    (hN : mechSampleThreshold P l p δ ≤ (N : ℝ)) :
    IsApproxLDiverse (mechAnonymizedPMF P Qbar N) l δ :=
  thm_mech_l_delta_diverse P hl₁ hl₂ hδ₀ hp₀ hp
    (lt_of_le_of_lt hp (sortedMarginalProb_lt_one_of_nontrivial P hsupp hl₁ hl₂)) hQbar hN

/-! ### Counterexample to literal exact-level $(\ell,\delta)$-diversity -/

/-- On `Q = Fin 2` and `S = Fin 3` under the uniform distribution, singleton partition `⊥`,
$\ell = 2$, $p = 1/6$, $N = 30$, and $\delta = 4 (5/6)^{30} \in (0, 1)$, all standing and
mechanism hypotheses hold with exact integer sample threshold `mechSampleThreshold = 30` and
`IsApproxLDiverse` holds, yet `HasExactApproxLDiversity` fails because all $6$ attribute pairs
occur simultaneously with probability exceeding $\delta$. -/
theorem not_hasExactApproxLDiversity_counterexample :
    let P : PMF (Fin 2 × Fin 3) := PMF.uniformFintype (Fin 2 × Fin 3)
    let Qbar : Finpartition (Finset.univ : Finset (Fin 2)) := ⊥
    let δ : ℝ := 4 * (5 / 6 : ℝ) ^ 30
    (∀ q : Fin 2, q ∈ (P.map Prod.fst).support) ∧ (∀ s : Fin 3, s ∈ (P.map Prod.snd).support) ∧
      0 < δ ∧ δ < 1 ∧ (1 / 6 : ℝ) ≤ sortedMarginalProb P 2 ∧
      IsAdmissiblePartition P 2 (1 / 6) Qbar ∧ mechSampleThreshold P 2 (1 / 6) δ = 30 ∧
      IsApproxLDiverse (mechAnonymizedPMF P Qbar 30) 2 δ ∧
      ¬ HasExactApproxLDiversity (mechAnonymizedPMF P Qbar 30) 2 δ := by
  let P : PMF (Fin 2 × Fin 3) := PMF.uniformFintype (Fin 2 × Fin 3)
  let Qbar : Finpartition (Finset.univ : Finset (Fin 2)) := ⊥
  let δ : ℝ := 4 * (5 / 6 : ℝ) ^ 30
  have hP_val : ∀ x : Fin 2 × Fin 3, (P x).toReal = 1 / 6 := fun x ↦ by
    rw [PMF.uniformFintype_apply, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; norm_num
  have hsupp_fst : ∀ q : Fin 2, q ∈ (P.map Prod.fst).support := fun q ↦
    (PMF.mem_support_map_iff _ _ _).mpr ⟨(q, 0), by simp [P, PMF.support_uniformFintype], rfl⟩
  have hsupp_snd : ∀ s : Fin 3, s ∈ (P.map Prod.snd).support := fun s ↦
    (PMF.mem_support_map_iff _ _ _).mpr ⟨(0, s), by simp [P, PMF.support_uniformFintype], rfl⟩
  have hmarg_snd : ∀ s : Fin 3, ((P.map Prod.snd) s).toReal = 1 / 3 := fun s ↦ by
    rw [← classJointProb_univ, classJointProb_def, Fin.sum_univ_two, hP_val, hP_val]; norm_num
  have hp2 : sortedMarginalProb P 2 = 1 / 3 :=
    sortedMarginalProb_eq_of_const_snd P hmarg_snd (by decide) (by simp)
  have hp3 : sortedMarginalProb P 3 = 1 / 3 :=
    sortedMarginalProb_eq_of_const_snd P hmarg_snd (by decide) (by simp)
  have hp_le : (1 / 6 : ℝ) ≤ sortedMarginalProb P 2 := by rw [hp2]; norm_num
  have hδ₀ : 0 < δ := by dsimp [δ]; norm_num
  have hδ₁ : δ < 1 := by dsimp [δ]; norm_num
  have hadm : IsAdmissiblePartition P 2 (1 / 6) Qbar := by
    rw [isAdmissiblePartition_iff]; intro qbar hqbar
    obtain ⟨q, -, rfl⟩ := Finpartition.mem_bot_iff.mp hqbar
    rw [show heavySensAttrs P (1 / 6) {q} = Finset.univ by
      ext s; simp [mem_heavySensAttrs_iff, classJointProb_def, hP_val]]; decide
  have hm_eq : mechClassBound P 2 (1 / 6) = 2 := by
    rw [mechClassBound_def, Fintype.card_fin,
      show Finset.Icc 2 (Fintype.card (Fin 3)) = {2, 3} by rw [Fintype.card_fin]; decide,
      Finset.sum_pair (by decide), hp2, hp3]; norm_num
  have hthresh : mechSampleThreshold P 2 (1 / 6) δ = 30 := by
    rw [mechSampleThreshold_def, hm_eq]
    have hlog_ne : Real.log (6 / 5 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [show (2 : ℝ) * (2 : ℕ) / δ = (6 / 5 : ℝ) ^ 30 by dsimp [δ]; norm_num,
      show (1 : ℝ) / (1 - 1 / 6) = 6 / 5 by norm_num, Real.log_pow,
      mul_div_cancel_right₀ _ hlog_ne]; norm_num
  have happrox : IsApproxLDiverse (mechAnonymizedPMF P Qbar 30) 2 δ :=
    thm_mech_l_delta_diverse P (by decide) (by simp) hδ₀ (by norm_num) hp_le (by norm_num)
      hadm (by linarith [hthresh])
  have hnot_exact : ¬ HasExactApproxLDiversity (mechAnonymizedPMF P Qbar 30) 2 δ := by
    rw [hasExactApproxLDiversity_def, mechAnonymizedPMF_def, PMF.toOuterMeasure_map_apply]
    intro hexact
    let A : Set (Fin 30 → Fin 2 × Fin 3) := {X | (anonymizeSamples X Qbar).HasExactLDiversity 2}
    let E (p : Fin 2 × Fin 3) : Set (Fin 30 → Fin 2 × Fin 3) :=
      {X | sampleClassCount X {p.1} p.2 = 0}
    have hsub : A ⊆ ⋃ pair ∈ (Finset.univ : Finset (Fin 2 × Fin 3)), E pair := by
      intro X hX; by_contra hno_zero
      have hpos : ∀ (q : Fin 2) (s : Fin 3), 0 < sampleClassCount X {q} s := fun q s ↦
        Nat.pos_of_ne_zero fun h0 ↦ hno_zero (Set.mem_iUnion₂.mpr ⟨(q, s), Finset.mem_univ _, h0⟩)
      have hdiv3 : (anonymizeSamples X Qbar).IsLDiverse 3 := by
        rw [AnonymizedDataset.isLDiverse_def]; refine ⟨by decide, by simp, fun qbar hq _ ↦ ?_⟩
        rw [anonymizeSamples_classes] at hq
        obtain ⟨q, -, rfl⟩ := Finpartition.mem_bot_iff.mp hq
        rw [distinctSensCount_def, show distinctSensAttrs ((anonymizeSamples X Qbar).count {q}) =
          Finset.univ by ext s; rw [mem_distinctSensAttrs_iff,
            anonymizeSamples_count_eq_sampleClassCount X hq]; simpa using hpos q s]; decide
      have hgreat : IsGreatest {l' : ℕ | (anonymizeSamples X Qbar).IsLDiverse l'} 2 := by
        rwa [← AnonymizedDataset.hasExactLDiversity_def]
      exact absurd (hgreat.2 hdiv3) (by decide)
    have hprob_le : ((PMF.iidPMF 30 P).toOuterMeasure A).toReal ≤ 6 * (5 / 6 : ℝ) ^ 30 := calc
      ((PMF.iidPMF 30 P).toOuterMeasure A).toReal
        ≤ ∑ pair : Fin 2 × Fin 3, ((PMF.iidPMF 30 P).toOuterMeasure (E pair)).toReal :=
            (toOuterMeasure_mono_toReal (PMF.iidPMF 30 P) hsub).trans
              (toOuterMeasure_biUnion_finset_toReal_le (PMF.iidPMF 30 P) Finset.univ _)
      _ = ∑ _pair : Fin 2 × Fin 3, (5 / 6 : ℝ) ^ 30 := Finset.sum_congr rfl fun pair _ ↦ by
            rw [prob_sampleClassCount_eq_zero_eq, classJointProb_def, Finset.sum_singleton, hP_val]
            norm_num
      _ = 6 * (5 / 6 : ℝ) ^ 30 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              Fintype.card_fin, nsmul_eq_mul]; norm_num
    exact (by dsimp [δ]; norm_num : ¬ (1 - δ ≤ 6 * (5 / 6 : ℝ) ^ 30)) (hexact.trans hprob_le)
  exact ⟨hsupp_fst, hsupp_snd, hδ₀, hδ₁, hp_le, hadm, hthresh, happrox, hnot_exact⟩

end Papers.arxiv_2506_18405
