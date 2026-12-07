module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongxuan Yang, "Variational principles for
   BS dimension under amenable group actions", arXiv:2507.00703,
   https://arxiv.org/abs/2507.00703v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2507_00703.Defs

import Mathlib.Analysis.PSeries

/-!
# Basic BS Dimension Theory and Bowen's Equation

Develops the compact `5r` covering lemma, monotonicity and countable stability of BS dimension,
equivalence between supremum- and center-evaluated BS dimensions, and Bowen's equation relating BS
dimension to Pesin–Pitskel topological pressure under continuous group actions.

## Main declarations

- **5r covering (`Lemma \ref{cover}`)**:
  `exists_finset_ball_five_cover`, `exists_finset_actionBowenBall_five_cover`,
  `exists_finset_actionBowenClosedBall_five_cover`.
- **BS dimension properties**:
  `bsDim_eq_altBSDim`, `bsScaleDim_mono`, `altBSScaleDim_mono`,
  `bsScaleDim_iUnion_eq_iSup`, `altBSScaleDim_iUnion_eq_iSup`,
  `bsDim_mono`, `bsDim_iUnion_eq_iSup`, `altBSDim_mono`, `altBSDim_iUnion_eq_iSup`.
- **Bowen's equation**:
  `pesinPitskelPressure_neg_smul_eq_zero_iff`,
  `existsUnique_pesinPitskelPressure_eq_zero`,
  `bsDim_eq_ofReal_of_pesinPitskelPressure_eq_zero`.

## Source correspondence

Corresponds to Sections 2.1, 2.3, and `Lemma \ref{cover}` of Zhongxuan Yang, *Variational
principles for BS dimension under amenable group actions* (`1.tex`,
`arXiv:2507.00703v2`):
- `Proposition \ref{inter}`: `bsDim_eq_altBSDim`
- `Proposition \ref{prop 2.21}`: `bsDim_mono`, `bsDim_iUnion_eq_iSup`
- `Theorem \ref{bowen}`: `pesinPitskelPressure_neg_smul_eq_zero_iff`,
  `existsUnique_pesinPitskelPressure_eq_zero`, `bsDim_eq_ofReal_of_pesinPitskelPressure_eq_zero`
- `Lemma \ref{cover}`: `exists_finset_ball_five_cover`,
  `exists_finset_actionBowenBall_five_cover`, `exists_finset_actionBowenClosedBall_five_cover`

## Formalization Notes

- `Theorem \ref{bowen}` requires `H.Nonempty` and `bsDim F Φ H < ⊤` for a finite real root `t` to
  exist (`pesinPitskelPressure_neg_smul_eq_zero_iff` characterizes the general case).
-/

public section

open Dynamics ENNReal Filter MeasureTheory Set Topology
open scoped NNReal

namespace Papers.arxiv_2507_00703

section FiveCovering

private lemma exists_finset_five_cover_aux {X ι : Type*} (B B5 : ι → Set X)
    (hself : ∀ i : ι, (B i).Nonempty)
    (hfive : ∀ i j m : ι, (B m ∩ B i).Nonempty → (B m ∩ B j).Nonempty → B i ⊆ B5 j)
    (hfin : ∃ N : ℕ, ∀ J : Finset ι,
      (J : Set ι).Pairwise (fun i j ↦
        Disjoint {k : ι | (B k ∩ B i).Nonempty} {k : ι | (B k ∩ B j).Nonempty}) → J.card ≤ N) :
    ∃ J : Finset ι,
      (J : Set ι).Pairwise (fun i j ↦
        Disjoint {k : ι | (B k ∩ B i).Nonempty} {k : ι | (B k ∩ B j).Nonempty}) ∧
      (⋃ i : ι, B i) ⊆ ⋃ j ∈ J, B5 j := by
  classical
  let I : ι → Set ι := fun i ↦ {k : ι | (B k ∩ B i).Nonempty}
  let S : Set ℕ := {n : ℕ | ∃ J : Finset ι,
    J.card = n ∧ (J : Set ι).Pairwise fun i j ↦ Disjoint (I i) (I j)}
  obtain ⟨N, hN⟩ := hfin
  have hS_ne : S.Nonempty := ⟨0, ∅, Finset.card_empty, by simp⟩
  have hS_bdd : BddAbove S := ⟨N, fun _ ⟨J, hJn, hJ⟩ ↦ hJn ▸ hN J hJ⟩
  obtain ⟨J, hJcard, hJ⟩ := Nat.sSup_mem hS_ne hS_bdd
  refine ⟨J, hJ, ?_⟩
  refine iUnion_subset fun k ↦ ?_
  have h_ex : ∃ j ∈ J, (I k ∩ I j).Nonempty := by
    by_cases hk : k ∈ J
    · obtain ⟨x, hx⟩ := hself k
      exact ⟨k, hk, k, ⟨x, hx, hx⟩, ⟨x, hx, hx⟩⟩
    · by_contra! hdisj
      have hJ' : ((insert k J : Finset ι) : Set ι).Pairwise fun i j ↦ Disjoint (I i) (I j) := by
        rw [Finset.coe_insert]
        refine Set.pairwise_insert.mpr ⟨hJ, fun j hj _ ↦ ?_⟩
        have hd := Set.disjoint_iff_inter_eq_empty.mpr (hdisj j hj)
        exact ⟨hd, hd.symm⟩
      have hle := le_csSup hS_bdd ⟨insert k J, rfl, hJ'⟩
      rw [Finset.card_insert_of_notMem hk, hJcard] at hle
      omega
  obtain ⟨j, hj, m, hmk, hmj⟩ := h_ex
  exact (hfive k j m hmk hmj).trans (subset_biUnion_of_mem (u := fun j ↦ B5 j) hj)

/-- **Compact metric `5r` covering lemma** (`Lemma \ref{cover}`): for any indexed family of open
`r`-balls in a compact pseudometric space, there is a finite subcollection whose intersection
neighborhoods `I(i)` are pairwise disjoint and whose `5r`-dilations cover the full union. -/
theorem exists_finset_ball_five_cover {X ι : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (x : ι → X) {r : ℝ} (hr : 0 < r) :
    let I : ι → Set ι := fun i ↦ {j : ι | (Metric.ball (x j) r ∩ Metric.ball (x i) r).Nonempty}
    ∃ J : Finset ι, (J : Set ι).Pairwise (fun i j ↦ Disjoint (I i) (I j)) ∧
      (⋃ i : ι, Metric.ball (x i) r) ⊆ ⋃ j ∈ J, Metric.ball (x j) (5 * r) := by
  classical
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun c : X ↦ Metric.ball c (r / 2))
    (fun _ ↦ Metric.isOpen_ball) (fun y _ ↦ mem_iUnion.mpr ⟨y, Metric.mem_ball_self (half_pos hr)⟩)
  refine exists_finset_five_cover_aux (fun i ↦ Metric.ball (x i) r)
    (fun i ↦ Metric.ball (x i) (5 * r)) (fun i ↦ ⟨x i, Metric.mem_ball_self hr⟩) ?_ ⟨t.card, ?_⟩
  · intro i j m ⟨z₁, hzm, hzi⟩ ⟨z₂, hzm', hzj⟩ y hyi
    rw [Metric.mem_ball] at hzm hzi hzm' hzj hyi ⊢
    have h1 : dist y (x i) < r := hyi
    have h2 : dist (x i) z₁ < r := by rw [dist_comm]; exact hzi
    have h3 : dist z₁ (x m) < r := hzm
    have h4 : dist (x m) z₂ < r := by rw [dist_comm]; exact hzm'
    have h5 : dist z₂ (x j) < r := hzj
    linarith [dist_triangle y (x i) (x j), dist_triangle (x i) z₁ (x j),
      dist_triangle z₁ (x m) (x j), dist_triangle (x m) z₂ (x j)]
  · intro J hJ
    have hcov : ∀ i : J, ∃ c ∈ t, x i.1 ∈ Metric.ball c (r / 2) := fun i ↦ by
      simpa using ht (mem_univ (x i.1))
    choose φ hφt hφb using hcov
    have hinj : Function.Injective (fun i : J ↦ (⟨φ i, hφt i⟩ : t)) := by
      intro i j hij
      by_contra hne
      have hdisj : Disjoint {k : ι | (Metric.ball (x k) r ∩ Metric.ball (x i.1) r).Nonempty}
          {k : ι | (Metric.ball (x k) r ∩ Metric.ball (x j.1) r).Nonempty} :=
        hJ i.2 j.2 (Subtype.coe_injective.ne hne)
      have hdist : dist (x i.1) (x j.1) < r := by
        have hceq : φ i = φ j := congrArg Subtype.val hij
        have h1 : dist (x i.1) (φ i) < r / 2 := Metric.mem_ball.mp (hφb i)
        have h2 : dist (φ i) (x j.1) < r / 2 := by
          rw [dist_comm, hceq]; exact Metric.mem_ball.mp (hφb j)
        exact (dist_triangle _ _ _).trans_lt (by linarith)
      have hj_inter : (Metric.ball (x j.1) r ∩ Metric.ball (x i.1) r).Nonempty :=
        ⟨x j.1, Metric.mem_ball_self hr, Metric.mem_ball.mpr (by rw [dist_comm]; exact hdist)⟩
      exact (Set.disjoint_left.mp hdisj hj_inter)
        ⟨x j.1, Metric.mem_ball_self hr, Metric.mem_ball_self hr⟩
    rw [← Fintype.card_coe J, ← Fintype.card_coe t]
    exact Fintype.card_le_of_injective _ hinj

private lemma exists_finset_actionBowenBall_half_cover {G X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [SMul G X] [ContinuousConstSMul G X] (F : Finset G) {r : ℝ} (hr : 0 < r) :
    ∃ t : Finset X, ∀ x : X, ∃ c ∈ t, x ∈ actionBowenBall (F : Set G) c (r / 2) := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun c : X ↦ actionBowenBall (F : Set G) c (r / 2))
    (fun c ↦ isOpen_actionBowenBall F.finite_toSet c (r / 2))
    (fun y _ ↦ mem_iUnion.mpr ⟨y, mem_actionBowenBall_self _ y (half_pos hr)⟩)
  exact ⟨t, fun x ↦ by simpa using ht (mem_univ x)⟩

/-- **Bowen-metric `5r` covering lemma** (open Bowen balls, `Lemma \ref{cover}` applied to
`d_F`). -/
theorem exists_finset_actionBowenBall_five_cover {G X ι : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [SMul G X] [ContinuousConstSMul G X] (F : Finset G) (x : ι → X)
    {r : ℝ} (hr : 0 < r) :
    let I : ι → Set ι := fun i ↦
      {j : ι | (actionBowenBall (F : Set G) (x j) r ∩
        actionBowenBall (F : Set G) (x i) r).Nonempty}
    ∃ J : Finset ι, (J : Set ι).Pairwise (fun i j ↦ Disjoint (I i) (I j)) ∧
      (⋃ i : ι, actionBowenBall (F : Set G) (x i) r) ⊆
        ⋃ j ∈ J, actionBowenBall (F : Set G) (x j) (5 * r) := by
  classical
  obtain ⟨t, ht⟩ := exists_finset_actionBowenBall_half_cover (X := X) F hr
  refine exists_finset_five_cover_aux (fun i ↦ actionBowenBall (F : Set G) (x i) r)
    (fun i ↦ actionBowenBall (F : Set G) (x i) (5 * r))
    (fun i ↦ ⟨x i, mem_actionBowenBall_self _ (x i) hr⟩) ?_ ⟨t.card, ?_⟩
  · intro i j m ⟨z₁, hzm, hzi⟩ ⟨z₂, hzm', hzj⟩ y hyi g hg
    have h1 := mem_actionBowenBall_iff.mp hyi g hg
    have h2 : dist (g • x i) (g • z₁) < r := by rw [dist_comm]; exact hzi g hg
    have h3 := mem_actionBowenBall_iff.mp hzm g hg
    have h4 : dist (g • x m) (g • z₂) < r := by rw [dist_comm]; exact hzm' g hg
    have h5 := mem_actionBowenBall_iff.mp hzj g hg
    linarith [dist_triangle (g • y) (g • x i) (g • x j),
      dist_triangle (g • x i) (g • z₁) (g • x j),
      dist_triangle (g • z₁) (g • x m) (g • x j),
      dist_triangle (g • x m) (g • z₂) (g • x j)]
  · intro J hJ
    choose φ hφt hφb using fun i : J ↦ ht (x i.1)
    have hinj : Function.Injective (fun i : J ↦ (⟨φ i, hφt i⟩ : t)) := by
      intro i j hij
      by_contra hne
      have hdisj := hJ i.2 j.2 (Subtype.coe_injective.ne hne)
      have hceq : φ i = φ j := congrArg Subtype.val hij
      have hji : x i.1 ∈ actionBowenBall (F : Set G) (x j.1) r := fun g hg ↦ by
        have ha : dist (g • x i.1) (g • φ i) < r / 2 := (hφb i) g hg
        have hb : dist (g • φ i) (g • x j.1) < r / 2 := by
          rw [dist_comm, hceq]; exact (hφb j) g hg
        exact (dist_triangle (g • x i.1) (g • φ i) (g • x j.1)).trans_lt (by linarith)
      exact (Set.disjoint_left.mp hdisj
        ⟨x i.1, mem_actionBowenBall_self _ (x i.1) hr, mem_actionBowenBall_self _ (x i.1) hr⟩)
        ⟨x i.1, mem_actionBowenBall_self _ (x i.1) hr, hji⟩
    rw [← Fintype.card_coe J, ← Fintype.card_coe t]
    exact Fintype.card_le_of_injective _ hinj

/-- **Bowen-metric `5r` covering lemma for closed Bowen balls** (`Lemma \ref{cover}` applied to
closed balls in `d_F`). -/
theorem exists_finset_actionBowenClosedBall_five_cover {G X ι : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [SMul G X] [ContinuousConstSMul G X] (F : Finset G) (x : ι → X)
    {r : ℝ} (hr : 0 < r) :
    let I : ι → Set ι := fun i ↦
      {j : ι | (actionBowenClosedBall (F : Set G) (x j) r ∩
        actionBowenClosedBall (F : Set G) (x i) r).Nonempty}
    ∃ J : Finset ι, (J : Set ι).Pairwise (fun i j ↦ Disjoint (I i) (I j)) ∧
      (⋃ i : ι, actionBowenClosedBall (F : Set G) (x i) r) ⊆
        ⋃ j ∈ J, actionBowenClosedBall (F : Set G) (x j) (5 * r) := by
  classical
  obtain ⟨t, ht⟩ := exists_finset_actionBowenBall_half_cover (X := X) F hr
  refine exists_finset_five_cover_aux (fun i ↦ actionBowenClosedBall (F : Set G) (x i) r)
    (fun i ↦ actionBowenClosedBall (F : Set G) (x i) (5 * r))
    (fun i ↦ ⟨x i, mem_actionBowenClosedBall_self _ (x i) hr.le⟩) ?_ ⟨t.card, ?_⟩
  · intro i j m ⟨z₁, hzm, hzi⟩ ⟨z₂, hzm', hzj⟩ y hyi
    rw [mem_actionBowenClosedBall_iff]
    intro g hg
    have h1 := mem_actionBowenClosedBall_iff.mp hyi g hg
    have h2 : dist (g • x i) (g • z₁) ≤ r := by
      rw [dist_comm]; exact mem_actionBowenClosedBall_iff.mp hzi g hg
    have h3 := mem_actionBowenClosedBall_iff.mp hzm g hg
    have h4 : dist (g • x m) (g • z₂) ≤ r := by
      rw [dist_comm]; exact mem_actionBowenClosedBall_iff.mp hzm' g hg
    have h5 := mem_actionBowenClosedBall_iff.mp hzj g hg
    linarith [dist_triangle (g • y) (g • x i) (g • x j),
      dist_triangle (g • x i) (g • z₁) (g • x j),
      dist_triangle (g • z₁) (g • x m) (g • x j),
      dist_triangle (g • x m) (g • z₂) (g • x j)]
  · intro J hJ
    choose φ hφt hφb using fun i : J ↦ ht (x i.1)
    have hinj : Function.Injective (fun i : J ↦ (⟨φ i, hφt i⟩ : t)) := by
      intro i j hij
      by_contra hne
      have hdisj := hJ i.2 j.2 (Subtype.coe_injective.ne hne)
      have hceq : φ i = φ j := congrArg Subtype.val hij
      have hji : x i.1 ∈ actionBowenClosedBall (F : Set G) (x j.1) r :=
        mem_actionBowenClosedBall_iff.mpr fun g hg ↦ by
          have ha : dist (g • x i.1) (g • φ i) < r / 2 := (hφb i) g hg
          have hb : dist (g • φ i) (g • x j.1) < r / 2 := by
            rw [dist_comm, hceq]; exact (hφb j) g hg
          linarith [dist_triangle (g • x i.1) (g • φ i) (g • x j.1)]
      exact (Set.disjoint_left.mp hdisj
        ⟨x i.1, mem_actionBowenClosedBall_self _ (x i.1) hr.le,
          mem_actionBowenClosedBall_self _ (x i.1) hr.le⟩)
        ⟨x i.1, mem_actionBowenClosedBall_self _ (x i.1) hr.le, hji⟩
    rw [← Fintype.card_coe J, ← Fintype.card_coe t]
    exact Fintype.card_le_of_injective _ hinj

end FiveCovering

section OptionPremeasureAux

variable {G X : Type*} [Monoid G] [PseudoMetricSpace X] [MulAction G X]

private noncomputable def optionCost (w : X × ℕ → ℝ≥0∞) (u : ℕ → Option (X × ℕ)) : ℝ≥0∞ :=
  ∑' i : ℕ, match u i with | none => 0 | some p => w p

private noncomputable def optionPre (F : ℕ → Finset G) (H : Set X) (N : ℕ) (ε : ℝ)
    (w : X × ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (u : ℕ → Option (X × ℕ))
    (_ : ∀ i p, u i = some p → N ≤ p.2)
    (_ : H ⊆ ⋃ i, ⋃ p ∈ u i, actionBowenBall (F p.2 : Set G) p.1 ε), optionCost w u

private noncomputable def optionMeas (F : ℕ → Finset G) (H : Set X) (ε : ℝ)
    (w : X × ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ N : ℕ, optionPre F H N ε w

private lemma optionPre_mono_horizon (F : ℕ → Finset G) (H : Set X) (ε : ℝ) (w : X × ℕ → ℝ≥0∞) :
    Monotone (fun N ↦ optionPre F H N ε w) := by
  intro N₁ N₂ hN
  exact iInf_mono fun _ ↦ iInf_mono' fun hu ↦ ⟨fun i p hp ↦ hN.trans (hu i p hp), le_rfl⟩

private lemma optionPre_mono_subset (F : ℕ → Finset G) {H₁ H₂ : Set X} (hH : H₁ ⊆ H₂)
    (N : ℕ) (ε : ℝ) (w : X × ℕ → ℝ≥0∞) :
    optionPre F H₁ N ε w ≤ optionPre F H₂ N ε w :=
  iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono' fun hc ↦ ⟨hH.trans hc, le_rfl⟩

private lemma optionMeas_mono_subset (F : ℕ → Finset G) {H₁ H₂ : Set X} (hH : H₁ ⊆ H₂)
    (ε : ℝ) (w : X × ℕ → ℝ≥0∞) :
    optionMeas F H₁ ε w ≤ optionMeas F H₂ ε w :=
  iSup_mono fun N ↦ optionPre_mono_subset F hH N ε w

private lemma optionPre_mono_weight (F : ℕ → Finset G) (H : Set X) (N : ℕ) (ε : ℝ)
    {w₁ w₂ : X × ℕ → ℝ≥0∞} (hw : ∀ p, w₁ p ≤ w₂ p) :
    optionPre F H N ε w₁ ≤ optionPre F H N ε w₂ := by
  refine iInf_mono fun u ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦ tsum_le_tsum fun i ↦ ?_
  cases u i with
  | none => exact le_rfl
  | some p => exact hw p

private lemma optionMeas_mono_weight (F : ℕ → Finset G) (H : Set X) (ε : ℝ)
    {w₁ w₂ : X × ℕ → ℝ≥0∞} (hw : ∀ p, w₁ p ≤ w₂ p) :
    optionMeas F H ε w₁ ≤ optionMeas F H ε w₂ :=
  iSup_mono fun N ↦ optionPre_mono_weight F H N ε hw

private lemma optionPre_anti_radius (F : ℕ → Finset G) (H : Set X) (N : ℕ)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {w₁ w₂ : X × ℕ → ℝ≥0∞} (hw : ∀ p, w₂ p ≤ w₁ p) :
    optionPre F H N ε₂ w₂ ≤ optionPre F H N ε₁ w₁ :=
  iInf_mono fun u ↦ iInf_mono fun _ ↦ iInf_mono' fun hc ↦
    ⟨hc.trans (iUnion_mono fun _ ↦ iUnion₂_mono fun p _ ↦
      actionBowenBall_mono (F p.2 : Set G) p.1 hε),
      tsum_le_tsum fun i ↦ by cases u i with | none => exact le_rfl | some p => exact hw p⟩

private lemma optionPre_empty (F : ℕ → Finset G) (N : ℕ) (ε : ℝ) (w : X × ℕ → ℝ≥0∞) :
    optionPre F ∅ N ε w = 0 :=
  nonpos_iff_eq_zero.mp <|
    (iInf_le_of_le (fun _ ↦ none) (iInf₂_le (fun _ _ h ↦ by simp at h)
      (empty_subset _))).trans_eq (by simp [optionCost])

private lemma optionPre_le_finset_sum {ι : Type*} (F : ℕ → Finset G) (H : Set X) (N : ℕ) (ε : ℝ)
    (w : X × ℕ → ℝ≥0∞) (J : Finset ι) (p : ι → X × ℕ) (hpN : ∀ j ∈ J, N ≤ (p j).2)
    (hcov : H ⊆ ⋃ j ∈ J, actionBowenBall (F (p j).2 : Set G) (p j).1 ε) :
    optionPre F H N ε w ≤ ∑ j ∈ J, w (p j) := by
  classical
  let e : Fin J.card ≃ J := (Finset.equivFin J).symm
  let u : ℕ → Option (X × ℕ) := fun k ↦
    if hk : k < J.card then some (p (e ⟨k, hk⟩).1) else none
  have huN : ∀ k q, u k = some q → N ≤ q.2 := by
    intro k q hk
    dsimp only [u] at hk
    split_ifs at hk with hlt
    cases hk; exact hpN _ (e ⟨k, hlt⟩).2
  have hucov : H ⊆ ⋃ k, ⋃ q ∈ u k, actionBowenBall (F q.2 : Set G) q.1 ε := by
    intro x hx
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (hcov hx)
    obtain ⟨k, hk⟩ := e.surjective ⟨j, hj⟩
    refine mem_iUnion.mpr ⟨k.1, mem_iUnion₂.mpr ⟨p j, ?_, hxj⟩⟩
    have hval : (e ⟨k.1, k.2⟩).1 = j := congrArg Subtype.val hk
    simp only [u, k.2, dite_true, Option.mem_def]
    congr 1; exact congrArg p hval
  refine (iInf_le_of_le u (iInf₂_le huN hucov)).trans_eq ?_
  dsimp only [optionCost, u]
  rw [tsum_eq_sum (s := Finset.range J.card)]
  · calc ∑ k ∈ Finset.range J.card,
          (match (if hk : k < J.card then some (p (e ⟨k, hk⟩).1) else none) with
            | none => 0 | some q => w q)
        = ∑ k ∈ Finset.range J.card,
            if hk : k < J.card then w (p (e ⟨k, hk⟩).1) else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs <;> rfl
      _ = ∑ k : Fin J.card, w (p (e k).1) := by
          rw [← Fin.sum_univ_eq_sum_range (fun k ↦ if hk : k < J.card then w (p (e ⟨k, hk⟩).1)
            else 0)]
          refine Finset.sum_congr rfl fun k _ ↦ by simp [k.2]
      _ = ∑ j : J, w (p j.1) := e.sum_comp (fun j : J ↦ w (p j.1))
      _ = ∑ j ∈ J, w (p j) := Finset.sum_coe_sort J (fun j ↦ w (p j))
  · intro k hk
    rw [Finset.mem_range, not_lt] at hk
    change (match if hlt : k < J.card then some (p (e ⟨k, hlt⟩).1) else none with
      | none => 0 | some q => w q) = 0
    rw [dite_eq_right_of_eq_false (eq_false (not_lt.mpr hk))]

private lemma exists_lt_optionPre {F : ℕ → Finset G} {H : Set X} {N : ℕ} {ε : ℝ}
    {w : X × ℕ → ℝ≥0∞} {r : ℝ≥0∞} (hr : optionPre F H N ε w < r) :
    ∃ (u : ℕ → Option (X × ℕ)),
      (∀ i p, u i = some p → N ≤ p.2) ∧
      (H ⊆ ⋃ i, ⋃ p ∈ u i, actionBowenBall (F p.2 : Set G) p.1 ε) ∧
      optionCost w u < r := by
  rw [optionPre, iInf_lt_iff] at hr
  obtain ⟨u, hu⟩ := hr
  rw [iInf_lt_iff] at hu; obtain ⟨huN, hu⟩ := hu
  rw [iInf_lt_iff] at hu; obtain ⟨hucov, hucost⟩ := hu
  exact ⟨u, huN, hucov, hucost⟩

private lemma optionPre_iUnion_le (F : ℕ → Finset G) (H : ℕ → Set X) (N : ℕ) (ε : ℝ)
    (w : X × ℕ → ℝ≥0∞) :
    optionPre F (⋃ m, H m) N ε w ≤ ∑' m : ℕ, optionPre F (H m) N ε w := by
  by_cases htop : (∑' m : ℕ, optionPre F (H m) N ε w) = ⊤
  · exact htop ▸ le_top
  refine ENNReal.le_of_forall_pos_le_add fun r hr hsum_lt ↦ ?_
  have hr_pos : (0 : ℝ≥0∞) < r := ENNReal.coe_pos.mpr hr
  have hex : ∀ m : ℕ, ∃ u : ℕ → Option (X × ℕ),
      (∀ i p, u i = some p → N ≤ p.2) ∧
      (H m ⊆ ⋃ i, ⋃ p ∈ u i, actionBowenBall (F p.2 : Set G) p.1 ε) ∧
      optionCost w u < optionPre F (H m) N ε w + (r : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (m + 1) := by
    intro m
    have hfin : optionPre F (H m) N ε w ≠ ⊤ :=
      (lt_of_le_of_lt (le_tsum (f := fun k ↦ optionPre F (H k) N ε w) m) hsum_lt).ne
    have hpos : (0 : ℝ≥0∞) < (r : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (m + 1) :=
      ENNReal.mul_pos hr_pos.ne' (pow_ne_zero _ (by simp))
    exact exists_lt_optionPre (ENNReal.lt_add_right hfin hpos.ne')
  choose u huN hucov hucost using hex
  let v : ℕ → Option (X × ℕ) := fun k ↦
    u (Nat.pairEquiv.symm k).1 (Nat.pairEquiv.symm k).2
  have hvN : ∀ k p, v k = some p → N ≤ p.2 := fun k p hk ↦ huN _ _ _ hk
  have hvcov : (⋃ m, H m) ⊆ ⋃ k, ⋃ p ∈ v k, actionBowenBall (F p.2 : Set G) p.1 ε := by
    intro x hx
    obtain ⟨m, hxm⟩ := mem_iUnion.mp hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hucov m hxm)
    refine mem_iUnion.mpr ⟨Nat.pairEquiv (m, i), ?_⟩
    simpa [v] using hxi
  refine (iInf_le_of_le v (iInf₂_le hvN hvcov)).trans ?_
  have hcost_eq : optionCost w v = ∑' m : ℕ, optionCost w (u m) := by
    dsimp only [optionCost, v]
    have h1 : (∑' k : ℕ, match u (Nat.pairEquiv.symm k).1 (Nat.pairEquiv.symm k).2 with
        | none => (0 : ℝ≥0∞) | some q => w q) =
        ∑' p : ℕ × ℕ, match u p.1 p.2 with | none => (0 : ℝ≥0∞) | some q => w q :=
      Nat.pairEquiv.symm.tsum_eq
        (fun p : ℕ × ℕ ↦ match u p.1 p.2 with | none => (0 : ℝ≥0∞) | some q => w q)
    exact h1.trans tsum_prod'
  rw [hcost_eq]
  have htsum_add : (∑' m : ℕ, optionCost w (u m)) ≤
      ∑' m : ℕ, (optionPre F (H m) N ε w + (r : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (m + 1)) :=
    tsum_le_tsum fun m ↦ (hucost m).le
  refine htsum_add.trans_eq ?_
  rw [tsum_add, ENNReal.tsum_mul_left]
  have hgeom : (∑' m : ℕ, (2⁻¹ : ℝ≥0∞) ^ (m + 1)) = 1 := by
    have heq : (∑' m : ℕ, (2⁻¹ : ℝ≥0∞) ^ (m + 1)) =
        (2⁻¹ : ℝ≥0∞) * ∑' m : ℕ, (2⁻¹ : ℝ≥0∞) ^ m := by
      simp_rw [pow_succ', ENNReal.tsum_mul_left]
    rw [heq, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,
      ENNReal.mul_inv_cancel (by simp) (by simp)]
  rw [hgeom, mul_one]

private lemma optionMeas_iUnion_le (F : ℕ → Finset G) (H : ℕ → Set X) (ε : ℝ)
    (w : X × ℕ → ℝ≥0∞) :
    optionMeas F (⋃ m, H m) ε w ≤ ∑' m : ℕ, optionMeas F (H m) ε w := by
  refine iSup_le fun N ↦ (optionPre_iUnion_le F H N ε w).trans ?_
  exact tsum_le_tsum fun m ↦ le_iSup (fun n ↦ optionPre F (H m) n ε w) N

private lemma optionMeas_eq_zero_of_lt_top (F : ℕ → Finset G) (H : Set X) (ε : ℝ)
    {w₁ w₂ : X × ℕ → ℝ≥0∞} {a : ℕ → ℝ≥0∞} (ha : Tendsto a atTop (𝓝 0))
    (hle : ∀ p : X × ℕ, w₂ p ≤ a p.2 * w₁ p)
    (hfin : optionMeas F H ε w₁ < ⊤) :
    optionMeas F H ε w₂ = 0 := by
  rw [optionMeas, ENNReal.iSup_eq_zero]
  intro N
  refine nonpos_iff_eq_zero.mp <| le_of_forall_gt_imp_ge_of_dense fun δ hδ ↦ ?_
  have hfin_ne : optionMeas F H ε w₁ ≠ ⊤ := hfin.ne
  let c : ℝ≥0∞ := δ / (optionMeas F H ε w₁ + 1)
  have hc_pos : 0 < c :=
    ENNReal.div_pos hδ.ne' (ENNReal.add_ne_top.mpr ⟨hfin_ne, ENNReal.one_ne_top⟩)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (ha.eventually (gt_mem_nhds hc_pos))
  let M := max N N₀
  have hpre_fin : optionPre F H M ε w₁ < optionMeas F H ε w₁ + 1 :=
    (le_iSup (fun n ↦ optionPre F H n ε w₁) M).trans_lt (ENNReal.lt_add_right hfin_ne one_ne_zero)
  obtain ⟨u, huN, hucov, hucost⟩ := exists_lt_optionPre hpre_fin
  refine (optionPre_mono_horizon F H ε w₂ (le_max_left N N₀)).trans ?_
  have hc_le : optionPre F H M ε w₂ ≤ c * optionCost w₁ u := by
    refine (iInf_le_of_le u (iInf₂_le huN hucov)).trans ?_
    dsimp only [optionCost]
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun i ↦ ?_
    cases h : u i with
    | none => simp
    | some p =>
      dsimp only
      refine (hle p).trans ?_
      have hle' : a p.2 ≤ c := (hN₀ p.2 ((le_max_right N N₀).trans (huN i p h))).le
      gcongr
  refine hc_le.trans ?_
  have hmul : c * optionCost w₁ u ≤ c * (optionMeas F H ε w₁ + 1) := by gcongr
  refine hmul.trans ?_
  dsimp only [c]
  rw [mul_comm]
  exact ENNReal.mul_div_le


end OptionPremeasureAux

section BSDimProps

variable {G X : Type*} [Monoid G] [PseudoMetricSpace X] [MulAction G X]

private lemma bsPremeasure_eq_optionPre (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X)
    (s : ℝ) (N : ℕ) (ε : ℝ) :
    bsPremeasure F Φ H s N ε = optionPre F H N ε
      (fun p ↦ ENNReal.ofReal (Real.exp (-s * supOrbitPotentialSum (F p.2) Φ p.1 ε))) := by
  rw [bsPremeasure_def]; rfl

private lemma bsMeasure_eq_optionMeas (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X)
    (s ε : ℝ) :
    bsMeasure F Φ H s ε = optionMeas F H ε
      (fun p ↦ ENNReal.ofReal (Real.exp (-s * supOrbitPotentialSum (F p.2) Φ p.1 ε))) := by
  rw [bsMeasure_def]; simp_rw [bsPremeasure_eq_optionPre]; rfl

private lemma altBSPremeasure_eq_optionPre (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X)
    (s : ℝ) (N : ℕ) (ε : ℝ) :
    altBSPremeasure F Φ H s N ε = optionPre F H N ε
      (fun p ↦ ENNReal.ofReal (Real.exp (-s * orbitPotentialSum (F p.2) Φ p.1))) := by
  rw [altBSPremeasure_def]; rfl

private lemma altBSMeasure_eq_optionMeas (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X)
    (s ε : ℝ) :
    altBSMeasure F Φ H s ε = optionMeas F H ε
      (fun p ↦ ENNReal.ofReal (Real.exp (-s * orbitPotentialSum (F p.2) Φ p.1))) := by
  rw [altBSMeasure_def]; simp_rw [altBSPremeasure_eq_optionPre]; rfl

private lemma pesinPitskelPremeasure_eq_optionPre (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X)
    (s : ℝ) (N : ℕ) (ε : ℝ) :
    pesinPitskelPremeasure F Φ H s N ε = optionPre F H N ε
      (fun p ↦ ENNReal.ofReal
        (Real.exp (-s * ((F p.2).card : ℝ) + orbitPotentialSum (F p.2) Φ p.1))) := by
  rw [pesinPitskelPremeasure_def]; rfl

private lemma pesinPitskelMeasure_eq_optionMeas (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X)
    (s ε : ℝ) :
    pesinPitskelMeasure F Φ H s ε = optionMeas F H ε
      (fun p ↦ ENNReal.ofReal
        (Real.exp (-s * ((F p.2).card : ℝ) + orbitPotentialSum (F p.2) Φ p.1))) := by
  rw [pesinPitskelMeasure_def]; simp_rw [pesinPitskelPremeasure_eq_optionPre]; rfl

/-- Monotonicity of `bsPremeasure` in `N`. -/
theorem bsPremeasure_mono_horizon (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X)
    (s : ℝ) (ε : ℝ) : Monotone (fun N ↦ bsPremeasure F Φ H s N ε) := by
  intro N₁ N₂ hN
  simp_rw [bsPremeasure_eq_optionPre]
  exact optionPre_mono_horizon F H ε _ hN

/-- Monotonicity of `altBSPremeasure` in `N`. -/
theorem altBSPremeasure_mono_horizon (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X)
    (s : ℝ) (ε : ℝ) : Monotone (fun N ↦ altBSPremeasure F Φ H s N ε) := by
  intro N₁ N₂ hN
  simp_rw [altBSPremeasure_eq_optionPre]
  exact optionPre_mono_horizon F H ε _ hN

/-- Subset monotonicity of `bsMeasure`. -/
theorem bsMeasure_mono_subset (F : ℕ → Finset G) (Φ : C(X, ℝ)) {H₁ H₂ : Set X} (hH : H₁ ⊆ H₂)
    (s ε : ℝ) : bsMeasure F Φ H₁ s ε ≤ bsMeasure F Φ H₂ s ε := by
  simp_rw [bsMeasure_eq_optionMeas]
  exact optionMeas_mono_subset F hH ε _

/-- Subset monotonicity of `altBSMeasure`. -/
theorem altBSMeasure_mono_subset (F : ℕ → Finset G) (Φ : C(X, ℝ)) {H₁ H₂ : Set X} (hH : H₁ ⊆ H₂)
    (s ε : ℝ) : altBSMeasure F Φ H₁ s ε ≤ altBSMeasure F Φ H₂ s ε := by
  simp_rw [altBSMeasure_eq_optionMeas]
  exact optionMeas_mono_subset F hH ε _

/-- Countable subadditivity of `bsMeasure`. -/
theorem bsMeasure_iUnion_le (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : ℕ → Set X) (s ε : ℝ) :
    bsMeasure F Φ (⋃ i, H i) s ε ≤ ∑' i : ℕ, bsMeasure F Φ (H i) s ε := by
  simp_rw [bsMeasure_eq_optionMeas]
  exact optionMeas_iUnion_le F H ε _

/-- Countable subadditivity of `altBSMeasure`. -/
theorem altBSMeasure_iUnion_le (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : ℕ → Set X) (s ε : ℝ) :
    altBSMeasure F Φ (⋃ i, H i) s ε ≤ ∑' i : ℕ, altBSMeasure F Φ (H i) s ε := by
  simp_rw [altBSMeasure_eq_optionMeas]
  exact optionMeas_iUnion_le F H ε _

/-- Finite-cover upper bound for `altBSPremeasure`. -/
theorem altBSPremeasure_le_finset_sum {ι : Type*} (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X)
    (s : ℝ) (N : ℕ) (ε : ℝ) (J : Finset ι) (p : ι → X × ℕ) (hpN : ∀ j ∈ J, N ≤ (p j).2)
    (hcov : H ⊆ ⋃ j ∈ J, actionBowenBall (F (p j).2 : Set G) (p j).1 ε) :
    altBSPremeasure F Φ H s N ε ≤
      ∑ j ∈ J, ENNReal.ofReal (Real.exp (-s * orbitPotentialSum (F (p j).2) Φ (p j).1)) := by
  rw [altBSPremeasure_eq_optionPre]
  exact optionPre_le_finset_sum F H N ε _ J p hpN hcov

/-- Finite-cover upper bound for `bsPremeasure`. -/
theorem bsPremeasure_le_finset_sum {ι : Type*} (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X)
    (s : ℝ) (N : ℕ) (ε : ℝ) (J : Finset ι) (p : ι → X × ℕ) (hpN : ∀ j ∈ J, N ≤ (p j).2)
    (hcov : H ⊆ ⋃ j ∈ J, actionBowenBall (F (p j).2 : Set G) (p j).1 ε) :
    bsPremeasure F Φ H s N ε ≤
      ∑ j ∈ J, ENNReal.ofReal
        (Real.exp (-s * supOrbitPotentialSum (F (p j).2) Φ (p j).1 ε)) := by
  rw [bsPremeasure_eq_optionPre]
  exact optionPre_le_finset_sum F H N ε _ J p hpN hcov

/-- When `Φ ≥ 0`, `orbitPotentialSum` is nonnegative. -/
theorem orbitPotentialSum_nonneg {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 ≤ Φ x) (F : Finset G) (x : X) :
    0 ≤ orbitPotentialSum F Φ x := by
  rw [orbitPotentialSum_def]
  exact Finset.sum_nonneg fun g _ ↦ hΦ (g • x)

/-- When `Φ ≥ 0` and `0 < ε`, `supOrbitPotentialSum` is nonnegative on compact `X`. -/
theorem supOrbitPotentialSum_nonneg [CompactSpace X] [ContinuousConstSMul G X] {Φ : C(X, ℝ)}
    (hΦ : ∀ x, 0 ≤ Φ x) (F : Finset G) (x : X) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ supOrbitPotentialSum F Φ x ε :=
  (orbitPotentialSum_nonneg hΦ F x).trans (orbitPotentialSum_le_supOrbitPotentialSum_self F Φ x hε)

/-- Antitonicity of `altBSMeasure` in `s` when `Φ ≥ 0`. -/
theorem altBSMeasure_antitone_s (F : ℕ → Finset G) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 ≤ Φ x)
    (H : Set X) (ε : ℝ) : Antitone (fun s : ℝ ↦ altBSMeasure F Φ H s ε) := by
  intro s₁ s₂ hs
  simp_rw [altBSMeasure_eq_optionMeas]
  refine optionMeas_mono_weight F H ε fun p ↦ ENNReal.ofReal_le_ofReal ?_
  exact Real.exp_le_exp.mpr (by nlinarith [orbitPotentialSum_nonneg hΦ (F p.2) p.1])

/-- Antitonicity of `bsMeasure` in `s` on compact `X` when `Φ ≥ 0` and `0 < ε`. -/
theorem bsMeasure_antitone_s [CompactSpace X] [ContinuousConstSMul G X] (F : ℕ → Finset G)
    {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 ≤ Φ x) (H : Set X) {ε : ℝ} (hε : 0 < ε) :
    Antitone (fun s : ℝ ↦ bsMeasure F Φ H s ε) := by
  intro s₁ s₂ hs
  simp_rw [bsMeasure_eq_optionMeas]
  refine optionMeas_mono_weight F H ε fun p ↦ ENNReal.ofReal_le_ofReal ?_
  exact Real.exp_le_exp.mpr (by nlinarith [supOrbitPotentialSum_nonneg hΦ (F p.2) p.1 hε])

/-- Antitonicity of `altBSScaleDim` in radius `ε`. -/
theorem altBSScaleDim_antitone_radius (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) :
    Antitone (altBSScaleDim F Φ H) := by
  intro ε₁ ε₂ hε
  simp_rw [altBSScaleDim_def]
  refine iInf₂_mono' fun s hs ↦ ⟨s, nonpos_iff_eq_zero.mp ?_, le_rfl⟩
  rw [← hs, altBSMeasure_eq_optionMeas, altBSMeasure_eq_optionMeas]
  exact iSup_mono fun N ↦ optionPre_anti_radius F H N hε (fun _ ↦ le_rfl)

/-- Antitonicity of `bsScaleDim` in radius `ε > 0` for `0 ≤ s` (`Φ` arbitrary, `s : ℝ≥0`). -/
theorem bsScaleDim_antitoneOn_radius [CompactSpace X] [ContinuousConstSMul G X]
    (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) :
    AntitoneOn (bsScaleDim F Φ H) (Set.Ioi 0) := by
  intro ε₁ hε₁ ε₂ hε₂ hε
  simp_rw [bsScaleDim_def]
  refine iInf₂_mono' fun s hs ↦ ⟨s, nonpos_iff_eq_zero.mp ?_, le_rfl⟩
  rw [← hs, bsMeasure_eq_optionMeas, bsMeasure_eq_optionMeas]
  refine iSup_mono fun N ↦ optionPre_anti_radius F H N hε fun p ↦ ENNReal.ofReal_le_ofReal ?_
  refine Real.exp_le_exp.mpr ?_
  have hsup : supOrbitPotentialSum (F p.2) Φ p.1 ε₁ ≤ supOrbitPotentialSum (F p.2) Φ p.1 ε₂ := by
    rw [supOrbitPotentialSum_def]
    refine csSup_le (Set.Nonempty.image _ ⟨p.1, mem_actionBowenBall_self _ _ hε₁⟩) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact orbitPotentialSum_le_supOrbitPotentialSum (F p.2) Φ
      (actionBowenBall_mono _ _ hε hy)
  exact mul_le_mul_of_nonpos_left hsup (neg_nonpos.mpr s.2)

/-- Subset monotonicity of `bsScaleDim`. -/
theorem bsScaleDim_mono (F : ℕ → Finset G) (Φ : C(X, ℝ)) {H₁ H₂ : Set X} (hH : H₁ ⊆ H₂)
    (ε : ℝ) : bsScaleDim F Φ H₁ ε ≤ bsScaleDim F Φ H₂ ε := by
  simp_rw [bsScaleDim_def]
  exact iInf₂_mono' fun s hs ↦
    ⟨s, nonpos_iff_eq_zero.mp (hs ▸ bsMeasure_mono_subset F Φ hH (s : ℝ) ε), le_rfl⟩

/-- Subset monotonicity of `altBSScaleDim`. -/
theorem altBSScaleDim_mono (F : ℕ → Finset G) (Φ : C(X, ℝ)) {H₁ H₂ : Set X} (hH : H₁ ⊆ H₂)
    (ε : ℝ) : altBSScaleDim F Φ H₁ ε ≤ altBSScaleDim F Φ H₂ ε := by
  simp_rw [altBSScaleDim_def]
  exact iInf₂_mono' fun s hs ↦
    ⟨s, nonpos_iff_eq_zero.mp (hs ▸ altBSMeasure_mono_subset F Φ hH (s : ℝ) ε), le_rfl⟩

/-- Subset monotonicity of `bsDim` (`Proposition \ref{prop 2.21}(1)`). -/
theorem bsDim_mono (F : ℕ → Finset G) (Φ : C(X, ℝ)) {H₁ H₂ : Set X} (hH : H₁ ⊆ H₂) :
    bsDim F Φ H₁ ≤ bsDim F Φ H₂ := by
  simp_rw [bsDim_def]
  exact iSup₂_mono fun ε _ ↦ bsScaleDim_mono F Φ hH ε

/-- Subset monotonicity of `altBSDim`. -/
theorem altBSDim_mono (F : ℕ → Finset G) (Φ : C(X, ℝ)) {H₁ H₂ : Set X} (hH : H₁ ⊆ H₂) :
    altBSDim F Φ H₁ ≤ altBSDim F Φ H₂ := by
  simp_rw [altBSDim_def]
  exact iSup₂_mono fun ε _ ↦ altBSScaleDim_mono F Φ hH ε

omit [PseudoMetricSpace X] in
private lemma scaleDim_iUnion_eq_iSup_aux {μ : Set X → ℝ≥0 → ℝ≥0∞}
    (hmono : ∀ {A B}, A ⊆ B → ∀ s, μ A s ≤ μ B s)
    (hanti : ∀ A, Antitone (μ A))
    (hunion : ∀ (A : ℕ → Set X) (s : ℝ≥0), μ (⋃ i, A i) s ≤ ∑' i : ℕ, μ (A i) s)
    (H : ℕ → Set X) :
    (⨅ (s : ℝ≥0) (_ : μ (⋃ i, H i) s = 0), (s : ℝ≥0∞)) =
      ⨆ i : ℕ, ⨅ (s : ℝ≥0) (_ : μ (H i) s = 0), (s : ℝ≥0∞) := by
  let d : Set X → ℝ≥0∞ := fun A ↦ ⨅ (s : ℝ≥0) (_ : μ A s = 0), (s : ℝ≥0∞)
  change d (⋃ i, H i) = ⨆ i : ℕ, d (H i)
  have hd_mono : ∀ {A B}, A ⊆ B → d A ≤ d B := fun hAB ↦
    iInf₂_mono' fun s hs ↦ ⟨s, nonpos_iff_eq_zero.mp (hs ▸ hmono hAB s), le_rfl⟩
  refine le_antisymm ?_ (iSup_le fun i ↦ hd_mono (subset_iUnion H i))
  by_cases htop : (⨆ i : ℕ, d (H i)) = ⊤
  · exact htop ▸ le_top
  refine ENNReal.le_of_forall_pos_le_add fun r hr _ ↦ ?_
  have hr_pos : 0 < (r : ℝ≥0∞) := ENNReal.coe_pos.mpr hr
  have hlt : (⨆ i : ℕ, d (H i)) < (⨆ i : ℕ, d (H i)) + r := ENNReal.lt_add_right htop hr_pos.ne'
  lift (⨆ i : ℕ, d (H i)) to ℝ≥0 using htop with M hM
  let t : ℝ≥0 := M + r
  have ht_all : ∀ i : ℕ, μ (H i) t = 0 := fun i ↦ by
    have hi_lt : d (H i) < (t : ℝ≥0∞) :=
      (le_iSup (fun j ↦ d (H j)) i).trans_lt (by simpa [t, hM] using hlt)
    rw [show d (H i) = ⨅ (s : ℝ≥0) (_ : μ (H i) s = 0), (s : ℝ≥0∞) from rfl] at hi_lt
    simp only [iInf_lt_iff] at hi_lt
    obtain ⟨s, hs0, hst⟩ := hi_lt
    have hsle : s ≤ t := ENNReal.coe_lt_coe.mp hst |>.le
    exact nonpos_iff_eq_zero.mp ((hanti (H i) hsle).trans_eq hs0)
  have hU0 : μ (⋃ i, H i) t = 0 := nonpos_iff_eq_zero.mp <|
    (hunion H t).trans (by simp [ht_all])
  exact (iInf₂_le t hU0).trans_eq (by simp [t, hM])

/-- Countable union stability of `bsScaleDim` (`0 < ε`, `Φ ≥ 0`). -/
theorem bsScaleDim_iUnion_eq_iSup [CompactSpace X] [ContinuousConstSMul G X] (F : ℕ → Finset G)
    {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 ≤ Φ x) (H : ℕ → Set X) {ε : ℝ} (hε : 0 < ε) :
    bsScaleDim F Φ (⋃ i, H i) ε = ⨆ i : ℕ, bsScaleDim F Φ (H i) ε := by
  simp_rw [bsScaleDim_def]
  exact scaleDim_iUnion_eq_iSup_aux (fun h s ↦ bsMeasure_mono_subset F Φ h (s : ℝ) ε)
    (fun A _ _ hs ↦ bsMeasure_antitone_s F hΦ A hε hs)
    (fun A s ↦ bsMeasure_iUnion_le F Φ A (s : ℝ) ε) H

/-- Countable union stability of `altBSScaleDim` (`Φ ≥ 0`). -/
theorem altBSScaleDim_iUnion_eq_iSup (F : ℕ → Finset G) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 ≤ Φ x)
    (H : ℕ → Set X) (ε : ℝ) :
    altBSScaleDim F Φ (⋃ i, H i) ε = ⨆ i : ℕ, altBSScaleDim F Φ (H i) ε := by
  simp_rw [altBSScaleDim_def]
  exact scaleDim_iUnion_eq_iSup_aux (fun h s ↦ altBSMeasure_mono_subset F Φ h (s : ℝ) ε)
    (fun A _ _ hs ↦ altBSMeasure_antitone_s F hΦ A ε hs)
    (fun A s ↦ altBSMeasure_iUnion_le F Φ A (s : ℝ) ε) H

/-- Countable union stability of `bsDim` (`Proposition \ref{prop 2.21}(2)`). -/
theorem bsDim_iUnion_eq_iSup [CompactSpace X] [ContinuousConstSMul G X] (F : ℕ → Finset G)
    {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 ≤ Φ x) (H : ℕ → Set X) :
    bsDim F Φ (⋃ i, H i) = ⨆ i : ℕ, bsDim F Φ (H i) := by
  simp_rw [bsDim_def]
  rw [iSup_comm]
  refine iSup_congr fun ε ↦ ?_
  by_cases hε : 0 < ε
  · simp only [iSup_pos hε]
    rw [bsScaleDim_iUnion_eq_iSup F hΦ H hε]
  · simp only [iSup_neg hε, iSup_const]

/-- Countable union stability of `altBSDim`. -/
theorem altBSDim_iUnion_eq_iSup (F : ℕ → Finset G) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 ≤ Φ x)
    (H : ℕ → Set X) :
    altBSDim F Φ (⋃ i, H i) = ⨆ i : ℕ, altBSDim F Φ (H i) := by
  simp_rw [altBSDim_def, altBSScaleDim_iUnion_eq_iSup F hΦ H]
  rw [iSup_comm]
  refine iSup_congr fun ε ↦ ?_
  by_cases hε : 0 < ε
  · simp only [iSup_pos hε]
  · simp only [iSup_neg hε, iSup_const]

/-- At fixed `ε > 0`, `bsScaleDim ≤ altBSScaleDim` (`Φ ≥ 0`). -/
theorem bsScaleDim_le_altBSScaleDim [CompactSpace X] [ContinuousConstSMul G X]
    (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) {ε : ℝ} (hε : 0 < ε) :
    bsScaleDim F Φ H ε ≤ altBSScaleDim F Φ H ε := by
  rw [bsScaleDim_def, altBSScaleDim_def]
  refine iInf₂_mono' fun s hs ↦ ⟨s, nonpos_iff_eq_zero.mp ?_, le_rfl⟩
  rw [← hs, bsMeasure_eq_optionMeas, altBSMeasure_eq_optionMeas]
  refine iSup_mono fun N ↦ optionPre_mono_weight F H N ε fun p ↦ ENNReal.ofReal_le_ofReal ?_
  refine Real.exp_le_exp.mpr ?_
  exact mul_le_mul_of_nonpos_left
    (orbitPotentialSum_le_supOrbitPotentialSum_self (F p.2) Φ p.1 hε) (neg_nonpos.mpr s.2)

/-- Oscillation comparison: `(1 - potOsc Φ ε / minPotential Φ) * altBSScaleDim ≤ bsScaleDim`
for small `ε > 0` (`potOsc Φ ε ≤ minPotential Φ`). -/
theorem mul_altBSScaleDim_le_bsScaleDim [CompactSpace X] [Nonempty X] [ContinuousConstSMul G X]
    (F : ℕ → Finset G) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x) (H : Set X) {ε : ℝ} (hε : 0 < ε)
    (hosc : potOsc Φ ε ≤ minPotential Φ) :
    ENNReal.ofReal (1 - potOsc Φ ε / minPotential Φ) * altBSScaleDim F Φ H ε ≤
      bsScaleDim F Φ H ε := by
  have hmin : 0 < minPotential Φ := minPotential_pos hΦ
  let c : ℝ := 1 - potOsc Φ ε / minPotential Φ
  have hc : 0 ≤ c := sub_nonneg.mpr ((div_le_one hmin).mpr hosc)
  rcases eq_or_lt_of_le hc with hc0 | hc_pos
  · simp [c, ← hc0]
  rw [bsScaleDim_def]
  refine le_iInf₂ fun u hu ↦ ?_
  let t : ℝ≥0 := ⟨(u : ℝ) / c, div_nonneg u.2 hc_pos.le⟩
  have hct : c * (t : ℝ) = (u : ℝ) := mul_div_cancel₀ _ hc_pos.ne'
  have hcs : altBSMeasure F Φ H (t : ℝ) ε ≤ bsMeasure F Φ H (u : ℝ) ε := by
    rw [altBSMeasure_eq_optionMeas, bsMeasure_eq_optionMeas]
    refine iSup_mono fun N ↦ optionPre_mono_weight F H N ε fun p ↦ ENNReal.ofReal_le_ofReal ?_
    refine Real.exp_le_exp.mpr ?_
    have hsup_le := supOrbitPotentialSum_le_add_osc (F p.2) Φ p.1 hε
    have hcard_min := card_mul_minPotential_le_orbitPotentialSum (F p.2) Φ p.1
    have hsup_pos : ((F p.2).card : ℝ) * potOsc Φ ε ≤
        (potOsc Φ ε / minPotential Φ) * supOrbitPotentialSum (F p.2) Φ p.1 ε := by
      have hdiv : ((F p.2).card : ℝ) ≤ supOrbitPotentialSum (F p.2) Φ p.1 ε / minPotential Φ :=
        (le_div_iff₀ hmin).mpr
          (hcard_min.trans (orbitPotentialSum_le_supOrbitPotentialSum_self _ _ _ hε))
      have hm := mul_le_mul_of_nonneg_right hdiv (potOsc_nonneg Φ ε)
      linarith [show supOrbitPotentialSum (F p.2) Φ p.1 ε / minPotential Φ * potOsc Φ ε =
        potOsc Φ ε / minPotential Φ * supOrbitPotentialSum (F p.2) Φ p.1 ε from by ring]
    have hmul : c * supOrbitPotentialSum (F p.2) Φ p.1 ε ≤ orbitPotentialSum (F p.2) Φ p.1 := by
      dsimp only [c]
      rw [sub_mul, one_mul]
      linarith
    have hle_prod := mul_le_mul_of_nonneg_left hmul t.2
    calc -(t : ℝ) * orbitPotentialSum (F p.2) Φ p.1
        = -((t : ℝ) * orbitPotentialSum (F p.2) Φ p.1) := by ring
      _ ≤ -((t : ℝ) * (c * supOrbitPotentialSum (F p.2) Φ p.1 ε)) := neg_le_neg hle_prod
      _ = -(u : ℝ) * supOrbitPotentialSum (F p.2) Φ p.1 ε := by rw [← hct]; ring
  have ht0 : altBSMeasure F Φ H (t : ℝ) ε = 0 := nonpos_iff_eq_zero.mp (hu ▸ hcs)
  have halt : altBSScaleDim F Φ H ε ≤ (t : ℝ≥0∞) := by
    rw [altBSScaleDim_def]; exact iInf₂_le t ht0
  calc ENNReal.ofReal c * altBSScaleDim F Φ H ε
      ≤ ENNReal.ofReal c * (t : ℝ≥0∞) := by gcongr
    _ = ENNReal.ofReal c * ENNReal.ofReal (t : ℝ) := by simp
    _ = ENNReal.ofReal (c * (t : ℝ)) := (ENNReal.ofReal_mul hc_pos.le).symm
    _ = (u : ℝ≥0∞) := by rw [hct]; simp

/-- Equivalence of BS dimension and center-evaluated BS dimension (`Proposition \ref{inter}`):
`bsDim F Φ H = altBSDim F Φ H`. -/
theorem bsDim_eq_altBSDim [CompactSpace X] [ContinuousConstSMul G X]
    (F : ℕ → Finset G) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x) (H : Set X) :
    bsDim F Φ H = altBSDim F Φ H := by
  refine le_antisymm ?_ ?_
  · rw [bsDim_def, altBSDim_def]
    exact iSup₂_mono fun ε hε ↦ bsScaleDim_le_altBSScaleDim F Φ H hε
  · rcases isEmpty_or_nonempty X with hX | hne
    · have : H = ∅ := Set.eq_empty_of_isEmpty H
      subst this
      have hzero : ∀ ε : ℝ, altBSScaleDim F Φ ∅ ε = 0 := fun ε ↦ by
        rw [altBSScaleDim_def]
        exact nonpos_iff_eq_zero.mp (iInf₂_le (0 : ℝ≥0) (by
          simp [altBSMeasure_eq_optionMeas, optionMeas, optionPre_empty]))
      simp [altBSDim_def, hzero]
    have hmin : 0 < minPotential Φ := minPotential_pos hΦ
    rw [altBSDim_def]
    refine iSup₂_le fun ε₀ hε₀ ↦ ?_
    have h_mul : ∀ r : ℝ, r < 1 → 0 < r →
        ENNReal.ofReal r * altBSScaleDim F Φ H ε₀ ≤ bsDim F Φ H := by
      intro r hr1 hr0
      obtain ⟨η, hη, hη_uc⟩ := Metric.tendsto_nhdsWithin_nhds.mp (tendsto_potOsc_zero Φ)
        ((1 - r) * minPotential Φ) (mul_pos (sub_pos.mpr hr1) hmin)
      let ε : ℝ := min (η / 2) (ε₀ / 2)
      have hε_pos : 0 < ε := lt_min (half_pos hη) (half_pos hε₀)
      have hε_lt_ε₀ : ε < ε₀ := (min_le_right _ _).trans_lt (half_lt_self hε₀)
      have hε_lt_η : ε < η := (min_le_left _ _).trans_lt (half_lt_self hη)
      have hosc_lt : potOsc Φ ε < (1 - r) * minPotential Φ := by
        have h1 := hη_uc hε_pos (by rwa [Real.dist_eq, sub_zero, abs_of_pos hε_pos])
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (potOsc_nonneg Φ ε)] at h1
        exact h1
      have hosc_le : potOsc Φ ε ≤ minPotential Φ :=
        (hosc_lt.trans_le (mul_le_of_le_one_left hmin.le (by linarith))).le
      have hr_le : r ≤ 1 - potOsc Φ ε / minPotential Φ := by
        have hdiv : potOsc Φ ε / minPotential Φ ≤ 1 - r := (div_le_iff₀ hmin).mpr hosc_lt.le
        linarith
      calc ENNReal.ofReal r * altBSScaleDim F Φ H ε₀
          ≤ ENNReal.ofReal (1 - potOsc Φ ε / minPotential Φ) * altBSScaleDim F Φ H ε := by
            gcongr
            exact altBSScaleDim_antitone_radius F Φ H hε_lt_ε₀.le
        _ ≤ bsScaleDim F Φ H ε := mul_altBSScaleDim_le_bsScaleDim F hΦ H hε_pos hosc_le
        _ ≤ bsDim F Φ H := by
          rw [bsDim_def]
          exact le_iSup₂ (f := fun (e : ℝ) (_ : 0 < e) ↦ bsScaleDim F Φ H e) ε hε_pos
    rcases eq_or_ne (altBSScaleDim F Φ H ε₀) ⊤ with htop | hfin
    · have hhalf := h_mul (1 / 2) (by norm_num) (by norm_num)
      rw [htop, ENNReal.mul_top (by simp)] at hhalf
      exact htop ▸ hhalf
    · have htend_mul : Tendsto (fun k : ℕ ↦
          ENNReal.ofReal (1 - 1 / ((k : ℝ) + 2)) * altBSScaleDim F Φ H ε₀)
          atTop (𝓝 (1 * altBSScaleDim F Φ H ε₀)) := by
        refine ENNReal.Tendsto.mul_const ?_ (Or.inr hfin)
        have hlim : Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2)) atTop (𝓝 1) := by
          have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
          simpa using tendsto_const_nhds.sub h0
        simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 1).comp hlim
      rw [one_mul] at htend_mul
      exact le_of_tendsto htend_mul (Eventually.of_forall fun k ↦ by
        refine h_mul (1 - 1 / ((k : ℝ) + 2)) ?_ ?_
        · have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
          linarith [one_div_pos.mpr hk]
        · have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          have hle : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) hk
          linarith)

end BSDimProps

section BowenEquation

variable {G X : Type*} [Monoid G] [PseudoMetricSpace X] [MulAction G X]

/-- Maximum value of a continuous potential on `X`. -/
noncomputable def maxPotential (Φ : C(X, ℝ)) : ℝ :=
  sSup (Set.range Φ)

theorem maxPotential_def (Φ : C(X, ℝ)) : maxPotential Φ = sSup (Set.range Φ) := by rfl

/-- On a compact space, `Φ x ≤ maxPotential Φ` for every `x`. -/
theorem le_maxPotential [CompactSpace X] (Φ : C(X, ℝ)) (x : X) :
    Φ x ≤ maxPotential Φ :=
  le_csSup (isCompact_range Φ.continuous).bddAbove (mem_range_self x)

/-- On a nonempty compact space, a positive continuous potential has `0 < maxPotential Φ`. -/
theorem maxPotential_pos [CompactSpace X] [Nonempty X] {Φ : C(X, ℝ)}
    (hΦ : ∀ x : X, 0 < Φ x) : 0 < maxPotential Φ :=
  let ⟨x⟩ := ‹Nonempty X›
  (hΦ x).trans_le (le_maxPotential Φ x)

/-- Upper bound `orbitPotentialSum F Φ x ≤ F.card * maxPotential Φ` on compact `X`. -/
theorem orbitPotentialSum_le_card_mul_maxPotential [CompactSpace X]
    (F : Finset G) (Φ : C(X, ℝ)) (x : X) :
    orbitPotentialSum F Φ x ≤ (F.card : ℝ) * maxPotential Φ := by
  rw [orbitPotentialSum_def]
  calc ∑ g ∈ F, Φ (g • x) ≤ ∑ _g ∈ F, maxPotential Φ :=
        Finset.sum_le_sum fun g _ ↦ le_maxPotential Φ (g • x)
    _ = (F.card : ℝ) * maxPotential Φ := by simp

private lemma pesinPitskelPremeasure_neg_smul_zero (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X)
    (t : ℝ) (N : ℕ) (ε : ℝ) :
    pesinPitskelPremeasure F (-(t • Φ)) H 0 N ε = altBSPremeasure F Φ H t N ε := by
  simp only [pesinPitskelPremeasure_def, altBSPremeasure_def, zero_mul, neg_zero, zero_add,
    orbitPotentialSum_neg, orbitPotentialSum_smul, neg_mul]

private lemma pesinPitskelMeasure_neg_smul_zero (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X)
    (t ε : ℝ) :
    pesinPitskelMeasure F (-(t • Φ)) H 0 ε = altBSMeasure F Φ H t ε := by
  simp only [pesinPitskelMeasure_def, altBSMeasure_def, pesinPitskelPremeasure_neg_smul_zero]

private lemma pesinPitskelMeasure_antitone_s (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X)
    (ε : ℝ) : Antitone (fun s : ℝ ↦ pesinPitskelMeasure F Φ H s ε) := by
  intro s₁ s₂ hs
  simp_rw [pesinPitskelMeasure_eq_optionMeas]
  refine iSup_mono fun N ↦ optionPre_mono_weight F H N ε fun p ↦ ENNReal.ofReal_le_ofReal ?_
  refine Real.exp_le_exp.mpr ?_
  have hcard : (0 : ℝ) ≤ (F p.2).card := Nat.cast_nonneg _
  nlinarith

private lemma pesinPitskelScalePressure_add_le [CompactSpace X] (F : ℕ → Finset G) (Φ : C(X, ℝ))
    (H : Set X) (ε t : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    pesinPitskelScalePressure F (-((t + τ) • Φ)) H ε + ((τ * minPotential Φ : ℝ) : EReal) ≤
      pesinPitskelScalePressure F (-(t • Φ)) H ε := by
  simp only [pesinPitskelScalePressure_def]
  refine le_sInf ?_
  rintro _ ⟨s, rfl, hs0⟩
  have hm_le : pesinPitskelMeasure F (-((t + τ) • Φ)) H (s - τ * minPotential Φ) ε ≤
      pesinPitskelMeasure F (-(t • Φ)) H s ε := by
    simp_rw [pesinPitskelMeasure_eq_optionMeas]
    refine iSup_mono fun N ↦ optionPre_mono_weight F H N ε fun p ↦ ENNReal.ofReal_le_ofReal ?_
    refine Real.exp_le_exp.mpr ?_
    simp only [orbitPotentialSum_neg, orbitPotentialSum_smul]
    have hmin := card_mul_minPotential_le_orbitPotentialSum (F p.2) Φ p.1
    nlinarith
  have hm0 : pesinPitskelMeasure F (-((t + τ) • Φ)) H (s - τ * minPotential Φ) ε = 0 :=
    nonpos_iff_eq_zero.mp (hs0 ▸ hm_le)
  have hp_le : pesinPitskelScalePressure F (-((t + τ) • Φ)) H ε ≤
      ((s - τ * minPotential Φ : ℝ) : EReal) := by
    rw [pesinPitskelScalePressure_def]
    exact sInf_le ⟨s - τ * minPotential Φ, rfl, hm0⟩
  have hsub : ((s - τ * minPotential Φ : ℝ) : EReal) + ((τ * minPotential Φ : ℝ) : EReal) =
      (s : EReal) := by
    rw [← EReal.coe_add]
    congr 1; ring
  have hhp : pesinPitskelScalePressure F (-((t + τ) • Φ)) H ε +
      ((τ * minPotential Φ : ℝ) : EReal) ≤
      ((s - τ * minPotential Φ : ℝ) : EReal) + ((τ * minPotential Φ : ℝ) : EReal) :=
    add_le_add hp_le (le_refl ((τ * minPotential Φ : ℝ) : EReal))
  rw [pesinPitskelScalePressure_def] at hhp
  exact hhp.trans_eq hsub

/-- Monotonicity shift inequality for `pesinPitskelPressure`:
`P^B_H(F, -(t + τ) • Φ) + τ * minPotential Φ ≤ P^B_H(F, -t • Φ)` for `τ ≥ 0`. -/
theorem pesinPitskelPressure_add_le [CompactSpace X] (F : ℕ → Finset G) (Φ : C(X, ℝ))
    (H : Set X) (t : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    pesinPitskelPressure F (-((t + τ) • Φ)) H + ((τ * minPotential Φ : ℝ) : EReal) ≤
      pesinPitskelPressure F (-(t • Φ)) H := by
  let c : ℝ := τ * minPotential Φ
  have hε_le : ∀ ε > 0,
      pesinPitskelScalePressure F (-((t + τ) • Φ)) H ε + (c : EReal) ≤
        pesinPitskelPressure F (-(t • Φ)) H := fun ε hε ↦
    (pesinPitskelScalePressure_add_le F Φ H ε t hτ).trans <| by
      rw [pesinPitskelPressure_def]
      exact le_iSup₂ (f := fun e (_ : 0 < e) ↦ pesinPitskelScalePressure F (-(t • Φ)) H e) ε hε
  cases hR : pesinPitskelPressure F (-(t • Φ)) H using EReal.rec with
  | bot =>
    have hbot : ∀ ε > 0, pesinPitskelScalePressure F (-((t + τ) • Φ)) H ε = ⊥ := by
      intro ε hε
      have h := hε_le ε hε
      rw [hR] at h
      cases hL : pesinPitskelScalePressure F (-((t + τ) • Φ)) H ε using EReal.rec with
      | bot => rfl
      | top => rw [hL, EReal.top_add_coe] at h; exact absurd h (by simp)
      | coe x =>
        rw [hL, ← EReal.coe_add] at h
        exact absurd h (by simp)
    have hLbot : pesinPitskelPressure F (-((t + τ) • Φ)) H = ⊥ := by
      rw [pesinPitskelPressure_def]
      exact le_antisymm (iSup₂_le fun ε hε ↦ (hbot ε hε).le) bot_le
    rw [hLbot, EReal.bot_add]
  | top => exact le_top
  | coe b =>
    have hL_le : pesinPitskelPressure F (-((t + τ) • Φ)) H ≤ ((b - c : ℝ) : EReal) := by
      rw [pesinPitskelPressure_def]
      refine iSup₂_le fun ε hε ↦ ?_
      have h := hε_le ε hε
      rw [hR] at h
      cases hL : pesinPitskelScalePressure F (-((t + τ) • Φ)) H ε using EReal.rec with
      | bot => exact bot_le
      | top => rw [hL, EReal.top_add_coe] at h; exact absurd h (by simp)
      | coe x =>
        rw [hL, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
        exact EReal.coe_le_coe_iff.mpr (by linarith)
    exact (add_le_add hL_le (le_refl (c : EReal))).trans_eq
      (by rw [← EReal.coe_add]; congr 1; ring)

private lemma pesinPitskelScalePressure_nonneg_of_nonempty (F : ℕ → Finset G)
    {H : Set X} (hH : H.Nonempty) (ε : ℝ) :
    (0 : EReal) ≤ pesinPitskelScalePressure F 0 H ε := by
  rw [pesinPitskelScalePressure_def]
  refine le_sInf ?_
  rintro _ ⟨s, rfl, hs0⟩
  by_contra! hlt
  have hs_neg : s < 0 := EReal.coe_lt_coe_iff.mp hlt
  obtain ⟨x₀, hx₀⟩ := hH
  have hone : (1 : ℝ≥0∞) ≤ pesinPitskelPremeasure F 0 H s 0 ε := by
    rw [pesinPitskelPremeasure_def]
    refine le_iInf fun u ↦ le_iInf fun _ ↦ le_iInf fun hcov ↦ ?_
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx₀)
    rcases hu : u i with _ | p
    · simp [hu] at hi
    · refine (show (1 : ℝ≥0∞) ≤ _ from ?_).trans (le_tsum (f := fun j ↦ match u j with
        | none => 0
        | some q => ENNReal.ofReal
            (Real.exp (-s * ((F q.2).card : ℝ) + orbitPotentialSum (F q.2) 0 q.1))) i)
      rw [hu]
      have hexp : 0 ≤ -s * ((F p.2).card : ℝ) :=
        mul_nonneg (neg_pos.mpr hs_neg).le (Nat.cast_nonneg _)
      simpa [orbitPotentialSum_def] using ENNReal.one_le_ofReal.mpr (Real.one_le_exp hexp)
  have hpos : (0 : ℝ≥0∞) < pesinPitskelMeasure F 0 H s ε := by
    rw [pesinPitskelMeasure_def]
    exact zero_lt_one.trans_le (hone.trans (le_iSup (fun N ↦ pesinPitskelPremeasure F 0 H s N ε) 0))
  exact hpos.ne' hs0

private lemma altBSMeasure_eq_zero_of_gt
    (F : ℕ → Finset G) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x) (H : Set X) {ε : ℝ} (hε : 0 < ε)
    {u : ℝ} (hu : altBSDim F Φ H < ENNReal.ofReal u) :
    altBSMeasure F Φ H u ε = 0 := by
  rcases le_or_gt u 0 with hu0 | hu_pos
  · have : ENNReal.ofReal u = 0 := ENNReal.ofReal_of_nonpos hu0
    rw [this] at hu
    exact False.elim (not_lt_of_ge bot_le hu)
  rw [altBSDim_def] at hu
  have hε_lt : altBSScaleDim F Φ H ε < ENNReal.ofReal u :=
    (le_iSup₂ (f := fun e (_ : 0 < e) ↦ altBSScaleDim F Φ H e) ε hε).trans_lt hu
  let u₀ : ℝ≥0 := ⟨u, hu_pos.le⟩
  have hlt_coe : altBSScaleDim F Φ H ε < (u₀ : ℝ≥0∞) := by
    rwa [ENNReal.coe_nnreal_eq]
  rw [altBSScaleDim_def] at hlt_coe
  simp only [iInf_lt_iff] at hlt_coe
  obtain ⟨s, hs0, hsu⟩ := hlt_coe
  have hsle : (s : ℝ) ≤ u := NNReal.coe_le_coe.mpr (ENNReal.coe_lt_coe.mp hsu).le
  exact nonpos_iff_eq_zero.mp
    ((altBSMeasure_antitone_s F (fun x ↦ (hΦ x).le) H ε hsle).trans_eq hs0)

private lemma pesinPitskelPressure_neg_smul_le_zero [CompactSpace X] [Nonempty X]
    [ContinuousConstSMul G X] (F : ℕ → Finset G) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x) (H : Set X)
    {t : ℝ} (ht : 0 ≤ t) (hdim : bsDim F Φ H ≤ ENNReal.ofReal t) :
    pesinPitskelPressure F (-(t • Φ)) H ≤ 0 := by
  have hmax : 0 < maxPotential Φ := maxPotential_pos hΦ
  rw [bsDim_eq_altBSDim F hΦ H] at hdim
  rw [pesinPitskelPressure_def]
  refine iSup₂_le fun ε hε ↦ ?_
  have hs_le : ∀ s : ℝ, 0 < s → pesinPitskelScalePressure F (-(t • Φ)) H ε ≤ (s : EReal) := by
    intro s hs_pos
    rw [pesinPitskelScalePressure_def]
    refine sInf_le ⟨s, rfl, ?_⟩
    have hle_alt : pesinPitskelMeasure F (-(t • Φ)) H s ε ≤
        altBSMeasure F Φ H (t + s / maxPotential Φ) ε := by
      rw [pesinPitskelMeasure_eq_optionMeas, altBSMeasure_eq_optionMeas]
      refine iSup_mono fun N ↦ optionPre_mono_weight F H N ε fun p ↦ ENNReal.ofReal_le_ofReal ?_
      refine Real.exp_le_exp.mpr ?_
      simp only [orbitPotentialSum_neg, orbitPotentialSum_smul]
      have hcard_le : orbitPotentialSum (F p.2) Φ p.1 ≤ ((F p.2).card : ℝ) * maxPotential Φ :=
        orbitPotentialSum_le_card_mul_maxPotential (F p.2) Φ p.1
      have hdiv : orbitPotentialSum (F p.2) Φ p.1 / maxPotential Φ ≤ (F p.2).card :=
        (div_le_iff₀ hmax).mpr hcard_le
      have hs_div : -(s * ((F p.2).card : ℝ)) ≤
          -(s / maxPotential Φ) * orbitPotentialSum (F p.2) Φ p.1 := by
        have hm := mul_le_mul_of_nonneg_left hdiv hs_pos.le
        have heq : s * (orbitPotentialSum (F p.2) Φ p.1 / maxPotential Φ) =
            (s / maxPotential Φ) * orbitPotentialSum (F p.2) Φ p.1 := by ring
        linarith
      linarith
    have hlt : altBSDim F Φ H < ENNReal.ofReal (t + s / maxPotential Φ) :=
      hdim.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr
        (by linarith [div_pos hs_pos hmax]))
    exact nonpos_iff_eq_zero.mp (hle_alt.trans_eq (altBSMeasure_eq_zero_of_gt F hΦ H hε hlt))
  cases hP : pesinPitskelScalePressure F (-(t • Φ)) H ε using EReal.rec with
  | bot => exact bot_le
  | top =>
    have h1 := hs_le 1 zero_lt_one
    rw [hP] at h1
    exact absurd h1 (EReal.coe_lt_top 1).not_ge
  | coe x =>
    by_contra! hgt
    have hx : 0 < x := EReal.coe_lt_coe_iff.mp hgt
    have hhalf := hs_le (x / 2) (half_pos hx)
    rw [hP, EReal.coe_le_coe_iff] at hhalf
    linarith

private lemma pesinPitskelPressure_neg_smul_ge_zero [CompactSpace X] [Nonempty X]
    [ContinuousConstSMul G X] (F : ℕ → Finset G) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x)
    {H : Set X} (hH : H.Nonempty) {t : ℝ} (hdim : ENNReal.ofReal t ≤ bsDim F Φ H) :
    0 ≤ pesinPitskelPressure F (-(t • Φ)) H := by
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have h0 : (0 : EReal) ≤ pesinPitskelPressure F 0 H :=
      (pesinPitskelScalePressure_nonneg_of_nonempty F hH 1).trans <| by
        rw [pesinPitskelPressure_def]
        exact le_iSup₂ (f := fun e (_ : 0 < e) ↦ pesinPitskelScalePressure F 0 H e) 1 zero_lt_one
    have hshift := pesinPitskelPressure_add_le F Φ H t (τ := -t) (neg_pos.mpr ht_neg).le
    have hmin : 0 < minPotential Φ := minPotential_pos hΦ
    simp only [add_neg_cancel, zero_smul, neg_zero] at hshift
    have hpos : (0 : EReal) ≤ ((-t * minPotential Φ : ℝ) : EReal) :=
      EReal.coe_nonneg.mpr (mul_nonneg (neg_pos.mpr ht_neg).le hmin.le)
    exact ((by simpa using add_le_add h0 hpos : (0 : EReal) ≤
      pesinPitskelPressure F 0 H + ((-t * minPotential Φ : ℝ) : EReal))).trans hshift
  · simp only [zero_smul, neg_zero, pesinPitskelPressure_def]
    exact (pesinPitskelScalePressure_nonneg_of_nonempty F hH 1).trans
      (le_iSup₂ (f := fun e (_ : 0 < e) ↦ pesinPitskelScalePressure F 0 H e) 1 zero_lt_one)
  · have hmax : 0 < maxPotential Φ := maxPotential_pos hΦ
    rw [bsDim_eq_altBSDim F hΦ H] at hdim
    have h_neg : ∀ s : ℝ, s < 0 → (s : EReal) < pesinPitskelPressure F (-(t • Φ)) H := by
      intro s hs_neg
      let r : ℝ := min ((-s) / 2) (t * maxPotential Φ / 2)
      have hr_pos : 0 < r := lt_min (half_pos (neg_pos.mpr hs_neg)) (by positivity)
      have hs_lt_r : s < -r := by
        have : r ≤ (-s) / 2 := min_le_left _ _
        linarith
      let u : ℝ := t - r / maxPotential Φ
      have hu_pos : 0 < u := by
        have : r ≤ t * maxPotential Φ / 2 := min_le_right _ _
        have : r / maxPotential Φ ≤ t / 2 := (div_le_iff₀ hmax).mpr (by linarith)
        dsimp only [u]; linarith
      have hu_lt_dim : ENNReal.ofReal u < altBSDim F Φ H :=
        ((ENNReal.ofReal_lt_ofReal_iff ht_pos).mpr
          (by dsimp only [u]; linarith [div_pos hr_pos hmax])).trans_le hdim
      rw [altBSDim_def] at hu_lt_dim
      simp only [lt_iSup_iff] at hu_lt_dim
      obtain ⟨ε, hε, hε_lt⟩ := hu_lt_dim
      have hne0 : altBSMeasure F Φ H u ε ≠ 0 := by
        intro h0
        let u₀ : ℝ≥0 := ⟨u, hu_pos.le⟩
        have hle : altBSScaleDim F Φ H ε ≤ (u₀ : ℝ≥0∞) := by
          rw [altBSScaleDim_def]
          exact iInf₂_le u₀ h0
        have heq : (u₀ : ℝ≥0∞) = ENNReal.ofReal u := (ENNReal.ofReal_eq_coe_nnreal hu_pos.le).symm
        exact (hle.trans_eq heq).not_gt hε_lt
      have hm_ne0 : pesinPitskelMeasure F (-(t • Φ)) H (-r) ε ≠ 0 := by
        have hle_alt : altBSMeasure F Φ H u ε ≤ pesinPitskelMeasure F (-(t • Φ)) H (-r) ε := by
          rw [altBSMeasure_eq_optionMeas, pesinPitskelMeasure_eq_optionMeas]
          refine iSup_mono fun N ↦ optionPre_mono_weight F H N ε fun p ↦ ENNReal.ofReal_le_ofReal ?_
          refine Real.exp_le_exp.mpr ?_
          simp only [orbitPotentialSum_neg, orbitPotentialSum_smul]
          have hcard_le := orbitPotentialSum_le_card_mul_maxPotential (F p.2) Φ p.1
          have hdiv : orbitPotentialSum (F p.2) Φ p.1 / maxPotential Φ ≤ (F p.2).card :=
            (div_le_iff₀ hmax).mpr hcard_le
          have hr_mul : (r / maxPotential Φ) * orbitPotentialSum (F p.2) Φ p.1 ≤
              r * ((F p.2).card : ℝ) := by
            have := mul_le_mul_of_nonneg_left hdiv hr_pos.le
            linarith [show r * (orbitPotentialSum (F p.2) Φ p.1 / maxPotential Φ) =
              (r / maxPotential Φ) * orbitPotentialSum (F p.2) Φ p.1 from by ring]
          dsimp only [u]
          linarith
        exact fun h0 ↦ hne0 (nonpos_iff_eq_zero.mp (h0 ▸ hle_alt))
      have hp_ge : ((-r : ℝ) : EReal) ≤ pesinPitskelScalePressure F (-(t • Φ)) H ε := by
        rw [pesinPitskelScalePressure_def]
        refine le_sInf ?_
        rintro _ ⟨s', rfl, hs'0⟩
        by_contra! hlt
        have hs'_le : s' ≤ -r := (EReal.coe_lt_coe_iff.mp hlt).le
        exact hm_ne0 (nonpos_iff_eq_zero.mp
          ((pesinPitskelMeasure_antitone_s F _ H ε hs'_le).trans_eq hs'0))
      have hP : ((-r : ℝ) : EReal) ≤ pesinPitskelPressure F (-(t • Φ)) H := by
        rw [pesinPitskelPressure_def]
        exact hp_ge.trans (le_iSup₂ (f := fun e (_ : 0 < e) ↦
          pesinPitskelScalePressure F (-(t • Φ)) H e) ε hε)
      exact (EReal.coe_lt_coe_iff.mpr hs_lt_r).trans_le hP
    refine le_of_forall_lt fun a ha ↦ ?_
    cases a using EReal.rec with
    | bot =>
      exact bot_lt_iff_ne_bot.mpr
        (ne_of_gt ((EReal.bot_lt_coe (-1)).trans (h_neg (-1) (by norm_num))))
    | top => exact absurd ha (by simp)
    | coe s => exact h_neg s (EReal.coe_lt_coe_iff.mp ha)

/-- Characterization of roots of Bowen's equation `P^B_H(F, -t • Φ) = 0` (`Theorem \ref{bowen}`
in full generality). -/
theorem pesinPitskelPressure_neg_smul_eq_zero_iff [CompactSpace X] [Nonempty X]
    [ContinuousConstSMul G X] (F : ℕ → Finset G) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x)
    {H : Set X} (hH : H.Nonempty) (t : ℝ) :
    pesinPitskelPressure F (-(t • Φ)) H = 0 ↔ 0 ≤ t ∧ bsDim F Φ H = ENNReal.ofReal t := by
  have hmin : 0 < minPotential Φ := minPotential_pos hΦ
  constructor
  · intro ht0
    have ht_nonneg : 0 ≤ t := by
      by_contra! ht_neg
      have h0 : (0 : EReal) ≤ pesinPitskelPressure F 0 H :=
        (pesinPitskelScalePressure_nonneg_of_nonempty F hH 1).trans <| by
          rw [pesinPitskelPressure_def]
          exact le_iSup₂ (f := fun e (_ : 0 < e) ↦ pesinPitskelScalePressure F 0 H e) 1 zero_lt_one
      have hshift := pesinPitskelPressure_add_le F Φ H t (τ := -t) (neg_pos.mpr ht_neg).le
      simp only [add_neg_cancel, zero_smul, neg_zero, ht0] at hshift
      have hle : ((-t * minPotential Φ : ℝ) : EReal) ≤ 0 := by
        calc ((-t * minPotential Φ : ℝ) : EReal)
            = 0 + ((-t * minPotential Φ : ℝ) : EReal) := by simp
          _ ≤ pesinPitskelPressure F 0 H + ((-t * minPotential Φ : ℝ) : EReal) :=
              add_le_add h0 le_rfl
          _ ≤ 0 := hshift
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hle
      linarith [mul_pos (neg_pos.mpr ht_neg) hmin]
    refine ⟨ht_nonneg, le_antisymm ?_ ?_⟩
    · by_contra! hlt
      rcases eq_or_ne (bsDim F Φ H) ⊤ with htop | hfin
      · have h1 := pesinPitskelPressure_neg_smul_ge_zero F hΦ hH (t := t + 1) (htop ▸ le_top)
        have hshift := pesinPitskelPressure_add_le F Φ H t (τ := 1) zero_le_one
        have hcomb : ((1 * minPotential Φ : ℝ) : EReal) ≤ 0 := by
          calc ((1 * minPotential Φ : ℝ) : EReal)
              = 0 + ((1 * minPotential Φ : ℝ) : EReal) := by simp
            _ ≤ pesinPitskelPressure F (-((t + 1) • Φ)) H +
                ((1 * minPotential Φ : ℝ) : EReal) := add_le_add h1 le_rfl
            _ ≤ pesinPitskelPressure F (-(t • Φ)) H := hshift
            _ = 0 := ht0
        rw [one_mul, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hcomb
        linarith
      · let u : ℝ := (t + (bsDim F Φ H).toReal) / 2
        have htu : t < u := by
          have : t < (bsDim F Φ H).toReal :=
            (ENNReal.ofReal_lt_iff_lt_toReal ht_nonneg hfin).mp hlt
          dsimp only [u]; linarith
        have hu_le : ENNReal.ofReal u ≤ bsDim F Φ H := by
          refine (ENNReal.ofReal_le_iff_le_toReal hfin).mpr ?_
          have : t < (bsDim F Φ H).toReal :=
            (ENNReal.ofReal_lt_iff_lt_toReal ht_nonneg hfin).mp hlt
          dsimp only [u]; linarith
        have h1 : (0 : EReal) ≤ pesinPitskelPressure F (-((t + (u - t)) • Φ)) H := by
          simpa [show t + (u - t) = u by ring] using
            pesinPitskelPressure_neg_smul_ge_zero F hΦ hH hu_le
        have hshift := pesinPitskelPressure_add_le F Φ H t (τ := u - t) (sub_pos.mpr htu).le
        have hcomb : (((u - t) * minPotential Φ : ℝ) : EReal) ≤ 0 := by
          calc (((u - t) * minPotential Φ : ℝ) : EReal)
              = 0 + (((u - t) * minPotential Φ : ℝ) : EReal) := by simp
            _ ≤ pesinPitskelPressure F (-((t + (u - t)) • Φ)) H +
                (((u - t) * minPotential Φ : ℝ) : EReal) := add_le_add h1 le_rfl
            _ ≤ pesinPitskelPressure F (-(t • Φ)) H := hshift
            _ = 0 := ht0
        rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hcomb
        linarith [mul_pos (sub_pos.mpr htu) hmin]
    · by_contra! hlt
      let u : ℝ := (t + (bsDim F Φ H).toReal) / 2
      have hdim_fin : bsDim F Φ H ≠ ⊤ := (hlt.trans_le le_top).ne
      have hdim_lt : (bsDim F Φ H).toReal < t :=
        (ENNReal.lt_ofReal_iff_toReal_lt hdim_fin).mp hlt
      have hu_lt : u < t := by dsimp only [u]; linarith
      have hu_ge : bsDim F Φ H ≤ ENNReal.ofReal u :=
        (ENNReal.le_ofReal_iff_toReal_le hdim_fin (by
          have : 0 ≤ (bsDim F Φ H).toReal := ENNReal.toReal_nonneg
          dsimp only [u]; linarith)).mpr (by dsimp only [u]; linarith)
      have h0 : pesinPitskelPressure F (-(u • Φ)) H ≤ 0 :=
        pesinPitskelPressure_neg_smul_le_zero F hΦ H (by
          have : 0 ≤ (bsDim F Φ H).toReal := ENNReal.toReal_nonneg
          dsimp only [u]; linarith) hu_ge
      have hshift := pesinPitskelPressure_add_le F Φ H u (τ := t - u) (sub_pos.mpr hu_lt).le
      rw [show u + (t - u) = t by ring, ht0, zero_add] at hshift
      have hle : (((t - u) * minPotential Φ : ℝ) : EReal) ≤ 0 :=
        hshift.trans h0
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hle
      linarith [mul_pos (sub_pos.mpr hu_lt) hmin]
  · rintro ⟨ht_nonneg, hdim⟩
    exact le_antisymm
      (pesinPitskelPressure_neg_smul_le_zero F hΦ H ht_nonneg hdim.le)
      (pesinPitskelPressure_neg_smul_ge_zero F hΦ hH hdim.ge)

/-- **Bowen's equation for BS dimension** (`Theorem \ref{bowen}`): when `bsDim F Φ H < ⊤` and
`H` is nonempty, `(bsDim F Φ H).toReal` is the unique real root of
`pesinPitskelPressure F (-(t • Φ)) H = 0`. -/
theorem existsUnique_pesinPitskelPressure_eq_zero [CompactSpace X] [Nonempty X]
    [ContinuousConstSMul G X] (F : ℕ → Finset G) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x)
    {H : Set X} (hH : H.Nonempty) (hfin : bsDim F Φ H < ⊤) :
    ∃! t : ℝ, pesinPitskelPressure F (-(t • Φ)) H = 0 := by
  refine ⟨(bsDim F Φ H).toReal, ?_, fun t ht ↦ ?_⟩
  · exact (pesinPitskelPressure_neg_smul_eq_zero_iff F hΦ hH _).mpr
      ⟨ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hfin.ne).symm⟩
  · obtain ⟨ht0, heq⟩ := (pesinPitskelPressure_neg_smul_eq_zero_iff F hΦ hH t).mp ht
    rw [heq, ENNReal.toReal_ofReal ht0]

/-- If `t : ℝ` solves Bowen's equation `pesinPitskelPressure F (-(t • Φ)) H = 0`, then
`bsDim F Φ H = ENNReal.ofReal t`. -/
theorem bsDim_eq_ofReal_of_pesinPitskelPressure_eq_zero [CompactSpace X] [Nonempty X]
    [ContinuousConstSMul G X] (F : ℕ → Finset G) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x)
    {H : Set X} (hH : H.Nonempty) {t : ℝ}
    (ht : pesinPitskelPressure F (-(t • Φ)) H = 0) :
    bsDim F Φ H = ENNReal.ofReal t :=
  ((pesinPitskelPressure_neg_smul_eq_zero_iff F hΦ hH t).mp ht).2

end BowenEquation

end Papers.arxiv_2507_00703
