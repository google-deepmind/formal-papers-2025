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

public import Papers.arxiv_2507_00703.MeasureBSPacking

import Mathlib.Topology.Bases

/-!
# Packing Tree Extraction and Lindelöf Core Helpers

Formalizes `Lemma \ref{lem 3.1}` (interval sum extraction from infinite BS packing premeasure
limit) together with scale-boost infinite-measure lemmas, second-countable Lindelöf cores for
center-evaluated BS packing outer measure, and metric/potential separation radii needed for the
analytic-set tree construction in `PackingTree.lean`.

## Main declarations

- `bsPackingPremeasure_le_altBSPackingPremeasure`, `bsPackingMeasure_le_altBSPackingMeasure`:
  comparison between supremum- and center-evaluated BS packing measures.
- `exists_finset_disjoint_altBSPack_sum_mem_Ioo`, `exists_finset_disjoint_bsPack_sum_mem_Ioo`:
  finite disjoint packing extraction (`Lemma \ref{lem 3.1}`).
- `altBSPackingOuterMeasure_union_le`, `altBSPackingMeasure_eq_top_of_pos_of_lt`,
  `altBSPackingMeasure_eq_top_of_outer_pos_of_lt`,
  `exists_lindelof_core_altBSPackingOuterMeasure`: Lindelöf core extraction and `t → s` blow-up.
- `exists_pos_pairwise_disjoint_closedBall_and_potential`: small-ball separation and local
  orbit-potential oscillation control on a finite disjoint Bowen packing.

## Source correspondence

- `Lemma \ref{lem 3.1}` (`1.tex:1432-1441`): `exists_finset_disjoint_bsPack_sum_mem_Ioo`,
  `exists_finset_disjoint_altBSPack_sum_mem_Ioo`.
- Steps 1–3 preliminaries (`1.tex:1451-1556`): `exists_lindelof_core_altBSPackingOuterMeasure`,
  `altBSPackingMeasure_eq_top_of_outer_pos_of_lt`,
  `exists_pos_pairwise_disjoint_closedBall_and_potential`.

## Formalization Notes

- In `1.tex:1438,1440`, the proof of `Lemma \ref{lem 3.1}` writes
  `e^{|F_{N_1}| \hat{\Phi} s}` (missing the minus sign `- |F_{N_1}| (\min \Phi) s`); the lemma
  statement itself is sound and formalized below.
-/

public section

open Dynamics ENNReal Filter MeasureTheory Set Topology
open scoped NNReal

namespace Papers.arxiv_2507_00703

section Helpers

private lemma tendsto_one_div_add_core (c : ℝ) :
    Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + c)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (Filter.tendsto_atTop_add_const_right _ c tendsto_natCast_atTop_atTop)

private lemma ennreal_eq_top_of_forall_nat_le_core {x : ℝ≥0∞}
    (h : ∀ M : ℕ, (M : ℝ≥0∞) ≤ x) : x = ⊤ := by
  by_contra htop
  obtain ⟨M, hM⟩ := exists_nat_gt x.toReal
  have hle : (M : ℝ) ≤ x.toReal := by simpa using ENNReal.toReal_mono htop (h M)
  linarith

private lemma finset_min_pos {α : Type*} (S : Finset α) (f : α → ℝ) (hf : ∀ a ∈ S, 0 < f a)
    {bound : ℝ} (hb : 0 < bound) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ bound ∧ ∀ a ∈ S, γ ≤ f a := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨bound, hb, le_rfl, fun _ h ↦ by simp at h⟩
  | @insert a T _ ih =>
    obtain ⟨γ, hγ0, hγb, hγT⟩ := ih (fun b hbT ↦ hf b (Finset.mem_insert_of_mem hbT))
    refine ⟨min (f a) γ, lt_min (hf a (Finset.mem_insert_self a T)) hγ0,
      (min_le_right _ _).trans hγb, fun b hbT ↦ ?_⟩
    rcases Finset.mem_insert.mp hbT with rfl | hb'
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hγT b hb')

private lemma exists_subset_sum_mem_Ioo {ι : Type*} (S : Finset ι) (f : ι → ℝ) {a b δ : ℝ}
    (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hδ_lt : δ < b - a) (hf_le : ∀ i ∈ S, f i ≤ δ)
    (hb : b ≤ ∑ i ∈ S, f i) :
    ∃ S' ⊆ S, (∑ i ∈ S', f i) ∈ Set.Ioo a b := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty] at hb
    exfalso; linarith
  | @insert x T hx ih =>
    rw [Finset.sum_insert hx] at hb
    by_cases hT : b ≤ ∑ i ∈ T, f i
    · obtain ⟨S', hS'T, hS'⟩ := ih (fun i hi ↦ hf_le i (Finset.mem_insert_of_mem hi)) hT
      exact ⟨S', hS'T.trans (Finset.subset_insert x T), hS'⟩
    · refine ⟨T, Finset.subset_insert x T, ?_, lt_of_not_ge hT⟩
      have hfx : f x ≤ δ := hf_le x (Finset.mem_insert_self x T)
      linarith

end Helpers

section Lemma31

/-- Comparison `bsPackingPremeasure ≤ altBSPackingPremeasure` for `0 ≤ s` and `0 ≤ ε`. -/
theorem bsPackingPremeasure_le_altBSPackingPremeasure {G X : Type*} [Monoid G]
    [PseudoMetricSpace X] [CompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) {s : ℝ} (hs : 0 ≤ s) (N : ℕ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    bsPackingPremeasure F Φ H s N ε ≤ altBSPackingPremeasure F Φ H s N ε := by
  rw [bsPackingPremeasure_def, altBSPackingPremeasure_def]
  refine iSup_mono fun u ↦ iSup_mono fun _ ↦ iSup_mono fun _ ↦ tsum_le_tsum fun i ↦ ?_
  cases u i with
  | none => exact le_rfl
  | some p =>
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonpos_left
      (orbitPotentialSum_le_closedSupOrbitPotentialSum_self (F p.2) Φ p.1 hε)
      (neg_nonpos.mpr hs)

/-- Comparison `bsPackingMeasure ≤ altBSPackingMeasure` for `0 ≤ s` and `0 ≤ ε`. -/
theorem bsPackingMeasure_le_altBSPackingMeasure {G X : Type*} [Monoid G]
    [PseudoMetricSpace X] [CompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (F : ℕ → Finset G) (Φ : C(X, ℝ)) (H : Set X) {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 ≤ ε) :
    bsPackingMeasure F Φ H s ε ≤ altBSPackingMeasure F Φ H s ε := by
  rw [bsPackingMeasure_def, altBSPackingMeasure_def]
  exact iInf_mono fun N ↦ bsPackingPremeasure_le_altBSPackingPremeasure F Φ H hs N hε

/-- Finite disjoint packing with interval weight sum from infinite `altBSPackingMeasure`. -/
theorem exists_finset_disjoint_altBSPack_sum_mem_Ioo {G X : Type*} [Monoid G]
    [PseudoMetricSpace X] [CompactSpace X] [MulAction G X] (F : ℕ → Finset G)
    (hcard : Tendsto (fun n ↦ (F n).card) atTop atTop) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x)
    {H : Set X} {s ε : ℝ} (hs : 0 < s) (hε : 0 ≤ ε)
    (hmeas : altBSPackingMeasure F Φ H s ε = ⊤) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (N : ℕ) :
    ∃ (K : Finset X) (m : X → ℕ), (K : Set X) ⊆ H ∧ (∀ x ∈ K, N ≤ m x) ∧
      ((K : Set X).Pairwise fun x y ↦
        Disjoint (actionBowenClosedBall (F (m x) : Set G) x ε)
          (actionBowenClosedBall (F (m y) : Set G) y ε)) ∧
      (∑ x ∈ K, Real.exp (-s * orbitPotentialSum (F (m x)) Φ x)) ∈ Set.Ioo a b := by
  classical
  have hne : Nonempty X := by
    by_contra! hemp
    have hH : H = ∅ := Set.eq_empty_of_isEmpty H
    rw [hH, altBSPackingMeasure_empty] at hmeas
    exact ENNReal.zero_ne_top hmeas
  have hmin : 0 < minPotential Φ := minPotential_pos hΦ
  let δ : ℝ := (b - a) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hab)
  have htend_exp :
      Tendsto (fun n : ℕ ↦ Real.exp (-s * ((F n).card : ℝ) * minPotential Φ)) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun n : ℕ ↦ -s * ((F n).card : ℝ) * minPotential Φ) atTop atBot := by
      have hcard_real : Tendsto (fun n : ℕ ↦ ((F n).card : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hcard
      rw [show (fun n : ℕ ↦ -s * ((F n).card : ℝ) * minPotential Φ) =
        fun n : ℕ ↦ -(s * minPotential Φ) * ((F n).card : ℝ) by ext n; ring]
      exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (mul_pos hs hmin)) hcard_real
    exact Real.tendsto_exp_atBot.comp ht1
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htend_exp.eventually_le_const hδ)
  let N₁ : ℕ := max N N₀
  have hpre_top : altBSPackingPremeasure F Φ H s N₁ ε = ⊤ := by
    rw [← top_le_iff]
    exact hmeas ▸ by
      rw [altBSPackingMeasure_def]
      exact iInf_le (fun n ↦ altBSPackingPremeasure F Φ H s n ε) N₁
  have hpre_lt : ENNReal.ofReal b < altBSPackingPremeasure F Φ H s N₁ ε := by
    rw [hpre_top]; exact ENNReal.ofReal_lt_top
  rw [altBSPackingPremeasure_def, lt_iSup_iff] at hpre_lt
  obtain ⟨u, hpre_lt⟩ := hpre_lt
  rw [lt_iSup_iff] at hpre_lt
  obtain ⟨huN, hpre_lt⟩ := hpre_lt
  rw [lt_iSup_iff] at hpre_lt
  obtain ⟨hdisj, htsum_gt⟩ := hpre_lt
  rw [_root_.tsum_eq_iSup_sum, lt_iSup_iff] at htsum_gt
  obtain ⟨J, hJ_gt⟩ := htsum_gt
  let J₀ : Finset ℕ := J.filter fun i ↦ (u i).isSome
  have hJ₀_gt : ENNReal.ofReal b < ∑ i ∈ J₀,
      match u i with
      | none => 0
      | some p => ENNReal.ofReal (Real.exp (-s * orbitPotentialSum (F p.2) Φ p.1)) := by
    refine hJ_gt.trans_eq ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases h : u i with
    | none => simp
    | some p => simp
  obtain ⟨x₀⟩ := hne
  let p : ℕ → X × ℕ := fun i ↦ (u i).getD (x₀, N₁)
  have hp_eq : ∀ i ∈ J₀, u i = some (p i) := fun i hi ↦ by
    have hs' := (Finset.mem_filter.mp hi).2
    cases h : u i with
    | none => simp [h] at hs'
    | some q => simp [p, h]
  have hp_inj : Set.InjOn (fun i ↦ (p i).1) (J₀ : Set ℕ) := fun i hi j hj heq ↦ by
    by_contra hij
    have hd := hdisj hij (p i) (hp_eq i hi) (p j) (hp_eq j hj)
    have hmem : (p i).1 ∈ actionBowenClosedBall (F (p i).2 : Set G) (p i).1 ε ∩
        actionBowenClosedBall (F (p j).2 : Set G) (p j).1 ε :=
      ⟨mem_actionBowenClosedBall_self _ _ hε,
        by rw [show (p i).1 = (p j).1 from heq]; exact mem_actionBowenClosedBall_self _ _ hε⟩
    exact Set.disjoint_left.mp hd hmem.1 hmem.2
  let K₀ : Finset X := J₀.image fun i ↦ (p i).1
  choose idx hidx_mem hidx_eq using fun x (hx : x ∈ K₀) ↦ Finset.mem_image.mp hx
  let m₀ : X → ℕ := fun x ↦ if hx : x ∈ K₀ then (p (idx x hx)).2 else N₁
  have hm₀_eq : ∀ i ∈ J₀, m₀ (p i).1 = (p i).2 := fun i hi ↦ by
    have hx : (p i).1 ∈ K₀ := Finset.mem_image_of_mem _ hi
    dsimp only [m₀]
    rw [dite_eq_left hx]
    have hinj := hp_inj (hidx_mem (p i).1 hx) hi (hidx_eq (p i).1 hx)
    rw [hinj]
  have hsum_eq :
      ∑ x ∈ K₀, Real.exp (-s * orbitPotentialSum (F (m₀ x)) Φ x) =
        ∑ i ∈ J₀, Real.exp (-s * orbitPotentialSum (F (p i).2) Φ (p i).1) := by
    rw [Finset.sum_image hp_inj]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hm₀_eq i hi]
  have hsum_gt_b : b < ∑ x ∈ K₀, Real.exp (-s * orbitPotentialSum (F (m₀ x)) Φ x) := by
    have hof : ENNReal.ofReal b <
        ENNReal.ofReal (∑ i ∈ J₀, Real.exp (-s * orbitPotentialSum (F (p i).2) Φ (p i).1)) := by
      refine hJ₀_gt.trans_eq ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.exp_nonneg _)]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hp_eq i hi]
    rw [← hsum_eq] at hof
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (ha.trans hab.le)).mp hof
  have hK₀_mem : ∀ x ∈ K₀, N₁ ≤ m₀ x ∧ x ∈ H := fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [hm₀_eq i hi]
    exact huN i (p i) (hp_eq i hi)
  have hK₀_le : ∀ x ∈ K₀, Real.exp (-s * orbitPotentialSum (F (m₀ x)) Φ x) ≤ δ := fun x hx ↦ by
    have hN₁_x : N₁ ≤ m₀ x := (hK₀_mem x hx).1
    have hN₀_x : N₀ ≤ m₀ x := (le_max_right N N₀).trans hN₁_x
    have hpot : ((F (m₀ x)).card : ℝ) * minPotential Φ ≤ orbitPotentialSum (F (m₀ x)) Φ x :=
      card_mul_minPotential_le_orbitPotentialSum (F (m₀ x)) Φ x
    have hexp : Real.exp (-s * orbitPotentialSum (F (m₀ x)) Φ x) ≤
        Real.exp (-s * ((F (m₀ x)).card : ℝ) * minPotential Φ) := by
      refine Real.exp_le_exp.mpr ?_
      nlinarith [hs.le]
    exact hexp.trans (hN₀ (m₀ x) hN₀_x)
  obtain ⟨K, hKK₀, hK_sum⟩ := exists_subset_sum_mem_Ioo K₀
    (fun x ↦ Real.exp (-s * orbitPotentialSum (F (m₀ x)) Φ x)) ha hδ.le
    (by dsimp only [δ]; linarith) hK₀_le hsum_gt_b.le
  refine ⟨K, m₀, fun x hx ↦ (hK₀_mem x (hKK₀ hx)).2,
    fun x hx ↦ (le_max_left N N₀).trans (hK₀_mem x (hKK₀ hx)).1, ?_, hK_sum⟩
  intro x hx y hy hxy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hKK₀ hx)
  obtain ⟨j, hj, hy_eq⟩ := Finset.mem_image.mp (hKK₀ hy)
  have hij : i ≠ j := fun h ↦ hxy (by rw [h, hy_eq])
  rw [← hy_eq, hm₀_eq i hi, hm₀_eq j hj]
  exact hdisj hij (p i) (hp_eq i hi) (p j) (hp_eq j hj)

/-- Finite disjoint packing with interval weight sum from infinite BS packing measure
(`Lemma \ref{lem 3.1}`). -/
theorem exists_finset_disjoint_bsPack_sum_mem_Ioo {G X : Type*} [Monoid G]
    [PseudoMetricSpace X] [CompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (F : ℕ → Finset G) (hcard : Tendsto (fun n ↦ (F n).card) atTop atTop)
    {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x) {H : Set X} {s ε : ℝ} (hs : 0 < s) (hε : 0 ≤ ε)
    (hmeas : bsPackingMeasure F Φ H s ε = ⊤) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (N : ℕ) :
    ∃ (K : Finset X) (m : X → ℕ), (K : Set X) ⊆ H ∧ (∀ x ∈ K, N ≤ m x) ∧
      ((K : Set X).Pairwise fun x y ↦
        Disjoint (actionBowenClosedBall (F (m x) : Set G) x ε)
          (actionBowenClosedBall (F (m y) : Set G) y ε)) ∧
      (∑ x ∈ K, Real.exp (-s * orbitPotentialSum (F (m x)) Φ x)) ∈ Set.Ioo a b :=
  exists_finset_disjoint_altBSPack_sum_mem_Ioo F hcard hΦ hs hε
    (eq_top_iff.mpr (hmeas ▸ bsPackingMeasure_le_altBSPackingMeasure F Φ H hs.le hε)) ha hab N

end Lemma31

section PackingTreeHelpers

/-- Binary union subadditivity of `altBSPackingOuterMeasure`. -/
theorem altBSPackingOuterMeasure_union_le {G X : Type*} [Monoid G] [PseudoMetricSpace X]
    [MulAction G X] (F : ℕ → Finset G) (Φ : C(X, ℝ)) (A B : Set X) (s ε : ℝ) :
    altBSPackingOuterMeasure F Φ (A ∪ B) s ε ≤
      altBSPackingOuterMeasure F Φ A s ε + altBSPackingOuterMeasure F Φ B s ε := by
  let U : ℕ → Set X := fun n ↦ match n with
    | 0 => A
    | 1 => B
    | _ + 2 => ∅
  have hcov : A ∪ B ⊆ ⋃ n : ℕ, U n := by
    intro x hx
    rcases hx with hxA | hxB
    · exact mem_iUnion.mpr ⟨0, hxA⟩
    · exact mem_iUnion.mpr ⟨1, hxB⟩
  have hle := (altBSPackingOuterMeasure_mono_subset F Φ hcov s ε).trans
    (altBSPackingOuterMeasure_iUnion_le F Φ U s ε)
  refine hle.trans_eq ?_
  have htsum : (∑' n : ℕ, altBSPackingOuterMeasure F Φ (U n) s ε) =
      ∑ n ∈ Finset.range 2, altBSPackingOuterMeasure F Φ (U n) s ε := by
    refine tsum_eq_sum fun n hn ↦ ?_
    rw [Finset.mem_range, not_lt] at hn
    rcases Nat.exists_eq_add_of_le' hn with ⟨k, rfl⟩
    simp [U, altBSPackingOuterMeasure_empty]
  rw [htsum, Finset.sum_range_succ, Finset.sum_range_one]

/-- Positive `altBSPackingMeasure` at scale `t` forces infinite `altBSPackingMeasure` at any
strictly smaller scale `s < t`. -/
theorem altBSPackingMeasure_eq_top_of_pos_of_lt {G X : Type*} [Monoid G] [PseudoMetricSpace X]
    [CompactSpace X] [MulAction G X] (F : ℕ → Finset G)
    (hcard : Tendsto (fun n ↦ (F n).card) atTop atTop) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x)
    {H : Set X} {s t ε : ℝ} (hst : s < t) (hpos : 0 < altBSPackingMeasure F Φ H t ε) :
    altBSPackingMeasure F Φ H s ε = ⊤ := by
  have hne : Nonempty X := by
    by_contra! hemp
    have hH : H = ∅ := Set.eq_empty_of_isEmpty H
    rw [hH, altBSPackingMeasure_empty] at hpos
    exact lt_irrefl 0 hpos
  have hmin : 0 < minPotential Φ := minPotential_pos hΦ
  obtain ⟨y, hy0, hya⟩ := exists_between hpos
  lift y to ℝ≥0 using (hya.trans_le le_top).ne
  have hy_pos : 0 < (y : ℝ) := ENNReal.coe_pos.mp hy0
  rw [altBSPackingMeasure_def, eq_top_iff]
  refine le_iInf fun N ↦ eq_top_iff.mp (ennreal_eq_top_of_forall_nat_le_core fun M ↦ ?_)
  have hrs : 0 < t - s := sub_pos.mpr hst
  let C : ℝ := (max (M : ℝ) 1 / (y : ℝ)) / ((t - s) * minPotential Φ)
  have hC_nat : ∃ N₁ : ℕ, ∀ n ≥ N₁, C ≤ ((F n).card : ℝ) :=
    eventually_atTop.mp ((tendsto_natCast_atTop_atTop.comp hcard).eventually_ge_atTop C)
  obtain ⟨N₁, hN₁⟩ := hC_nat
  let N₂ : ℕ := max N N₁
  have hpre_lt : (y : ℝ≥0∞) < altBSPackingPremeasure F Φ H t N₂ ε := by
    refine hya.trans_le ?_
    rw [altBSPackingMeasure_def]
    exact iInf_le (fun n ↦ altBSPackingPremeasure F Φ H t n ε) N₂
  rw [altBSPackingPremeasure_def, lt_iSup_iff] at hpre_lt
  obtain ⟨u, hpre_lt⟩ := hpre_lt
  rw [lt_iSup_iff] at hpre_lt
  obtain ⟨huN, hpre_lt⟩ := hpre_lt
  rw [lt_iSup_iff] at hpre_lt
  obtain ⟨hdisj, hcost_gt⟩ := hpre_lt
  let c : ℝ := Real.exp ((t - s) * C * minPotential Φ)
  have hM_le_cy : (M : ℝ≥0∞) ≤ ENNReal.ofReal c * (y : ℝ≥0∞) := by
    have hcexp : max (M : ℝ) 1 / (y : ℝ) ≤ c := by
      have hexp : (t - s) * C * minPotential Φ ≤ c := (Real.add_one_le_exp _).trans' (by linarith)
      have hval : (t - s) * C * minPotential Φ = max (M : ℝ) 1 / (y : ℝ) := by
        dsimp only [C]; field_simp [hrs.ne', hmin.ne']
      exact hval ▸ hexp
    have hmul : (M : ℝ) ≤ c * (y : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hcexp hy_pos.le
      rw [div_mul_cancel₀ _ hy_pos.ne'] at h1
      exact (le_max_left (M : ℝ) 1).trans h1
    calc (M : ℝ≥0∞) = ENNReal.ofReal (M : ℝ) := (ENNReal.ofReal_natCast M).symm
      _ ≤ ENNReal.ofReal (c * (y : ℝ)) := ENNReal.ofReal_le_ofReal hmul
      _ = ENNReal.ofReal c * ENNReal.ofReal (y : ℝ) := ENNReal.ofReal_mul (Real.exp_nonneg _)
      _ = ENNReal.ofReal c * (y : ℝ≥0∞) := by rw [ENNReal.ofReal_coe_nnreal]
  have huN_le : ∀ i p, u i = some p → N ≤ p.2 ∧ p.1 ∈ H := fun i p hp ↦
    ⟨(le_max_left N N₁).trans (huN i p hp).1, (huN i p hp).2⟩
  have hscale_tsum :
      ENNReal.ofReal c * (∑' i : ℕ, match u i with
        | none => 0
        | some p => ENNReal.ofReal (Real.exp (-t * orbitPotentialSum (F p.2) Φ p.1))) ≤
        ∑' i : ℕ, match u i with
        | none => 0
        | some p => ENNReal.ofReal (Real.exp (-s * orbitPotentialSum (F p.2) Φ p.1)) := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun i ↦ ?_
    cases hi : u i with
    | none => simp
    | some p =>
      dsimp only
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hpN₁ : N₁ ≤ p.2 := (le_max_right N N₁).trans (huN i p hi).1
      have hcard_p : C ≤ ((F p.2).card : ℝ) := hN₁ p.2 hpN₁
      have hpot : C * minPotential Φ ≤ orbitPotentialSum (F p.2) Φ p.1 :=
        (mul_le_mul_of_nonneg_right hcard_p hmin.le).trans
          (card_mul_minPotential_le_orbitPotentialSum (F p.2) Φ p.1)
      nlinarith [mul_le_mul_of_nonneg_left hpot hrs.le]
  refine hM_le_cy.trans ((mul_le_mul_of_nonneg_left hcost_gt.le zero_le).trans
    (hscale_tsum.trans ?_))
  rw [altBSPackingPremeasure_def]
  exact le_iSup_of_le u (le_iSup₂_of_le huN_le hdisj le_rfl)

/-- Positive `altBSPackingOuterMeasure` at scale `t` forces infinite `altBSPackingMeasure` at any
strictly smaller scale `s < t`. -/
theorem altBSPackingMeasure_eq_top_of_outer_pos_of_lt {G X : Type*} [Monoid G]
    [PseudoMetricSpace X] [CompactSpace X] [MulAction G X] (F : ℕ → Finset G)
    (hcard : Tendsto (fun n ↦ (F n).card) atTop atTop) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x)
    {H : Set X} {s t ε : ℝ} (hst : s < t) (hpos : 0 < altBSPackingOuterMeasure F Φ H t ε) :
    altBSPackingMeasure F Φ H s ε = ⊤ :=
  altBSPackingMeasure_eq_top_of_pos_of_lt F hcard hΦ hst
    (hpos.trans_le (altBSPackingOuterMeasure_le_altBSPackingMeasure F Φ H t ε))

/-- Lindelöf core extraction on a second-countable space: removing the union of all open sets
whose intersection with `A` has zero `altBSPackingOuterMeasure` leaves a subset `A' ⊆ A` with
identical outer measure such that every open set meeting `A'` has strictly positive outer measure
on `A' ∩ U`. -/
theorem exists_lindelof_core_altBSPackingOuterMeasure {G X : Type*} [Monoid G]
    [PseudoMetricSpace X] [SecondCountableTopology X] [MulAction G X] (F : ℕ → Finset G)
    (Φ : C(X, ℝ)) (A : Set X) (t ε : ℝ) :
    ∃ A' ⊆ A,
      altBSPackingOuterMeasure F Φ A' t ε = altBSPackingOuterMeasure F Φ A t ε ∧
      ∀ U : Set X, IsOpen U → (A' ∩ U).Nonempty →
        0 < altBSPackingOuterMeasure F Φ (A' ∩ U) t ε := by
  let S : Set (Set X) := {U : Set X | IsOpen U ∧ altBSPackingOuterMeasure F Φ (A ∩ U) t ε = 0}
  obtain ⟨T, hT_count, hTS, hT_eq⟩ :=
    TopologicalSpace.isOpen_sUnion_countable S (fun _ hU ↦ hU.1)
  let Q : Set X := ⋃₀ S
  have hAQ0 : altBSPackingOuterMeasure F Φ (A ∩ Q) t ε = 0 := by
    rcases T.eq_empty_or_nonempty with rfl | hTne
    · have hQ : Q = ∅ := by dsimp only [Q]; rw [← hT_eq, Set.sUnion_empty]
      rw [hQ, inter_empty, altBSPackingOuterMeasure_empty]
    · have : Countable T := hT_count.to_subtype
      have : Nonempty T := hTne.to_subtype
      obtain ⟨f, hf_surj⟩ := exists_surjective_nat T
      have hcov : A ∩ Q ⊆ ⋃ n : ℕ, A ∩ (f n).1 := by
        intro x ⟨hxA, hxQ⟩
        dsimp only [Q] at hxQ
        rw [← hT_eq, Set.mem_sUnion] at hxQ
        obtain ⟨U, hUT, hxU⟩ := hxQ
        obtain ⟨n, hn⟩ := hf_surj ⟨U, hUT⟩
        exact mem_iUnion.mpr ⟨n, hxA, by simpa [hn] using hxU⟩
      refine nonpos_iff_eq_zero.mp ((altBSPackingOuterMeasure_mono_subset F Φ hcov t ε).trans
        ((altBSPackingOuterMeasure_iUnion_le F Φ (fun n ↦ A ∩ (f n).1) t ε).trans ?_))
      have h0 : ∀ n : ℕ, altBSPackingOuterMeasure F Φ (A ∩ (f n).1) t ε = 0 := fun n ↦
        (hTS (f n).2).2
      simp [h0]
  let A' : Set X := A \ Q
  have hAA' : A ⊆ A' ∪ (A ∩ Q) := fun x hx ↦ by
    by_cases hxQ : x ∈ Q
    · exact Or.inr ⟨hx, hxQ⟩
    · exact Or.inl ⟨hx, hxQ⟩
  have heq : altBSPackingOuterMeasure F Φ A' t ε = altBSPackingOuterMeasure F Φ A t ε := by
    refine le_antisymm (altBSPackingOuterMeasure_mono_subset F Φ Set.sdiff_subset t ε) ?_
    refine (altBSPackingOuterMeasure_mono_subset F Φ hAA' t ε).trans
      ((altBSPackingOuterMeasure_union_le F Φ A' (A ∩ Q) t ε).trans ?_)
    rw [hAQ0, add_zero]
  refine ⟨A', Set.sdiff_subset, heq, fun U hUo hne ↦ ?_⟩
  by_contra! h0
  have hA'U0 : altBSPackingOuterMeasure F Φ (A' ∩ U) t ε = 0 := nonpos_iff_eq_zero.mp h0
  have hAU_sub : A ∩ U ⊆ (A' ∩ U) ∪ (A ∩ Q) := fun x ⟨hxA, hxU⟩ ↦ by
    by_cases hxQ : x ∈ Q
    · exact Or.inr ⟨hxA, hxQ⟩
    · exact Or.inl ⟨⟨hxA, hxQ⟩, hxU⟩
  have hAU0 : altBSPackingOuterMeasure F Φ (A ∩ U) t ε = 0 := nonpos_iff_eq_zero.mp <|
    ((altBSPackingOuterMeasure_mono_subset F Φ hAU_sub t ε).trans
      (altBSPackingOuterMeasure_union_le F Φ (A' ∩ U) (A ∩ Q) t ε)).trans_eq
      (by rw [hA'U0, hAQ0, zero_add])
  have hUQ : U ⊆ Q := Set.subset_sUnion_of_mem ⟨hUo, hAU0⟩
  obtain ⟨x, hxA', hxU⟩ := hne
  exact hxA'.2 (hUQ hxU)

/-- Given a finite collection `K` with pairwise disjoint closed Bowen balls
`actionBowenClosedBall (F (m x)) x ε₀`, there exists `γ ∈ (0, bound]` separating the centers,
separating `actionBowenClosedBall (F (m x)) z ε₀` (for `z ∈ closedBall x γ`) from `closedBall y γ`
whenever `x ≠ y`, and keeping `orbitPotentialSum (F (m x)) Φ` within `1` on `closedBall x γ`. -/
theorem exists_pos_pairwise_disjoint_closedBall_and_potential {G X : Type*} [Monoid G]
    [MetricSpace X] [MulAction G X] [ContinuousConstSMul G X] (F : ℕ → Finset G) (Φ : C(X, ℝ))
    (K : Finset X) (m : X → ℕ) {ε₀ bound : ℝ} (hε₀ : 0 ≤ ε₀) (hbound : 0 < bound)
    (hdisj : (K : Set X).Pairwise fun x y ↦
      Disjoint (actionBowenClosedBall (F (m x) : Set G) x ε₀)
        (actionBowenClosedBall (F (m y) : Set G) y ε₀)) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ bound ∧
      (∀ x ∈ K, ∀ y ∈ K, x ≠ y → 2 * γ < dist x y) ∧
      (∀ x ∈ K, ∀ y ∈ K, x ≠ y → ∀ z ∈ Metric.closedBall x γ,
        Disjoint (actionBowenClosedBall (F (m x) : Set G) z ε₀) (Metric.closedBall y γ)) ∧
      (∀ x ∈ K, ∀ z ∈ Metric.closedBall x γ,
        |orbitPotentialSum (F (m x)) Φ z - orbitPotentialSum (F (m x)) Φ x| ≤ 1) := by
  classical
  have hpair_sep : ∀ p : X × X, p ∈ K.offDiag →
      ∃ k : ℕ, ∀ z ∈ Metric.closedBall p.1 (1 / ((k : ℝ) + 1)),
        Disjoint (actionBowenClosedBall (F (m p.1) : Set G) z ε₀)
          (Metric.closedBall p.2 (1 / ((k : ℝ) + 1))) := by
    intro ⟨x, y⟩ hxy
    rw [Finset.mem_offDiag] at hxy
    by_contra! hno
    let z : ℕ → X := fun k ↦ (hno k).choose
    have hz : ∀ k : ℕ, z k ∈ Metric.closedBall x (1 / ((k : ℝ) + 1)) := fun k ↦
      (hno k).choose_spec.1
    let w : ℕ → X := fun k ↦ (Set.not_disjoint_iff.mp (hno k).choose_spec.2).choose
    have hw_bow : ∀ k : ℕ, w k ∈ actionBowenClosedBall (F (m x) : Set G) (z k) ε₀ := fun k ↦
      (Set.not_disjoint_iff.mp (hno k).choose_spec.2).choose_spec.1
    have hw_ball : ∀ k : ℕ, w k ∈ Metric.closedBall y (1 / ((k : ℝ) + 1)) := fun k ↦
      (Set.not_disjoint_iff.mp (hno k).choose_spec.2).choose_spec.2
    have hz_tend : Tendsto z atTop (𝓝 x) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ Metric.mem_closedBall.mp (hz k)) (tendsto_one_div_add_core 1)
    have hw_tend : Tendsto w atTop (𝓝 y) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ Metric.mem_closedBall.mp (hw_ball k)) (tendsto_one_div_add_core 1)
    have hy_mem : y ∈ actionBowenClosedBall (F (m x) : Set G) x ε₀ := by
      rw [mem_actionBowenClosedBall_iff]
      intro g hg
      have hdist_tend : Tendsto (fun k : ℕ ↦ dist (g • w k) (g • z k)) atTop
          (𝓝 (dist (g • y) (g • x))) :=
        (((continuous_const_smul g).continuousAt.tendsto.comp hw_tend).dist
          ((continuous_const_smul g).continuousAt.tendsto.comp hz_tend))
      exact le_of_tendsto' hdist_tend fun k ↦ mem_actionBowenClosedBall_iff.mp (hw_bow k) g hg
    exact Set.disjoint_left.mp (hdisj hxy.1 hxy.2.1 hxy.2.2) hy_mem
      (mem_actionBowenClosedBall_self _ y hε₀)
  choose k_sep hk_sep using hpair_sep
  have hpot_rad : ∀ x : X, x ∈ K → ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Metric.closedBall x δ,
      |orbitPotentialSum (F (m x)) Φ z - orbitPotentialSum (F (m x)) Φ x| ≤ 1 := by
    intro x _
    obtain ⟨η, hη, hη_cont⟩ := Metric.continuousAt_iff.mp
      (continuous_orbitPotentialSum (F (m x)) Φ).continuousAt 1 zero_lt_one
    refine ⟨η / 2, half_pos hη, fun z hz ↦ ?_⟩
    have hlt : dist z x < η := (Metric.mem_closedBall.mp hz).trans_lt (half_lt_self hη)
    simpa [Real.dist_eq] using (hη_cont hlt).le
  choose δ_pot hδ_pot_pos hδ_pot using hpot_rad
  let f_pair : K.offDiag → ℝ := fun p ↦ min (dist p.1.1 p.1.2 / 3)
    (1 / ((k_sep p.1 p.2 : ℝ) + 1))
  obtain ⟨γ₁, hγ₁_pos, hγ₁_bound, hγ₁_le⟩ := finset_min_pos K.offDiag.attach f_pair
    (fun p _ ↦ by
      have hp := Finset.mem_offDiag.mp p.2
      exact lt_min (div_pos (dist_pos.mpr hp.2.2) (by norm_num)) (by positivity))
    hbound
  obtain ⟨γ, hγ_pos, hγ_bound, hγ_pot⟩ := finset_min_pos K.attach
    (fun x ↦ δ_pot x.1 x.2) (fun x _ ↦ hδ_pot_pos x.1 x.2) hγ₁_pos
  refine ⟨γ, hγ_pos, hγ_bound.trans hγ₁_bound, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have hp : (x, y) ∈ K.offDiag := Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩
    have hle : γ ≤ dist x y / 3 := hγ_bound.trans
      ((hγ₁_le ⟨(x, y), hp⟩ (Finset.mem_attach _ _)).trans (min_le_left _ _))
    have hdist : 0 < dist x y := dist_pos.mpr hxy
    linarith
  · intro x hx y hy hxy z hz
    have hp : (x, y) ∈ K.offDiag := Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩
    have hle : γ ≤ 1 / ((k_sep (x, y) hp : ℝ) + 1) := hγ_bound.trans
      ((hγ₁_le ⟨(x, y), hp⟩ (Finset.mem_attach _ _)).trans (min_le_right _ _))
    have hz' : z ∈ Metric.closedBall x (1 / ((k_sep (x, y) hp : ℝ) + 1)) :=
      Metric.closedBall_subset_closedBall hle hz
    exact (hk_sep (x, y) hp z hz').mono Subset.rfl (Metric.closedBall_subset_closedBall hle)
  · intro x hx z hz
    have hle : γ ≤ δ_pot x hx := hγ_pot ⟨x, hx⟩ (Finset.mem_attach _ _)
    exact hδ_pot x hx z (Metric.closedBall_subset_closedBall hle hz)

end PackingTreeHelpers

end Papers.arxiv_2507_00703
