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

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Papers.arxiv_2507_00703.PackingTreeLevel

/-!
# Analytic-Set Cantor Tree Level Construction

Constructs the infinite Cantor-tree sequence of finite separated packings `K n ⊆ X`, Følner
horizon indices `m n`, ball radii `γ n`, and nested compact approximations `F_tree n` inside an
analytic set `H` of positive `altBSPackingOuterMeasure F Φ H t ε₀`, used in `PackingTree.lean` to
extract the Frostman limit measure for `Theorem \ref{thm 1.1}` (`= \ref{m3}`).

## Main declarations

- `exists_packingTree_levels`: inductive construction of the Cantor tree levels `(K n, m n, γ n)`
  and closed covers `F_tree n` whose intersection `K_tree` is a compact subset of `H` carrying the
  branching potential mass estimates.
-/

public section

open Dynamics ENNReal Filter MeasureTheory Set Topology
open scoped NNReal

namespace Papers.arxiv_2507_00703

section AnalyticCylinderSets

private lemma tendsto_one_div_add_builder (c : ℝ) :
    Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + c)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (Filter.tendsto_atTop_add_const_right _ c tendsto_natCast_atTop_atTop)

private def gammaPrefix (p : ℕ) (u : ℕ → ℕ) : Set (ℕ → ℕ) :=
  {α : ℕ → ℕ | ∀ i : ℕ, i < p → α i ≤ u i}

private def hcyl {X : Type*} (φ : (ℕ → ℕ) → X) (p : ℕ) (u : ℕ → ℕ) : Set X :=
  φ '' gammaPrefix p u

private lemma hcyl_zero {X : Type*} (φ : (ℕ → ℕ) → X) (u : ℕ → ℕ) :
    hcyl φ 0 u = Set.range φ := by
  have hg : gammaPrefix 0 u = Set.univ := by ext α; simp [gammaPrefix]
  simp [hcyl, hg]

private lemma hcyl_congr {X : Type*} (φ : (ℕ → ℕ) → X) (p : ℕ) {u v : ℕ → ℕ}
    (huv : ∀ i < p, u i = v i) : hcyl φ p u = hcyl φ p v := by
  have hg : gammaPrefix p u = gammaPrefix p v := by
    ext α; simp only [gammaPrefix, mem_ofPred_eq]
    exact forall₂_congr fun i hi ↦ by rw [huv i hi]
  rw [hcyl, hcyl, hg]

private lemma hcyl_mono_update {X : Type*} (φ : (ℕ → ℕ) → X) (p : ℕ) (u : ℕ → ℕ) {n m : ℕ}
    (hnm : n ≤ m) :
    hcyl φ (p + 1) (Function.update u p n) ⊆ hcyl φ (p + 1) (Function.update u p m) := by
  refine Set.image_mono fun α hα i hi ↦ ?_
  have hαi := hα i hi
  rcases eq_or_ne i p with rfl | hne
  · simp only [Function.update_self] at hαi ⊢
    exact hαi.trans hnm
  · simpa [hne] using hαi

private lemma hcyl_iUnion_update {X : Type*} (φ : (ℕ → ℕ) → X) (p : ℕ) (u : ℕ → ℕ) :
    hcyl φ p u = ⋃ n : ℕ, hcyl φ (p + 1) (Function.update u p n) := by
  ext y
  constructor
  · rintro ⟨α, hα, rfl⟩
    refine mem_iUnion.mpr ⟨α p, α, fun i hi ↦ ?_, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hip | rfl
    · simpa [hip.ne] using hα i hip
    · simp
  · intro hy
    obtain ⟨n, α, hα, rfl⟩ := mem_iUnion.mp hy
    refine ⟨α, fun i hi ↦ ?_, rfl⟩
    simpa [hi.ne] using hα i (Nat.lt_succ_of_lt hi)

private lemma exists_update_hcyl_mem_and_outer_pos {G X : Type*} [Monoid G] [PseudoMetricSpace X]
    [MulAction G X] (F : ℕ → Finset G) (Φ : C(X, ℝ)) (φ : (ℕ → ℕ) → X) (p : ℕ) (u : ℕ → ℕ)
    (K : Finset X) (γ t ε₀ : ℝ) (hK : (K : Set X) ⊆ hcyl φ p u)
    (houter : ∀ x ∈ K,
      0 < altBSPackingOuterMeasure F Φ (hcyl φ p u ∩ Metric.ball x (γ / 4)) t ε₀) :
    ∃ n_p : ℕ, (K : Set X) ⊆ hcyl φ (p + 1) (Function.update u p n_p) ∧
      ∀ x ∈ K, 0 < altBSPackingOuterMeasure F Φ
        (hcyl φ (p + 1) (Function.update u p n_p) ∩ Metric.ball x (γ / 4)) t ε₀ := by
  classical
  have hex_x : ∀ x : K, ∃ n : ℕ,
      x.1 ∈ hcyl φ (p + 1) (Function.update u p n) ∧
      0 < altBSPackingOuterMeasure F Φ
        (hcyl φ (p + 1) (Function.update u p n) ∩ Metric.ball x.1 (γ / 4)) t ε₀ := fun x ↦ by
    obtain ⟨α, hα, hφα⟩ := hK x.2
    have hcov : hcyl φ p u ∩ Metric.ball x.1 (γ / 4) =
        ⋃ n : ℕ, hcyl φ (p + 1) (Function.update u p n) ∩ Metric.ball x.1 (γ / 4) := by
      rw [hcyl_iUnion_update, iUnion_inter]
    have hex_n : ∃ n : ℕ, 0 < altBSPackingOuterMeasure F Φ
        (hcyl φ (p + 1) (Function.update u p n) ∩ Metric.ball x.1 (γ / 4)) t ε₀ := by
      by_contra! hall0
      have h0 : ∀ n : ℕ, altBSPackingOuterMeasure F Φ
          (hcyl φ (p + 1) (Function.update u p n) ∩ Metric.ball x.1 (γ / 4)) t ε₀ = 0 :=
        fun n ↦ nonpos_iff_eq_zero.mp (hall0 n)
      have hzero : altBSPackingOuterMeasure F Φ
          (hcyl φ p u ∩ Metric.ball x.1 (γ / 4)) t ε₀ = 0 :=
        nonpos_iff_eq_zero.mp <|
          (hcov ▸ altBSPackingOuterMeasure_iUnion_le F Φ
            (fun n ↦ hcyl φ (p + 1) (Function.update u p n) ∩ Metric.ball x.1 (γ / 4)) t ε₀).trans
            (by simp [h0])
      exact (houter x.1 x.2).ne' hzero
    obtain ⟨n₁, hn₁⟩ := hex_n
    let n : ℕ := max (α p) n₁
    refine ⟨n, ⟨α, fun i hi ↦ ?_, hφα⟩, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hip | rfl
      · simpa [hip.ne] using hα i hip
      · simp [n]
    · refine hn₁.trans_le (altBSPackingOuterMeasure_mono_subset F Φ ?_ t ε₀)
      exact inter_subset_inter_left _ (hcyl_mono_update φ p u (le_max_right (α p) n₁))
  choose n_fn hn_mem hn_outer using hex_x
  let n_p : ℕ := K.attach.sup n_fn
  refine ⟨n_p, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hle : n_fn ⟨x, hx⟩ ≤ n_p := Finset.le_sup (Finset.mem_attach K ⟨x, hx⟩)
    exact hcyl_mono_update φ p u hle (hn_mem ⟨x, hx⟩)
  · have hle : n_fn ⟨x, hx⟩ ≤ n_p := Finset.le_sup (Finset.mem_attach K ⟨x, hx⟩)
    exact (hn_outer ⟨x, hx⟩).trans_le (altBSPackingOuterMeasure_mono_subset F Φ
      (inter_subset_inter_left _ (hcyl_mono_update φ p u hle)) t ε₀)

private lemma iInter_closure_hcyl_subset_range {X : Type*} [MetricSpace X]
    {φ : (ℕ → ℕ) → X} (hφ : Continuous φ) (u : ℕ → ℕ) :
    (⋂ p : ℕ, closure (hcyl φ p u)) ⊆ Set.range φ := by
  intro z hz
  have hex_α : ∀ p : ℕ, ∃ α : ℕ → ℕ,
      α ∈ gammaPrefix p u ∧ dist (φ α) z < 1 / ((p : ℝ) + 1) := fun p ↦ by
    have hzc : z ∈ closure (hcyl φ p u) := mem_iInter.mp hz p
    rw [Metric.mem_closure_iff] at hzc
    obtain ⟨y, hy, hdy⟩ := hzc (1 / ((p : ℝ) + 1)) (by positivity)
    obtain ⟨α, hα, rfl⟩ := hy
    exact ⟨α, hα, by simpa [dist_comm] using hdy⟩
  choose α hα_pref hα_dist using hex_α
  let M : ℕ → ℕ := fun j ↦ max (u j) ((Finset.range (j + 1)).sup fun p ↦ α p j)
  let B : Set (ℕ → ℕ) := Set.univ.pi fun j ↦ Set.Iic (M j)
  have hα_mem : ∀ p : ℕ, α p ∈ B := fun p j _ ↦ by
    rw [Set.mem_Iic]
    by_cases hjp : j < p
    · exact (hα_pref p j hjp).trans (le_max_left _ _)
    · have hp_mem : p ∈ Finset.range (j + 1) := Finset.mem_range.mpr (by omega)
      exact (Finset.le_sup (f := fun q ↦ α q j) hp_mem).trans (le_max_right _ _)
  have hB_compact : IsCompact B := isCompact_univ_pi fun j ↦ (Set.finite_Iic (M j)).isCompact
  have hmap_le : Filter.map α atTop ≤ 𝓟 B :=
    Filter.tendsto_principal.mpr (Eventually.of_forall hα_mem)
  obtain ⟨α_lim, _, hcluster⟩ := hB_compact.exists_clusterPt hmap_le
  have hcluster_φ : ClusterPt (φ α_lim) (Filter.map (φ ∘ α) atTop) :=
    hcluster.map hφ.continuousAt Filter.tendsto_map
  have htend_z : Tendsto (φ ∘ α) atTop (𝓝 z) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg)
      (fun p ↦ (hα_dist p).le) (tendsto_one_div_add_builder 1)
  have hne_bot : (𝓝 (φ α_lim) ⊓ 𝓝 z).NeBot := hcluster_φ.mono htend_z
  exact ⟨α_lim, eq_of_nhds_neBot hne_bot⟩

end AnalyticCylinderSets

section TreeConstruction

private noncomputable def childrenBall {X : Type*} [PseudoMetricSpace X]
    (K : Finset X) (x : X) (r : ℝ) : Finset X :=
  let _ : DecidablePred (fun y ↦ y ∈ Metric.ball x r) := Classical.decPred _
  K.filter fun y ↦ y ∈ Metric.ball x r

private lemma mem_childrenBall {X : Type*} [PseudoMetricSpace X]
    {K : Finset X} {x y : X} {r : ℝ} :
    y ∈ childrenBall K x r ↔ y ∈ K ∧ y ∈ Metric.ball x r := by
  let _ : DecidablePred (fun y ↦ y ∈ Metric.ball x r) := Classical.decPred _
  exact Finset.mem_filter

private structure PackingLevel (X : Type*) where
  u : ℕ → ℕ
  K : Finset X
  m : X → ℕ
  γ : ℝ

private structure PackingLevelInv {G X : Type*} [Monoid G] [MetricSpace X] [MulAction G X]
    (F : ℕ → Finset G) (Φ : C(X, ℝ)) (φ : (ℕ → ℕ) → X) (t ε₀ : ℝ) (p : ℕ)
    (L : PackingLevel X) : Prop where
  K_ne : L.K.Nonempty
  γ_pos : 0 < L.γ
  γ_le : L.γ ≤ (1 / 4 : ℝ) ^ p
  K_sub : (L.K : Set X) ⊆ hcyl φ p L.u
  m_ge : ∀ x ∈ L.K, p ≤ L.m x
  sep_balls : ∀ x ∈ L.K, ∀ y ∈ L.K, x ≠ y → 2 * L.γ < dist x y
  sep_bowen : ∀ x ∈ L.K, ∀ y ∈ L.K, x ≠ y → ∀ z ∈ Metric.closedBall x L.γ,
    Disjoint (actionBowenClosedBall (F (L.m x) : Set G) z ε₀) (Metric.closedBall y L.γ)
  pot : ∀ x ∈ L.K, ∀ z ∈ Metric.closedBall x L.γ,
    |orbitPotentialSum (F (L.m x)) Φ z - orbitPotentialSum (F (L.m x)) Φ x| ≤ 1
  outer : ∀ x ∈ L.K, 0 < altBSPackingOuterMeasure F Φ
    (hcyl φ p L.u ∩ Metric.ball x (L.γ / 4)) t ε₀

private structure PackingStepRel {G X : Type*} [Monoid G] [MetricSpace X] [MulAction G X]
    (F : ℕ → Finset G) (Φ : C(X, ℝ)) (s : ℝ) (p : ℕ) (L₀ L₁ : PackingLevel X) : Prop where
  u_agree : ∀ i < p, L₁.u i = L₀.u i
  γ_step : L₁.γ ≤ L₀.γ / 4
  child_cover : ∀ y ∈ L₁.K, ∃ x ∈ L₀.K, y ∈ Metric.ball x (L₀.γ / 4)
  weight_bounds : ∀ x ∈ L₀.K,
    (childrenBall L₁.K x (L₀.γ / 4)).Nonempty ∧
    (∑ y ∈ childrenBall L₁.K x (L₀.γ / 4),
      Real.exp (-s * orbitPotentialSum (F (L₁.m y)) Φ y)) ∈
        Set.Ioo (Real.exp (-s * orbitPotentialSum (F (L₀.m x)) Φ x))
          ((1 + (1 / 2 : ℝ) ^ (p + 2)) *
            Real.exp (-s * orbitPotentialSum (F (L₀.m x)) Φ x))

private lemma exists_packingLevel_zero {G X : Type*} [Monoid G] [MetricSpace X] [CompactSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (F : ℕ → Finset G)
    (hcard : Tendsto (fun n ↦ (F n).card) atTop atTop) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x)
    {H : Set X} {φ : (ℕ → ℕ) → X} (hφ_range : Set.range φ = H) {s t ε₀ : ℝ} (hs : 0 < s)
    (hst : s < t) (hε₀ : 0 ≤ ε₀) (hH_outer : 0 < altBSPackingOuterMeasure F Φ H t ε₀) :
    ∃ L₀ : PackingLevel X, PackingLevelInv F Φ φ t ε₀ 0 L₀ ∧
      (∑ x ∈ L₀.K, Real.exp (-s * orbitPotentialSum (F (L₀.m x)) Φ x)) ∈ Set.Ioo 1 2 := by
  obtain ⟨H', hH'H, hH'eq, hH'core⟩ :=
    exists_lindelof_core_altBSPackingOuterMeasure F Φ H t ε₀
  have hH'pos : 0 < altBSPackingOuterMeasure F Φ H' t ε₀ := hH'eq.symm ▸ hH_outer
  have hH'meas : altBSPackingMeasure F Φ H' s ε₀ = ⊤ :=
    altBSPackingMeasure_eq_top_of_outer_pos_of_lt F hcard hΦ hst hH'pos
  obtain ⟨K₀, m₀, hK₀H', _, hK₀disj, hK₀sum⟩ :=
    exists_finset_disjoint_altBSPack_sum_mem_Ioo F hcard hΦ hs hε₀ hH'meas zero_le_one
      one_lt_two 0
  have hK₀_ne : K₀.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hK₀sum
    linarith [hK₀sum.1]
  obtain ⟨γ₀, hγ₀_pos, hγ₀_le, hsep_balls, hsep_bowen, hpot⟩ :=
    exists_pos_pairwise_disjoint_closedBall_and_potential F Φ K₀ m₀ hε₀ zero_lt_one hK₀disj
  refine ⟨⟨fun _ ↦ 0, K₀, m₀, γ₀⟩, ⟨hK₀_ne, hγ₀_pos, by simpa using hγ₀_le, ?_,
    fun _ _ ↦ Nat.zero_le _, hsep_balls, hsep_bowen, hpot, ?_⟩, hK₀sum⟩
  · rw [hcyl_zero, hφ_range]; exact hK₀H'.trans hH'H
  · intro x hx
    rw [hcyl_zero, hφ_range]
    have hsub : H' ∩ Metric.ball x (γ₀ / 4) ⊆ H ∩ Metric.ball x (γ₀ / 4) :=
      inter_subset_inter_left _ hH'H
    refine (hH'core (Metric.ball x (γ₀ / 4)) Metric.isOpen_ball
      ⟨x, hK₀H' hx, Metric.mem_ball_self (by positivity)⟩).trans_le ?_
    exact altBSPackingOuterMeasure_mono_subset F Φ hsub t ε₀

private lemma exists_packingLevel_succ {G X : Type*} [Monoid G] [MetricSpace X] [CompactSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (F : ℕ → Finset G)
    (hcard : Tendsto (fun n ↦ (F n).card) atTop atTop) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x)
    (φ : (ℕ → ℕ) → X) {s t ε₀ : ℝ} (hs : 0 < s) (hst : s < t) (hε₀ : 0 ≤ ε₀)
    (p : ℕ) (L₀ : PackingLevel X) (hL₀ : PackingLevelInv F Φ φ t ε₀ p L₀) :
    ∃ L₁ : PackingLevel X, PackingLevelInv F Φ φ t ε₀ (p + 1) L₁ ∧
      PackingStepRel F Φ s p L₀ L₁ := by
  classical
  obtain ⟨n_p, hK_sub_u', houter_u'⟩ := exists_update_hcyl_mem_and_outer_pos F Φ φ p L₀.u
    L₀.K L₀.γ t ε₀ hL₀.K_sub hL₀.outer
  let u' : ℕ → ℕ := Function.update L₀.u p n_p
  choose A_core hA_core_sub hA_core_eq hA_core_open using fun x : X ↦
    exists_lindelof_core_altBSPackingOuterMeasure F Φ
      (hcyl φ (p + 1) u' ∩ Metric.ball x (L₀.γ / 4)) t ε₀
  let xs : List X := L₀.K.toList
  have hxs_nodup : xs.Nodup := Finset.nodup_toList L₀.K
  have hxs_disj : xs.Pairwise fun x₁ x₂ ↦ Disjoint (A_core x₁) (A_core x₂) := by
    refine hxs_nodup.imp_of_mem fun {x₁ x₂} hx₁ hx₂ hne ↦ ?_
    have h2γ : 2 * L₀.γ < dist x₁ x₂ :=
      hL₀.sep_balls x₁ (Finset.mem_toList.mp hx₁) x₂ (Finset.mem_toList.mp hx₂) hne
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    have hz₁_b : dist z x₁ < L₀.γ / 4 := (hA_core_sub x₁ hz₁).2
    have hz₂_b : dist z x₂ < L₀.γ / 4 := (hA_core_sub x₂ hz₂).2
    have htri : dist x₁ x₂ ≤ dist x₁ z + dist z x₂ := dist_triangle x₁ z x₂
    rw [dist_comm x₁ z] at htri
    linarith [hL₀.γ_pos]
  have hxs_outer : ∀ x ∈ xs, 0 < altBSPackingOuterMeasure F Φ (A_core x) t ε₀ := by
    intro x hx
    rw [hA_core_eq x]
    exact houter_u' x (Finset.mem_toList.mp hx)
  let N_min : ℕ := L₀.K.sup L₀.m + 1
  have hN_min_ge : p + 1 ≤ N_min := by
    obtain ⟨x₀, hx₀⟩ := hL₀.K_ne
    exact Nat.succ_le_succ ((hL₀.m_ge x₀ hx₀).trans (Finset.le_sup hx₀))
  let w_fn : X → ℝ := fun x ↦ Real.exp (-s * orbitPotentialSum (F (L₀.m x)) Φ x)
  obtain ⟨E, m₁, hE_sub, hm₁_ge, _, hE_sum, hS_sep⟩ :=
    exists_next_packingLevel_list F hcard hΦ hs hst hε₀ N_min
      (δ_rel := (1 / 2 : ℝ) ^ (p + 2)) (by positivity) w_fn (fun _ ↦ Real.exp_pos _)
      xs ∅ (fun _ ↦ 0) A_core hxs_nodup hxs_disj hxs_outer
      (fun _ _ ↦ by simp) (by simp) (fun _ _ _ h ↦ by simp at h)
  let K₁ : Finset X := L₀.K.biUnion E
  have hE_ne : ∀ x ∈ L₀.K, (E x).Nonempty := fun x hx ↦ by
    by_contra hemp
    have hsum := (hE_sum x (Finset.mem_toList.mpr hx)).1
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum
    exact not_lt_of_ge (Real.exp_pos _).le hsum
  have hK₁_ne : K₁.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hL₀.K_ne
    obtain ⟨y₀, hy₀⟩ := hE_ne x₀ hx₀
    exact ⟨y₀, Finset.mem_biUnion.mpr ⟨x₀, hx₀, hy₀⟩⟩
  have hK₁_sep : (K₁ : Set X).Pairwise fun y₁ y₂ ↦
      y₂ ∉ actionBowenClosedBall (F (m₁ y₁) : Set G) y₁ ε₀ := by
    simpa [K₁, xs] using hS_sep
  obtain ⟨γ₁, hγ₁_pos, hγ₁_le, hsep_balls₁, hsep_bowen₁, hpot₁⟩ :=
    exists_pos_pairwise_separated_closedBall_and_potential F Φ K₁ m₁ (half_pos hL₀.γ_pos) hK₁_sep
  let L₁ : PackingLevel X := ⟨u', K₁, m₁, min γ₁ (L₀.γ / 4)⟩
  have hγ₁_min_pos : 0 < L₁.γ := lt_min hγ₁_pos (by linarith [hL₀.γ_pos])
  have hγ₁_min_le_quarter : L₁.γ ≤ L₀.γ / 4 := min_le_right _ _
  have hγ₁_min_le_pow : L₁.γ ≤ (1 / 4 : ℝ) ^ (p + 1) := by
    have hpow : (1 / 4 : ℝ) ^ (p + 1) = (1 / 4 : ℝ) ^ p / 4 := by rw [pow_succ]; ring
    linarith [hL₀.γ_le, hγ₁_min_le_quarter]
  have hK₁_sub_hcyl : (K₁ : Set X) ⊆ hcyl φ (p + 1) u' := by
    intro y hy
    obtain ⟨x, hx, hyE⟩ := Finset.mem_biUnion.mp hy
    exact (hA_core_sub x (hE_sub x (Finset.mem_toList.mpr hx) hyE)).1
  have hm₁_ge_p1 : ∀ y ∈ K₁, p + 1 ≤ m₁ y := fun y hy ↦ by
    obtain ⟨x, hx, hyE⟩ := Finset.mem_biUnion.mp hy
    exact hN_min_ge.trans (hm₁_ge x (Finset.mem_toList.mpr hx) y hyE)
  have hsep_balls_min : ∀ y₁ ∈ K₁, ∀ y₂ ∈ K₁, y₁ ≠ y₂ → 2 * L₁.γ < dist y₁ y₂ := by
    intro y₁ hy₁ y₂ hy₂ hne
    have hle : L₁.γ ≤ γ₁ := min_le_left _ _
    linarith [hsep_balls₁ y₁ hy₁ y₂ hy₂ hne]
  have hsep_bowen_min : ∀ y₁ ∈ K₁, ∀ y₂ ∈ K₁, y₁ ≠ y₂ → ∀ z ∈ Metric.closedBall y₁ L₁.γ,
      Disjoint (actionBowenClosedBall (F (m₁ y₁) : Set G) z ε₀) (Metric.closedBall y₂ L₁.γ) := by
    intro y₁ hy₁ y₂ hy₂ hne z hz
    have hle : L₁.γ ≤ γ₁ := min_le_left _ _
    exact (hsep_bowen₁ y₁ hy₁ y₂ hy₂ hne z (Metric.closedBall_subset_closedBall hle hz)).mono
      Subset.rfl (Metric.closedBall_subset_closedBall hle)
  have hpot_min : ∀ y ∈ K₁, ∀ z ∈ Metric.closedBall y L₁.γ,
      |orbitPotentialSum (F (m₁ y)) Φ z - orbitPotentialSum (F (m₁ y)) Φ y| ≤ 1 := by
    intro y hy z hz
    exact hpot₁ y hy z (Metric.closedBall_subset_closedBall (min_le_left _ _) hz)
  have houter_min : ∀ y ∈ K₁, 0 < altBSPackingOuterMeasure F Φ
      (hcyl φ (p + 1) u' ∩ Metric.ball y (L₁.γ / 4)) t ε₀ := by
    intro y hy
    obtain ⟨x, hx, hyE⟩ := Finset.mem_biUnion.mp hy
    have hyA : y ∈ A_core x := hE_sub x (Finset.mem_toList.mpr hx) hyE
    have hpos := hA_core_open x (Metric.ball y (L₁.γ / 4)) Metric.isOpen_ball
      ⟨y, hyA, Metric.mem_ball_self (by positivity)⟩
    refine hpos.trans_le (altBSPackingOuterMeasure_mono_subset F Φ ?_ t ε₀)
    exact inter_subset_inter_left _ fun w hw ↦ (hA_core_sub x hw).1
  have hE_eq_children : ∀ x ∈ L₀.K, childrenBall K₁ x (L₀.γ / 4) = E x := fun x hx ↦ by
    ext y
    rw [mem_childrenBall]
    simp only [K₁, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨x', hx', hyE'⟩, hyx⟩
      have hy_b' : y ∈ Metric.ball x' (L₀.γ / 4) :=
        (hA_core_sub x' (hE_sub x' (Finset.mem_toList.mpr hx') hyE')).2
      have hx_eq : x' = x := by
        by_contra hne
        have htri : dist x x' ≤ dist x y + dist y x' := dist_triangle x y x'
        rw [dist_comm x y] at htri
        have h2γ := hL₀.sep_balls x hx x' hx' (Ne.symm hne)
        linarith [Metric.mem_ball.mp hyx, Metric.mem_ball.mp hy_b', hL₀.γ_pos]
      exact hx_eq ▸ hyE'
    · intro hyE
      exact ⟨⟨x, hx, hyE⟩, (hA_core_sub x (hE_sub x (Finset.mem_toList.mpr hx) hyE)).2⟩
  refine ⟨L₁, ⟨hK₁_ne, hγ₁_min_pos, hγ₁_min_le_pow, hK₁_sub_hcyl, hm₁_ge_p1,
    hsep_balls_min, hsep_bowen_min, hpot_min, houter_min⟩, ?_⟩
  refine ⟨fun i hi ↦ ?_, hγ₁_min_le_quarter, ?_, fun x hx ↦ ?_⟩
  · exact Function.update_of_ne hi.ne _ L₀.u
  · intro y hy
    obtain ⟨x, hx, hyE⟩ := Finset.mem_biUnion.mp hy
    exact ⟨x, hx, (hA_core_sub x (hE_sub x (Finset.mem_toList.mpr hx) hyE)).2⟩
  · change (childrenBall K₁ x (L₀.γ / 4)).Nonempty ∧
      (∑ y ∈ childrenBall K₁ x (L₀.γ / 4),
        Real.exp (-s * orbitPotentialSum (F (m₁ y)) Φ y)) ∈ _
    rw [hE_eq_children x hx]
    exact ⟨hE_ne x hx, hE_sum x (Finset.mem_toList.mpr hx)⟩

/-- Constructs the nested compact Cantor-tree subsets `F_tree n` (`K_tree = ⋂ n, F_tree n ⊆ H`),
finite center sets `K n`, horizon indices `m n`, and radii `γ n` satisfying separation, potential
oscillation, and branch-weight bounds on a nonempty analytic set `H` with
`0 < altBSPackingOuterMeasure F Φ H t ε₀`. -/
theorem exists_packingTree_levels {G X : Type*} [Monoid G] [MetricSpace X] [CompactSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (F : ℕ → Finset G)
    (hcard : Tendsto (fun n ↦ (F n).card) atTop atTop) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x)
    {H : Set X} (hH_ana : AnalyticSet H) (hH_ne : H.Nonempty) {s t ε₀ : ℝ} (hs : 0 < s)
    (hst : s < t) (hε₀ : 0 ≤ ε₀) (hH_outer : 0 < altBSPackingOuterMeasure F Φ H t ε₀) :
    ∃ (K_tree : Set X) (F_tree : ℕ → Set X) (K : ℕ → Finset X) (m : ℕ → X → ℕ) (γ : ℕ → ℝ),
      IsClosed K_tree ∧ IsCompact K_tree ∧ K_tree ⊆ H ∧
      (∀ n, IsClosed (F_tree n)) ∧ K_tree = (⋂ n : ℕ, F_tree n) ∧
      (∀ i j, i ≤ j → F_tree j ⊆ F_tree i) ∧
      (∀ n, F_tree n = ⋃ x ∈ K n, Metric.closedBall x (γ n / 2)) ∧
      (∀ n, 0 < γ n) ∧ (∀ n, γ (n + 1) ≤ γ n / 4) ∧ (∀ n, ∀ x ∈ K n, n ≤ m n x) ∧
      (∀ n, ∀ x ∈ K n, ∀ y ∈ K n, x ≠ y → 2 * γ n < dist x y) ∧
      (∀ n, ∀ x ∈ K n, ∀ y ∈ K n, x ≠ y → ∀ z ∈ Metric.closedBall x (γ n),
        Disjoint (actionBowenClosedBall (F (m n x) : Set G) z ε₀) (Metric.closedBall y (γ n))) ∧
      (∀ n, ∀ x ∈ K n, ∀ z ∈ Metric.closedBall x (γ n),
        |orbitPotentialSum (F (m n x)) Φ z - orbitPotentialSum (F (m n x)) Φ x| ≤ 1) ∧
      (∀ n, ∀ y ∈ K (n + 1), ∃ x ∈ K n, y ∈ Metric.ball x (γ n / 4)) ∧
      1 < ∑ x ∈ K 0, Real.exp (-s * orbitPotentialSum (F (m 0 x)) Φ x) ∧
      (∀ n, ∀ x ∈ K n, ∀ B : Finset X,
        (∀ y, y ∈ B ↔ y ∈ K (n + 1) ∧ y ∈ Metric.ball x (γ n / 4)) →
        Real.exp (-s * orbitPotentialSum (F (m n x)) Φ x) <
          (∑ y ∈ B, Real.exp (-s * orbitPotentialSum (F (m (n + 1) y)) Φ y)) ∧
        (∑ y ∈ B, Real.exp (-s * orbitPotentialSum (F (m (n + 1) y)) Φ y)) <
          (1 + (1 / 2 : ℝ) ^ (n + 2)) *
            Real.exp (-s * orbitPotentialSum (F (m n x)) Φ x)) := by
  classical
  obtain ⟨β, τβ, hPolish, f_pol, hf_cont, hf_range⟩ :=
    analyticSet_iff_exists_polishSpace_range.mp hH_ana
  have hβ_ne : Nonempty β := by
    obtain ⟨x₀, hx₀⟩ := hH_ne
    rw [← hf_range] at hx₀
    exact ⟨hx₀.choose⟩
  let _ : TopologicalSpace β := τβ
  let _ : PolishSpace β := hPolish
  obtain ⟨g_surj, hg_cont, hg_surj⟩ :=
    @PolishSpace.exists_nat_nat_continuous_surjective β τβ hPolish hβ_ne
  let φ : (ℕ → ℕ) → X := f_pol ∘ g_surj
  have hφ_cont : Continuous φ := hf_cont.comp hg_cont
  have hφ_range : Set.range φ = H := by
    rw [← hf_range, Set.range_comp, hg_surj.range_eq, Set.image_univ]
  obtain ⟨L₀, hL₀_inv, hL₀_sum⟩ := exists_packingLevel_zero F hcard hΦ hφ_range hs hst
    hε₀ hH_outer
  let stepRec : ∀ p : ℕ, {L : PackingLevel X // PackingLevelInv F Φ φ t ε₀ p L} :=
    Nat.rec ⟨L₀, hL₀_inv⟩ fun p ⟨L, hL⟩ ↦
      let h := exists_packingLevel_succ F hcard hΦ φ hs hst hε₀ p L hL
      ⟨h.choose, h.choose_spec.1⟩
  let seq : ℕ → PackingLevel X := fun p ↦ (stepRec p).1
  have hseq_inv : ∀ p, PackingLevelInv F Φ φ t ε₀ p (seq p) := fun p ↦ (stepRec p).2
  have hseq_step : ∀ p, PackingStepRel F Φ s p (seq p) (seq (p + 1)) := fun p ↦
    (exists_packingLevel_succ F hcard hΦ φ hs hst hε₀ p (seq p) (hseq_inv p)).choose_spec.2
  let u_star : ℕ → ℕ := fun p ↦ (seq (p + 1)).u p
  have hu_agree : ∀ p i : ℕ, i < p → (seq p).u i = u_star i := fun p i hip ↦ by
    have hdiff : ∀ d : ℕ, (seq (i + 1 + d)).u i = (seq (i + 1)).u i := fun d ↦ by
      induction d with
      | zero => rfl
      | succ d ih =>
        rw [show i + 1 + (d + 1) = (i + 1 + d) + 1 by omega]
        exact ((hseq_step (i + 1 + d)).u_agree i (by omega)).trans ih
    have hp_eq : p = i + 1 + (p - (i + 1)) := by omega
    rw [hp_eq]
    exact hdiff (p - (i + 1))
  let F_tree : ℕ → Set X := fun n ↦ ⋃ x ∈ (seq n).K, Metric.closedBall x ((seq n).γ / 2)
  have hF_closed : ∀ n : ℕ, IsClosed (F_tree n) := fun n ↦
    (seq n).K.finite_toSet.isClosed_biUnion fun x _ ↦ Metric.isClosed_closedBall
  have hF_anti : ∀ n : ℕ, F_tree (n + 1) ⊆ F_tree n := fun n z hz ↦ by
    obtain ⟨y, hyK, hyz⟩ := mem_iUnion₂.mp hz
    obtain ⟨x, hxK, hyx⟩ := (hseq_step n).child_cover y hyK
    refine mem_iUnion₂.mpr ⟨x, hxK, Metric.mem_closedBall.mpr ?_⟩
    have hzy : dist z y ≤ (seq (n + 1)).γ / 2 := Metric.mem_closedBall.mp hyz
    have hyx' : dist y x < (seq n).γ / 4 := Metric.mem_ball.mp hyx
    have hγ_le : (seq (n + 1)).γ ≤ (seq n).γ / 4 := (hseq_step n).γ_step
    have htri : dist z x ≤ dist z y + dist y x := dist_triangle z y x
    linarith [(hseq_inv n).γ_pos]
  have hF_anti_le : ∀ i j : ℕ, i ≤ j → F_tree j ⊆ F_tree i := fun i j hij ↦ by
    induction j with
    | zero => rw [Nat.le_zero.mp hij]
    | succ j ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact Subset.rfl
      · exact (hF_anti j).trans (ih (Nat.lt_succ_iff.mp hlt))
  let K_tree : Set X := ⋂ n : ℕ, F_tree n
  have hK_closed : IsClosed K_tree := isClosed_iInter hF_closed
  have hK_compact : IsCompact K_tree := hK_closed.isCompact
  have hK_sub_H : K_tree ⊆ H := by
    rw [← hφ_range]
    refine Subset.trans ?_ (iInter_closure_hcyl_subset_range hφ_cont u_star)
    intro z hz
    rw [mem_iInter]
    intro p
    have hz_Fn : ∀ q : ℕ, z ∈ F_tree q := fun q ↦ mem_iInter.mp hz q
    rw [Metric.mem_closure_iff]
    intro δ hδ
    have htend_γ : Tendsto (fun q : ℕ ↦ (seq q).γ / 2) atTop (𝓝 0) := by
      have hpow : Tendsto (fun q : ℕ ↦ (1 / 4 : ℝ) ^ q / 2) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (by norm_num : (1 / 4 : ℝ) < 1)).div_const 2
      exact squeeze_zero (fun q ↦ div_nonneg (hseq_inv q).γ_pos.le zero_lt_two.le)
        (fun q ↦ div_le_div_of_nonneg_right (hseq_inv q).γ_le zero_lt_two.le) hpow
    obtain ⟨q₀, hq₀⟩ := eventually_atTop.mp (htend_γ.eventually_lt_const hδ)
    let q : ℕ := max p q₀
    obtain ⟨x, hxK, hzx⟩ := mem_iUnion₂.mp (hz_Fn q)
    have hxq : x ∈ hcyl φ p u_star := by
      have hx1 : x ∈ hcyl φ q (seq q).u := (hseq_inv q).K_sub hxK
      rw [hcyl_congr φ q (hu_agree q)] at hx1
      obtain ⟨α, hα, rfl⟩ := hx1
      exact ⟨α, fun i hi ↦ hα i (hi.trans_le (le_max_left p q₀)), rfl⟩
    have hdist_zx : dist z x < δ :=
      (Metric.mem_closedBall.mp hzx).trans_lt (hq₀ q (le_max_right p q₀))
    exact ⟨x, hxq, hdist_zx⟩
  refine ⟨K_tree, F_tree, fun n ↦ (seq n).K, fun n ↦ (seq n).m, fun n ↦ (seq n).γ,
    hK_closed, hK_compact, hK_sub_H, hF_closed, rfl, hF_anti_le, fun _ ↦ rfl,
    fun n ↦ (hseq_inv n).γ_pos, fun n ↦ (hseq_step n).γ_step, fun n ↦ (hseq_inv n).m_ge,
    fun n ↦ (hseq_inv n).sep_balls, fun n ↦ (hseq_inv n).sep_bowen, fun n ↦ (hseq_inv n).pot,
    fun n ↦ (hseq_step n).child_cover, hL₀_sum.1, fun n x hx B hB ↦ ?_⟩
  have hB_eq : B = childrenBall (seq (n + 1)).K x ((seq n).γ / 4) := by
    ext y
    rw [hB, mem_childrenBall]
  rw [hB_eq]
  exact ((hseq_step n).weight_bounds x hx).2

end TreeConstruction

end Papers.arxiv_2507_00703
