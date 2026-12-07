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

public import Papers.arxiv_2507_00703.PackingTreeCore

/-!
# Metric-Ball Separation and Sequential Packing Level Extraction

Provides the geometric center-separation lemma and sequential multi-branch packing level
extraction used in the analytic-set Cantor tree construction for BS packing dimension
(`Theorem \ref{thm 1.1}` `= \ref{m3}` in `1.tex`).

## Proof repair for general Følner sequences

In `1.tex:1515, 1548`, the cross-branch collection
`{actionBowenClosedBall (F (m_{p+1}(y))) y ε : y ∈ K_{p+1}}` need not be pairwise disjoint when the
Følner sequence is not nested (`¬ (F_n ⊆ F_{n+1})`). Instead, `exists_next_packingLevel_list`
extracts branches sequentially by decomposing a single large packing on each branch into `M`
pairwise disjoint sub-packings (each pruned of at most `|S|` points hitting earlier centers) and
applying pigeonhole with binary outer-measure subadditivity, guaranteeing center-exclusion
separation `y₂ ∉ actionBowenClosedBall (F (m_{p+1} y₁)) y₁ ε` across all branches. This weaker
condition yields the same small-ball and potential-oscillation isolation in
`exists_pos_pairwise_separated_closedBall_and_potential`.

## Main declarations

- `exists_pos_pairwise_separated_closedBall_and_potential`: small metric-ball separation and local
  potential oscillation control from center-exclusion separation `y ∉ actionBowenClosedBall ...`.
- `exists_next_packingLevel_list`: sequential multi-branch extraction preserving positive
  center-evaluated BS packing outer measure on remaining branches and center-exclusion separation.
-/

public section

open Dynamics ENNReal Filter MeasureTheory Set Topology
open scoped NNReal

namespace Papers.arxiv_2507_00703

section Helpers

private lemma tendsto_one_div_add_tree (c : ℝ) :
    Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + c)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (Filter.tendsto_atTop_add_const_right _ c tendsto_natCast_atTop_atTop)

private lemma finset_min_pos_tree {α : Type*} (S : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ S, 0 < f a) {bound : ℝ} (hb : 0 < bound) :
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

private lemma exists_subset_sum_mem_Ioo_tree {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    {a b δ : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hδ_lt : δ < b - a) (hf_le : ∀ i ∈ S, f i ≤ δ)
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

private lemma exists_pairwise_disjoint_subsets_sum_mem_Ioo {ι : Type*} :
    ∀ (M : ℕ) {P : Finset ι} {f : ι → ℝ} {a b δ : ℝ},
      0 ≤ a → 0 ≤ δ → δ < b - a → (∀ i ∈ P, 0 ≤ f i ∧ f i ≤ δ) →
      (M : ℝ) * b ≤ ∑ i ∈ P, f i →
      ∃ Q : Fin M → Finset ι,
        (∀ ℓ, Q ℓ ⊆ P) ∧ Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint (Q ℓ₁) (Q ℓ₂)) ∧
          ∀ ℓ, (∑ i ∈ Q ℓ, f i) ∈ Set.Ioo a b
  | 0, _, _, _, _, _, _, _, _, _, _ =>
    ⟨Fin.elim0, fun ℓ ↦ ℓ.elim0, fun ℓ₁ ↦ ℓ₁.elim0, fun ℓ ↦ ℓ.elim0⟩
  | M + 1, P, f, a, b, δ, ha, hδ0, hδ, hf, hsum => by
    classical
    have hab : a < b := by linarith
    have hb_pos : 0 < b := ha.trans_lt hab
    have hM1 : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M]
    have hb_le : b ≤ ∑ i ∈ P, f i := ((le_mul_iff_one_le_left hb_pos).mpr hM1).trans (by
      simpa [Nat.cast_add, Nat.cast_one] using hsum)
    obtain ⟨Q₀, hQ₀P, hQ₀_sum⟩ := exists_subset_sum_mem_Ioo_tree P f ha hδ0 hδ
      (fun i hi ↦ (hf i hi).2) hb_le
    have hrem_sum : (M : ℝ) * b ≤ ∑ i ∈ P \ Q₀, f i := by
      rw [← Finset.sum_sdiff hQ₀P] at hsum
      have hcast : ((M + 1 : ℕ) : ℝ) * b = (M : ℝ) * b + b := by push_cast; ring
      linarith [hQ₀_sum.2]
    obtain ⟨Q', hQ'P, hQ'disj, hQ'sum⟩ := exists_pairwise_disjoint_subsets_sum_mem_Ioo M ha hδ0 hδ
      (fun i hi ↦ hf i (Finset.sdiff_subset hi)) hrem_sum
    refine ⟨Fin.cons Q₀ Q',
      fun ℓ ↦ Fin.cases hQ₀P (fun j ↦ (hQ'P j).trans Finset.sdiff_subset) ℓ,
      ?_, fun ℓ ↦ Fin.cases hQ₀_sum hQ'sum ℓ⟩
    intro ℓ₁ ℓ₂ hne
    induction ℓ₁ using Fin.cases with
    | zero =>
      induction ℓ₂ using Fin.cases with
      | zero => exact (hne rfl).elim
      | succ j => exact (Finset.sdiff_disjoint.mono_left (hQ'P j)).symm
    | succ i =>
      induction ℓ₂ using Fin.cases with
      | zero => exact Finset.sdiff_disjoint.mono_left (hQ'P i)
      | succ j => exact hQ'disj fun hij ↦ hne (congrArg Fin.succ hij)

private lemma card_sdiff_le_of_pairwise_disjoint {G X : Type*} [DecidableEq X] [Monoid G]
    [PseudoMetricSpace X] [MulAction G X] (F : ℕ → Finset G) (m : X → ℕ) (ε₀ : ℝ)
    (Q Q' S : Finset X)
    (hdisj : (Q : Set X).Pairwise fun y₁ y₂ ↦
      Disjoint (actionBowenClosedBall (F (m y₁) : Set G) y₁ ε₀)
        (actionBowenClosedBall (F (m y₂) : Set G) y₂ ε₀))
    (hmiss : ∀ y ∈ Q \ Q', ∃ z ∈ S, z ∈ actionBowenClosedBall (F (m y) : Set G) y ε₀) :
    (Q \ Q').card ≤ S.card := by
  let p : X → X → Prop := fun z y ↦ z ∈ actionBowenClosedBall (F (m y) : Set G) y ε₀
  let _ : ∀ z : X, DecidablePred (p z) := fun _ ↦ Classical.decPred _
  have hsub : Q \ Q' ⊆ S.biUnion fun z ↦ Q.filter (p z) := by
    intro y hy
    obtain ⟨z, hzS, hzy⟩ := hmiss y hy
    exact Finset.mem_biUnion.mpr ⟨z, hzS, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy).1, hzy⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ z ∈ S, (Q.filter (p z)).card
      ≤ ∑ _z ∈ S, 1 := Finset.sum_le_sum fun z _ ↦ Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ ↦ by
        obtain ⟨hy₁Q, hz₁⟩ := Finset.mem_filter.mp hy₁
        obtain ⟨hy₂Q, hz₂⟩ := Finset.mem_filter.mp hy₂
        by_contra hne
        exact Set.disjoint_left.mp (hdisj hy₁Q hy₂Q hne) hz₁ hz₂
    _ = S.card := by simp

end Helpers

section SeparatedBalls

/-- Given a finite collection `K` whose centers avoid each other's closed Bowen balls
`y ∉ actionBowenClosedBall (F (m x)) x ε₀`, there exists `γ ∈ (0, bound]` separating the centers,
separating `actionBowenClosedBall (F (m x)) z ε₀` (for `z ∈ closedBall x γ`) from `closedBall y γ`
whenever `x ≠ y`, and keeping `orbitPotentialSum (F (m x)) Φ` within `1` on `closedBall x γ`. -/
theorem exists_pos_pairwise_separated_closedBall_and_potential {G X : Type*} [Monoid G]
    [MetricSpace X] [MulAction G X] [ContinuousConstSMul G X] (F : ℕ → Finset G) (Φ : C(X, ℝ))
    (K : Finset X) (m : X → ℕ) {ε₀ bound : ℝ} (hbound : 0 < bound)
    (hsep : (K : Set X).Pairwise fun x y ↦
      y ∉ actionBowenClosedBall (F (m x) : Set G) x ε₀) :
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
        (fun k ↦ Metric.mem_closedBall.mp (hz k)) (tendsto_one_div_add_tree 1)
    have hw_tend : Tendsto w atTop (𝓝 y) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ Metric.mem_closedBall.mp (hw_ball k)) (tendsto_one_div_add_tree 1)
    have hy_mem : y ∈ actionBowenClosedBall (F (m x) : Set G) x ε₀ := by
      rw [mem_actionBowenClosedBall_iff]
      intro g hg
      have hdist_tend : Tendsto (fun k : ℕ ↦ dist (g • w k) (g • z k)) atTop
          (𝓝 (dist (g • y) (g • x))) :=
        (((continuous_const_smul g).continuousAt.tendsto.comp hw_tend).dist
          ((continuous_const_smul g).continuousAt.tendsto.comp hz_tend))
      exact le_of_tendsto' hdist_tend fun k ↦ mem_actionBowenClosedBall_iff.mp (hw_bow k) g hg
    exact hsep hxy.1 hxy.2.1 hxy.2.2 hy_mem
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
  obtain ⟨γ₁, hγ₁_pos, hγ₁_bound, hγ₁_le⟩ := finset_min_pos_tree K.offDiag.attach f_pair
    (fun p _ ↦ by
      have hp := Finset.mem_offDiag.mp p.2
      exact lt_min (div_pos (dist_pos.mpr hp.2.2) (by norm_num)) (by positivity))
    hbound
  obtain ⟨γ, hγ_pos, hγ_bound, hγ_pot⟩ := finset_min_pos_tree K.attach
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

end SeparatedBalls

section SequentialLevelExtraction

/-- Sequential multi-branch packing level extraction: given disjoint branch cores `A x` of positive
`altBSPackingOuterMeasure` avoiding earlier centers `S`, constructs child finsets `E x ⊆ A x` and
horizon indices `m_out ≥ N_min` with branch weight sums in `(w x, (1 + δ_rel) * w x)` and
center-exclusion separation on `S ∪ xs.toFinset.biUnion E`. -/
theorem exists_next_packingLevel_list {G X : Type*} [DecidableEq X] [Monoid G] [MetricSpace X]
    [CompactSpace X] [MulAction G X] (F : ℕ → Finset G)
    (hcard : Tendsto (fun n ↦ (F n).card) atTop atTop) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x)
    {s t ε₀ : ℝ} (hs : 0 < s) (hst : s < t) (hε₀ : 0 ≤ ε₀) (N_min : ℕ) {δ_rel : ℝ}
    (hδ_rel : 0 < δ_rel) (w : X → ℝ) (hw : ∀ x, 0 < w x) :
    ∀ (xs : List X) (S : Finset X) (m_S : X → ℕ) (A : X → Set X),
      xs.Nodup →
      (xs.Pairwise fun x₁ x₂ ↦ Disjoint (A x₁) (A x₂)) →
      (∀ x ∈ xs, 0 < altBSPackingOuterMeasure F Φ (A x) t ε₀) →
      (∀ x ∈ xs, Disjoint (S : Set X) (A x)) →
      ((S : Set X).Pairwise fun y₁ y₂ ↦
        y₂ ∉ actionBowenClosedBall (F (m_S y₁) : Set G) y₁ ε₀) →
      (∀ x ∈ xs, ∀ y ∈ S, ∀ z ∈ A x,
        z ∉ actionBowenClosedBall (F (m_S y) : Set G) y ε₀) →
      ∃ (E : X → Finset X) (m_out : X → ℕ),
        (∀ x ∈ xs, (E x : Set X) ⊆ A x) ∧
        (∀ x ∈ xs, ∀ y ∈ E x, N_min ≤ m_out y) ∧
        (∀ y ∈ S, m_out y = m_S y) ∧
        (∀ x ∈ xs, (∑ y ∈ E x, Real.exp (-s * orbitPotentialSum (F (m_out y)) Φ y)) ∈
          Set.Ioo (w x) ((1 + δ_rel) * w x)) ∧
        (((S ∪ xs.toFinset.biUnion E : Finset X) : Set X).Pairwise fun y₁ y₂ ↦
          y₂ ∉ actionBowenClosedBall (F (m_out y₁) : Set G) y₁ ε₀)
  | [], S, m_S, _, _, _, _, _, hS_sep, _ =>
    ⟨fun _ ↦ ∅, m_S, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, fun _ _ ↦ rfl,
      fun _ h ↦ by simp at h, by simpa using hS_sep⟩
  | x :: rest, S, m_S, A, hnodup, hA_disj, hA_outer, hS_disj_A, hS_sep, hA_avoid => by
    classical
    have hx_not_rest : x ∉ rest := (List.nodup_cons.mp hnodup).1
    have hrest_nodup : rest.Nodup := (List.nodup_cons.mp hnodup).2
    have hAx_outer : 0 < altBSPackingOuterMeasure F Φ (A x) t ε₀ := hA_outer x (by simp)
    have hAx_meas : altBSPackingMeasure F Φ (A x) s ε₀ = ⊤ :=
      altBSPackingMeasure_eq_top_of_outer_pos_of_lt F hcard hΦ hst hAx_outer
    have hmin : 0 < minPotential Φ := @minPotential_pos X _ _ ⟨x⟩ Φ hΦ
    let wx : ℝ := w x
    have hwx : 0 < wx := hw x
    let δ : ℝ := δ_rel * wx
    have hδ : 0 < δ := mul_pos hδ_rel hwx
    let δ_indiv : ℝ := (δ / 2) / ((S.card : ℝ) + 2)
    have hδ_indiv : 0 < δ_indiv := by positivity
    have htend_exp :
        Tendsto (fun n : ℕ ↦ Real.exp (-s * ((F n).card : ℝ) * minPotential Φ)) atTop (𝓝 0) := by
      have ht1 : Tendsto (fun n : ℕ ↦ -s * ((F n).card : ℝ) * minPotential Φ) atTop atBot := by
        have hcard_real : Tendsto (fun n ↦ ((F n).card : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp hcard
        rw [show (fun n : ℕ ↦ -s * ((F n).card : ℝ) * minPotential Φ) =
          fun n ↦ -(s * minPotential Φ) * ((F n).card : ℝ) by ext n; ring]
        exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (mul_pos hs hmin)) hcard_real
      exact Real.tendsto_exp_atBot.comp ht1
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htend_exp.eventually_le_const hδ_indiv)
    let N₁ : ℕ := max N_min N₀
    let M : ℕ := rest.length + 1
    obtain ⟨P, m_P, hPA, hm_P, hP_disj, hP_sum⟩ := exists_finset_disjoint_altBSPack_sum_mem_Ioo
      F hcard hΦ hs hε₀ hAx_meas (a := (M : ℝ) * (wx + δ))
      (b := (M : ℝ) * (wx + δ) + δ / 2) (by positivity) (by linarith) N₁
    have hP_indiv : ∀ y ∈ P, Real.exp (-s * orbitPotentialSum (F (m_P y)) Φ y) ≤ δ_indiv := by
      intro y hy
      have hN₀y : N₀ ≤ m_P y := (le_max_right N_min N₀).trans (hm_P y hy)
      have hpot := card_mul_minPotential_le_orbitPotentialSum (F (m_P y)) Φ y
      exact (Real.exp_le_exp.mpr (by nlinarith [hs.le])).trans (hN₀ (m_P y) hN₀y)
    have hδ_lt : δ_indiv < (wx + δ) - (wx + δ / 2) := by
      have hS2 : (1 : ℝ) < (S.card : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) S.card]
      dsimp only [δ_indiv]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    obtain ⟨Q, hQP, hQ_disj, hQ_sum⟩ := exists_pairwise_disjoint_subsets_sum_mem_Ioo M
      (f := fun y ↦ Real.exp (-s * orbitPotentialSum (F (m_P y)) Φ y))
      (a := wx + δ / 2) (b := wx + δ) (δ := δ_indiv) (by positivity) hδ_indiv.le hδ_lt
      (fun y hy ↦ ⟨(Real.exp_pos _).le, hP_indiv y hy⟩) hP_sum.1.le
    let Q' : Fin M → Finset X := fun ℓ ↦
      (Q ℓ).filter fun y ↦ ∀ z ∈ S, z ∉ actionBowenClosedBall (F (m_P y) : Set G) y ε₀
    have hQ'_sum : ∀ ℓ : Fin M,
        (∑ y ∈ Q' ℓ, Real.exp (-s * orbitPotentialSum (F (m_P y)) Φ y)) ∈
          Set.Ioo wx (wx + δ) := fun ℓ ↦ by
      have hsub_Q : Q' ℓ ⊆ Q ℓ := Finset.filter_subset _ _
      have hdisj_Q : (Q ℓ : Set X).Pairwise fun y₁ y₂ ↦
          Disjoint (actionBowenClosedBall (F (m_P y₁) : Set G) y₁ ε₀)
            (actionBowenClosedBall (F (m_P y₂) : Set G) y₂ ε₀) :=
        hP_disj.mono (hQP ℓ)
      have hcard_del : (Q ℓ \ Q' ℓ).card ≤ S.card :=
        card_sdiff_le_of_pairwise_disjoint F m_P ε₀ (Q ℓ) (Q' ℓ) S hdisj_Q fun y hy ↦ by
          rw [Finset.mem_sdiff] at hy
          have hnot : ¬ ∀ z ∈ S, z ∉ actionBowenClosedBall (F (m_P y) : Set G) y ε₀ := fun h ↦
            hy.2 (Finset.mem_filter.mpr ⟨hy.1, h⟩)
          push Not at hnot
          exact hnot
      have hdel_le : ∑ y ∈ Q ℓ \ Q' ℓ, Real.exp (-s * orbitPotentialSum (F (m_P y)) Φ y) ≤
          (S.card : ℝ) * δ_indiv := by
        calc ∑ y ∈ Q ℓ \ Q' ℓ, Real.exp (-s * orbitPotentialSum (F (m_P y)) Φ y)
            ≤ ∑ _y ∈ Q ℓ \ Q' ℓ, δ_indiv :=
              Finset.sum_le_sum fun y hy ↦ hP_indiv y (hQP ℓ (Finset.sdiff_subset hy))
          _ = ((Q ℓ \ Q' ℓ).card : ℝ) * δ_indiv := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (S.card : ℝ) * δ_indiv := by gcongr
      have hS_lt_half : (S.card : ℝ) * δ_indiv < δ / 2 := by
        dsimp only [δ_indiv]
        rw [mul_div_assoc', div_lt_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) S.card])]
        nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
      have hsum_split : ∑ y ∈ Q ℓ, Real.exp (-s * orbitPotentialSum (F (m_P y)) Φ y) =
          ∑ y ∈ Q' ℓ, Real.exp (-s * orbitPotentialSum (F (m_P y)) Φ y) +
            ∑ y ∈ Q ℓ \ Q' ℓ, Real.exp (-s * orbitPotentialSum (F (m_P y)) Φ y) := by
        rw [← Finset.sum_sdiff hsub_Q, add_comm]
      have hle_Q : ∑ y ∈ Q' ℓ, Real.exp (-s * orbitPotentialSum (F (m_P y)) Φ y) ≤
          ∑ y ∈ Q ℓ, Real.exp (-s * orbitPotentialSum (F (m_P y)) Φ y) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_Q fun _ _ _ ↦ (Real.exp_pos _).le
      exact ⟨by linarith [(hQ_sum ℓ).1], hle_Q.trans_lt (hQ_sum ℓ).2⟩
    let U : Fin M → Set X := fun ℓ ↦
      ⋃ y ∈ Q' ℓ, actionBowenClosedBall (F (m_P y) : Set G) y ε₀
    have hU_disj : Pairwise fun ℓ₁ ℓ₂ ↦ Disjoint (U ℓ₁) (U ℓ₂) := fun ℓ₁ ℓ₂ hne ↦ by
      dsimp only
      rw [Set.disjoint_left]
      intro z hz₁ hz₂
      simp only [U, mem_iUnion, exists_prop] at hz₁ hz₂
      obtain ⟨y₁, hy₁, hz₁⟩ := hz₁
      obtain ⟨y₂, hy₂, hz₂⟩ := hz₂
      have hy₁Q : y₁ ∈ Q ℓ₁ := Finset.mem_of_mem_filter _ hy₁
      have hy₂Q : y₂ ∈ Q ℓ₂ := Finset.mem_of_mem_filter _ hy₂
      have hy_ne : y₁ ≠ y₂ := fun heq ↦
        Finset.disjoint_left.mp (hQ_disj hne) hy₁Q (heq ▸ hy₂Q)
      exact Set.disjoint_left.mp (hP_disj (hQP ℓ₁ hy₁Q) (hQP ℓ₂ hy₂Q) hy_ne) hz₁ hz₂
    let badPer (r' : X) : Finset (Fin M) :=
      Finset.univ.filter fun ℓ ↦ altBSPackingOuterMeasure F Φ (A r' \ U ℓ) t ε₀ = 0
    have hbad_card : ∀ r' ∈ rest, (badPer r').card ≤ 1 := fun r' hr' ↦ by
      refine Finset.card_le_one.mpr fun ℓ₁ h₁ ℓ₂ h₂ ↦ ?_
      rw [Finset.mem_filter] at h₁ h₂
      by_contra hne
      have hcov : A r' ⊆ (A r' \ U ℓ₁) ∪ (A r' \ U ℓ₂) := fun z hz ↦ by
        by_cases hU1 : z ∈ U ℓ₁
        · exact Or.inr ⟨hz, fun hU2 ↦ Set.disjoint_left.mp (hU_disj hne) hU1 hU2⟩
        · exact Or.inl ⟨hz, hU1⟩
      have h0 : altBSPackingOuterMeasure F Φ (A r') t ε₀ = 0 := nonpos_iff_eq_zero.mp <|
        (altBSPackingOuterMeasure_mono_subset F Φ hcov t ε₀).trans <|
          (altBSPackingOuterMeasure_union_le F Φ (A r' \ U ℓ₁) (A r' \ U ℓ₂) t ε₀).trans
            (by rw [h₁.2, h₂.2, zero_add])
      exact (hA_outer r' (List.mem_cons_of_mem x hr')).ne' h0
    let badAll : Finset (Fin M) := rest.toFinset.biUnion badPer
    have hbadAll_lt : badAll.card < (Finset.univ : Finset (Fin M)).card := by
      have h1 : badAll.card ≤ ∑ r' ∈ rest.toFinset, (badPer r').card := Finset.card_biUnion_le
      have h2 : ∑ r' ∈ rest.toFinset, (badPer r').card ≤ rest.toFinset.card := by
        simpa using Finset.sum_le_sum fun r' hr' ↦ hbad_card r' (List.mem_toFinset.mp hr')
      have h3 : rest.toFinset.card ≤ rest.length := List.toFinset_card_le rest
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨ℓ₀, _, hℓ₀_nbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hbadAll_lt
    let E₀ : Finset X := Q' ℓ₀
    let S₁ : Finset X := S ∪ E₀
    let m_S₁ : X → ℕ := fun y ↦ if y ∈ E₀ then m_P y else m_S y
    let A₁ : X → Set X := fun r' ↦ A r' \ U ℓ₀
    have hE₀_sub_Ax : (E₀ : Set X) ⊆ A x := (Finset.coe_subset.mpr
      ((Finset.filter_subset _ _).trans (hQP ℓ₀))).trans hPA
    have hAx_disj_rest : ∀ r' ∈ rest, Disjoint (A x) (A r') := fun r' hr' ↦
      (List.pairwise_cons.mp hA_disj).1 r' hr'
    have hm_S₁_S : ∀ y ∈ S, m_S₁ y = m_S y := fun y hy ↦ by
      have hy_nE₀ : y ∉ E₀ := fun hyE ↦
        Set.disjoint_left.mp (hS_disj_A x (by simp)) hy (hE₀_sub_Ax hyE)
      exact ite_eq_right hy_nE₀
    have hm_S₁_E₀ : ∀ y ∈ E₀, m_S₁ y = m_P y := fun y hy ↦ ite_eq_left hy
    have hS₁_sep : (S₁ : Set X).Pairwise fun y₁ y₂ ↦
        y₂ ∉ actionBowenClosedBall (F (m_S₁ y₁) : Set G) y₁ ε₀ := by
      intro y₁ hy₁ y₂ hy₂ hne
      rw [Finset.mem_coe, Finset.mem_union] at hy₁ hy₂
      rcases hy₁ with hy₁S | hy₁E <;> rcases hy₂ with hy₂S | hy₂E
      · rw [hm_S₁_S y₁ hy₁S]
        exact hS_sep hy₁S hy₂S hne
      · rw [hm_S₁_S y₁ hy₁S]
        exact hA_avoid x (by simp) y₁ hy₁S y₂ (hE₀_sub_Ax hy₂E)
      · rw [hm_S₁_E₀ y₁ hy₁E]
        exact (Finset.mem_filter.mp hy₁E).2 y₂ hy₂S
      · rw [hm_S₁_E₀ y₁ hy₁E]
        intro hmem
        have hdisj := hP_disj (hQP ℓ₀ (Finset.mem_of_mem_filter _ hy₁E))
          (hQP ℓ₀ (Finset.mem_of_mem_filter _ hy₂E)) hne
        exact Set.disjoint_left.mp hdisj hmem (mem_actionBowenClosedBall_self _ y₂ hε₀)
    have hA₁_disj : rest.Pairwise fun x₁ x₂ ↦ Disjoint (A₁ x₁) (A₁ x₂) :=
      (List.pairwise_cons.mp hA_disj).2.imp fun hd ↦ hd.mono Set.sdiff_subset Set.sdiff_subset
    have hA₁_outer : ∀ r' ∈ rest, 0 < altBSPackingOuterMeasure F Φ (A₁ r') t ε₀ :=
      fun r' hr' ↦ by
        rw [pos_iff_ne_zero]
        intro h0
        exact hℓ₀_nbad (Finset.mem_biUnion.mpr ⟨r', List.mem_toFinset.mpr hr',
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩)
    have hS₁_disj_A₁ : ∀ r' ∈ rest, Disjoint (S₁ : Set X) (A₁ r') := fun r' hr' ↦ by
      rw [Finset.coe_union, Set.disjoint_union_left]
      exact ⟨(hS_disj_A r' (List.mem_cons_of_mem x hr')).mono_right Set.sdiff_subset,
        (hAx_disj_rest r' hr').mono hE₀_sub_Ax Set.sdiff_subset⟩
    have hA₁_avoid : ∀ r' ∈ rest, ∀ y ∈ S₁, ∀ z ∈ A₁ r',
        z ∉ actionBowenClosedBall (F (m_S₁ y) : Set G) y ε₀ := fun r' hr' y hy z hz ↦ by
      rw [Finset.mem_union] at hy
      rcases hy with hyS | hyE
      · rw [hm_S₁_S y hyS]
        exact hA_avoid r' (List.mem_cons_of_mem x hr') y hyS z hz.1
      · rw [hm_S₁_E₀ y hyE]
        intro hmem
        exact hz.2 (mem_iUnion₂.mpr ⟨y, hyE, hmem⟩)
    obtain ⟨E_rest, m_out, hE_sub, hm_out_ge, hm_out_S₁, hE_sum, hS_out_sep⟩ :=
      exists_next_packingLevel_list F hcard hΦ hs hst hε₀ N_min hδ_rel w hw
        rest S₁ m_S₁ A₁ hrest_nodup hA₁_disj hA₁_outer hS₁_disj_A₁ hS₁_sep hA₁_avoid
    let E : X → Finset X := fun u ↦ if u = x then E₀ else E_rest u
    have hm_out_E₀ : ∀ y ∈ E₀, m_out y = m_P y := fun y hy ↦
      (hm_out_S₁ y (Finset.mem_union_right S hy)).trans (hm_S₁_E₀ y hy)
    have hE_eq_rest : ∀ r' ∈ rest, E r' = E_rest r' := fun r' hr' ↦ by
      have hne : r' ≠ x := fun heq ↦ hx_not_rest (heq ▸ hr')
      exact ite_eq_right hne
    refine ⟨E, m_out, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu_rest
      · simpa [E] using hE₀_sub_Ax
      · rw [hE_eq_rest u hu_rest]
        exact (hE_sub u hu_rest).trans Set.sdiff_subset
    · intro u hu y hy
      rcases List.mem_cons.mp hu with rfl | hu_rest
      · dsimp only [E] at hy
        rw [ite_eq_left rfl] at hy
        rw [hm_out_E₀ y hy]
        dsimp only [E₀, Q'] at hy
        exact (le_max_left N_min N₀).trans (hm_P y (hQP ℓ₀ (Finset.mem_filter.mp hy).1))
      · rw [hE_eq_rest u hu_rest] at hy
        exact hm_out_ge u hu_rest y hy
    · intro y hy
      exact (hm_out_S₁ y (Finset.mem_union_left E₀ hy)).trans (hm_S₁_S y hy)
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu_rest
      · dsimp only [E]
        rw [ite_eq_left rfl]
        have hsum_congr : ∑ y ∈ E₀, Real.exp (-s * orbitPotentialSum (F (m_out y)) Φ y) =
            ∑ y ∈ E₀, Real.exp (-s * orbitPotentialSum (F (m_P y)) Φ y) :=
          Finset.sum_congr rfl fun y hy ↦ by rw [hm_out_E₀ y hy]
        rw [hsum_congr]
        simpa [wx, δ, add_mul, one_mul, mul_comm δ_rel (w u)] using hQ'_sum ℓ₀
      · rw [hE_eq_rest u hu_rest]
        exact hE_sum u hu_rest
    · have hset_eq :
          S ∪ (x :: rest).toFinset.biUnion E = S₁ ∪ rest.toFinset.biUnion E_rest := by
        ext y
        simp only [Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset, List.mem_cons, S₁]
        constructor
        · rintro (hyS | ⟨u, rfl | hu_rest, hyE⟩)
          · exact Or.inl (Or.inl hyS)
          · dsimp only [E] at hyE
            rw [ite_eq_left rfl] at hyE
            exact Or.inl (Or.inr hyE)
          · rw [hE_eq_rest u hu_rest] at hyE
            exact Or.inr ⟨u, hu_rest, hyE⟩
        · rintro ((hyS | hyE₀) | ⟨u, hu_rest, hyE⟩)
          · exact Or.inl hyS
          · exact Or.inr ⟨x, Or.inl rfl, by simpa [E] using hyE₀⟩
          · exact Or.inr ⟨u, Or.inr hu_rest, by rw [hE_eq_rest u hu_rest]; exact hyE⟩
      rw [hset_eq]
      exact hS_out_sep

end SequentialLevelExtraction

end Papers.arxiv_2507_00703
