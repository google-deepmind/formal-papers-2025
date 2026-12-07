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

public import Papers.arxiv_2507_00703.PackingTreeBuilder

import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Frostman Weak-* Limit Measure on the Analytic Cantor Tree

Formalizes the weak-* compactness and Frostman mass-distribution step of `Theorem \ref{thm 1.1}`
(`= \ref{m3}`) in Zhongxuan Yang, *Variational principles for BS dimension under amenable group
actions* (`1.tex`, `arXiv:2507.00703v2`), extracting a compact
subset `K ⊆ H` and Borel probability measure `μ` with `μ K = 1` and
`ENNReal.ofReal s ≤ upperMeasureBSDim F Φ μ` from the inductive tree constructed in
`PackingTreeBuilder.lean`.

## Main declarations

- `exists_compact_subset_measure_upperMeasureBSDim_ge`: Frostman compact subset and Borel
  probability measure witnessing `ENNReal.ofReal s ≤ upperMeasureBSDim F Φ μ`.
-/

public section

open Dynamics ENNReal Filter MeasureTheory Set Topology
open scoped NNReal

namespace Papers.arxiv_2507_00703

section WeakStarLimitAndFrostman

private lemma tendsto_one_div_add_tree (c : ℝ) :
    Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + c)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (Filter.tendsto_atTop_add_const_right _ c tendsto_natCast_atTop_atTop)

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma ofReal_le_localMeasureBSRatio_of_measure_le_tree {G X : Type*} [Monoid G]
    [PseudoMetricSpace X] [MeasurableSpace X] [MulAction G X]
    (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X) {ε r : ℝ} (hr : 0 ≤ r)
    {n : ℕ} {x : X} (hΦn : 0 < orbitPotentialSum (F n) Φ x)
    (hm : μ (actionBowenBall (F n : Set G) x ε) ≤
      ENNReal.ofReal (Real.exp (-r * orbitPotentialSum (F n) Φ x))) :
    ENNReal.ofReal r ≤ localMeasureBSRatio F Φ μ ε n x := by
  let Φn : ℝ := orbitPotentialSum (F n) Φ x
  let m : ℝ≥0∞ := μ (actionBowenBall (F n : Set G) x ε)
  rw [localMeasureBSRatio_def]
  change ENNReal.ofReal r ≤ (-ENNReal.log m).toENNReal / ENNReal.ofReal Φn
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hΦn).ne')
    (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hr]
  rcases eq_or_ne m 0 with hm0 | hm0
  · rw [hm0, ENNReal.log_zero, EReal.neg_bot, EReal.toENNReal_top]; exact le_top
  have hm_top : m ≠ ⊤ := (hm.trans_lt ENNReal.ofReal_lt_top).ne
  have hm_pos : 0 < m.toReal := ENNReal.toReal_pos hm0 hm_top
  have hm_le : m.toReal ≤ Real.exp (-r * Φn) := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
    rwa [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h1
  have hlog : Real.log m.toReal ≤ -r * Φn := (Real.log_le_iff_le_exp hm_pos).mpr hm_le
  rw [ENNReal.log_pos_real hm0 hm_top, ← EReal.coe_neg]
  change ENNReal.ofReal (r * Φn) ≤ ENNReal.ofReal (-Real.log m.toReal)
  exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma one_add_inv_pow_prod_le_exp_half (i j : ℕ) :
    ∏ k ∈ Finset.Ico i j, (1 + (1 / 2 : ℝ) ^ (k + 2)) ≤ Real.exp (1 / 2) := by
  have hprod : ∏ k ∈ Finset.Ico i j, (1 + (1 / 2 : ℝ) ^ (k + 2)) ≤
      ∏ k ∈ Finset.Ico i j, Real.exp ((1 / 2 : ℝ) ^ (k + 2)) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
      fun k _ ↦ by linarith [Real.add_one_le_exp ((1 / 2 : ℝ) ^ (k + 2))]
  rw [← Real.exp_sum] at hprod
  refine hprod.trans (Real.exp_le_exp.mpr ?_)
  have hgeo : ∑ k ∈ Finset.range j, (1 / 2 : ℝ) ^ (k + 2) ≤ 1 / 2 := by
    have hsum : ∑ k ∈ Finset.range j, (1 / 2 : ℝ) ^ (k + 2) =
        (1 / 4 : ℝ) * ∑ k ∈ Finset.range j, (1 / 2 : ℝ) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_add]; ring
    rw [hsum, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hpow_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j := by positivity
    have halg : (1 / 4 : ℝ) * (((1 / 2 : ℝ) ^ j - 1) / (1 / 2 - 1)) =
        (1 - (1 / 2 : ℝ) ^ j) / 2 := by ring
    rw [halg]
    linarith
  exact (Finset.sum_le_sum_of_subset_of_nonneg
    (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
    fun _ _ _ ↦ by positivity).trans hgeo

/-- Analytic-set Cantor tree construction (`Theorem \ref{thm 1.1}` upper-bound core):
given `|F n| / log n → ∞`, positive continuous `Φ`, nonempty analytic `H ⊆ X`, and `0 < s` with
`ENNReal.ofReal s < bsPackingDim F Φ H`, there exist a compact `K ⊆ H` and a Borel probability
measure `μ` with `μ K = 1` and `ENNReal.ofReal s ≤ upperMeasureBSDim F Φ μ`. -/
theorem exists_compact_subset_measure_upperMeasureBSDim_ge {G X : Type*} [Monoid G]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {F : ℕ → Finset G}
    (hgrow : Tendsto (fun n : ℕ ↦ ((F n).card : ℝ) / Real.log n) atTop atTop)
    {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x) {H : Set X} (hH_ana : AnalyticSet H)
    (hH_ne : H.Nonempty) {s : ℝ} (hs : 0 < s) (hs_lt : ENNReal.ofReal s < bsPackingDim F Φ H) :
    ∃ (K : Set X) (μ : Measure X),
      IsCompact K ∧ K ⊆ H ∧ IsProbabilityMeasure μ ∧ μ K = 1 ∧
      ENNReal.ofReal s ≤ upperMeasureBSDim F Φ μ := by
  classical
  have hcard : Tendsto (fun n ↦ (F n).card) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (tendsto_atTop.mp hgrow ((M : ℝ) / Real.log 2))
    refine ⟨max N 2, fun n hn ↦ ?_⟩
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right N 2).trans hn
    have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log zero_lt_two hn2
    have hlog_pos : 0 < Real.log (n : ℝ) := hlog2.trans_le hlog_ge
    have h1 : ((M : ℝ) / Real.log 2) * Real.log (n : ℝ) ≤ ((F n).card : ℝ) :=
      (le_div_iff₀ hlog_pos).mp (hN n ((le_max_left N 2).trans hn))
    have h2 : (M : ℝ) ≤ ((M : ℝ) / Real.log 2) * Real.log (n : ℝ) := by
      calc (M : ℝ) = ((M : ℝ) / Real.log 2) * Real.log 2 := (div_mul_cancel₀ _ hlog2.ne').symm
        _ ≤ ((M : ℝ) / Real.log 2) * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_left hlog_ge (by positivity)
    exact_mod_cast h2.trans h1
  rw [bsPackingDim_eq_altBSPackingDim F hΦ H, altBSPackingDim_def, lt_iSup_iff] at hs_lt
  obtain ⟨ε₀, hs_lt⟩ := hs_lt
  rw [lt_iSup_iff] at hs_lt
  obtain ⟨hε₀, hs_lt⟩ := hs_lt
  obtain ⟨t_enn, hs_t, ht_lt⟩ := exists_between hs_lt
  lift t_enn to ℝ≥0 using (ht_lt.trans_le le_top).ne
  let t : ℝ := (t_enn : ℝ)
  have hst : s < t := by
    have hs_t' : ENNReal.ofReal s < ENNReal.ofReal t := by simpa [t] using hs_t
    have ht_pos : 0 < t := ENNReal.ofReal_pos.mp ((ENNReal.ofReal_pos.mpr hs).trans hs_t')
    exact (ENNReal.ofReal_lt_ofReal_iff ht_pos).mp hs_t'
  have hH_outer : 0 < altBSPackingOuterMeasure F Φ H t ε₀ := by
    rw [pos_iff_ne_zero]
    intro h0
    have hle : altBSPackingScaleDim F Φ H ε₀ ≤ (t_enn : ℝ≥0∞) := by
      rw [altBSPackingScaleDim_def]; exact iInf₂_le t_enn h0
    exact not_lt_of_ge hle ht_lt
  obtain ⟨K_tree, F_tree, K, m, γ, hK_closed, hK_compact, hK_sub_H, hF_closed, hK_inter,
    hF_anti_le, hF_eq, hγ_pos, hγ_step, hm_ge, hsep_balls, hsep_bowen, hpot, hchild_cover,
    hK0_sum, hweight_bounds⟩ :=
    exists_packingTree_levels F hcard hΦ hH_ana hH_ne hs hst hε₀.le hH_outer
  let w : ℕ → X → ℝ := fun i x ↦ Real.exp (-s * orbitPotentialSum (F (m i x)) Φ x)
  let W : ℕ → ℝ := fun i ↦ ∑ x ∈ K i, w i x
  have hγ_step_pow : ∀ i k : ℕ, γ (i + k) ≤ γ i * (1 / 4 : ℝ) ^ k := fun i k ↦ by
    induction k with
    | zero => simp
    | succ k ihk =>
      calc γ (i + (k + 1)) ≤ γ (i + k) / 4 := hγ_step (i + k)
        _ ≤ (γ i * (1 / 4 : ℝ) ^ k) / 4 := div_le_div_of_nonneg_right ihk (by norm_num)
        _ = γ i * (1 / 4 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
  have hK_ancestor : ∀ (i d : ℕ) (y : X), y ∈ K (i + d) →
      ∃ x ∈ K i, dist y x ≤ γ i / 3 * (1 - (1 / 4 : ℝ) ^ d) := fun i d ↦ by
    induction d with
    | zero =>
      intro y hy
      exact ⟨y, hy, by simp⟩
    | succ d ih =>
      intro y hy
      obtain ⟨z, hzK, hyz⟩ := hchild_cover (i + d) y hy
      obtain ⟨x, hxK, hzx⟩ := ih z hzK
      have hyz_lt : dist y z < γ (i + d) / 4 := Metric.mem_ball.mp hyz
      have htri : dist y x ≤ dist y z + dist z x := dist_triangle y z x
      have hstep : dist y z + dist z x ≤ γ i / 3 * (1 - (1 / 4 : ℝ) ^ (d + 1)) := by
        have h1 := hyz_lt.le.trans (div_le_div_of_nonneg_right (hγ_step_pow i d) (by norm_num))
        calc dist y z + dist z x
            ≤ γ i * (1 / 4 : ℝ) ^ d / 4 + γ i / 3 * (1 - (1 / 4 : ℝ) ^ d) := add_le_add h1 hzx
          _ = γ i / 3 * (1 - (1 / 4 : ℝ) ^ (d + 1)) := by rw [pow_succ]; ring
      exact ⟨x, hxK, htri.trans hstep⟩
  have hK_ancestor_half : ∀ {i j : ℕ}, i ≤ j → ∀ y ∈ K j,
      ∃ x ∈ K i, y ∈ Metric.closedBall x (γ i / 2) := fun {i j} hij y hy ↦ by
    rcases Nat.exists_eq_add_of_le hij with ⟨d, rfl⟩
    obtain ⟨x, hxK, hdx⟩ := hK_ancestor i d y hy
    refine ⟨x, hxK, Metric.mem_closedBall.mpr (hdx.trans ?_)⟩
    have hpow : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ d := by positivity
    nlinarith [hγ_pos i]
  have hfilter_eq : ∀ {i j : ℕ}, i ≤ j → ∀ x ∈ K i,
      ((K j).filter fun y ↦ y ∈ Metric.ball x (γ i)) =
        ((K j).filter fun y ↦ y ∈ Metric.closedBall x (γ i / 2)) :=
    fun {i j} hij x hx ↦ by
      ext y
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hyK, hyb⟩
        obtain ⟨x', hx'K, hyx'⟩ := hK_ancestor_half hij y hyK
        have hx'eq : x' = x := by
          by_contra hne
          have htri : dist x x' ≤ dist x y + dist y x' := dist_triangle x y x'
          rw [dist_comm x y] at htri
          linarith [Metric.mem_ball.mp hyb, Metric.mem_closedBall.mp hyx',
            hsep_balls i x hx x' hx'K (Ne.symm hne), hγ_pos i]
        exact ⟨hyK, hx'eq ▸ hyx'⟩
      · rintro ⟨hyK, hyc⟩
        exact ⟨hyK, Metric.closedBall_subset_ball (by linarith [hγ_pos i]) hyc⟩
  have hbranch_mass : ∀ (i d : ℕ), ∀ x ∈ K i,
      w i x ≤ (∑ y ∈ (K (i + d)).filter (fun y ↦ y ∈ Metric.ball x (γ i)), w (i + d) y) ∧
      (∑ y ∈ (K (i + d)).filter (fun y ↦ y ∈ Metric.ball x (γ i)), w (i + d) y) ≤
        (∏ k ∈ Finset.Ico i (i + d), (1 + (1 / 2 : ℝ) ^ (k + 2))) * w i x := fun i d ↦ by
    induction d with
    | zero =>
      intro x hx
      have hfilt : ((K i).filter fun y ↦ y ∈ Metric.ball x (γ i)) = {x} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hyK, hyb⟩
          by_contra hne
          have h1 := Metric.mem_ball.mp hyb
          rw [dist_comm] at h1
          linarith [h1, hsep_balls i x hx y hyK (Ne.symm hne), hγ_pos i]
        · rintro rfl
          exact ⟨hx, Metric.mem_ball_self (hγ_pos i)⟩
      rw [Nat.add_zero, hfilt, Finset.sum_singleton]
      simp
    | succ d ih =>
      intro x hx
      let K_sub := (K (i + d)).filter fun z ↦ z ∈ Metric.ball x (γ i)
      have hpart : ((K (i + d + 1)).filter fun y ↦ y ∈ Metric.ball x (γ i)) =
          K_sub.biUnion fun z ↦
            (K (i + d + 1)).filter fun y ↦ y ∈ Metric.ball z (γ (i + d) / 4) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_biUnion, K_sub]
        constructor
        · rintro ⟨hyK, hyx⟩
          obtain ⟨z, hzK, hyz⟩ := hchild_cover (i + d) y hyK
          have hzx : z ∈ Metric.ball x (γ i) := by
            obtain ⟨x', hx'K, hzx'⟩ := hK_ancestor_half (Nat.le_add_right i d) z hzK
            have hx'eq : x' = x := by
              by_contra hne
              have hγ_le : γ (i + d) ≤ γ i := by
                have h1 := hγ_step_pow i d
                have hpow1 : (1 / 4 : ℝ) ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
                nlinarith [hγ_pos i]
              have htri1 : dist y x' ≤ dist y z + dist z x' := dist_triangle y z x'
              have htri2 : dist x x' ≤ dist x y + dist y x' := dist_triangle x y x'
              rw [dist_comm x y] at htri2
              linarith [Metric.mem_ball.mp hyx, Metric.mem_ball.mp hyz,
                Metric.mem_closedBall.mp hzx', hsep_balls i x hx x' hx'K (Ne.symm hne), hγ_pos i]
            exact hx'eq ▸ Metric.closedBall_subset_ball (by linarith [hγ_pos i]) hzx'
          exact ⟨z, ⟨hzK, hzx⟩, hyK, hyz⟩
        · rintro ⟨z, ⟨hzK, hzx⟩, hyK, hyz⟩
          have hz_half : z ∈ Metric.closedBall x (γ i / 2) := by
            have hz_f : z ∈ (K (i + d)).filter fun a ↦ a ∈ Metric.closedBall x (γ i / 2) := by
              rw [← hfilter_eq (Nat.le_add_right i d) x hx]
              exact Finset.mem_filter.mpr ⟨hzK, hzx⟩
            exact (Finset.mem_filter.mp hz_f).2
          have hγ_le : γ (i + d) ≤ γ i := by
            have h1 := hγ_step_pow i d
            have hpow1 : (1 / 4 : ℝ) ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            nlinarith [hγ_pos i]
          have htri : dist y x ≤ dist y z + dist z x := dist_triangle y z x
          refine ⟨hyK, Metric.mem_ball.mpr ?_⟩
          linarith [Metric.mem_ball.mp hyz, Metric.mem_closedBall.mp hz_half, hγ_pos i]
      have hdisj : (K_sub : Set X).PairwiseDisjoint fun z ↦
          (K (i + d + 1)).filter fun y ↦ y ∈ Metric.ball z (γ (i + d) / 4) := by
        intro z₁ hz₁ z₂ hz₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro y hy₁ hy₂
        rw [Finset.mem_filter] at hy₁ hy₂
        have hz₁K := (Finset.mem_filter.mp hz₁).1
        have hz₂K := (Finset.mem_filter.mp hz₂).1
        have htri : dist z₁ z₂ ≤ dist z₁ y + dist y z₂ := dist_triangle z₁ y z₂
        rw [dist_comm z₁ y] at htri
        linarith [Metric.mem_ball.mp hy₁.2, Metric.mem_ball.mp hy₂.2,
          hsep_balls (i + d) z₁ hz₁K z₂ hz₂K hne, hγ_pos (i + d)]
      have hsum_eq :
          (∑ y ∈ (K (i + (d + 1))).filter (fun y ↦ y ∈ Metric.ball x (γ i)),
            w (i + (d + 1)) y) =
          ∑ z ∈ K_sub, ∑ y ∈ (K (i + d + 1)).filter
            (fun y ↦ y ∈ Metric.ball z (γ (i + d) / 4)), w (i + d + 1) y := by
        rw [show i + (d + 1) = i + d + 1 by omega, hpart, Finset.sum_biUnion hdisj]
      rw [hsum_eq]
      have hstep_sum : ∀ z ∈ K_sub, w (i + d) z ≤
          ∑ y ∈ (K (i + d + 1)).filter
            (fun y ↦ y ∈ Metric.ball z (γ (i + d) / 4)), w (i + d + 1) y ∧
          ∑ y ∈ (K (i + d + 1)).filter
            (fun y ↦ y ∈ Metric.ball z (γ (i + d) / 4)), w (i + d + 1) y ≤
            (1 + (1 / 2 : ℝ) ^ (i + d + 2)) * w (i + d) z := fun z hz ↦ by
        have hwb := hweight_bounds (i + d) z (Finset.mem_filter.mp hz).1
          ((K (i + d + 1)).filter fun y ↦ y ∈ Metric.ball z (γ (i + d) / 4))
          (fun _ ↦ Finset.mem_filter)
        exact ⟨hwb.1.le, hwb.2.le⟩
      have hlow : w i x ≤ ∑ z ∈ K_sub, ∑ y ∈ (K (i + d + 1)).filter
          (fun y ↦ y ∈ Metric.ball z (γ (i + d) / 4)), w (i + d + 1) y :=
        (ih x hx).1.trans (Finset.sum_le_sum fun z hz ↦ (hstep_sum z hz).1)
      have hhigh : ∑ z ∈ K_sub, ∑ y ∈ (K (i + d + 1)).filter
          (fun y ↦ y ∈ Metric.ball z (γ (i + d) / 4)), w (i + d + 1) y ≤
          (∏ k ∈ Finset.Ico i (i + (d + 1)), (1 + (1 / 2 : ℝ) ^ (k + 2))) * w i x := by
        calc ∑ z ∈ K_sub, ∑ y ∈ (K (i + d + 1)).filter
              (fun y ↦ y ∈ Metric.ball z (γ (i + d) / 4)), w (i + d + 1) y
            ≤ ∑ z ∈ K_sub, (1 + (1 / 2 : ℝ) ^ (i + d + 2)) * w (i + d) z :=
              Finset.sum_le_sum fun z hz ↦ (hstep_sum z hz).2
          _ = (1 + (1 / 2 : ℝ) ^ (i + d + 2)) * ∑ z ∈ K_sub, w (i + d) z := by
              rw [← Finset.mul_sum]
          _ ≤ (1 + (1 / 2 : ℝ) ^ (i + d + 2)) *
                ((∏ k ∈ Finset.Ico i (i + d), (1 + (1 / 2 : ℝ) ^ (k + 2))) * w i x) :=
              mul_le_mul_of_nonneg_left (ih x hx).2 (by positivity)
          _ = (∏ k ∈ Finset.Ico i (i + (d + 1)), (1 + (1 / 2 : ℝ) ^ (k + 2))) * w i x := by
              rw [show i + (d + 1) = (i + d) + 1 by omega,
                Finset.prod_Ico_succ_top (by omega : i ≤ i + d)]
              ring
      exact ⟨hlow, hhigh⟩
  have hW_ge_one : ∀ i : ℕ, 1 < W i := fun i ↦ by
    have h0 : 1 < W 0 := hK0_sum
    have hpart0 : K i = (K 0).biUnion fun x ↦
        (K i).filter fun y ↦ y ∈ Metric.ball x (γ 0) := by
      ext y
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hy
        obtain ⟨x, hx, hyx⟩ := hK_ancestor_half (Nat.zero_le i) y hy
        exact ⟨x, hx, hy, Metric.closedBall_subset_ball (by linarith [hγ_pos 0]) hyx⟩
      · rintro ⟨_, _, hy, _⟩; exact hy
    have hdisj0 : (K 0 : Set X).PairwiseDisjoint fun x ↦
        (K i).filter fun y ↦ y ∈ Metric.ball x (γ 0) := fun x₁ hx₁ x₂ hx₂ hne ↦ by
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      rw [Finset.mem_filter] at hy₁ hy₂
      have htri : dist x₁ x₂ ≤ dist x₁ y + dist y x₂ := dist_triangle x₁ y x₂
      rw [dist_comm x₁ y] at htri
      linarith [Metric.mem_ball.mp hy₁.2, Metric.mem_ball.mp hy₂.2,
        hsep_balls 0 x₁ hx₁ x₂ hx₂ hne]
    have hW_eq : W i = ∑ x ∈ K 0, ∑ y ∈ (K i).filter
        (fun y ↦ y ∈ Metric.ball x (γ 0)), w i y := by
      dsimp only [W]
      conv_lhs => rw [hpart0]
      rw [Finset.sum_biUnion hdisj0]
    rw [hW_eq]
    exact h0.trans_le (Finset.sum_le_sum fun x hx ↦ by simpa using (hbranch_mass 0 i x hx).1)
  let ν : ℕ → ProbabilityMeasure X := fun i ↦
    ⟨∑ x ∈ K i, ENNReal.ofReal (w i x / W i) • Measure.dirac x, ⟨by
      have hWi_pos : 0 < W i := zero_lt_one.trans (hW_ge_one i)
      rw [finset_sum_measure_apply]
      simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
        mem_univ, indicator_of_mem, Pi.one_apply, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), ← Finset.sum_div,
        div_self hWi_pos.ne', ENNReal.ofReal_one]⟩⟩
  obtain ⟨μ₀, _, ns, hns_mono, hns_tend⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (ProbabilityMeasure X))).isSeqCompact
      (fun n ↦ Set.mem_univ (ν n))
  have hμ_Fn : ∀ n : ℕ, (μ₀ : Measure X) (F_tree n) = 1 := fun n ↦ by
    refine le_antisymm ((measure_mono (subset_univ _)).trans_eq measure_univ) ?_
    have hlimsup : (1 : ℝ≥0∞) ≤ atTop.limsup fun k ↦ (ν (ns k) : Measure X) (F_tree n) := by
      have hev : ∀ᶠ k in atTop, (1 : ℝ≥0∞) ≤ (ν (ns k) : Measure X) (F_tree n) := by
        filter_upwards [eventually_ge_atTop n] with k hk
        have hnk : n ≤ ns k := hk.trans (hns_mono.id_le k)
        have hsub : (K (ns k) : Set X) ⊆ F_tree n := fun y hyK ↦ hF_anti_le n (ns k) hnk <|
          (hF_eq (ns k)).symm ▸ mem_iUnion₂.mpr
            ⟨y, hyK, Metric.mem_closedBall_self (by linarith [hγ_pos (ns k)])⟩
        have hdir : (ν (ns k) : Measure X) (F_tree n) = 1 := by
          have hmeas : MeasurableSet (F_tree n) := (hF_closed n).measurableSet
          change (∑ y ∈ K (ns k),
            ENNReal.ofReal (w (ns k) y / W (ns k)) • Measure.dirac y) (F_tree n) = 1
          rw [finset_sum_measure_apply]
          simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hmeas]
          have hW_pos : 0 < W (ns k) := zero_lt_one.trans (hW_ge_one (ns k))
          rw [Finset.sum_congr rfl (fun y hy ↦ by
            rw [Set.indicator_of_mem (hsub hy), Pi.one_apply, mul_one])]
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), ← Finset.sum_div,
            div_self hW_pos.ne', ENNReal.ofReal_one]
        exact hdir.ge
      exact (Filter.limsup_const (1 : ℝ≥0∞)).symm.trans_le (Filter.limsup_le_limsup hev)
    exact hlimsup.trans
      (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hns_tend (hF_closed n))
  have hμ_K : (μ₀ : Measure X) K_tree = 1 := by
    have hcompl0 : (μ₀ : Measure X) K_treeᶜ = 0 := by
      rw [hK_inter, compl_iInter]
      refine nonpos_iff_eq_zero.mp ((measure_iUnion_le _).trans ?_)
      simp [measure_compl (hF_closed _).measurableSet (measure_ne_top _ _), hμ_Fn]
    have h := measure_compl hK_closed.measurableSet (measure_ne_top (μ₀ : Measure X) _)
    rw [hcompl0, measure_univ] at h
    exact le_antisymm ((measure_mono (subset_univ _)).trans_eq measure_univ)
      (tsub_eq_zero_iff_le.mp h.symm)
  have hμ_ball : ∀ (i : ℕ) (x : X), x ∈ K i →
      (μ₀ : Measure X) (Metric.ball x (γ i)) ≤
        ENNReal.ofReal (Real.exp (1 / 2) * w i x) := fun i x hx ↦ by
    have hev : ∀ᶠ k in atTop, (ν (ns k) : Measure X) (Metric.ball x (γ i)) ≤
        ENNReal.ofReal (Real.exp (1 / 2) * w i x) := by
      filter_upwards [eventually_ge_atTop i] with k hk
      have hik : i ≤ ns k := hk.trans (hns_mono.id_le k)
      rcases Nat.exists_eq_add_of_le hik with ⟨d, hd⟩
      change (∑ y ∈ K (ns k),
        ENNReal.ofReal (w (ns k) y / W (ns k)) • Measure.dirac y) (Metric.ball x (γ i)) ≤ _
      rw [finset_sum_measure_apply]
      simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet]
      have hsum_dir : ∑ y ∈ K (ns k),
          ENNReal.ofReal (w (ns k) y / W (ns k)) * (Metric.ball x (γ i)).indicator 1 y =
          ∑ y ∈ (K (ns k)).filter (fun y ↦ y ∈ Metric.ball x (γ i)),
            ENNReal.ofReal (w (ns k) y / W (ns k)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hy : y ∈ Metric.ball x (γ i)
        · simp [hy]
        · simp [hy]
      rw [hsum_dir]
      have hW1 : 1 ≤ W (ns k) := (hW_ge_one (ns k)).le
      have hsum_le : ∑ y ∈ (K (ns k)).filter (fun y ↦ y ∈ Metric.ball x (γ i)),
          w (ns k) y / W (ns k) ≤ Real.exp (1 / 2) * w i x := by
        calc ∑ y ∈ (K (ns k)).filter (fun y ↦ y ∈ Metric.ball x (γ i)),
              w (ns k) y / W (ns k)
            ≤ ∑ y ∈ (K (ns k)).filter (fun y ↦ y ∈ Metric.ball x (γ i)),
                w (ns k) y := Finset.sum_le_sum fun _ _ ↦ div_le_self (Real.exp_pos _).le hW1
          _ ≤ (∏ k' ∈ Finset.Ico i (i + d), (1 + (1 / 2 : ℝ) ^ (k' + 2))) * w i x := by
                rw [hd]; exact (hbranch_mass i d x hx).2
          _ ≤ Real.exp (1 / 2) * w i x :=
                mul_le_mul_of_nonneg_right (one_add_inv_pow_prod_le_exp_half i (i + d))
                  (Real.exp_pos _).le
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
      exact ENNReal.ofReal_le_ofReal hsum_le
    have hlim : atTop.liminf (fun k ↦ (ν (ns k) : Measure X) (Metric.ball x (γ i))) ≤
        ENNReal.ofReal (Real.exp (1 / 2) * w i x) :=
      (Filter.liminf_le_liminf hev).trans_eq (Filter.liminf_const _)
    exact (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hns_tend
      Metric.isOpen_ball).trans hlim
  have h_local : ∀ z ∈ K_tree, ENNReal.ofReal s ≤ upperLocalMeasureBS F Φ (μ₀ : Measure X) z := by
    intro z hz
    have h_sub : ∀ s' : ℝ, 0 < s' → s' < s →
        ENNReal.ofReal s' ≤ upperLocalMeasureBSAtScale F Φ (μ₀ : Measure X) ε₀ z := by
      intro s' hs'_pos hs'_lt
      let _ : Nonempty X := ⟨z⟩
      have hmin : 0 < minPotential Φ := minPotential_pos hΦ
      have hdiff_pos : 0 < (s - s') * minPotential Φ := mul_pos (sub_pos.mpr hs'_lt) hmin
      let C₁ : ℝ := Real.exp (1 / 2) * Real.exp s
      have hC₁ : 0 < C₁ := by positivity
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
        (tendsto_atTop.mp (tendsto_natCast_atTop_atTop.comp hcard)
          (Real.log C₁ / ((s - s') * minPotential Φ)))
      have hfreq : ∃ᶠ n : ℕ in atTop,
          ENNReal.ofReal s' ≤ localMeasureBSRatio F Φ (μ₀ : Measure X) ε₀ n z := by
        rw [Filter.frequently_atTop]
        intro N
        let i : ℕ := max N N₁
        have hz_Fi : z ∈ F_tree i := mem_iInter.mp (hK_inter ▸ hz) i
        obtain ⟨x, hxK, hzx⟩ := mem_iUnion₂.mp ((hF_eq i) ▸ hz_Fi)
        have hzx_ball : z ∈ Metric.closedBall x (γ i) :=
          Metric.closedBall_subset_closedBall (by linarith [hγ_pos i]) hzx
        let n : ℕ := m i x
        have hn_ge : i ≤ n := hm_ge i x hxK
        have hN_le : N ≤ n := (le_max_left N N₁).trans hn_ge
        have hN₁_le : N₁ ≤ n := (le_max_right N N₁).trans hn_ge
        have hbow_sub : actionBowenBall (F n : Set G) z ε₀ ∩ K_tree ⊆
            Metric.ball x (γ i) := by
          intro v ⟨hv_bow, hv_K⟩
          have hv_Fi : v ∈ F_tree i := mem_iInter.mp (hK_inter ▸ hv_K) i
          obtain ⟨y, hyK, hvy⟩ := mem_iUnion₂.mp ((hF_eq i) ▸ hv_Fi)
          have hxy : x = y := by
            by_contra hne
            have hdisj := hsep_bowen i x hxK y hyK hne z hzx_ball
            exact Set.disjoint_left.mp hdisj
              (actionBowenBall_subset_actionBowenClosedBall _ _ _ hv_bow)
              (Metric.closedBall_subset_closedBall (by linarith [hγ_pos i]) hvy)
          subst hxy
          exact Metric.closedBall_subset_ball (by linarith [hγ_pos i]) hvy
        have hmu_bow : (μ₀ : Measure X) (actionBowenBall (F n : Set G) z ε₀) ≤
            ENNReal.ofReal (Real.exp (1 / 2) * w i x) := by
          have hK_compl : (μ₀ : Measure X) K_treeᶜ = 0 := by
            have h := measure_compl hK_closed.measurableSet (measure_ne_top (μ₀ : Measure X) _)
            rw [hμ_K, measure_univ, tsub_self] at h
            exact h
          have heq_inter : (μ₀ : Measure X) (actionBowenBall (F n : Set G) z ε₀) =
              (μ₀ : Measure X) (actionBowenBall (F n : Set G) z ε₀ ∩ K_tree) := by
            refine le_antisymm ?_ (measure_mono inter_subset_left)
            calc (μ₀ : Measure X) (actionBowenBall (F n : Set G) z ε₀)
                ≤ (μ₀ : Measure X) (actionBowenBall (F n : Set G) z ε₀ ∩ K_tree ∪ K_treeᶜ) :=
                  measure_mono fun v hv ↦ by
                    by_cases hvK : v ∈ K_tree
                    · exact Or.inl ⟨hv, hvK⟩
                    · exact Or.inr hvK
              _ ≤ (μ₀ : Measure X) (actionBowenBall (F n : Set G) z ε₀ ∩ K_tree) +
                    (μ₀ : Measure X) K_treeᶜ := measure_union_le _ _
              _ = (μ₀ : Measure X) (actionBowenBall (F n : Set G) z ε₀ ∩ K_tree) := by
                  rw [hK_compl, add_zero]
          rw [heq_inter]
          exact (measure_mono hbow_sub).trans (hμ_ball i x hxK)
        have hpot_x : orbitPotentialSum (F (m i x)) Φ z - 1 ≤
            orbitPotentialSum (F (m i x)) Φ x := by
          have h2 := (abs_le.mp (hpot i x hxK z hzx_ball)).2
          linarith
        have hwx_le : Real.exp (1 / 2) * w i x ≤
            C₁ * Real.exp (-s * orbitPotentialSum (F n) Φ z) := by
          dsimp only [C₁, w, n]
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          rw [← Real.exp_add, Real.exp_le_exp]
          nlinarith [hs.le, hpot_x]
        have hC₁_le : C₁ ≤ Real.exp ((s - s') * orbitPotentialSum (F n) Φ z) := by
          have hlog : Real.log C₁ ≤ ((F n).card : ℝ) * ((s - s') * minPotential Φ) :=
            (div_le_iff₀ hdiff_pos).mp (hN₁ n hN₁_le)
          have hpot_z := mul_le_mul_of_nonneg_left
            (card_mul_minPotential_le_orbitPotentialSum (F n) Φ z) (sub_pos.mpr hs'_lt).le
          calc C₁ = Real.exp (Real.log C₁) := (Real.exp_log hC₁).symm
            _ ≤ Real.exp ((s - s') * orbitPotentialSum (F n) Φ z) :=
                Real.exp_le_exp.mpr (hlog.trans (by linarith))
        have hmu_s' : (μ₀ : Measure X) (actionBowenBall (F n : Set G) z ε₀) ≤
            ENNReal.ofReal (Real.exp (-s' * orbitPotentialSum (F n) Φ z)) := by
          refine hmu_bow.trans (ENNReal.ofReal_le_ofReal (hwx_le.trans ?_))
          calc C₁ * Real.exp (-s * orbitPotentialSum (F n) Φ z)
              ≤ Real.exp ((s - s') * orbitPotentialSum (F n) Φ z) *
                  Real.exp (-s * orbitPotentialSum (F n) Φ z) :=
                mul_le_mul_of_nonneg_right hC₁_le (Real.exp_pos _).le
            _ = Real.exp (-s' * orbitPotentialSum (F n) Φ z) := by
                rw [← Real.exp_add]; congr 1; ring
        have hFn_ne : (F n).Nonempty := by
          have hpos_card : 0 < (F n).card := by
            by_contra h0
            have hN₁' := hN₁ n hN₁_le
            dsimp only [Function.comp_def] at hN₁'
            rw [Nat.eq_zero_of_not_pos h0] at hN₁'
            have hlog := (div_le_iff₀ hdiff_pos).mp hN₁'
            simp only [Nat.cast_zero, zero_mul] at hlog
            have hC₁_pos : 1 < C₁ := by
              dsimp only [C₁]
              rw [← Real.exp_add]
              exact Real.one_lt_exp_iff.mpr (by linarith)
            exact absurd (Real.log_pos hC₁_pos) (not_lt.mpr hlog)
          exact Finset.card_pos.mp hpos_card
        have hratio_le : ENNReal.ofReal s' ≤ localMeasureBSRatio F Φ (μ₀ : Measure X) ε₀ n z :=
          ofReal_le_localMeasureBSRatio_of_measure_le_tree F Φ (μ₀ : Measure X) hs'_pos.le
            (orbitPotentialSum_pos hFn_ne hΦ z) hmu_s'
        exact ⟨n, hN_le, hratio_le⟩
      rw [upperLocalMeasureBSAtScale_def]
      exact Filter.le_limsup_of_frequently_le hfreq
    have h_scale : ENNReal.ofReal s ≤ upperLocalMeasureBSAtScale F Φ (μ₀ : Measure X) ε₀ z := by
      have htend_s : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (s - s / ((k : ℝ) + 2))) atTop
          (𝓝 (ENNReal.ofReal s)) := by
        have hdiv : Tendsto (fun k : ℕ ↦ s / ((k : ℝ) + 2)) atTop (𝓝 0) := by
          rw [show (fun k : ℕ ↦ s / ((k : ℝ) + 2)) = fun k : ℕ ↦ s * (1 / ((k : ℝ) + 2)) by
            ext k; ring]
          simpa using tendsto_const_nhds.mul (tendsto_one_div_add_tree 2)
        simpa [Function.comp_def] using
          (ENNReal.continuous_ofReal.tendsto s).comp (by simpa using tendsto_const_nhds.sub hdiv)
      refine le_of_tendsto' htend_s fun k : ℕ ↦ ?_
      have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hdiv_le : s / ((k : ℝ) + 2) ≤ s / 2 :=
        div_le_div_of_nonneg_left hs.le zero_lt_two hk2
      exact h_sub (s - s / ((k : ℝ) + 2)) (by linarith)
        (by linarith [div_pos hs (by positivity : 0 < (k : ℝ) + 2)])
    refine h_scale.trans ?_
    rw [upperLocalMeasureBS_def]
    exact le_iSup₂ (f := fun e (_ : 0 < e) ↦ upperLocalMeasureBSAtScale F Φ (μ₀ : Measure X) e z)
      ε₀ hε₀
  have hdim : ENNReal.ofReal s ≤ upperMeasureBSDim F Φ (μ₀ : Measure X) := by
    rw [upperMeasureBSDim_def]
    have hae : ∀ᵐ z ∂(μ₀ : Measure X),
        ENNReal.ofReal s ≤ upperLocalMeasureBS F Φ (μ₀ : Measure X) z := by
      have hK_ae : ∀ᵐ z ∂(μ₀ : Measure X), z ∈ K_tree := by
        rw [ae_iff, show {z : X | ¬z ∈ K_tree} = K_treeᶜ from rfl]
        have h := measure_compl hK_closed.measurableSet (measure_ne_top (μ₀ : Measure X) _)
        rw [hμ_K, measure_univ, tsub_self] at h
        exact h
      exact hK_ae.mono h_local
    calc ENNReal.ofReal s = ENNReal.ofReal s * (μ₀ : Measure X) Set.univ := by
          rw [measure_univ, mul_one]
      _ = ∫⁻ _ : X, ENNReal.ofReal s ∂(μ₀ : Measure X) := (lintegral_const (ENNReal.ofReal s)).symm
      _ ≤ ∫⁻ z : X, upperLocalMeasureBS F Φ (μ₀ : Measure X) z ∂(μ₀ : Measure X) :=
          lintegral_mono_ae hae
  exact ⟨K_tree, (μ₀ : Measure X), hK_compact, hK_sub_H, inferInstance, hμ_K, hdim⟩

end WeakStarLimitAndFrostman

end Papers.arxiv_2507_00703
