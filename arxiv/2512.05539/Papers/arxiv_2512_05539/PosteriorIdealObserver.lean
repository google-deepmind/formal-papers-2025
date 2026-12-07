module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swantje Mahncke, Malte Ott, Lars C.
   Reining, Thomas S. A. Wallis, "Ideal Observer for Segmentation of Dead Leaves Images",
   arXiv:2512.05539 (v3), https://arxiv.org/abs/2512.05539. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05539.GaussianLikelihood
public import Papers.arxiv_2512_05539.LeafProbability

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Independence.Integration

/-!
# Intended-Domain Non-Vacuity, Posterior Factorization, and Ideal Observer

Formalization of intended-domain non-vacuity of the power-law disk dead leaves environment
(`dead_leaves_model.tex`), recursive prior computation (Algorithm 2, `prior.tex:1193-1240`),
unordered and repaired ordered posterior factorizations (`posterior.tex:5-37`), and the repaired
log-space ideal observer argmax loop (Algorithm 3, `ideal_observer.tex:52-66`) of Mahncke,
Ott, Reining, and Wallis, *"Ideal Observer for Segmentation of Dead Leaves Images"*
(`arXiv:2512.05539v3`), proved under standard Lean axioms.

## Formalization notes
* `posterior.tex:32-33`: denominator corrected from `a_{∖ i}` to `a_{∖ i-1}` (`remainingPixels`).
* `ideal_observer.tex:55`: `MAP ← 0` replaced by `Option` initialized to `none`.
-/

public section

namespace Papers.arxiv_2512_05539

open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Real RealInnerProductSpace Matrix Topology
  Papers.arxiv_2512_05539

/-! ### Intended-domain non-vacuity witness (`DeadLeavesEnvironment`, `IsDeadLeavesPartition`) -/

section NonVacuityWitness

private noncomputable def diskClosed (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    Closeds (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.closedBall x r, Metric.isClosed_closedBall⟩

private noncomputable def clampRadius (rMin rMax r : ℝ) : ℝ := max rMin (min rMax r)

private lemma clampRadius_mem_Icc {rMin rMax : ℝ} (hle : rMin ≤ rMax) (r : ℝ) :
    clampRadius rMin rMax r ∈ Set.Icc rMin rMax :=
  ⟨le_max_left _ _, max_le hle (min_le_left _ _)⟩

private lemma clampRadius_eq_self {rMin rMax r : ℝ} (h1 : rMin ≤ r) (h2 : r ≤ rMax) :
    clampRadius rMin rMax r = r := by
  rw [clampRadius, min_eq_right h2, max_eq_right h1]

private lemma edist_diskClosed_zero_le {r₁ r₂ : ℝ} (h1 : 0 ≤ r₁) (h2 : 0 ≤ r₂) :
    edist (diskClosed 0 r₁) (diskClosed 0 r₂) ≤ edist r₁ r₂ := by
  wlog hle : r₂ ≤ r₁ generalizing r₁ r₂
  · rw [edist_comm, edist_comm r₁ r₂]; exact this h2 h1 (le_of_not_ge hle)
  rw [Closeds.edist_eq, edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
  refine Metric.hausdorffEDist_le_of_mem_edist ?_ ?_
  · intro x hx
    rw [diskClosed, Closeds.coe_mk, Metric.mem_closedBall, dist_zero_right] at hx
    by_cases hx2 : ‖x‖ ≤ r₂
    · exact ⟨x, by simpa [diskClosed, Metric.mem_closedBall, dist_zero_right] using hx2, by simp⟩
    · have hlt : r₂ < ‖x‖ := lt_of_not_ge hx2
      have hxpos : 0 < ‖x‖ := h2.trans_lt hlt
      let y : EuclideanSpace ℝ (Fin 2) := (r₂ / ‖x‖) • x
      have hy_norm : ‖y‖ = r₂ := by
        simp only [y, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg h2, abs_of_pos hxpos]
        field_simp
      refine ⟨y, by simpa [diskClosed, Metric.mem_closedBall, dist_zero_right] using hy_norm.le, ?_⟩
      have hnorm : ‖x - y‖ = ‖x‖ - r₂ := by
        rw [show x - y = (1 - r₂ / ‖x‖) • x by simp [y, sub_smul, one_smul], norm_smul,
          Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ((div_le_one hxpos).mpr hlt.le))]
        field_simp
      rw [edist_dist, dist_eq_norm, hnorm]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_right hx r₂)
  · intro y hy
    simp only [diskClosed, Closeds.coe_mk, Metric.mem_closedBall, dist_zero_right] at hy ⊢
    exact ⟨y, hy.trans hle, by simp⟩

private lemma measurable_diskClosed_clamp (rMin rMax : ℝ) (h0 : 0 < rMin) (hlt : rMin < rMax) :
    Measurable (fun r : ℝ ↦ diskClosed 0 (clampRadius rMin rMax r)) := by
  have hlip : LipschitzWith 1 (fun r : ℝ ↦ diskClosed 0 (max 0 r)) := fun r₁ r₂ ↦ by
    simp only [ENNReal.coe_one, one_mul]
    refine (edist_diskClosed_zero_le (le_max_left 0 r₁) (le_max_left 0 r₂)).trans ?_
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, max_comm 0 r₁, max_comm 0 r₂]
    exact ENNReal.ofReal_le_ofReal (abs_max_sub_max_le_abs r₁ r₂ 0)
  rw [show (fun r : ℝ ↦ diskClosed 0 (clampRadius rMin rMax r)) =
      (fun x ↦ diskClosed 0 (max 0 x)) ∘ clampRadius rMin rMax from
    funext fun r ↦ by simp [max_eq_right (h0.le.trans (clampRadius_mem_Icc hlt.le r).1)]]
  exact (hlip.continuous.comp
    (continuous_const.max (continuous_const.min continuous_id))).measurable

private lemma boundedSquare_vol_pos {s rMax : ℝ} (hs : 0 < s) (hr : 0 < rMax) :
    0 < MeasureTheory.volume (boundedSquare s rMax) := by
  have hsB : 0 < s + 2 * rMax := by linarith
  rw [volume_boundedSquare hsB.le]; exact ENNReal.ofReal_pos.mpr (sq_pos_of_pos hsB)

private lemma boundedSquare_isProb {s rMax : ℝ} (hs : 0 < s) (hr : 0 < rMax) :
    IsProbabilityMeasure (MeasureTheory.volume[|boundedSquare s rMax]) :=
  cond_isProbabilityMeasure_of_finite (boundedSquare_vol_pos hs hr).ne'
    (isBounded_boundedSquare s rMax).measure_lt_top.ne

private lemma boundedSquare_ball_pos {s rMax r : ℝ} (h0 : 0 < r) (hr : r ≤ rMax)
    {c : EuclideanSpace ℝ (Fin 2)} (hc0 : c 0 ∈ Set.Icc 0 s) (hc1 : c 1 ∈ Set.Icc 0 s) :
    0 < (MeasureTheory.volume[|boundedSquare s rMax]) (Metric.ball c r) := by
  have hU_sub : Metric.ball c r ⊆ boundedSquare s rMax := fun p hp ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hp
    have h0_le := abs_lt.mp ((PiLp.norm_apply_le (p - c) 0).trans_lt (hp.trans_le hr))
    have h1_le := abs_lt.mp ((PiLp.norm_apply_le (p - c) 1).trans_lt (hp.trans_le hr))
    simp only [PiLp.sub_apply] at h0_le h1_le
    exact mem_boundedSquare_iff.mpr
      ⟨⟨by linarith [hc0.1], by linarith [hc0.2]⟩, ⟨by linarith [hc1.1], by linarith [hc1.2]⟩⟩
  rw [cond_apply (isClosed_boundedSquare s rMax).measurableSet,
    Set.inter_eq_self_of_subset_right hU_sub, EuclideanSpace.volume_ball_fin_two]
  exact ENNReal.mul_pos
    (ENNReal.inv_ne_zero.mpr (isBounded_boundedSquare s rMax).measure_lt_top.ne)
    (ENNReal.mul_pos (pow_ne_zero 2 (ENNReal.ofReal_pos.mpr h0).ne')
      (ENNReal.ofReal_pos.mpr Real.pi_pos).ne').ne'

private lemma iIndepFun_prod_infinitePi {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    iIndepFun (fun (i : ℕ) (ω : (ℕ → α) × (ℕ → β)) ↦ (ω.1 i, ω.2 i))
      ((Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ ν)) := by
  have hm_pair : ∀ i : ℕ, Measurable (fun ω : (ℕ → α) × (ℕ → β) ↦ (ω.1 i, ω.2 i)) := fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm_pair]
  refine Measure.eq_infinitePi _ fun u t ht ↦ ?_
  have hm_all := measurable_pi_iff.2 hm_pair
  have hm_pi : MeasurableSet (Set.pi (u : Set ℕ) t) := .pi u.countable_toSet fun _ _ ↦ ht _
  rw [Measure.map_apply hm_all hm_pi]
  have hm_i : ∀ i : ℕ, Measure.map (fun ω : (ℕ → α) × (ℕ → β) ↦ (ω.1 i, ω.2 i))
      ((Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ ν)) =
      μ.prod ν := fun i ↦ by
    change Measure.map (Prod.map (Function.eval i) (Function.eval i)) _ = _
    rw [← Measure.map_prod_map _ _ (measurable_pi_apply i) (measurable_pi_apply i),
      Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  simp_rw [hm_i]
  have hpre : ((fun ω : (ℕ → α) × (ℕ → β) ↦ fun i ↦ (ω.1 i, ω.2 i)) ⁻¹'
      (Set.pi (u : Set ℕ) t)) = {ω | ∀ i ∈ u, (ω.1 i, ω.2 i) ∈ t i} := rfl
  rw [Measure.prod_apply (hm_pi.preimage hm_all), hpre]
  have hsl : ∀ p : ℕ → α, (Measure.infinitePi fun _ : ℕ ↦ ν)
      (Prod.mk p ⁻¹' {ω : (ℕ → α) × (ℕ → β) | ∀ i ∈ u, (ω.1 i, ω.2 i) ∈ t i}) =
      ∏ i ∈ u, ν {y | (p i, y) ∈ t i} := fun p ↦ by
    change (Measure.infinitePi fun _ : ℕ ↦ ν) (Set.pi (u : Set ℕ) fun i ↦ {y | (p i, y) ∈ t i}) = _
    exact Measure.infinitePi_pi _ fun i _ ↦ (ht i).preimage (measurable_const.prodMk measurable_id)
  rw [lintegral_congr hsl]
  let X : ℕ → α → ℝ≥0∞ := fun i q ↦ ν {y | (q, y) ∈ t i}
  have hm_X : ∀ i : ℕ, Measurable (X i) := fun i ↦ measurable_measure_prodMk_left (ht i)
  have hind_X : iIndepFun (fun i (p : ℕ → α) ↦ X i (p i)) (Measure.infinitePi fun _ : ℕ ↦ μ) := by
    refine ((iIndepFun_iff_map_fun_eq_infinitePi_map
      (fun i ↦ measurable_pi_apply i)).mpr ?_).comp X hm_X
    change Measure.map id (Measure.infinitePi fun _ : ℕ ↦ μ) = _
    rw [Measure.map_id]
    exact (Measure.eq_infinitePi _ fun s' t' ht' ↦ by
      rw [Measure.infinitePi_pi _ fun i _ ↦ ht' i]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [Measure.infinitePi_map_eval]).symm
  have hlin := lintegral_prod_eq_prod_lintegral_of_indepFun u (fun i (p : ℕ → α) ↦ X i (p i))
    hind_X (fun i ↦ (hm_X i).comp (measurable_pi_apply i))
  refine hlin.trans (Finset.prod_congr rfl fun i _ ↦ ?_)
  change (∫⁻ p, X i (Function.eval i p) ∂Measure.infinitePi fun _ : ℕ ↦ μ) = (μ.prod ν) (t i)
  rw [← lintegral_map (hm_X i) (measurable_pi_apply i), Measure.infinitePi_map_eval]
  exact (Measure.prod_apply (ht i)).symm

/-- Power-law radius probability measure on `ℝ` (Eq. (1)). -/
noncomputable def powerLawMeasure (rMin rMax : ℝ) : Measure ℝ :=
  volume.withDensity (fun r ↦ ENNReal.ofReal (powerLawDensity rMin rMax r))

/-- `powerLawMeasure rMin rMax` is a probability measure whenever `0 < rMin < rMax`. -/
lemma isProbabilityMeasure_powerLawMeasure {rMin rMax : ℝ} (h0 : 0 < rMin) (hlt : rMin < rMax) :
    IsProbabilityMeasure (powerLawMeasure rMin rMax) := by
  obtain ⟨hint, heq⟩ := integral_powerLawDensity_eq_one h0 hlt
  refine ⟨?_⟩
  rw [powerLawMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall (powerLawDensity_nonneg h0 hlt)),
    heq, ENNReal.ofReal_one]

/-- Pushforward of `powerLawMeasure` to `Closeds ℝ²` via centered closed disks
`r ↦ Metric.closedBall 0 r`. -/
noncomputable def powerLawShapeDist (rMin rMax : ℝ) :
    Measure (Closeds (EuclideanSpace ℝ (Fin 2))) :=
  (powerLawMeasure rMin rMax).map (fun r ↦ diskClosed 0 (clampRadius rMin rMax r))

/-- Definitional formula for `powerLawShapeDist`. -/
lemma powerLawShapeDist_def (rMin rMax : ℝ) :
    powerLawShapeDist rMin rMax =
      (powerLawMeasure rMin rMax).map
        (fun r ↦ ⟨Metric.closedBall 0 (max rMin (min rMax r)), Metric.isClosed_closedBall⟩) := by
  rfl

/-- Explicit intended-domain `DeadLeavesEnvironment` with uniform positions on
`boundedSquare s rMax` and power-law disk shapes (`dead_leaves_model.tex`). -/
noncomputable def powerLawEnvironment (s rMin rMax : ℝ) (hs : 0 < s) (h0 : 0 < rMin)
    (hlt : rMin < rMax) :
    DeadLeavesEnvironment ((ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) :=
  have _ : IsProbabilityMeasure (MeasureTheory.volume[|boundedSquare s rMax]) :=
    boundedSquare_isProb hs (h0.trans hlt)
  have _ : IsProbabilityMeasure (powerLawMeasure rMin rMax) :=
    isProbabilityMeasure_powerLawMeasure h0 hlt
  let μPos := Measure.infinitePi (fun _ : ℕ ↦ MeasureTheory.volume[|boundedSquare s rMax])
  let μRad := Measure.infinitePi (fun _ : ℕ ↦ powerLawMeasure rMin rMax)
  have hm_disk := measurable_diskClosed_clamp rMin rMax h0 hlt
  { measure := μPos.prod μRad
    isProb := inferInstance
    boundSet := boundedSquare s rMax
    bounded_boundSet := isBounded_boundedSquare s rMax
    measurable_boundSet := (isClosed_boundedSquare s rMax).measurableSet
    volume_boundSet_pos := boundedSquare_vol_pos hs (h0.trans hlt)
    pos := fun i ω ↦ ω.1 i
    pos_measurable := fun i ↦ (measurable_pi_apply i).comp measurable_fst
    uniform_pos := fun i ↦ {
      aemeasurable := ((measurable_pi_apply i).comp measurable_fst).aemeasurable
      map_eq := by
        change Measure.map (Function.eval i ∘ Prod.fst) (μPos.prod μRad) = _
        rw [← Measure.map_map (measurable_pi_apply i) measurable_fst, Measure.map_fst_prod,
          measure_univ, one_smul, Measure.infinitePi_map_eval] }
    shape := fun i ω ↦ diskClosed 0 (clampRadius rMin rMax (ω.2 i))
    shape_connected_closed := fun i ↦ isConnectedRandomClosedSet_iff.mpr
      ⟨⟨inferInstance, hm_disk.comp ((measurable_pi_apply i).comp measurable_snd)⟩, fun ω ↦
        (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2))
          (clampRadius rMin rMax (ω.2 i))).isConnected
            ⟨0, Metric.mem_closedBall_self (h0.le.trans (clampRadius_mem_Icc hlt.le (ω.2 i)).1)⟩⟩
    shape_identDistrib := fun i j ↦ by
      have hm (k : ℕ) : Measurable (fun ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ) ↦
          diskClosed 0 (clampRadius rMin rMax (ω.2 k))) :=
        hm_disk.comp ((measurable_pi_apply k).comp measurable_snd)
      refine ⟨(hm i).aemeasurable, (hm j).aemeasurable, ?_⟩
      change Measure.map ((fun r ↦ diskClosed 0 (clampRadius rMin rMax r)) ∘
          (Function.eval i ∘ Prod.snd)) (μPos.prod μRad) =
        Measure.map ((fun r ↦ diskClosed 0 (clampRadius rMin rMax r)) ∘
          (Function.eval j ∘ Prod.snd)) (μPos.prod μRad)
      rw [← Measure.map_map hm_disk ((measurable_pi_apply i).comp measurable_snd),
        ← Measure.map_map hm_disk ((measurable_pi_apply j).comp measurable_snd),
        ← Measure.map_map (measurable_pi_apply i) measurable_snd,
        ← Measure.map_map (measurable_pi_apply j) measurable_snd,
        Measure.map_snd_prod, measure_univ, one_smul,
        Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
    indep_pairs :=
      (iIndepFun_prod_infinitePi (MeasureTheory.volume[|boundedSquare s rMax])
        (powerLawMeasure rMin rMax)).comp
        (fun _ q ↦ (q.1, diskClosed 0 (clampRadius rMin rMax q.2)))
        (fun _ ↦ measurable_fst.prodMk (hm_disk.comp measurable_snd))
    indep_pos_shape := (indepFun_prod measurable_id measurable_id).comp measurable_id
      (measurable_pi_iff.mpr fun i ↦ hm_disk.comp (measurable_pi_apply i)) }

/-- Position sampling domain of `powerLawEnvironment` equals `boundedSquare s rMax`. -/
lemma powerLawEnvironment_boundSet (s rMin rMax : ℝ) (hs : 0 < s) (h0 : 0 < rMin)
    (hlt : rMin < rMax) :
    (powerLawEnvironment s rMin rMax hs h0 hlt).boundSet = boundedSquare s rMax := by
  rfl

/-- Ambient product probability measure of `powerLawEnvironment`. -/
lemma powerLawEnvironment_measure (s rMin rMax : ℝ) (hs : 0 < s) (h0 : 0 < rMin)
    (hlt : rMin < rMax) :
    (powerLawEnvironment s rMin rMax hs h0 hlt).measure =
      have _ : IsProbabilityMeasure (MeasureTheory.volume[|boundedSquare s rMax]) :=
        cond_isProbabilityMeasure_of_finite
          (by rw [volume_boundedSquare (by linarith)]; exact (ENNReal.ofReal_pos.mpr
            (sq_pos_of_pos (by linarith))).ne')
          (isBounded_boundedSquare s rMax).measure_lt_top.ne
      have _ : IsProbabilityMeasure (powerLawMeasure rMin rMax) :=
        isProbabilityMeasure_powerLawMeasure h0 hlt
      (Measure.infinitePi fun _ : ℕ ↦ MeasureTheory.volume[|boundedSquare s rMax]).prod
        (Measure.infinitePi fun _ : ℕ ↦ powerLawMeasure rMin rMax) := by
  rfl

/-- Coordinate projection for random leaf position in `powerLawEnvironment`. -/
lemma powerLawEnvironment_pos_apply (s rMin rMax : ℝ) (hs : 0 < s) (h0 : 0 < rMin)
    (hlt : rMin < rMax) (i : ℕ)
    (ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) :
    (powerLawEnvironment s rMin rMax hs h0 hlt).pos i ω = ω.1 i := by
  rfl

/-- Clamped closed-ball shape projection in `powerLawEnvironment`. -/
lemma powerLawEnvironment_shape_apply (s rMin rMax : ℝ) (hs : 0 < s) (h0 : 0 < rMin)
    (hlt : rMin < rMax) (i : ℕ)
    (ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) :
    (powerLawEnvironment s rMin rMax hs h0 hlt).shape i ω =
      ⟨Metric.closedBall 0 (max rMin (min rMax (ω.2 i))), Metric.isClosed_closedBall⟩ := by
  rfl

/-- Each shape `env.shape i` in `powerLawEnvironment` has exact law `powerLawShapeDist`. -/
lemma powerLawEnvironment_shape_hasLaw (s rMin rMax : ℝ) (hs : 0 < s) (h0 : 0 < rMin)
    (hlt : rMin < rMax) (i : ℕ) :
    HasLaw ((powerLawEnvironment s rMin rMax hs h0 hlt).shape i)
      (powerLawShapeDist rMin rMax)
      (powerLawEnvironment s rMin rMax hs h0 hlt).measure := by
  let env := powerLawEnvironment s rMin rMax hs h0 hlt
  have hprobB := boundedSquare_isProb hs (h0.trans hlt)
  have hprobR := isProbabilityMeasure_powerLawMeasure h0 hlt
  refine ⟨((isConnectedRandomClosedSet_iff.mp (env.shape_connected_closed i)).1.2).aemeasurable, ?_⟩
  have hm_disk := measurable_diskClosed_clamp rMin rMax h0 hlt
  change Measure.map ((fun r ↦ diskClosed 0 (clampRadius rMin rMax r)) ∘
      (Function.eval i ∘ Prod.snd)) env.measure = _
  rw [← Measure.map_map hm_disk ((measurable_pi_apply i).comp measurable_snd),
    ← Measure.map_map (measurable_pi_apply i) measurable_snd]
  change (((Measure.infinitePi _).prod (Measure.infinitePi fun _ ↦
      powerLawMeasure rMin rMax)).map Prod.snd |>.map (Function.eval i)).map _ = _
  rw [Measure.map_snd_prod, measure_univ, one_smul, Measure.infinitePi_map_eval]
  rfl

/-- `powerLawShapeDist` agrees with the pushforward of `powerLawMeasure` by unclamped centered
closed disks `r ↦ ⟨Metric.closedBall 0 r, Metric.isClosed_closedBall⟩`. -/
lemma powerLawShapeDist_eq_map_closedBall {rMin rMax : ℝ} (h0 : 0 < rMin) (hlt : rMin < rMax) :
    powerLawShapeDist rMin rMax =
      (powerLawMeasure rMin rMax).map
        (fun r ↦ (⟨Metric.closedBall 0 r, Metric.isClosed_closedBall⟩ :
          Closeds (EuclideanSpace ℝ (Fin 2)))) := by
  have _ := h0; have _ := hlt
  have hsub : {r | diskClosed 0 (clampRadius rMin rMax r) ≠
      (⟨Metric.closedBall 0 r, Metric.isClosed_closedBall⟩ :
        Closeds (EuclideanSpace ℝ (Fin 2)))} ⊆ (Set.Icc rMin rMax)ᶜ := fun r hr hmem ↦
    hr (by change diskClosed 0 (clampRadius rMin rMax r) = diskClosed 0 r
           rw [clampRadius_eq_self hmem.1 hmem.2])
  refine Measure.map_congr (ae_iff.mpr (measure_mono_null hsub ?_))
  rw [powerLawMeasure, withDensity_apply _ measurableSet_Icc.compl,
    setLIntegral_congr_fun measurableSet_Icc.compl fun r hr ↦ by
      rw [ENNReal.ofReal_eq_zero, powerLawDensity_of_notMem hr],
    lintegral_zero]

/-- Intended-domain non-vacuity (`dead_leaves_model.tex`): `powerLawEnvironment s rMin rMax`
almost surely covers `[0, s]^2`, so `IsDeadLeavesPartition` holds on `[0, s]^2`. -/
theorem powerLawEnvironment_isDeadLeavesPartition (s rMin rMax : ℝ) (hs : 0 < s)
    (h0 : 0 < rMin) (hlt : rMin < rMax) :
    IsDeadLeavesPartition (powerLawEnvironment s rMin rMax hs h0 hlt)
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc 0 s ∧ p 1 ∈ Set.Icc 0 s} := by
  let env := powerLawEnvironment s rMin rMax hs h0 hlt
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ∈ Set.Icc 0 s ∧ p 1 ∈ Set.Icc 0 s}
  have := env.isProb
  have hA_cpt : IsCompact A := Metric.isCompact_of_isClosed_isBounded
    ((isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)))
    ((isBounded_boundedSquare s rMax).subset fun p hp ↦ mem_boundedSquare_iff.mpr
      ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩)
  rcases hA_cpt.elim_finite_subcover (fun c : A ↦ Metric.ball c.1 (rMin / 2))
      (fun _ ↦ Metric.isOpen_ball) (fun x hx ↦ Set.mem_iUnion.mpr
        ⟨⟨x, hx⟩, Metric.mem_ball_self (by positivity)⟩) with ⟨t, ht_cov⟩
  have hpos_indep : iIndepFun env.pos env.measure :=
    env.indep_pairs.comp (fun _ p ↦ p.1) (fun _ ↦ measurable_fst)
  have hhit_c : ∀ c : A, ∀ᵐ ω ∂env.measure,
      ∃ i : ℕ, env.pos i ω ∈ Metric.ball c.1 (rMin / 2) := by
    intro c
    let U : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball c.1 (rMin / 2)
    have hq_eq : ∀ i : ℕ, env.measure (env.pos i ⁻¹' U) = env.measure (env.pos 0 ⁻¹' U) :=
      fun i ↦ by
        rw [← Measure.map_apply (env.pos_measurable i) Metric.isOpen_ball.measurableSet,
          ← Measure.map_apply (env.pos_measurable 0) Metric.isOpen_ball.measurableSet,
          (env.uniform_pos i).map_eq, (env.uniform_pos 0).map_eq]
    have hq_pos : 0 < env.measure (env.pos 0 ⁻¹' U) := by
      rw [← Measure.map_apply (env.pos_measurable 0) Metric.isOpen_ball.measurableSet,
        (env.uniform_pos 0).map_eq]
      exact boundedSquare_ball_pos (by positivity) (by linarith) c.2.1 c.2.2
    have hq_le : env.measure (env.pos 0 ⁻¹' U) ≤ 1 := prob_le_one
    have hcompl_eq : ∀ i : ℕ, env.measure (env.pos i ⁻¹' Uᶜ) =
        1 - env.measure (env.pos 0 ⁻¹' U) := fun i ↦ by
      rw [Set.preimage_compl,
        prob_compl_eq_one_sub (Metric.isOpen_ball.measurableSet.preimage (env.pos_measurable i)),
        hq_eq i]
    have hN : ∀ N : ℕ, env.measure (⋂ i ∈ Finset.range N, (env.pos i ⁻¹' U)ᶜ) =
        (1 - env.measure (env.pos 0 ⁻¹' U)) ^ N := fun N ↦ by
      change env.measure (⋂ i ∈ Finset.range N, env.pos i ⁻¹' Uᶜ) = _
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul.mp hpos_indep (Finset.range N)
        (sets := fun _ ↦ Uᶜ) (fun _ _ ↦ Metric.isOpen_ball.measurableSet.compl),
        Finset.prod_congr rfl fun i _ ↦ hcompl_eq i, Finset.prod_const, Finset.card_range]
    have hnull : env.measure (⋂ i : ℕ, (env.pos i ⁻¹' U)ᶜ) = 0 := by
      let q : ℝ := (env.measure (env.pos 0 ⁻¹' U)).toReal
      have hq_real_pos : 0 < q := ENNReal.toReal_pos hq_pos.ne' (measure_ne_top env.measure _)
      have hq_real_le : q ≤ 1 := by simpa [q] using ENNReal.toReal_mono ENNReal.one_ne_top hq_le
      have hbound : ∀ N : ℕ,
          (env.measure (⋂ i : ℕ, (env.pos i ⁻¹' U)ᶜ)).toReal ≤ (1 - q) ^ N := fun N ↦ by
        have hle_N : env.measure (⋂ i : ℕ, (env.pos i ⁻¹' U)ᶜ) ≤
            (1 - env.measure (env.pos 0 ⁻¹' U)) ^ N :=
          (measure_mono (Set.subset_iInter₂ fun i _ ↦ Set.iInter_subset _ i)).trans_eq (hN N)
        have htr := ENNReal.toReal_mono (ENNReal.pow_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top))
          hle_N
        rwa [ENNReal.toReal_pow, ENNReal.toReal_sub_of_le hq_le ENNReal.one_ne_top,
          ENNReal.toReal_one] at htr
      have heq0 : (env.measure (⋂ i : ℕ, (env.pos i ⁻¹' U)ᶜ)).toReal = 0 :=
        le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
          (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hq_real_le)
            (sub_lt_self 1 hq_real_pos))
          (Filter.Eventually.of_forall hbound)) ENNReal.toReal_nonneg
      exact ((ENNReal.toReal_eq_zero_iff _).mp heq0).resolve_right (measure_ne_top env.measure _)
    rw [ae_iff]; convert hnull using 2; ext ω; simp [U]
  refine isDeadLeavesPartition_iff_ae_isPartitionOf.mpr ?_
  filter_upwards [(ae_ball_iff t.countable_toSet).mpr fun c _ ↦ hhit_c c] with ω hω
  refine isPartitionOf_iff.mpr ⟨fun _ _ hij ↦ disjoint_visiblePart _ A hij, ?_⟩
  rw [iUnion_visiblePart, Set.inter_eq_right]
  intro x hx
  rcases Set.mem_iUnion₂.mp (ht_cov hx) with ⟨c, hct, hxc⟩
  rcases hω c hct with ⟨i, hic⟩
  have h1 := Metric.mem_ball.mp hxc
  have h2 := Metric.mem_ball.mp hic
  rw [dist_comm] at h2
  refine Set.mem_iUnion.mpr ⟨i, ?_⟩
  rw [DeadLeavesEnvironment.leaf_apply, SetLike.mem_coe, mem_translateCloseds_iff]
  change x - env.pos i ω ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2))
    (clampRadius rMin rMax (ω.2 i))
  rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
  exact ((dist_triangle _ c.1 _).trans_lt (by linarith)).le.trans (clampRadius_mem_Icc hlt.le _).1

/-- Non-trivial 2-pixel ordered partition witness on `powerLawEnvironment 1 (1/4) 2`
demonstrating nonzero `orderedLeafEvent` probability and strictly positive prior ratios. -/
theorem powerLawEnvironment_twoPixel_witness :
    let env := powerLawEnvironment 1 (1 / 4) 2 (by norm_num) (by norm_num) (by norm_num)
    let x₀ := EuclideanGeometry.planarPoint 0 0
    let x₁ := EuclideanGeometry.planarPoint 1 0
    let a : Finset (EuclideanSpace ℝ (Fin 2)) := {x₀, x₁}
    let v : Fin 2 → Finset (EuclideanSpace ℝ (Fin 2)) := ![{x₀}, {x₁}]
    IsOrderedFinpartition a v ∧
    v 0 ≠ v 1 ∧
    0 < (env.measure (orderedLeafEvent env.leaf a v)).toReal ∧
    ∀ i : Fin 2,
      0 < inclusionProb env i.1 (remainingPixels a v i) (v i) /
        (1 - inclusionProb env i.1 (remainingPixels a v i) ∅) := by
  intro env x₀ x₁ a v
  have hx01 : x₀ ≠ x₁ := fun h ↦ by
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h; simp [x₀, x₁] at this
  have hv : IsOrderedFinpartition a v := by
    refine isOrderedFinpartition_iff.mpr ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
    · fin_cases i <;> simp [v]
    · fin_cases i <;> fin_cases j <;>
        simp only [ne_eq, Fin.zero_eta, Fin.mk_one, not_true_eq_false] at hij
      · simp [Function.onFun, v, hx01]
      · simp [Function.onFun, v, hx01.symm]
    · ext x; simp [Fin.exists_fin_succ, v, a]
  have hpart := powerLawEnvironment_isDeadLeavesPartition 1 (1 / 4) 2
    (by norm_num) (by norm_num) (by norm_num)
  have haA : (a : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc 0 1 ∧ p 1 ∈ Set.Icc 0 1} := by
    intro p hp; simp only [Finset.mem_coe, a, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [x₀, x₁]
  let S_pos := Set.pi (({0, 1} : Finset ℕ) : Set ℕ)
    (fun i ↦ if i = 0 then Metric.ball x₀ (1 / 4) else Metric.ball x₁ (1 / 4))
  let S_rad := Set.pi (({0, 1} : Finset ℕ) : Set ℕ) (fun _ ↦ Set.Icc (1 / 4 : ℝ) (1 / 2))
  have hsub_ev : S_pos ×ˢ S_rad ⊆ orderedLeafEvent env.leaf a v := by
    rintro ⟨fp, fr⟩ ⟨hp, hr⟩
    have hp0 : fp 0 ∈ Metric.ball x₀ (1 / 4) := by simpa [S_pos] using hp 0 (by simp)
    have hp1 : fp 1 ∈ Metric.ball x₁ (1 / 4) := by simpa [S_pos] using hp 1 (by simp)
    have hr0 : fr 0 ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := by simpa [S_rad] using hr 0 (by simp)
    have hr1 : fr 1 ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := by simpa [S_rad] using hr 1 (by simp)
    have hcr0 := clampRadius_eq_self hr0.1 (hr0.2.trans (by norm_num : (1 / 2 : ℝ) ≤ 2))
    have hcr1 := clampRadius_eq_self hr1.1 (hr1.2.trans (by norm_num : (1 / 2 : ℝ) ≤ 2))
    have hx0_in_0 : x₀ ∈ (env.leaf 0 (fp, fr) : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [DeadLeavesEnvironment.leaf_apply, SetLike.mem_coe, mem_translateCloseds_iff]
      change x₀ - fp 0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2))
        (clampRadius (1 / 4) 2 (fr 0))
      rw [hcr0, Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm, dist_comm]
      exact (Metric.mem_ball.mp hp0).le.trans hr0.1
    have hx1_not_0 : x₁ ∉ (env.leaf 0 (fp, fr) : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [DeadLeavesEnvironment.leaf_apply, SetLike.mem_coe, mem_translateCloseds_iff]
      change x₁ - fp 0 ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2))
        (clampRadius (1 / 4) 2 (fr 0))
      rw [hcr0, Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm, not_le]
      have hd01 : dist x₀ x₁ = 1 := (sq_eq_sq₀ dist_nonneg zero_le_one).mp <| by
        rw [EuclideanGeometry.dist_sq_eq]; simp [x₀, x₁]
      have htri := dist_triangle_right x₀ x₁ (fp 0)
      have hlt0 := Metric.mem_ball.mp hp0
      rw [dist_comm] at hlt0; linarith [hr0.2]
    have hx1_in_1 : x₁ ∈ (env.leaf 1 (fp, fr) : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [DeadLeavesEnvironment.leaf_apply, SetLike.mem_coe, mem_translateCloseds_iff]
      change x₁ - fp 1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2))
        (clampRadius (1 / 4) 2 (fr 1))
      rw [hcr1, Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm, dist_comm]
      exact (Metric.mem_ball.mp hp1).le.trans hr1.1
    refine mem_orderedLeafEvent_iff.mpr ⟨fun x hx ↦ ?_, ![0, 1], fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · simp only [Finset.mem_coe, a, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Set.mem_iUnion.mpr ⟨0, hx0_in_0⟩
      · exact Set.mem_iUnion.mpr ⟨1, hx1_in_1⟩
    · fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · fin_cases i
      · ext x; simp only [Fin.zero_eta, Matrix.cons_val_zero, mem_visiblePart_iff, Finset.mem_coe,
          a, Finset.mem_insert, Finset.mem_singleton, v]
        exact ⟨fun ⟨hx0, _, hxa⟩ ↦ hxa.resolve_right fun h ↦ hx1_not_0 (h ▸ hx0),
          fun h ↦ ⟨h ▸ hx0_in_0, fun j hj ↦ False.elim (Nat.not_lt_zero j hj), Or.inl h⟩⟩
      · ext x; simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          mem_visiblePart_iff, Finset.mem_coe, a, Finset.mem_insert, Finset.mem_singleton, v]
        exact ⟨fun ⟨hx1, hocc, hxa⟩ ↦ hxa.resolve_left fun h ↦ hocc 0 zero_lt_one (h ▸ hx0_in_0),
          fun h ↦ ⟨h ▸ hx1_in_1, fun j hj ↦ (Nat.lt_one_iff.mp hj) ▸ (h ▸ hx1_not_0), Or.inr h⟩⟩
  have hprobB := boundedSquare_isProb zero_lt_one (by norm_num : (0 : ℝ) < 2)
  have hprobR := isProbabilityMeasure_powerLawMeasure
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 2)
  have hI_pos : 0 < powerLawMeasure (1 / 4) 2 (Set.Icc (1 / 4 : ℝ) (1 / 2)) := by
    rw [powerLawMeasure, withDensity_apply _ measurableSet_Icc]
    let c₀ : ℝ := (2 / ((1 / 4 : ℝ)⁻¹ ^ 2 - (2 : ℝ)⁻¹ ^ 2)) * (1 / 2 : ℝ) ^ (-3 : ℤ)
    have hle_dens : ENNReal.ofReal c₀ * volume (Set.Icc (1 / 4 : ℝ) (1 / 2)) ≤
        ∫⁻ r in Set.Icc (1 / 4 : ℝ) (1 / 2), ENNReal.ofReal (powerLawDensity (1 / 4) 2 r) := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono' measurableSet_Icc fun r hr ↦ ENNReal.ofReal_le_ofReal ?_
      rw [powerLawDensity_of_mem ⟨hr.1, hr.2.trans (by norm_num)⟩]
      have hz : (1 / 2 : ℝ) ^ (-3 : ℤ) ≤ r ^ (-3 : ℤ) := by
        rw [show (-3 : ℤ) = -(3 : ℕ) by rfl, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        exact inv_anti₀ (pow_pos (by linarith [hr.1]) 3)
          (pow_le_pow_left₀ (by linarith [hr.1]) hr.2 3)
      exact mul_le_mul_of_nonneg_left hz (by norm_num)
    refine lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num [c₀])).ne' ?_)
      hle_dens
    rw [Real.volume_Icc]; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hpos_prod : 0 < env.measure (S_pos ×ˢ S_rad) := by
    change 0 < ((Measure.infinitePi fun _ ↦ MeasureTheory.volume[|boundedSquare 1 2]).prod
      (Measure.infinitePi fun _ ↦ powerLawMeasure (1 / 4) 2)) (S_pos ×ˢ S_rad)
    rw [Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ ↦ by
        split_ifs <;> exact Metric.isOpen_ball.measurableSet),
      Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_Icc)]
    have h01 : (0 : ℕ) ≠ 1 := by decide
    have hx0A := haA (by simp [a] : x₀ ∈ (a : Set _))
    have hx1A := haA (by simp [a] : x₁ ∈ (a : Set _))
    have hsr :
        0 < ∏ i ∈ ({0, 1} : Finset ℕ), powerLawMeasure (1 / 4) 2 (Set.Icc (1 / 4) (1 / 2)) := by
      rw [Finset.prod_pair h01]; exact ENNReal.mul_pos hI_pos.ne' hI_pos.ne'
    refine ENNReal.mul_pos ?_ hsr.ne'
    rw [Finset.prod_pair h01]
    exact (ENNReal.mul_pos
      (boundedSquare_ball_pos (by norm_num) (by norm_num) hx0A.1 hx0A.2).ne'
      (boundedSquare_ball_pos (by norm_num) (by norm_num) hx1A.1 hx1A.2).ne').ne'
  have hev_toReal : 0 < (env.measure (orderedLeafEvent env.leaf a v)).toReal :=
    ENNReal.toReal_pos (lt_of_lt_of_le hpos_prod (measure_mono hsub_ev)).ne'
      (by have := env.isProb; exact measure_ne_top env.measure _)
  have hdecomp := orderedPrior_eq_prod_toReal env hpart haA hv
  refine ⟨hv, fun h ↦ hx01 (Finset.singleton_injective (by simpa [v] using h)),
    hev_toReal, fun i ↦ ?_⟩
  by_contra hle; push Not at hle
  have hzero_i : inclusionProb env i.1 (remainingPixels a v i) (v i) /
      (1 - inclusionProb env i.1 (remainingPixels a v i) ∅) = 0 :=
    le_antisymm hle (div_nonneg (inclusionProb_mem_Icc env i.1 _ _).1
      (sub_nonneg.mpr (inclusionProb_mem_Icc env i.1 _ _).2))
  have hprod_zero := Finset.prod_eq_zero (f := fun j : Fin 2 ↦
    inclusionProb env j.1 (remainingPixels a v j) (v j) /
      (1 - inclusionProb env j.1 (remainingPixels a v j) ∅)) (Finset.mem_univ i) hzero_i
  have hdecomp' : (env.measure (orderedLeafEvent env.leaf a v)).toReal =
      ∏ j : Fin 2, inclusionProb env j.1 (remainingPixels a v j) (v j) /
        (1 - inclusionProb env j.1 (remainingPixels a v j) ∅) := by
    rw [hdecomp]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [inclusionProb_def, toReal_leafHitNonempty_eq_one_sub]
  rw [hprod_zero] at hdecomp'
  linarith

end NonVacuityWitness

/-! ### Endogenous posterior factorization and repaired ideal observer loop (`alg:io`) -/

section PosteriorAndIdealObserver

/-- First covering leaf index `μ_ω(x)` generated by a `DeadLeavesEnvironment` on `a`
(`dead_leaves_model.tex:222-227`, Definition 4). -/
@[expose] noncomputable def generatedLeafIndex {Ω : Type*} [MeasurableSpace Ω]
    (env : DeadLeavesEnvironment Ω) (a : Finset (EuclideanSpace ℝ (Fin 2)))
    (x : a) (ω : Ω) : ℕ := by
  classical
  exact if h : ∃ m : ℕ, x.1 ∈ (env.leaf m ω : Set (EuclideanSpace ℝ (Fin 2))) then
    Nat.find h else 0

/-- If `x` lies in the `m`-th visible part of `env.leaf`, then `generatedLeafIndex` equals `m`. -/
lemma generatedLeafIndex_eq_of_mem_visiblePart {Ω : Type*} [MeasurableSpace Ω]
    (env : DeadLeavesEnvironment Ω) {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {x : a} {ω : Ω} {m : ℕ}
    (hx : x.1 ∈ visiblePart (fun j ↦ (env.leaf j ω : Set (EuclideanSpace ℝ (Fin 2))))
      (a : Set (EuclideanSpace ℝ (Fin 2))) m) :
    generatedLeafIndex env a x ω = m := by
  classical
  obtain ⟨hxm, hx_not, -⟩ := mem_visiblePart_iff.mp hx
  have hex : ∃ k : ℕ, x.1 ∈ (env.leaf k ω : Set (EuclideanSpace ℝ (Fin 2))) := ⟨m, hxm⟩
  change (if h : ∃ k : ℕ, x.1 ∈ (env.leaf k ω : Set (EuclideanSpace ℝ (Fin 2))) then
    Nat.find h else 0) = m
  rw [dite_eq_left hex]
  exact (Nat.find_eq_iff hex).mpr ⟨hxm, fun j hj ↦ hx_not j hj⟩

/-- Endogenous dead leaves image `S_x = C_{μ_ω(x)} + T_x`
(Definition 5, `dead_leaves_model.tex:296-304`). -/
@[expose] noncomputable def generatedDeadLeavesImage {Ω E : Type*} [MeasurableSpace Ω] [Add E]
    (env : DeadLeavesEnvironment Ω) (a : Finset (EuclideanSpace ℝ (Fin 2)))
    (C : ℕ → Ω → E) (T : a → Ω → E) (x : a) (ω : Ω) : E :=
  C (generatedLeafIndex env a x ω) ω + T x ω

lemma generatedDeadLeavesImage_apply {Ω E : Type*} [MeasurableSpace Ω] [Add E]
    (env : DeadLeavesEnvironment Ω) (a : Finset (EuclideanSpace ℝ (Fin 2)))
    (C : ℕ → Ω → E) (T : a → Ω → E) (x : a) (ω : Ω) :
    generatedDeadLeavesImage env a C T x ω = C (generatedLeafIndex env a x ω) ω + T x ω := rfl

private lemma measurable_leaf_gl {Ω : Type*} [MeasurableSpace Ω]
    (env : DeadLeavesEnvironment Ω) (j : ℕ) : Measurable (env.leaf j) :=
  (isConnectedRandomClosedSet_iff.mp (env.isConnectedRandomClosedSet_leaf j)).1.2

/-- Measurability of `generatedLeafIndex env a x` (`dead_leaves_model.tex`). -/
lemma measurable_generatedLeafIndex {Ω : Type*} [MeasurableSpace Ω]
    (env : DeadLeavesEnvironment Ω) (a : Finset (EuclideanSpace ℝ (Fin 2))) (x : a) :
    Measurable (generatedLeafIndex env a x) := by
  classical
  refine measurable_to_countable' fun m ↦ ?_
  let hit : ℕ → Set Ω := fun j ↦ env.leaf j ⁻¹' {L : Closeds (EuclideanSpace ℝ (Fin 2)) |
    x.1 ∈ (L : Set (EuclideanSpace ℝ (Fin 2)))}
  have hhit_meas : ∀ j, MeasurableSet (hit j) := fun j ↦
    (measurableSet_mem_closeds x.1).preimage (measurable_leaf_gl env j)
  rcases m with _ | k
  · have heq : generatedLeafIndex env a x ⁻¹' {0} = hit 0 ∪ ⋂ j : ℕ, (hit j)ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iInter,
        Set.mem_compl_iff, generatedLeafIndex]
      split_ifs with hex
      · rw [Nat.find_eq_zero]
        exact ⟨fun h0 ↦ Or.inl h0, fun h ↦ h.elim id fun hn ↦
          False.elim (let ⟨j, hj⟩ := hex; hn j hj)⟩
      · exact iff_of_true rfl (Or.inr fun j hj ↦ hex ⟨j, hj⟩)
    rw [heq]
    exact (hhit_meas 0).union (MeasurableSet.iInter fun j ↦ (hhit_meas j).compl)
  · have heq : generatedLeafIndex env a x ⁻¹' {k + 1} =
        hit (k + 1) ∩ ⋂ j ∈ Finset.range (k + 1), (hit j)ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_range, Set.mem_compl_iff, generatedLeafIndex]
      split_ifs with hex
      · rw [Nat.find_eq_iff]; rfl
      · simp only [false_iff, not_and]; exact fun h ↦ False.elim (hex ⟨k + 1, h⟩)
    rw [heq]
    exact (hhit_meas (k + 1)).inter
      (Finset.measurableSet_biInter _ fun j _ ↦ (hhit_meas j).compl)

lemma measurableSet_generatedDeadLeavesImage_eq {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSingletonClass E] [Add E] [MeasurableAdd₂ E]
    (env : DeadLeavesEnvironment Ω) (a : Finset (EuclideanSpace ℝ (Fin 2)))
    {C : ℕ → Ω → E} {T : a → Ω → E} (hCm : ∀ m, Measurable (C m))
    (hTm : ∀ x, Measurable (T x)) (s : a → E) :
    MeasurableSet {ω | ∀ x : a, generatedDeadLeavesImage env a C T x ω = s x} := by
  have heq : {ω | ∀ x : a, generatedDeadLeavesImage env a C T x ω = s x} =
      ⋂ x : a, ⋃ m : ℕ, (generatedLeafIndex env a x ⁻¹' {m}) ∩
        {ω | C m ω + T x ω = s x} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_singleton_iff, generatedDeadLeavesImage_apply]
    exact ⟨fun h x ↦ ⟨generatedLeafIndex env a x ω, rfl, h x⟩,
      fun h x ↦ by rcases h x with ⟨m, rfl, hm⟩; exact hm⟩
  rw [heq]
  exact MeasurableSet.iInter fun x ↦ MeasurableSet.iUnion fun m ↦
    ((measurable_generatedLeafIndex env a x) (MeasurableSet.singleton m)).inter
      (((hCm m).add (hTm x)) (MeasurableSet.singleton (s x)))

private lemma measurableSet_visiblePart_eq_gl (a w : Finset (EuclideanSpace ℝ (Fin 2)))
    (hwa : w ⊆ a) (m : ℕ) :
    MeasurableSet {c : ℕ → Closeds (EuclideanSpace ℝ (Fin 2)) |
      visiblePart (fun j ↦ (c j : Set (EuclideanSpace ℝ (Fin 2))))
        (a : Set (EuclideanSpace ℝ (Fin 2))) m = (w : Set (EuclideanSpace ℝ (Fin 2)))} := by
  let memX : EuclideanSpace ℝ (Fin 2) → Set (ℕ → Closeds (EuclideanSpace ℝ (Fin 2))) :=
    fun x ↦ (Function.eval m ⁻¹' {C : Closeds (EuclideanSpace ℝ (Fin 2)) | x ∈ (C : Set _)}) ∩
      ⋂ j ∈ Finset.range m, (Function.eval j ⁻¹' {C : Closeds (EuclideanSpace ℝ (Fin 2)) |
        x ∈ (C : Set _)})ᶜ
  have hm_memX : ∀ x, MeasurableSet (memX x) := fun x ↦
    ((measurableSet_mem_closeds x).preimage (measurable_pi_apply m)).inter
      (Finset.measurableSet_biInter _ fun j _ ↦
        ((measurableSet_mem_closeds x).preimage (measurable_pi_apply j)).compl)
  have heq : {c : ℕ → Closeds (EuclideanSpace ℝ (Fin 2)) |
        visiblePart (fun j ↦ (c j : Set (EuclideanSpace ℝ (Fin 2))))
          (a : Set (EuclideanSpace ℝ (Fin 2))) m = (w : Set (EuclideanSpace ℝ (Fin 2)))} =
      (⋂ x ∈ w, memX x) ∩ (⋂ x ∈ a \ w, (memX x)ᶜ) := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
      Finset.mem_sdiff, memX, Set.mem_preimage, Finset.mem_range]
    constructor
    · intro h
      refine ⟨fun x hxw ↦ ?_, fun x ⟨hxa, hxw⟩ hxmem ↦ hxw ?_⟩
      · have hx := (Set.ext_iff.mp h x).mpr hxw
        exact ⟨(mem_visiblePart_iff.mp hx).1, fun j hj ↦ (mem_visiblePart_iff.mp hx).2.1 j hj⟩
      · exact (Set.ext_iff.mp h x).mp (mem_visiblePart_iff.mpr ⟨hxmem.1, hxmem.2, hxa⟩)
    · rintro ⟨hw, haw⟩; ext x; simp only [mem_visiblePart_iff, Finset.mem_coe]
      exact ⟨fun ⟨hxm, hocc, hxa⟩ ↦ by_contra fun hxw ↦ haw x ⟨hxa, hxw⟩ ⟨hxm, hocc⟩,
        fun hxw ↦ ⟨(hw x hxw).1, (hw x hxw).2, hwa hxw⟩⟩
  rw [heq]
  exact (Finset.measurableSet_biInter _ fun x _ ↦ hm_memX x).inter
    (Finset.measurableSet_biInter _ fun x _ ↦ (hm_memX x).compl)

private lemma isPartitionOf_of_isOrderedFinpartition_pio {α : Type*} [DecidableEq α]
    {a : Finset α} {n : ℕ} {v : Fin n → Finset α} (hv : IsOrderedFinpartition a v) :
    IsPartitionOf (fun i : Fin n ↦ (v i : Set α)) (a : Set α) := by
  have hv' := isOrderedFinpartition_iff.mp hv
  refine isPartitionOf_iff.mpr ⟨fun _ _ hij ↦ Finset.disjoint_coe.mpr (hv'.2.1 hij), ?_⟩
  ext x; simp only [mem_iUnion, Finset.mem_coe]
  rw [← hv'.2.2, Finset.mem_biUnion]
  exact ⟨fun ⟨i, hx⟩ ↦ ⟨i, Finset.mem_univ i, hx⟩, fun ⟨i, _, hx⟩ ↦ ⟨i, hx⟩⟩

private lemma orderedJoint_eq_mul {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [Fintype E] [MeasurableSingletonClass E]
    [AddCommGroup E] [MeasurableAdd₂ E]
    (env : DeadLeavesEnvironment Ω) {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {n : ℕ} {v : Fin n → Finset (EuclideanSpace ℝ (Fin 2))} (hv : IsOrderedFinpartition a v)
    {C : ℕ → Ω → E} {T : a → Ω → E} (hCm : ∀ m, Measurable (C m))
    (hTm : ∀ x, Measurable (T x)) (hC_ind : iIndepFun C env.measure)
    (hT_ind : iIndepFun T env.measure)
    (hL_CT : IndepFun (fun ω m ↦ env.leaf m ω) (fun ω ↦ (fun m ↦ C m ω, fun x ↦ T x ω))
      env.measure)
    (hCT_ind : IndepFun (fun ω m ↦ C m ω) (fun ω x ↦ T x ω) env.measure)
    {p_c p_t : E → ℝ} (hp_c : ∀ m c, (env.measure (C m ⁻¹' {c})).toReal = p_c c)
    (hp_t : ∀ x t, (env.measure (T x ⁻¹' {t})).toReal = p_t t) (s : a → E) :
    (env.measure (orderedLeafEvent env.leaf a v ∩
        {ω | ∀ x : a, generatedDeadLeavesImage env a C T x ω = s x})).toReal =
      (env.measure (orderedLeafEvent env.leaf a v)).toReal *
        ∏ i : Fin n, ∑ c : E,
          p_c c * ∏ x : v i, p_t (s ⟨x.1, hv.subset i x.2⟩ - c) := by
  classical
  have := env.isProb
  let K := {k : Fin n → ℕ // StrictMono k}
  let R : K → Set (ℕ → Closeds (EuclideanSpace ℝ (Fin 2))) := fun k ↦
    {c | (a : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ⋃ m, (c m : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ∀ i : Fin n, visiblePart (fun m ↦ (c m : Set (EuclideanSpace ℝ (Fin 2))))
        (a : Set (EuclideanSpace ℝ (Fin 2))) (k.1 i) = (v i : Set (EuclideanSpace ℝ (Fin 2)))}
  let E_k : K → Set Ω := fun k ↦ (fun ω m ↦ env.leaf m ω) ⁻¹' R k
  let obs : Set Ω := {ω | ∀ x : a, generatedDeadLeavesImage env a C T x ω = s x}
  have hR_meas : ∀ k : K, MeasurableSet (R k) := fun k ↦ by
    have hcov_eq : {c : ℕ → Closeds (EuclideanSpace ℝ (Fin 2)) |
          (a : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ⋃ m, (c m : Set (EuclideanSpace ℝ (Fin 2)))} =
        ⋂ x ∈ a, ⋃ m, Function.eval m ⁻¹' {C : Closeds (EuclideanSpace ℝ (Fin 2)) |
          x ∈ (C : Set _)} := by ext c; simp [Set.subset_def]
    have hR_eq : R k = {c | (a : Set (EuclideanSpace ℝ (Fin 2))) ⊆
          ⋃ m, (c m : Set (EuclideanSpace ℝ (Fin 2)))} ∩
        ⋂ i : Fin n, {c | visiblePart (fun m ↦ (c m : Set (EuclideanSpace ℝ (Fin 2))))
          (a : Set (EuclideanSpace ℝ (Fin 2))) (k.1 i) = (v i : Set _)} := by
      ext c; simp [R]
    rw [hR_eq, hcov_eq]
    exact (Finset.measurableSet_biInter _ fun x _ ↦ MeasurableSet.iUnion fun m ↦
      (measurableSet_mem_closeds x).preimage (measurable_pi_apply m)).inter
      (MeasurableSet.iInter fun i ↦ measurableSet_visiblePart_eq_gl a (v i) (hv.subset i) (k.1 i))
  have hEk_meas : ∀ k : K, MeasurableSet (E_k k) := fun k ↦
    (hR_meas k).preimage (measurable_pi_iff.mpr (measurable_leaf_gl env))
  have hobs_meas := measurableSet_generatedDeadLeavesImage_eq env a hCm hTm s
  have hdisj : Pairwise (Function.onFun Disjoint E_k) := fun k₁ k₂ hne ↦ by
    change Disjoint (E_k k₁) (E_k k₂); rw [Set.disjoint_left]; intro ω h1 h2; apply hne; ext i
    rcases (isOrderedFinpartition_iff.mp hv).1 i with ⟨x, hxi⟩
    let s_leaf : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun m ↦ (env.leaf m ω : Set _)
    have hx1 : x ∈ visiblePart s_leaf (a : Set _) (k₁.1 i) := by rw [h1.2 i]; exact hxi
    have hx2 : x ∈ visiblePart s_leaf (a : Set _) (k₂.1 i) := by rw [h2.2 i]; exact hxi
    by_contra hki
    exact Set.disjoint_left.mp (disjoint_visiblePart s_leaf (a : Set _) hki) hx1 hx2
  have hunion : orderedLeafEvent env.leaf a v = ⋃ k : K, E_k k := by
    ext ω
    simp only [mem_orderedLeafEvent_iff, Set.mem_iUnion, E_k, Set.mem_preimage, R,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨hcov, k, hk, hvis⟩ ↦ ⟨⟨k, hk⟩, hcov, hvis⟩,
      fun ⟨⟨k, hk⟩, hcov, hvis⟩ ↦ ⟨hcov, k, hk, hvis⟩⟩
  let μ_v : a → Fin n :=
    fun x ↦ membershipFun (isPartitionOf_of_isOrderedFinpartition_pio hv) ⟨x.1, x.2⟩
  have hμ_v : ∀ x : a, ∀ i : Fin n, μ_v x = i ↔ x.1 ∈ v i := fun x i ↦
    membershipFun_eq_iff (isPartitionOf_of_isOrderedFinpartition_pio hv) ⟨x.1, x.2⟩ i
  let L_val : ℝ := ∏ i : Fin n, ∑ c : E, p_c c * ∏ x : v i, p_t (s ⟨x.1, hv.subset i x.2⟩ - c)
  have hstep : ∀ k : K, env.measure (E_k k ∩ obs) = env.measure (E_k k) * ENNReal.ofReal L_val := by
    intro k
    let S_k : Set ((ℕ → E) × (a → E)) := {p | ∀ x : a, p.1 (k.1 (μ_v x)) + p.2 x = s x}
    have hSk_meas : MeasurableSet S_k := by
      have hSk_eq : S_k = ⋂ x : a, ((fun p : (ℕ → E) × (a → E) ↦ p.1 (k.1 (μ_v x)) + p.2 x) ⁻¹'
          {s x}) := by ext p; simp [S_k]
      rw [hSk_eq]
      exact MeasurableSet.iInter fun x ↦
        (((measurable_pi_apply (k.1 (μ_v x))).comp measurable_fst).add
          ((measurable_pi_apply x).comp measurable_snd)) (MeasurableSet.singleton (s x))
    let obs_k : Set Ω := (fun ω ↦ (fun m ↦ C m ω, fun x ↦ T x ω)) ⁻¹' S_k
    have hinter_eq : E_k k ∩ obs = E_k k ∩ obs_k := by
      ext ω
      simp only [Set.mem_inter_iff, obs, obs_k, Set.mem_preimage, S_k, Set.mem_ofPred_eq,
        generatedDeadLeavesImage_apply]
      have hid : ∀ hk : ω ∈ E_k k, ∀ x : a, generatedLeafIndex env a x ω = k.1 (μ_v x) :=
        fun hk x ↦ generatedLeafIndex_eq_of_mem_visiblePart env
          (hk.2 (μ_v x) ▸ (hμ_v x (μ_v x)).mp rfl)
      exact ⟨fun ⟨hk, hω⟩ ↦ ⟨hk, fun x ↦ hid hk x ▸ hω x⟩,
        fun ⟨hk, hω⟩ ↦ ⟨hk, fun x ↦ (hid hk x).symm ▸ hω x⟩⟩
    rw [hinter_eq, (indepFun_iff_measure_inter_preimage_eq_mul.mp hL_CT) (R k) S_k (hR_meas k)
      hSk_meas]
    congr 1
    have hCkT : IndepFun (fun ω i ↦ C (k.1 i) ω) (fun ω x ↦ T x ω) env.measure :=
      hCT_ind.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (k.1 i)) measurable_id
    have hlik := likelihood_discrete_eq_prod hv hμ_v (fun i ↦ hCm (k.1 i)) hTm
      (hC_ind.precomp k.2.injective) hT_ind hCkT (fun i c ↦ hp_c (k.1 i) c) hp_t s
    change (env.measure {ω | ∀ x : a,
      deadLeavesImage μ_v (fun i ω ↦ C (k.1 i) ω) T x ω = s x}).toReal = L_val at hlik
    have hpre_eq : ((fun ω ↦ (fun m ↦ C m ω, fun x ↦ T x ω)) ⁻¹' S_k) =
        {ω | ∀ x : a, deadLeavesImage μ_v (fun i ω ↦ C (k.1 i) ω) T x ω = s x} := by
      ext ω; simp [S_k, deadLeavesImage_apply]
    rw [hpre_eq, ← hlik, ENNReal.ofReal_toReal (measure_ne_top env.measure _)]
  have hinter_union : orderedLeafEvent env.leaf a v ∩ obs = ⋃ k : K, (E_k k ∩ obs) := by
    rw [hunion, Set.iUnion_inter]
  have hmeas_eq : env.measure (orderedLeafEvent env.leaf a v ∩ obs) =
      env.measure (orderedLeafEvent env.leaf a v) * ENNReal.ofReal L_val := by
    rw [hinter_union, measure_iUnion (fun _ _ hne ↦
      (hdisj hne).mono Set.inter_subset_left Set.inter_subset_left)
      (fun k ↦ (hEk_meas k).inter hobs_meas),
      tsum_congr hstep, ENNReal.tsum_mul_right, ← measure_iUnion hdisj hEk_meas, ← hunion]
  have hL_nn : 0 ≤ L_val := Finset.prod_nonneg fun i _ ↦ Finset.sum_nonneg fun c _ ↦ mul_nonneg
    (hp_c 0 c ▸ ENNReal.toReal_nonneg)
    (Finset.prod_nonneg fun x _ ↦ hp_t ⟨x.1, hv.subset i x.2⟩ _ ▸ ENNReal.toReal_nonneg)
  rw [hmeas_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal hL_nn]

/-- Repaired ordered posterior factorization (`posterior.tex:32-33`): uses `remainingPixels a v i`
in both numerator and denominator of each prior factor (`a_{∖ i-1}`, fixing `a_{∖ i}`). -/
theorem orderedPosterior_eq_prod {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [Fintype E] [MeasurableSingletonClass E]
    [AddCommGroup E] [MeasurableAdd₂ E]
    (env : DeadLeavesEnvironment Ω) {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hpart : IsDeadLeavesPartition env A) {a : Finset (EuclideanSpace ℝ (Fin 2))}
    (haA : (a : Set (EuclideanSpace ℝ (Fin 2))) ⊆ A) {n : ℕ}
    {v : Fin n → Finset (EuclideanSpace ℝ (Fin 2))} (hv : IsOrderedFinpartition a v)
    {C : ℕ → Ω → E} {T : a → Ω → E} (hCm : ∀ m, Measurable (C m))
    (hTm : ∀ x, Measurable (T x)) (hC_ind : iIndepFun C env.measure)
    (hT_ind : iIndepFun T env.measure)
    (hL_CT : IndepFun (fun ω m ↦ env.leaf m ω) (fun ω ↦ (fun m ↦ C m ω, fun x ↦ T x ω))
      env.measure)
    (hCT_ind : IndepFun (fun ω m ↦ C m ω) (fun ω x ↦ T x ω) env.measure)
    {p_c p_t : E → ℝ} (hp_c : ∀ m c, (env.measure (C m ⁻¹' {c})).toReal = p_c c)
    (hp_t : ∀ x t, (env.measure (T x ⁻¹' {t})).toReal = p_t t) (s : a → E) :
    (env.measure[orderedLeafEvent env.leaf a v |
        {ω | ∀ x : a, generatedDeadLeavesImage env a C T x ω = s x}]).toReal =
      (∏ i : Fin n,
          (∑ c : E, p_c c * ∏ x : v i, p_t (s ⟨x.1, hv.subset i x.2⟩ - c)) *
          ((env.measure (leafHitEq env.leaf i.1 (remainingPixels a v i) (v i))).toReal /
            (env.measure (leafHitNonempty env.leaf i.1 (remainingPixels a v i))).toReal)) /
        (env.measure {ω | ∀ x : a, generatedDeadLeavesImage env a C T x ω = s x}).toReal := by
  have := env.isProb
  let obs : Set Ω := {ω | ∀ x : a, generatedDeadLeavesImage env a C T x ω = s x}
  have hobs : MeasurableSet obs := measurableSet_generatedDeadLeavesImage_eq env a hCm hTm s
  rw [cond_apply hobs, Set.inter_comm, ENNReal.toReal_mul, ENNReal.toReal_inv,
    orderedJoint_eq_mul env hv hCm hTm hC_ind hT_ind hL_CT hCT_ind hp_c hp_t s,
    orderedPrior_eq_prod_toReal env hpart haA hv, ← Finset.prod_mul_distrib,
    div_eq_inv_mul]
  simp_rw [mul_comm (∑ c : E, _)]
  rfl

/-- Unordered posterior factorization (`posterior.tex:27`) on the endogenous joint space. -/
theorem unorderedPosterior_eq_prod {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [Fintype E] [MeasurableSingletonClass E]
    [AddCommGroup E] [MeasurableAdd₂ E]
    (env : DeadLeavesEnvironment Ω) {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hpart : IsDeadLeavesPartition env A) {a : Finset (EuclideanSpace ℝ (Fin 2))}
    (haA : (a : Set (EuclideanSpace ℝ (Fin 2))) ⊆ A) (Part : Finpartition a)
    {C : ℕ → Ω → E} {T : a → Ω → E} (hCm : ∀ m, Measurable (C m))
    (hTm : ∀ x, Measurable (T x)) (hC_ind : iIndepFun C env.measure)
    (hT_ind : iIndepFun T env.measure)
    (hL_CT : IndepFun (fun ω m ↦ env.leaf m ω) (fun ω ↦ (fun m ↦ C m ω, fun x ↦ T x ω))
      env.measure)
    (hCT_ind : IndepFun (fun ω m ↦ C m ω) (fun ω x ↦ T x ω) env.measure)
    {p_c p_t : E → ℝ} (hp_c : ∀ m c, (env.measure (C m ⁻¹' {c})).toReal = p_c c)
    (hp_t : ∀ x t, (env.measure (T x ⁻¹' {t})).toReal = p_t t) (s : a → E) :
    (env.measure[unorderedLeafEvent env.leaf a Part |
        {ω | ∀ x : a, generatedDeadLeavesImage env a C T x ω = s x}]).toReal =
      ((∏ u : Part.parts, ∑ c : E, p_c c *
            ∏ x : ↥(u : Finset (EuclideanSpace ℝ (Fin 2))),
              p_t (s ⟨x.1, Part.le (Finset.mem_coe.mp u.2) x.2⟩ - c)) *
          (∑ σ : Equiv.Perm (Fin Part.parts.card), ∏ i : Fin Part.parts.card,
            (env.measure (leafHitEq env.leaf i.1
              (remainingPixels a (fun j ↦ (Part.parts.equivFin.symm (σ j)).1) i)
              (Part.parts.equivFin.symm (σ i)).1)).toReal /
              (env.measure (leafHitNonempty env.leaf i.1
                (remainingPixels a (fun j ↦ (Part.parts.equivFin.symm (σ j)).1) i))).toReal)) /
        (env.measure {ω | ∀ x : a, generatedDeadLeavesImage env a C T x ω = s x}).toReal := by
  have := env.isProb
  let obs : Set Ω := {ω | ∀ x : a, generatedDeadLeavesImage env a C T x ω = s x}
  let e : Fin Part.parts.card ≃ Part.parts := Part.parts.equivFin.symm
  let likVal : ℝ := ∏ u : Part.parts, ∑ c : E, p_c c *
    ∏ x : ↥(u : Finset (EuclideanSpace ℝ (Fin 2))),
      p_t (s ⟨x.1, Part.le (Finset.mem_coe.mp u.2) x.2⟩ - c)
  have hobs : MeasurableSet obs := measurableSet_generatedDeadLeavesImage_eq env a hCm hTm s
  have hdisj : Pairwise (Function.onFun Disjoint fun σ : Equiv.Perm (Fin Part.parts.card) ↦
      orderedLeafEvent env.leaf a (fun i ↦ (e (σ i)).1) ∩ obs) := fun σ₁ σ₂ hne ↦
    (pairwise_disjoint_orderedLeafEvent_perm env.leaf a Part e hne).mono
      Set.inter_subset_left Set.inter_subset_left
  have hinter : unorderedLeafEvent env.leaf a Part ∩ obs =
      ⋃ σ : Equiv.Perm (Fin Part.parts.card),
        orderedLeafEvent env.leaf a (fun i ↦ (e (σ i)).1) ∩ obs := by
    rw [unorderedLeafEvent_eq_iUnion env.leaf a Part e, Set.iUnion_inter]
  have hmeas_ev : ∀ σ : Equiv.Perm (Fin Part.parts.card),
      MeasurableSet (orderedLeafEvent env.leaf a (fun i ↦ (e (σ i)).1) ∩ obs) := fun σ ↦
    (measurableSet_orderedLeafEvent (measurable_leaf_gl env) a _).inter hobs
  have hlik_eq : ∀ σ : Equiv.Perm (Fin Part.parts.card),
      (∏ i : Fin Part.parts.card, ∑ c : E, p_c c *
          ∏ x : (e (σ i)).1,
            p_t (s ⟨x.1, (isOrderedFinpartition_of_finpartition Part e σ).subset i x.2⟩ - c)) =
        likVal := fun σ ↦ Fintype.prod_equiv (σ.trans e) _ _ fun _ ↦ rfl
  have hjoint : (env.measure (unorderedLeafEvent env.leaf a Part ∩ obs)).toReal =
      likVal * (env.measure (unorderedLeafEvent env.leaf a Part)).toReal := by
    rw [hinter, measure_iUnion hdisj hmeas_ev, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top env.measure _)]
    have hterm : ∀ σ : Equiv.Perm (Fin Part.parts.card),
        (env.measure (orderedLeafEvent env.leaf a (fun i ↦ (e (σ i)).1) ∩ obs)).toReal =
          (env.measure (orderedLeafEvent env.leaf a (fun i ↦ (e (σ i)).1))).toReal *
            likVal := fun σ ↦ by
      rw [orderedJoint_eq_mul env (isOrderedFinpartition_of_finpartition Part e σ)
          hCm hTm hC_ind hT_ind hL_CT hCT_ind hp_c hp_t s, hlik_eq σ]
    simp_rw [hterm, ← Finset.sum_mul, mul_comm _ likVal]
    congr 1
    rw [unorderedLeafEvent_eq_iUnion env.leaf a Part e,
      measure_iUnion (pairwise_disjoint_orderedLeafEvent_perm env.leaf a Part e)
        (fun _ ↦ measurableSet_orderedLeafEvent (measurable_leaf_gl env) a _),
      tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top env.measure _)]
  rw [cond_apply hobs, Set.inter_comm, ENNReal.toReal_mul, ENNReal.toReal_inv, hjoint,
    unorderedPrior_eq_sum_perm_prod_toReal env hpart haA Part e, div_eq_inv_mul,
    mul_comm (env.measure obs).toReal⁻¹]

/-- Repaired search state for Algorithm 3 (`ideal_observer.tex:55`): initialized
to `none` rather than `MAP ← 0` so negative log-posteriors are compared properly. -/
abbrev IoSearchState {α : Type*} [DecidableEq α] (a : Finset α) : Type _ :=
  Option (Finpartition a × ℝ)

/-- One step of the ideal observer argmax loop (Algorithm 3, `ideal_observer.tex:55-63`). -/
@[expose] noncomputable def algIoStep {α : Type*} [DecidableEq α] {a : Finset α}
    (score : Finpartition a → ℝ) (st : IoSearchState a) (part : Finpartition a) :
    IoSearchState a :=
  match st with
  | none => some (part, score part)
  | some (best, bestScore) =>
      if score part > bestScore then some (part, score part) else some (best, bestScore)

/-- Execute the repaired ideal observer argmax loop over a list of candidate partitions
(Algorithm 3, initialized at `none`). -/
@[expose] noncomputable def algIoRun {α : Type*} [DecidableEq α] {a : Finset α}
    (score : Finpartition a → ℝ) (parts : List (Finpartition a)) : IoSearchState a :=
  parts.foldl (algIoStep score) none

private lemma foldl_algIoStep_some {α : Type*} [DecidableEq α] {a : Finset α}
    (score : Finpartition a → ℝ) (parts : List (Finpartition a)) (b : Finpartition a) (sb : ℝ) :
    ∃ mStar : Finpartition a, ∃ sStar : ℝ,
      parts.foldl (algIoStep score) (some (b, sb)) = some (mStar, sStar) ∧
        ((mStar = b ∧ sStar = sb) ∨ (mStar ∈ parts ∧ sStar = score mStar)) ∧
        sb ≤ sStar ∧ ∀ m ∈ parts, score m ≤ sStar := by
  induction parts generalizing b sb with
  | nil => exact ⟨b, sb, rfl, Or.inl ⟨rfl, rfl⟩, le_rfl, fun _ hm ↦ False.elim (by simp at hm)⟩
  | cons p ps ih =>
    simp only [List.foldl_cons, algIoStep]
    by_cases hgt : score p > sb
    · rw [ite_eq_left hgt]
      rcases ih p (score p) with ⟨mStar, sStar, hfold, hor, hle, hmax⟩
      refine ⟨mStar, sStar, hfold, ?_, hgt.le.trans hle, fun m hm ↦ ?_⟩
      · rcases hor with ⟨rfl, rfl⟩ | ⟨hmps, hs⟩
        · exact Or.inr ⟨List.mem_cons_self, rfl⟩
        · exact Or.inr ⟨List.mem_cons_of_mem p hmps, hs⟩
      · rcases List.mem_cons.mp hm with rfl | hmps <;> [exact hle; exact hmax m hmps]
    · rw [ite_eq_right hgt]
      rcases ih b sb with ⟨mStar, sStar, hfold, hor, hle, hmax⟩
      refine ⟨mStar, sStar, hfold, ?_, hle, fun m hm ↦ ?_⟩
      · rcases hor with hbb | ⟨hmps, hs⟩
        · exact Or.inl hbb
        · exact Or.inr ⟨List.mem_cons_of_mem p hmps, hs⟩
      · rcases List.mem_cons.mp hm with rfl | hmps
        · exact (not_lt.mp hgt).trans hle
        · exact hmax m hmps

private lemma algIoRun_spec_mem {α : Type*} [DecidableEq α] {a : Finset α}
    (score : Finpartition a → ℝ) (parts : List (Finpartition a)) (hne : parts ≠ []) :
    ∃ mStar ∈ parts,
      algIoRun score parts = some (mStar, score mStar) ∧
      ∀ m ∈ parts, score m ≤ score mStar := by
  cases parts with
  | nil => exact (hne rfl).elim
  | cons p ps =>
    simp only [algIoRun, List.foldl_cons, algIoStep]
    rcases foldl_algIoStep_some score ps p (score p) with ⟨mStar, sStar, hfold, hor, hle, hmax⟩
    have hsStar : sStar = score mStar := by rcases hor with ⟨rfl, rfl⟩ | ⟨_, hs⟩ <;> [rfl; exact hs]
    have hmMem : mStar ∈ p :: ps := by
      rcases hor with ⟨rfl, _⟩ | ⟨hmps, _⟩
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem p hmps
    refine ⟨mStar, hmMem, by rw [hfold, hsStar], fun m hm ↦ ?_⟩
    rw [← hsStar]
    rcases List.mem_cons.mp hm with rfl | hmps <;> [exact hle; exact hmax m hmps]

/-- Exact argmax specification of `algIoRun` (Algorithm 3) over any list covering
`Finset.univ : Finset (Finpartition a)`. -/
theorem algIoRun_spec {α : Type*} [DecidableEq α] {a : Finset α} (score : Finpartition a → ℝ)
    (parts : List (Finpartition a)) (hcov : ∀ m : Finpartition a, m ∈ parts) :
    ∃ mStar : Finpartition a,
      algIoRun score parts = some (mStar, score mStar) ∧
      ∀ m : Finpartition a, score m ≤ score mStar := by
  have hne : parts ≠ [] := fun hnil ↦ by simpa [hnil] using hcov ⊥
  obtain ⟨mStar, _, hrun, hmax⟩ := algIoRun_spec_mem score parts hne
  exact ⟨mStar, hrun, fun m ↦ hmax m (hcov m)⟩

/-- Repaired negative-score correctness (`ideal_observer.tex:55`): even when every partition
has strictly negative log-posterior (`∀ m, score m < 0`), `algIoRun` still returns the exact
maximizer (whereas `MAP ← 0` fails to update). -/
theorem algIoRun_negative_scores {α : Type*} [DecidableEq α] {a : Finset α}
    (score : Finpartition a → ℝ) (parts : List (Finpartition a))
    (hcov : ∀ m : Finpartition a, m ∈ parts) (hneg : ∀ m : Finpartition a, score m < 0) :
    ∃ mStar : Finpartition a,
      algIoRun score parts = some (mStar, score mStar) ∧
      score mStar < 0 ∧
      ∀ m : Finpartition a, score m ≤ score mStar := by
  obtain ⟨mStar, hrun, hmax⟩ := algIoRun_spec score parts hcov
  exact ⟨mStar, hrun, hneg mStar, hmax⟩

/-- On any dead leaves partition covering `a`, every positive-measure observation `obs` meets at
least one realizable partition `m : Finpartition a` (even when unrealizable partitions such as the
`2 × 2` checkerboard have prior `0`). -/
theorem exists_pos_unorderedLeafEvent_inter_of_isDeadLeavesPartition {Ω : Type*} [MeasurableSpace Ω]
    (env : DeadLeavesEnvironment Ω) {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hpart : IsDeadLeavesPartition env A) {a : Finset (EuclideanSpace ℝ (Fin 2))}
    (haA : (a : Set (EuclideanSpace ℝ (Fin 2))) ⊆ A) {obs : Set Ω}
    (hobs_pos : 0 < env.measure obs) :
    ∃ m : Finpartition a, 0 < env.measure (unorderedLeafEvent env.leaf a m ∩ obs) := by
  classical
  have hae : ∀ᵐ ω ∂env.measure, ∃ m : Finpartition a, ω ∈ unorderedLeafEvent env.leaf a m := by
    filter_upwards [isDeadLeavesPartition_iff_ae_isPartitionOf.mp hpart] with ω hω
    rw [isPartitionOf_iff] at hω
    have hcov_a : (a : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        ⋃ i, visiblePart (fun k ↦ (env.leaf k ω : Set _)) A i :=
      fun x hx ↦ hω.2.symm ▸ haA hx
    have hmem_leaf : ∀ x ∈ a, ∃ i, x ∈ visiblePart (fun k ↦ (env.leaf k ω : Set _)) A i :=
      fun x hx ↦ mem_iUnion.mp (hcov_a hx)
    let k : EuclideanSpace ℝ (Fin 2) → ℕ := fun x ↦
      if hx : x ∈ a then Classical.choose (hmem_leaf x hx) else 0
    have hk_spec : ∀ x (hx : x ∈ a),
        x ∈ visiblePart (fun j ↦ (env.leaf j ω : Set _)) A (k x) := fun x hx ↦ by
      simpa [k, hx] using Classical.choose_spec (hmem_leaf x hx)
    have hcov_leaves : (a : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        ⋃ i, (env.leaf i ω : Set (EuclideanSpace ℝ (Fin 2))) := fun x hx ↦
      mem_iUnion.mpr ⟨k x, (mem_visiblePart_iff.mp (hk_spec x hx)).1⟩
    let parts : Finset (Finset (EuclideanSpace ℝ (Fin 2))) :=
      (a.image k).image fun idx ↦ a.filter fun x ↦ k x = idx
    let P : Finpartition a := {
      parts := parts
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro u hu v hv huv
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨i₁, _, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨i₂, _, rfl⟩
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_filter] at hx1 hx2
        exact huv (by rw [← hx1.2, ← hx2.2])
      sup_parts := by
        ext x
        rw [Finset.mem_sup]
        simp only [id_eq, parts, Finset.mem_image]
        constructor
        · rintro ⟨u, ⟨idx, _, rfl⟩, hxu⟩
          exact (Finset.mem_filter.mp hxu).1
        · intro hx
          exact ⟨a.filter fun y ↦ k y = k x, ⟨k x, ⟨x, hx, rfl⟩, rfl⟩,
            Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
      bot_notMem := by
        simp only [parts, Finset.bot_eq_empty, Finset.mem_image, not_exists, not_and]
        rintro idx ⟨x, hx, rfl⟩ heq
        have hmem : x ∈ a.filter fun y ↦ k y = k x := Finset.mem_filter.mpr ⟨hx, rfl⟩
        rw [heq] at hmem
        exact Finset.notMem_empty x hmem }
    have hex_idx : ∀ t : P.parts, ∃ idx ∈ a.image k,
        t.1 = a.filter (fun x ↦ k x = idx) := fun t ↦ by
      rcases Finset.mem_image.mp t.2 with ⟨idx, hidx, hEq⟩
      exact ⟨idx, hidx, hEq.symm⟩
    refine ⟨P, mem_unorderedLeafEvent_iff.mpr
      ⟨hcov_leaves, fun t ↦ Classical.choose (hex_idx t), ?_, ?_⟩⟩
    · intro t₁ t₂ hEq
      dsimp only at hEq
      have h1 := (Classical.choose_spec (hex_idx t₁)).2
      have h2 := (Classical.choose_spec (hex_idx t₂)).2
      apply Subtype.ext
      rw [h1, h2, hEq]
    · intro t
      have ht_eq := (Classical.choose_spec (hex_idx t)).2
      set idx := Classical.choose (hex_idx t)
      ext x
      dsimp only
      rw [mem_visiblePart_iff, Finset.mem_coe]
      conv_rhs => rw [Finset.mem_coe, ht_eq, Finset.mem_filter]
      constructor
      · rintro ⟨hx_leaf, hx_min, hx_a⟩
        refine ⟨hx_a, ?_⟩
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hx_min (k x) hlt (mem_visiblePart_iff.mp (hk_spec x hx_a)).1
        · exact (mem_visiblePart_iff.mp (hk_spec x hx_a)).2.1 _ hgt hx_leaf
      · rintro ⟨hx_a, hkx⟩
        have hspec := mem_visiblePart_iff.mp (hk_spec x hx_a)
        have hkx' : k x = Classical.choose (hex_idx t) := hkx
        exact ⟨hkx' ▸ hspec.1, fun j hj ↦ hspec.2.1 j (hkx'.symm ▸ hj), hx_a⟩
  have hcompl_null :
      env.measure (⋃ m : Finpartition a, unorderedLeafEvent env.leaf a m)ᶜ = 0 := by
    rw [ae_iff] at hae
    convert hae using 2
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
  have hnull : env.measure (obs ∩ (⋃ m : Finpartition a, unorderedLeafEvent env.leaf a m)ᶜ) = 0 :=
    measure_mono_null Set.inter_subset_right hcompl_null
  have hpos_iUnion :
      0 < env.measure (⋃ m : Finpartition a, (unorderedLeafEvent env.leaf a m ∩ obs)) := by
    have heq : (⋃ m : Finpartition a, (unorderedLeafEvent env.leaf a m ∩ obs)) =
        obs ∩ ⋃ m : Finpartition a, unorderedLeafEvent env.leaf a m := by
      rw [← Set.iUnion_inter, Set.inter_comm]
    rw [heq]
    have hsplit : env.measure obs =
        env.measure (obs ∩ ⋃ m : Finpartition a, unorderedLeafEvent env.leaf a m) +
          env.measure (obs ∩ (⋃ m : Finpartition a, unorderedLeafEvent env.leaf a m)ᶜ) := by
      have hm : MeasurableSet (⋃ m : Finpartition a, unorderedLeafEvent env.leaf a m) :=
        MeasurableSet.iUnion fun m ↦ measurableSet_unorderedLeafEvent (measurable_leaf_gl env) a m
      exact (measure_inter_add_sdiff obs hm).symm
    rw [hnull, add_zero] at hsplit
    rwa [← hsplit]
  by_contra hnone
  push Not at hnone
  have hzero : env.measure (⋃ m : Finpartition a, (unorderedLeafEvent env.leaf a m ∩ obs)) = 0 :=
    measure_iUnion_null fun m ↦ le_antisymm (hnone m) zero_le
  exact hpos_iUnion.ne' hzero

/-- MAP optimality of `algIoRun` on log-joint scores (Eq. (5), Algorithm 3): zero-joint-measure
partitions (such as unrealizable `2 × 2` checkerboard partitions, where `Real.log 0 = 0` would
otherwise beat negative log-posteriors) are filtered out via `posParts`, yielding exact MAP
optimality across all `m : Finpartition a`. -/
theorem algIoRun_map_optimal {Ω : Type*} [MeasurableSpace Ω]
    (env : DeadLeavesEnvironment Ω) (a : Finset (EuclideanSpace ℝ (Fin 2)))
    {obs : Set Ω} (hobs : MeasurableSet obs) (hobs_pos : 0 < env.measure obs)
    (hex : ∃ m : Finpartition a, 0 < env.measure (unorderedLeafEvent env.leaf a m ∩ obs))
    (parts : List (Finpartition a)) (hcov : ∀ m : Finpartition a, m ∈ parts) :
    let posParts := parts.filter fun m ↦
      @decide (0 < env.measure (unorderedLeafEvent env.leaf a m ∩ obs)) (Classical.propDecidable _)
    let score : Finpartition a → ℝ := fun m ↦
      Real.log (env.measure[obs | unorderedLeafEvent env.leaf a m]).toReal +
        Real.log (env.measure (unorderedLeafEvent env.leaf a m)).toReal
    ∃ mStar : Finpartition a,
      algIoRun score posParts = some (mStar, score mStar) ∧
      0 < env.measure (unorderedLeafEvent env.leaf a mStar ∩ obs) ∧
      ∀ m : Finpartition a,
        (env.measure[unorderedLeafEvent env.leaf a m | obs]).toReal ≤
          (env.measure[unorderedLeafEvent env.leaf a mStar | obs]).toReal := by
  have := env.isProb
  intro posParts score
  have hne : posParts ≠ [] := by
    rcases hex with ⟨m₀, hm₀⟩
    intro hnil
    have hmem : m₀ ∈ posParts := List.mem_filter.mpr ⟨hcov m₀, by simp [hm₀]⟩
    rw [hnil] at hmem
    simp at hmem
  obtain ⟨mStar, hmStar_mem, hrun, hmax⟩ := algIoRun_spec_mem score posParts hne
  have hmStar_pos : 0 < env.measure (unorderedLeafEvent env.leaf a mStar ∩ obs) := by
    have hf := (List.mem_filter.mp hmStar_mem).2
    simpa using hf
  let 𝓜pos := {m : Finpartition a // 0 < env.measure (unorderedLeafEvent env.leaf a m ∩ obs)}
  have hsub_le : ∀ m : 𝓜pos,
      (env.measure[unorderedLeafEvent env.leaf a m.1 | obs]).toReal ≤
        (env.measure[unorderedLeafEvent env.leaf a mStar | obs]).toReal := by
    refine (map_log_iff env.measure
      (fun m : 𝓜pos ↦ measurableSet_unorderedLeafEvent (measurable_leaf_gl env) a m.1)
      hobs hobs_pos (fun m ↦ m.2) ⟨mStar, hmStar_pos⟩).mpr ?_
    intro m
    exact hmax m.1 (List.mem_filter.mpr ⟨hcov m.1, by simp [m.2]⟩)
  refine ⟨mStar, hrun, hmStar_pos, fun m ↦ ?_⟩
  by_cases hm_pos : 0 < env.measure (unorderedLeafEvent env.leaf a m ∩ obs)
  · exact hsub_le ⟨m, hm_pos⟩
  · have hm_zero : env.measure (unorderedLeafEvent env.leaf a m ∩ obs) = 0 :=
      le_antisymm (not_lt.mp hm_pos) zero_le
    have hcond_zero : env.measure[unorderedLeafEvent env.leaf a m | obs] = 0 := by
      rw [cond_apply hobs, Set.inter_comm, hm_zero, mul_zero]
    rw [hcond_zero, ENNReal.toReal_zero]
    exact ENNReal.toReal_nonneg

/-- Unconditional MAP optimality of `algIoRun` on any dead leaves partition covering `a`
(`IsDeadLeavesPartition env A` with `a ⊆ A` and `0 < env.measure obs`). -/
theorem algIoRun_map_optimal_of_isDeadLeavesPartition {Ω : Type*} [MeasurableSpace Ω]
    (env : DeadLeavesEnvironment Ω) {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hpart : IsDeadLeavesPartition env A) {a : Finset (EuclideanSpace ℝ (Fin 2))}
    (haA : (a : Set (EuclideanSpace ℝ (Fin 2))) ⊆ A)
    {obs : Set Ω} (hobs : MeasurableSet obs) (hobs_pos : 0 < env.measure obs)
    (parts : List (Finpartition a)) (hcov : ∀ m : Finpartition a, m ∈ parts) :
    let posParts := parts.filter fun m ↦
      @decide (0 < env.measure (unorderedLeafEvent env.leaf a m ∩ obs)) (Classical.propDecidable _)
    let score : Finpartition a → ℝ := fun m ↦
      Real.log (env.measure[obs | unorderedLeafEvent env.leaf a m]).toReal +
        Real.log (env.measure (unorderedLeafEvent env.leaf a m)).toReal
    ∃ mStar : Finpartition a,
      algIoRun score posParts = some (mStar, score mStar) ∧
      0 < env.measure (unorderedLeafEvent env.leaf a mStar ∩ obs) ∧
      ∀ m : Finpartition a,
        (env.measure[unorderedLeafEvent env.leaf a m | obs]).toReal ≤
          (env.measure[unorderedLeafEvent env.leaf a mStar | obs]).toReal :=
  algIoRun_map_optimal env a hobs hobs_pos
    (exists_pos_unorderedLeafEvent_inter_of_isDeadLeavesPartition env hpart haA hobs_pos)
    parts hcov

/-- Recursive unordered prior decomposition (Algorithm 2, `posterior.tex:9`, `prior.tex:1237`):
`P(M_a) = ∑ u ∈ P.parts, (P(L_{a,0} = u) / P(L_{a,0} ≠ ∅)) * P(M_{a \ u})`. -/
theorem unorderedPrior_eq_sum_erase {Ω : Type*} [MeasurableSpace Ω]
    (env : DeadLeavesEnvironment Ω) {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hpart : IsDeadLeavesPartition env A) {a : Finset (EuclideanSpace ℝ (Fin 2))}
    (ha_ne : a.Nonempty) (haA : (a : Set (EuclideanSpace ℝ (Fin 2))) ⊆ A)
    (P : Finpartition a) :
    (env.measure (unorderedLeafEvent env.leaf a P)).toReal =
      ∑ u : P.parts,
        ((env.measure (leafHitEq env.leaf 0 a u.1)).toReal /
          (env.measure (leafHitNonempty env.leaf 0 a)).toReal) *
          (env.measure (unorderedLeafEvent env.leaf (a \ u.1) (P.avoid u.1))).toReal := by
  classical
  have := env.isProb
  have hmpos : 0 < P.parts.card := by
    rw [Finset.card_pos, Finset.nonempty_iff_ne_empty]
    intro hemp
    have hs := P.sup_parts
    rw [hemp, Finset.sup_empty, Finset.bot_eq_empty] at hs
    exact ha_ne.ne_empty hs.symm
  obtain ⟨k, hmk⟩ := Nat.exists_eq_succ_of_ne_zero hmpos.ne'
  let e : Fin (k + 1) ≃ P.parts :=
    (Fin.castOrderIso hmk.symm).toEquiv.trans P.parts.equivFin.symm
  rw [unorderedPrior_eq_sum_perm_prod_toReal env hpart haA P e]
  have hperm_eq :
      (∑ σ : Equiv.Perm (Fin (k + 1)), ∏ i : Fin (k + 1),
        (env.measure (leafHitEq env.leaf i.1
          (remainingPixels a (fun j ↦ (e (σ j)).1) i) (e (σ i)).1)).toReal /
          (env.measure (leafHitNonempty env.leaf i.1
            (remainingPixels a (fun j ↦ (e (σ j)).1) i))).toReal) =
      ∑ p : Fin (k + 1), ∑ τ : Equiv.Perm (Fin k),
        ((env.measure (leafHitEq env.leaf 0 a (e p).1)).toReal /
          (env.measure (leafHitNonempty env.leaf 0 a)).toReal) *
          (env.measure (orderedLeafEvent env.leaf (a \ (e p).1)
            (Fin.tail (fun j ↦ (e (Equiv.Perm.decomposeFin.symm (p, τ) j)).1)))).toReal := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Equiv.Perm.decomposeFin (n := k)) _ _ fun σ ↦ ?_
    let v : Fin (k + 1) → Finset (EuclideanSpace ℝ (Fin 2)) := fun j ↦ (e (σ j)).1
    have hv : IsOrderedFinpartition a v := isOrderedFinpartition_of_finpartition P e σ
    have hpr := orderedPrior_eq_prod_toReal env hpart haA hv
    have hv0 : v 0 = (e (Equiv.Perm.decomposeFin σ).1).1 := by
      simp [v, Equiv.Perm.decomposeFin]
    have htail_symm :
        Fin.tail (fun j ↦ (e (Equiv.Perm.decomposeFin.symm
          ((Equiv.Perm.decomposeFin σ).1, (Equiv.Perm.decomposeFin σ).2) j)).1) =
          Fin.tail v := by
      simp_rw [Prod.mk.eta, Equiv.symm_apply_apply]
      rfl
    rw [← hpr, top_leaf_prob_reduced_toReal env hpart haA hv, ← hv0, htail_symm]
  rw [hperm_eq]
  have hpart_avoid : ∀ p : Fin (k + 1),
      (∑ τ : Equiv.Perm (Fin k),
        (env.measure (orderedLeafEvent env.leaf (a \ (e p).1)
          (Fin.tail (fun j ↦ (e (Equiv.Perm.decomposeFin.symm (p, τ) j)).1)))).toReal) =
        (env.measure (unorderedLeafEvent env.leaf (a \ (e p).1) (P.avoid (e p).1))).toReal := by
    intro p
    let u := e p
    let P' := P.avoid u.1
    have hP'_parts : P'.parts = P.parts.erase u.1 := by
      ext s; simp only [P', Finpartition.mem_avoid, Finset.mem_erase]
      constructor
      · rintro ⟨w, hwp, hnotle, rfl⟩
        have hw_ne : w ≠ u.1 := fun h ↦ hnotle (h ▸ le_rfl)
        have hdisj : Disjoint w u.1 := P.disjoint hwp u.2 hw_ne
        rw [Finset.sdiff_eq_self_iff_disjoint.mpr hdisj]
        exact ⟨hw_ne, hwp⟩
      · rintro ⟨hne, hsp⟩
        have hdisj : Disjoint s u.1 := P.disjoint hsp u.2 hne
        refine ⟨s, hsp, fun hle ↦ hne ?_, Finset.sdiff_eq_self_iff_disjoint.mpr hdisj⟩
        have hne_s := P.nonempty_of_mem_parts hsp
        rcases hne_s with ⟨x, hxs⟩
        have hxu := hle hxs
        exact False.elim (Finset.disjoint_left.mp hdisj hxs hxu)
    let idx : Fin k → Fin (k + 1) := fun i ↦ Equiv.swap 0 p i.succ
    have hidx_ne : ∀ i : Fin k, idx i ≠ p := fun i h ↦ by
      have hinj := (Equiv.swap (0 : Fin (k + 1)) p).injective
      have h0 : (0 : Fin (k + 1)) = i.succ := hinj (by simpa [idx] using h.symm)
      exact Fin.succ_ne_zero i h0.symm
    let toP' : Fin k → P'.parts := fun i ↦
      ⟨(e (idx i)).1, by
        rw [hP'_parts, Finset.mem_erase]
        exact ⟨fun hval ↦ hidx_ne i (e.injective (Subtype.ext hval)), (e (idx i)).2⟩⟩
    have htoP'_inj : Function.Injective toP' := fun i j hij ↦ by
      have hval : idx i = idx j :=
        e.injective (Subtype.ext (congrArg (fun x : P'.parts ↦ x.1) hij))
      exact Fin.succ_injective _ ((Equiv.swap (0 : Fin (k + 1)) p).injective hval)
    have hcard_p' : Fintype.card P'.parts = k := by
      rw [Fintype.card_coe, hP'_parts, Finset.card_erase_of_mem u.2, hmk]
      omega
    let e' : Fin k ≃ P'.parts := Equiv.ofBijective toP'
      ((Fintype.bijective_iff_injective_and_card toP').mpr
        ⟨htoP'_inj, by rw [Fintype.card_fin, hcard_p']⟩)
    have htail : ∀ τ : Equiv.Perm (Fin k),
        Fin.tail (fun j ↦ (e (Equiv.Perm.decomposeFin.symm (p, τ) j)).1) =
          fun i ↦ (e' (τ i)).1 := fun τ ↦ by
      ext i x
      simp [Fin.tail, Equiv.Perm.decomposeFin_symm_apply_succ, e', toP', idx]
    simp_rw [htail]
    rw [unorderedLeafEvent_eq_iUnion env.leaf (a \ u.1) P' e',
      measure_iUnion (pairwise_disjoint_orderedLeafEvent_perm env.leaf (a \ u.1) P' e')
        (fun _ ↦ measurableSet_orderedLeafEvent (measurable_leaf_gl env) (a \ u.1) _),
      tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top env.measure _)]
  simp_rw [← Finset.mul_sum, hpart_avoid]
  exact Fintype.sum_equiv e _ _ fun p ↦ rfl

/-- Recursive unordered posterior decomposition (Algorithm 2, `posterior.tex:27`, `prior.tex:1237`)
combining `likelihood_discrete_finpartition_eq_prod` with `unorderedPrior_eq_sum_erase`. -/
theorem unorderedPosterior_eq_sum_erase {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [Fintype E] [MeasurableSingletonClass E]
    [AddCommGroup E] [MeasurableAdd₂ E]
    (env : DeadLeavesEnvironment Ω) {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hpart : IsDeadLeavesPartition env A) {a : Finset (EuclideanSpace ℝ (Fin 2))}
    (ha_ne : a.Nonempty) (haA : (a : Set (EuclideanSpace ℝ (Fin 2))) ⊆ A)
    (Part : Finpartition a) {C : ℕ → Ω → E} {T : a → Ω → E} (hCm : ∀ m, Measurable (C m))
    (hTm : ∀ x, Measurable (T x)) (hC_ind : iIndepFun C env.measure)
    (hT_ind : iIndepFun T env.measure)
    (hL_CT : IndepFun (fun ω m ↦ env.leaf m ω) (fun ω ↦ (fun m ↦ C m ω, fun x ↦ T x ω))
      env.measure)
    (hCT_ind : IndepFun (fun ω m ↦ C m ω) (fun ω x ↦ T x ω) env.measure)
    {p_c p_t : E → ℝ} (hp_c : ∀ m c, (env.measure (C m ⁻¹' {c})).toReal = p_c c)
    (hp_t : ∀ x t, (env.measure (T x ⁻¹' {t})).toReal = p_t t) (s : a → E) :
    (env.measure[unorderedLeafEvent env.leaf a Part |
        {ω | ∀ x : a, generatedDeadLeavesImage env a C T x ω = s x}]).toReal =
      ((∏ u : Part.parts, ∑ c : E, p_c c *
            ∏ x : ↥(u : Finset (EuclideanSpace ℝ (Fin 2))),
              p_t (s ⟨x.1, Part.le (Finset.mem_coe.mp u.2) x.2⟩ - c)) *
          ∑ u : Part.parts,
            ((env.measure (leafHitEq env.leaf 0 a u.1)).toReal /
              (env.measure (leafHitNonempty env.leaf 0 a)).toReal) *
              (env.measure (unorderedLeafEvent env.leaf (a \ u.1) (Part.avoid u.1))).toReal) /
        (env.measure {ω | ∀ x : a, generatedDeadLeavesImage env a C T x ω = s x}).toReal := by
  rw [unorderedPosterior_eq_prod env hpart haA Part hCm hTm hC_ind hT_ind hL_CT hCT_ind hp_c hp_t s,
    ← unorderedPrior_eq_sum_perm_prod_toReal env hpart haA Part Part.parts.equivFin.symm,
    unorderedPrior_eq_sum_erase env hpart ha_ne haA Part]

/-- Scale-cancelled constructive leaf integral `\tilde{P}(L_a = v)` computed inside Algorithm 2
(Algorithm 2, `prior.tex:1178, 1219-1232`, repaired with interior midpoints and explicit
full-circle branch-wrap terms). -/
@[expose] noncomputable def algPriorUnscaledLeaf
    (a v : Finset (EuclideanSpace ℝ (Fin 2))) {rMin rMax : ℝ} (hrlt : rMin < rMax) : ℝ :=
  ∑ l : Fin ((sortedCriticalRadii a rMin rMax).length - 1),
    let r_l := critRadLeft a rMin rMax hrlt l
    let r_r := critRadRight a rMin rMax hrlt l
    let r_m := (r_l + r_r) / 2
    2 * Real.pi * (possiblePosWrapCount a v r_m : ℝ) * Real.log (r_r / r_l) +
      ∑ x ∈ a, ∑ y ∈ a, ∑ isPos : Bool,
        relevantCircleInterBool a v r_m x y isPos * boundaryOrientSign v x y isPos *
          (leafAntideriv x y isPos r_r - leafAntideriv x y isPos r_l)

/-- Recursive prior algorithm `Prior(m_a, (r_min, r_max))` (Algorithm 2,
`prior.tex:1193-1240`, repaired with interior midpoints and branch-wrap terms): returns `1` on
`a = ∅`, and otherwise sums `(algPriorUnscaledLeaf a u / ∑ w ∈ a.powerset.erase ∅,
algPriorUnscaledLeaf a w) * algPrior (a \ u) (P.avoid u)` over `u ∈ P.parts`, demonstrating
explicitly that `|B|` and `r_min⁻² - r_max⁻²` cancel (`prior.tex:1178`). -/
noncomputable def algPrior {rMin rMax : ℝ} (hrlt : rMin < rMax)
    (a : Finset (EuclideanSpace ℝ (Fin 2))) (P : Finpartition a) : ℝ :=
  if a = ∅ then 1
  else
    let denom : ℝ := ∑ w ∈ a.powerset.erase ∅, algPriorUnscaledLeaf a w hrlt
    ∑ u : P.parts,
      (algPriorUnscaledLeaf a u.1 hrlt / denom) *
        algPrior hrlt (a \ u.1) (P.avoid u.1)
termination_by a.card
decreasing_by
  have hu_ne : u.1.Nonempty := P.nonempty_of_mem_parts u.2
  have hu_sub : u.1 ⊆ a := P.le u.2
  exact Finset.card_lt_card (Finset.sdiff_ssubset hu_sub hu_ne)

/-- Exact correctness of Algorithm 2 (`prior.tex:1178, 1193-1240`): for any
power-law disk `DeadLeavesEnvironment` forming a dead leaves partition on `A` with padded
`boundSet`, the scale-free recursive algorithm `algPrior` equals the exact unordered partition
prior `(env.measure (unorderedLeafEvent env.leaf a P)).toReal`. -/
theorem algPrior_eq_unorderedPrior {Ω : Type*} [MeasurableSpace Ω]
    (env : DeadLeavesEnvironment Ω) {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hpart : IsDeadLeavesPartition env A)
    {rad : Ω → ℝ} {rMin rMax : ℝ} (hrMin : 0 < rMin) (hrlt : rMin < rMax)
    (hshape : env.shape 0 = fun ω ↦ closedBallClosed 0 (rad ω))
    (hrad : HasLaw rad
      (MeasureTheory.volume.withDensity fun r ↦ ENNReal.ofReal (powerLawDensity rMin rMax r))
      env.measure) :
    ∀ (a : Finset (EuclideanSpace ℝ (Fin 2))) (P : Finpartition a),
      (a : Set (EuclideanSpace ℝ (Fin 2))) ⊆ A →
      (∀ r ∈ Set.Icc rMin rMax, nonEmptyPos a r ⊆ env.boundSet) →
      algPrior hrlt a P = (env.measure (unorderedLeafEvent env.leaf a P)).toReal := by
  intro a
  induction a using Finset.strongInduction with
  | H a ih =>
    intro P haA hsub
    unfold algPrior
    by_cases ha : a = ∅
    · subst ha
      rw [ite_eq_left rfl]
      have := env.isProb
      have hev : unorderedLeafEvent env.leaf (∅ : Finset (EuclideanSpace ℝ (Fin 2))) P =
          Set.univ := by
        ext ω
        simp only [mem_unorderedLeafEvent_iff, Finset.coe_empty, Set.empty_subset, true_and,
          Set.mem_univ, iff_true]
        have hPempty : P.parts = ∅ := by
          ext s
          simp only [Finset.notMem_empty, iff_false]
          intro hs
          exact (P.nonempty_of_mem_parts hs).ne_empty (Finset.subset_empty.mp (P.le hs))
        refine ⟨fun t ↦ False.elim (by simpa [hPempty] using t.2),
          fun t ↦ False.elim (by simpa [hPempty] using t.2),
          fun t ↦ False.elim (by simpa [hPempty] using t.2)⟩
      rw [hev, measure_univ, ENNReal.toReal_one]
    · rw [ite_eq_right ha]
      have ha_ne : a.Nonempty := Finset.nonempty_iff_ne_empty.mpr ha
      set c : ℝ := (MeasureTheory.volume.real env.boundSet * (rMin⁻¹ ^ 2 - rMax⁻¹ ^ 2))⁻¹
      have hc_ne : c ≠ 0 := by
        have hvol_pos : 0 < MeasureTheory.volume.real env.boundSet :=
          ENNReal.toReal_pos env.volume_boundSet_pos.ne' env.volume_boundSet_ne_top
        have hinv_pos : 0 < rMin⁻¹ ^ 2 - rMax⁻¹ ^ 2 := by
          have hlt_inv : rMax⁻¹ < rMin⁻¹ := inv_strictAnti₀ hrMin hrlt
          have hsq := sq_lt_sq' (by linarith [inv_pos.mpr (hrMin.trans hrlt)]) hlt_inv
          linarith
        exact inv_ne_zero (mul_pos hvol_pos hinv_pos).ne'
      have hleaf : ∀ w ∈ a.powerset.erase ∅,
          (env.measure (leafHitEq env.leaf 0 a w)).toReal =
            c * algPriorUnscaledLeaf a w hrlt := fun w hw ↦ by
        rcases Finset.mem_erase.mp hw with ⟨hw_ne, hw_pow⟩
        have hwa : w ⊆ a := Finset.mem_powerset.mp hw_pow
        have hw_nonempty : w.Nonempty := Finset.nonempty_iff_ne_empty.mpr hw_ne
        have hsub_w : ∀ r ∈ Set.Icc rMin rMax, possiblePos a w r ⊆ env.boundSet := fun r hr p hp ↦
          hsub r hr (by
            rcases hw_nonempty with ⟨x, hxw⟩
            exact mem_nonEmptyPos_iff.mpr ⟨x, hwa hxw, (mem_possiblePos_iff.mp hp).1 x hxw⟩)
        rw [← inclusionProb_def]
        exact inclusionProb_constructive env hrMin hrlt hshape hrad hw_nonempty hwa hsub_w
      have hden_eq : (env.measure (leafHitNonempty env.leaf 0 a)).toReal =
          c * ∑ w ∈ a.powerset.erase ∅, algPriorUnscaledLeaf a w hrlt := by
        rw [prob_leafHitNonempty_eq_sum_powerset_erase_empty env a, Finset.mul_sum]
        exact Finset.sum_congr rfl fun w hw ↦ hleaf w hw
      rw [unorderedPrior_eq_sum_erase env hpart ha_ne haA P]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hu_mem : u.1 ∈ a.powerset.erase ∅ :=
        Finset.mem_erase.mpr ⟨(P.nonempty_of_mem_parts u.2).ne_empty,
          Finset.mem_powerset.mpr (P.le u.2)⟩
      have hratio : algPriorUnscaledLeaf a u.1 hrlt /
            (∑ w ∈ a.powerset.erase ∅, algPriorUnscaledLeaf a w hrlt) =
          (env.measure (leafHitEq env.leaf 0 a u.1)).toReal /
            (env.measure (leafHitNonempty env.leaf 0 a)).toReal := by
        rw [hleaf u.1 hu_mem, hden_eq, mul_div_mul_left _ _ hc_ne]
      have hssub : a \ u.1 ⊂ a := Finset.sdiff_ssubset (P.le u.2) (P.nonempty_of_mem_parts u.2)
      have ha'_sub : ((a \ u.1 : Finset (EuclideanSpace ℝ (Fin 2))) : Set _) ⊆ A :=
        (Finset.coe_subset.mpr Finset.sdiff_subset).trans haA
      have hsub' : ∀ r ∈ Set.Icc rMin rMax, nonEmptyPos (a \ u.1) r ⊆ env.boundSet :=
        fun r hr p hp ↦ hsub r hr (by
          rcases mem_nonEmptyPos_iff.mp hp with ⟨x, hx, hdx⟩
          exact mem_nonEmptyPos_iff.mpr ⟨x, Finset.sdiff_subset hx, hdx⟩)
      rw [hratio, ih (a \ u.1) hssub (P.avoid u.1) ha'_sub hsub']

end PosteriorAndIdealObserver

end Papers.arxiv_2512_05539
