module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Babenko, V. Kolesnyk, O. Kovalenko,
   "Some optimal recovery problems for operators on classes of L-space valued functions",
   arXiv:2508.18747 (v1), https://arxiv.org/abs/2508.18747v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_18747.PointwiseRecovery
public import Papers.arxiv_2508_18747.RadialMonotonicity
public import TauCeti.MeasureTheory.Measure.Subtype
import Mathlib.Topology.Order.IntermediateValue

/-! # Optimal Uniform Recovery of the Convexifying Operator

Optimal recovery of the convexifying operator $P$ in the uniform metric on $B(T, X)$ over
$H^\omega(T, X)$ from ball-average measurements on closed Euclidean balls
$B_i = \overline{B}(x_i, \varepsilon) \subset T \subset \mathbb{R}^d$
(`arXiv:2508.18747v1`, Section 4.4, Theorem 6).

## Main declarations
* `isFiniteMeasure_comap_volume_of_isCompact`, `domain_closedBall_omega_avg_eq_ballAvg`,
  `ballAvg_mem_hoelderClass`, `continuous_ballAvg`: subtype Lebesgue measure and `ballAvg` API.
* `uniformRecoveryMethod`, `recoveryError_uniformRecoveryMethod_le`,
  `optimalRecoveryError_uniformRecovery_le`: Voronoi recovery operator and unconditional upper
  bound.
* `exists_pos_closedBall_subset_iff_forall_mem_interior`, `exists_coveringRadius_maximizer`,
  `exists_small_radius_separation`, `sSup_min_domain_ballAvg_eq_ballAvg`: positive covering radius
  $R = \max_{t \in T} \min_i \|t - x_i\| > 0$ and small-radius $4\varepsilon$ separation.
* `radialProfilePhi`, `truncatedRadialPsi`, `truncatedRadialPsi_mem_hoelderClass`,
  `setIntegral_closedBall_truncatedRadialPsi_eq_zero`, `truncatedRadialPsi_self`: radial witness
  $\Psi \in H^\omega(\mathbb{R}^d, \mathbb{R})$ (selecting $\overline{R} \in [R + \varepsilon,
  R + 3\varepsilon]$ via the intermediate value theorem to handle flat moduli $\omega$).
* `optimalRecoveryError_uniformRecovery_eq_of_separation`,
  `isOptimalRecoveryMethod_uniformRecoveryMethod_of_separation`,
  `exists_small_radius_optimal_uniformRecovery`: exact error and optimality of
  `uniformRecoveryMethod` for $0 < \varepsilon \le \varepsilon_0$ under standard Lean axioms.

## Source correspondence
* Section 1 & Section 4.4 (Problem 3 / equation (8), `output.tex:111-116`,
  Theorem 6): `uniformRecoveryMethod`, `recoveryError_uniformRecoveryMethod_le`,
  `optimalRecoveryError_uniformRecovery_le`, `exists_coveringRadius_maximizer`,
  `exists_small_radius_separation`, `radialProfilePhi`, `truncatedRadialPsi`,
  `optimalRecoveryError_uniformRecovery_eq_of_separation`,
  `isOptimalRecoveryMethod_uniformRecoveryMethod_of_separation`,
  `exists_small_radius_optimal_uniformRecovery`.

## Formalization Notes
* Section 4.4 (`output.tex:628-666`): The centers $x_i$ lie in $\mathrm{int}(T)$ so closed balls of
  sufficiently small positive radius $\varepsilon$ lie inside $T$
  (`exists_pos_closedBall_subset_iff_forall_mem_interior`), and the truncation radius
  $\overline{R} \in [R + \varepsilon, R + 3\varepsilon]$ is chosen via the intermediate value
  theorem (`exists_radialProfilePhi_eq_ballAvg`), covering moduli $\omega$ that may have flat
  intervals without requiring strict monotonicity; see `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory TopologicalSpace
open scoped ENNReal NNReal

namespace Papers.arxiv_2508_18747

/-! ### 1. Subtype Lebesgue Measure, Ball Averages, and Piecewise Voronoi Recovery -/

section SubtypeMeasureBridge

variable {d : ℕ}

/-- Compactness of `T ⊆ ℝ^d` implies finiteness of the induced Lebesgue measure on `T`. -/
theorem isFiniteMeasure_comap_volume_of_isCompact {T : Set (EuclideanSpace ℝ (Fin d))}
    (hT : IsCompact T) :
    IsFiniteMeasure (Measure.comap (Subtype.val : T → EuclideanSpace ℝ (Fin d)) volume) := by
  refine ⟨?_⟩
  rw [(MeasurableEmbedding.subtype_coe hT.isClosed.measurableSet).comap_apply,
    Subtype.coe_image_univ]
  exact hT.measure_lt_top

private lemma comap_volume_preimage_eq {T Q : Set (EuclideanSpace ℝ (Fin d))}
    (hT : MeasurableSet T) (hQ : Q ⊆ T) :
    (Measure.comap (Subtype.val : T → EuclideanSpace ℝ (Fin d)) volume)
      (Subtype.val ⁻¹' Q) = volume Q := by
  rw [(MeasurableEmbedding.subtype_coe hT).comap_apply, Subtype.image_preimage_coe,
    Set.inter_eq_self_of_subset_right hQ]

private lemma setIntegral_comap_volume_preimage_eq {T Q : Set (EuclideanSpace ℝ (Fin d))}
    (hT : MeasurableSet T) (hQ_meas : MeasurableSet Q) (hQ : Q ⊆ T)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∫ s : T in Subtype.val ⁻¹' Q, g s.1 ∂Measure.comap Subtype.val volume) =
      ∫ u in Q, g u ∂volume := by
  have hemb := MeasurableEmbedding.subtype_coe hT
  rw [← hemb.setIntegral_map g Q, hemb.map_comap, Subtype.range_coe,
    Measure.restrict_restrict hQ_meas, Set.inter_eq_left.mpr hQ]

/-- On a closed ball `closedBall x ε ⊆ T`, the normalized `ω`-distance integral on `T` equals
`ballAvg ω ε (t.1 - x)`. -/
theorem domain_closedBall_omega_avg_eq_ballAvg {T : Set (EuclideanSpace ℝ (Fin d))}
    (hT : MeasurableSet T) (ω : ModulusOfContinuity) {x : EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (hB : Metric.closedBall x ε ⊆ T) (t : T) :
    ((Measure.comap (Subtype.val : T → EuclideanSpace ℝ (Fin d)) volume).real
        (Subtype.val ⁻¹' Metric.closedBall x ε))⁻¹ *
      (∫ s in Subtype.val ⁻¹' Metric.closedBall x ε, ω (dist t s)
        ∂Measure.comap Subtype.val volume) = ballAvg ω ε (t.1 - x) := by
  have hvol : (Measure.comap (Subtype.val : T → EuclideanSpace ℝ (Fin d)) volume).real
      (Subtype.val ⁻¹' Metric.closedBall x ε) = volume.real (Metric.closedBall x ε) := by
    simp [MeasureTheory.measureReal_def, comap_volume_preimage_eq hT hB]
  have hint : (∫ s in Subtype.val ⁻¹' Metric.closedBall x ε, ω (dist t s)
      ∂Measure.comap Subtype.val volume) = ∫ u in Metric.closedBall x ε, ω (dist t.1 u) ∂volume :=
    setIntegral_comap_volume_preimage_eq hT measurableSet_closedBall hB (fun u ↦ ω (dist t.1 u))
  rw [hvol, hint, ball_shift_avg_eq]

/-- For positive radius `ε > 0`, `ballAvg ω ε` belongs to `H^ω(ℝ^d, ℝ)`. -/
theorem ballAvg_mem_hoelderClass (ω : ModulusOfContinuity) {ε : ℝ} (hε : 0 < ε) :
    ballAvg ω ε ∈ hoelderClass ω (EuclideanSpace ℝ (Fin d)) ℝ := by
  rw [mem_hoelderClass_iff]
  intro v₁ v₂
  let B0 : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 ε
  have hvol : 0 < volume.real B0 := volume_real_closedBall_pos 0 hε
  rw [Real.dist_eq, ballAvg_eq_mul_ballIntegral, ballAvg_eq_mul_ballIntegral, ← mul_sub,
    abs_mul, abs_of_pos (inv_pos.mpr hvol), ballIntegral_apply, ballIntegral_apply,
    ← integral_sub (integrableOn_omega_norm_sub ω ε v₂) (integrableOn_omega_norm_sub ω ε v₁)]
  have hpt : ∀ u : EuclideanSpace ℝ (Fin d),
      ‖ω ‖v₂ - u‖ - ω ‖v₁ - u‖‖ ≤ ω (dist v₁ v₂) := fun u ↦ by
    rw [Real.norm_eq_abs]
    refine (ω.abs_apply_sub_le (norm_nonneg _) (norm_nonneg _)).trans (ω.mono (abs_nonneg _) ?_)
    simpa [sub_sub_sub_cancel_right, dist_eq_norm, norm_sub_rev] using
      abs_norm_sub_norm_le (v₂ - u) (v₁ - u)
  calc (volume.real B0)⁻¹ * |∫ u in B0, (ω ‖v₂ - u‖ - ω ‖v₁ - u‖)|
      ≤ (volume.real B0)⁻¹ * ∫ _ in B0, ω (dist v₁ v₂) :=
        mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
          (integral_mono ((integrableOn_omega_norm_sub ω ε v₂).sub
            (integrableOn_omega_norm_sub ω ε v₁)).norm
            (integrableOn_const (hs := (isCompact_closedBall 0 ε).measure_lt_top.ne)) hpt))
          (inv_nonneg.mpr hvol.le)
    _ = ω (dist v₁ v₂) := by
        rw [setIntegral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hvol.ne', one_mul]

/-- Continuity of `ballAvg ω ε` for `ε > 0`. -/
theorem continuous_ballAvg (d : ℕ) (ω : ModulusOfContinuity) {ε : ℝ} (hε : 0 < ε) :
    Continuous (ballAvg (d := d) ω ε) :=
  continuous_of_mem_hoelderClass (ballAvg_mem_hoelderClass ω hε)

end SubtypeMeasureBridge

section VoronoiRecoveryMethod

variable {T X : Type*} [PseudoMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
  [MetricSpace X] [AddCommMonoid X] [DistribMulAction ℝ X] [IsLSpace X]

omit [PseudoMetricSpace T] [OpensMeasurableSpace T] in
private lemma boundedMeasurableFun_finset_sum_apply {ι : Type*} (s : Finset ι)
    (F : ι → BoundedMeasurableFun T X) (t : T) : (∑ i ∈ s, F i) t = ∑ i ∈ s, F i t := by
  classical
  exact Finset.induction_on s (by simp) fun a s ha ih ↦ by
    rw [Finset.sum_insert ha, BoundedMeasurableFun.add_apply, ih, Finset.sum_insert ha]

/-- Piecewise-constant Voronoi recovery method
`Φ*(y)(t) = ∑ i : Fin n, χ_{voronoiCell x i}(t) • y i` in `BoundedMeasurableFun T X`. -/
noncomputable def uniformRecoveryMethod {n : ℕ} (x : Fin n → T) (y : Fin n → X) :
    BoundedMeasurableFun T X :=
  ∑ i : Fin n, (BoundedMeasurableFun.indicatorOne (measurableSet_voronoiCell x i)).smulConst (y i)

theorem uniformRecoveryMethod_def {n : ℕ} (x : Fin n → T) (y : Fin n → X) :
    uniformRecoveryMethod x y = ∑ i : Fin n,
      (BoundedMeasurableFun.indicatorOne (measurableSet_voronoiCell x i)).smulConst (y i) := by
  rfl

@[simp, grind =]
theorem uniformRecoveryMethod_apply {n : ℕ} (x : Fin n → T) (y : Fin n → X) (t : T) :
    uniformRecoveryMethod x y t =
      ∑ i : Fin n, ((voronoiCell x i).indicator (fun _ ↦ (1 : ℝ)) t) • y i := by
  rw [uniformRecoveryMethod_def, boundedMeasurableFun_finset_sum_apply]
  simp [BoundedMeasurableFun.smulConst_apply, BoundedMeasurableFun.indicatorOne_apply]

/-- On the disjointified Voronoi cell `voronoiCell x i`, `uniformRecoveryMethod x y` takes the
constant value `y i`. -/
theorem uniformRecoveryMethod_eq_of_mem_voronoiCell {n : ℕ} {x : Fin n → T} (y : Fin n → X)
    {t : T} {i : Fin n} (ht : t ∈ voronoiCell x i) : uniformRecoveryMethod x y t = y i := by
  rw [uniformRecoveryMethod_apply, Finset.sum_eq_single i]
  · simp [Set.indicator_of_mem ht]
  · intro j _ hji
    have hnot : t ∉ voronoiCell x j := Set.disjoint_left.mp
      (pairwiseDisjoint_voronoiCell x (Set.mem_univ i) (Set.mem_univ j) hji.symm) ht
    simp [Set.indicator_of_notMem hnot, zero_smul_semilinear]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

end VoronoiRecoveryMethod

/-! ### 2. Unconditional Uniform Recovery Upper Bound -/

section UpperBound

variable {d : ℕ} [NeZero d] {T : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace T]
  {X : Type*} [MetricSpace X] [AddCommMonoid X] [DistribMulAction ℝ X] [IsLSpace X]
  {ω : ModulusOfContinuity} {n : ℕ} [NeZero n]

omit [CompactSpace T] in
private lemma min_ballAvg_eq_of_mem_voronoiCell (x : Fin n → EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    {hx : ∀ i, x i ∈ T} {t : T} {i : Fin n}
    (ht : t ∈ voronoiCell (fun j ↦ (⟨x j, hx j⟩ : T)) i) :
    ballAvg ω ε (t.1 - x i) = ⨅ j : Fin n, ballAvg ω ε (t.1 - x j) := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  refine le_antisymm (le_ciInf fun j ↦ ballAvg_mono_of_norm_le ω ε ?_)
    (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) i)
  simpa [Subtype.dist_eq, dist_eq_norm] using dist_le_of_mem_voronoiCell ht j

omit [NeZero d] [NeZero n] in
private lemma setOf_min_domain_ballAvg_eq_range (x : Fin n → EuclideanSpace ℝ (Fin d))
    {ε : ℝ} (hB : ∀ i : Fin n, Metric.closedBall (x i) ε ⊆ T) :
    {r : ℝ | ∃ t : T, r = ⨅ i : Fin n,
      ((Measure.comap (Subtype.val : T → EuclideanSpace ℝ (Fin d)) volume).real
          (Subtype.val ⁻¹' Metric.closedBall (x i) ε))⁻¹ *
        ∫ s in Subtype.val ⁻¹' Metric.closedBall (x i) ε, ω (dist t s)
          ∂Measure.comap Subtype.val volume} =
      Set.range (fun t : T ↦ ⨅ i : Fin n, ballAvg ω ε (t.1 - x i)) := by
  have hT_meas : MeasurableSet T :=
    (isCompact_iff_compactSpace.mpr inferInstance).isClosed.measurableSet
  have heq : ∀ t : T, (⨅ i : Fin n,
      ((Measure.comap (Subtype.val : T → EuclideanSpace ℝ (Fin d)) volume).real
          (Subtype.val ⁻¹' Metric.closedBall (x i) ε))⁻¹ *
        ∫ s in Subtype.val ⁻¹' Metric.closedBall (x i) ε, ω (dist t s)
          ∂Measure.comap Subtype.val volume) = ⨅ i : Fin n, ballAvg ω ε (t.1 - x i) :=
    fun t ↦ iInf_congr fun i ↦ domain_closedBall_omega_avg_eq_ballAvg hT_meas ω (hB i) t
  ext r; constructor <;> (rintro ⟨t, rfl⟩; exact ⟨t, (heq t).symm⟩)

omit [NeZero d] in
private lemma bddAbove_range_min_ballAvg (x : Fin n → EuclideanSpace ℝ (Fin d))
    {ε : ℝ} (hε : 0 < ε) :
    BddAbove (Set.range (fun t : T ↦ ⨅ i : Fin n, ballAvg ω ε (t.1 - x i))) := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  have hcont : Continuous (fun t : T ↦ ballAvg ω ε (t.1 - x 0)) :=
    (continuous_ballAvg d ω hε).comp (continuous_subtype_val.sub continuous_const)
  rcases (isCompact_univ.image hcont).bddAbove with ⟨M, hM⟩
  refine ⟨M, ?_⟩; rintro _ ⟨t, rfl⟩
  exact (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) 0).trans (hM ⟨t, trivial, rfl⟩)

/-- Worst-case uniform recovery error upper bound for `uniformRecoveryMethod` from ball-average
information on closed balls `closedBall (x i) ε ⊆ T` of any positive radius `ε > 0`. -/
theorem recoveryError_uniformRecoveryMethod_le (P : ConvexifyingOperator X)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε)
    (hB : ∀ i : Fin n, Metric.closedBall (x i) ε ⊆ T) :
    recoveryError (fun f : BoundedMeasurableFun T X ↦ f.compNonexpansive P P.nonexpansive)
        (hoelderBMFSet ω T X)
        (meanValueInfo P (Measure.comap Subtype.val volume)
          (fun i ↦ Subtype.val ⁻¹' Metric.closedBall (x i) ε))
        (uniformRecoveryMethod (fun i ↦ (⟨x i, hB i (Metric.mem_closedBall_self hε.le)⟩ : T))) ≤
      ENNReal.ofReal (sSup {r : ℝ | ∃ t : T, r = ⨅ i : Fin n,
        ((Measure.comap (Subtype.val : T → EuclideanSpace ℝ (Fin d)) volume).real
            (Subtype.val ⁻¹' Metric.closedBall (x i) ε))⁻¹ *
          ∫ s in Subtype.val ⁻¹' Metric.closedBall (x i) ε, ω (dist t s)
            ∂Measure.comap Subtype.val volume}) := by
  let μT : Measure T := Measure.comap Subtype.val volume
  let B : Fin n → Set T := fun i ↦ Subtype.val ⁻¹' Metric.closedBall (x i) ε
  let xT : Fin n → T := fun i ↦ ⟨x i, hB i (Metric.mem_closedBall_self hε.le)⟩
  have hT_meas : MeasurableSet T :=
    (isCompact_iff_compactSpace.mpr inferInstance).isClosed.measurableSet
  have hbdd := bddAbove_range_min_ballAvg (T := T) (ω := ω) x hε
  rw [setOf_min_domain_ballAvg_eq_range (ω := ω) x hB]
  have hC_nonneg : 0 ≤ sSup (Set.range (fun t : T ↦ ⨅ i : Fin n, ballAvg ω ε (t.1 - x i))) :=
    le_trans (le_ciInf fun _ ↦ ballAvg_nonneg ω ε _) (le_csSup hbdd ⟨xT 0, rfl⟩)
  rw [recoveryError_le_ofReal_iff hC_nonneg]; intro f hf
  have hf' : (f : T → X) ∈ hoelderClass ω T X := mem_hoelderBMFSet_iff.mp hf
  rw [BoundedMeasurableFun.dist_le_iff hC_nonneg]; intro t
  rcases exists_unique_mem_voronoiCell xT t with ⟨i, hti, _⟩
  rw [BoundedMeasurableFun.compNonexpansive_apply,
    uniformRecoveryMethod_eq_of_mem_voronoiCell _ hti, meanValueInfo_apply]
  have hBpos : 0 < μT (B i) :=
    comap_volume_preimage_eq hT_meas (hB i) ▸ Metric.measure_closedBall_pos volume (x i) hε
  have hof : BoundedMeasurableFun.ofHoelder hf' = f :=
    BoundedMeasurableFun.ext (BoundedMeasurableFun.ofHoelder_apply hf')
  refine (hof ▸ ostrowski_ineq_setLIntegral P μT hBpos t hf').trans ?_
  rw [domain_closedBall_omega_avg_eq_ballAvg hT_meas ω (hB i) t,
    min_ballAvg_eq_of_mem_voronoiCell x ε hti]
  exact le_csSup hbdd ⟨t, rfl⟩

/-- Unconditional upper bound on the optimal uniform recovery error of `P` on `H^ω(T, X)` from
ball-average measurements of any positive radius `ε > 0` with `closedBall (x i) ε ⊆ T`. -/
theorem optimalRecoveryError_uniformRecovery_le (P : ConvexifyingOperator X)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε)
    (hB : ∀ i : Fin n, Metric.closedBall (x i) ε ⊆ T) :
    optimalRecoveryError (fun f : BoundedMeasurableFun T X ↦ f.compNonexpansive P P.nonexpansive)
        (hoelderBMFSet ω T X)
        (meanValueInfo P (Measure.comap Subtype.val volume)
          (fun i ↦ Subtype.val ⁻¹' Metric.closedBall (x i) ε)) ≤
      ENNReal.ofReal (sSup {r : ℝ | ∃ t : T, r = ⨅ i : Fin n,
        ((Measure.comap (Subtype.val : T → EuclideanSpace ℝ (Fin d)) volume).real
            (Subtype.val ⁻¹' Metric.closedBall (x i) ε))⁻¹ *
          ∫ s in Subtype.val ⁻¹' Metric.closedBall (x i) ε, ω (dist t s)
            ∂Measure.comap Subtype.val volume}) :=
  (optimalRecoveryError_le _).trans (recoveryError_uniformRecoveryMethod_le P x hε hB)

end UpperBound

/-! ### 3. Covering Radius Maximizer and Small-Radius Separation -/

section CoveringRadiusAndSeparation

variable {d : ℕ} [NeZero d] {n : ℕ} [NeZero n]

omit [NeZero d] in
/-- Closed balls of some positive radius around every `x i` lie inside `T` if and only if every
`x i` belongs to `interior T`. -/
theorem exists_pos_closedBall_subset_iff_forall_mem_interior
    {T : Set (EuclideanSpace ℝ (Fin d))} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (∃ ε > 0, ∀ i : Fin n, Metric.closedBall (x i) ε ⊆ T) ↔ ∀ i : Fin n, x i ∈ interior T := by
  refine ⟨fun ⟨ε, hε, hB⟩ i ↦ mem_interior.mpr ⟨Metric.ball (x i) ε,
    Metric.ball_subset_closedBall.trans (hB i), Metric.isOpen_ball, Metric.mem_ball_self hε⟩,
    fun hx ↦ ?_⟩
  have hex : ∀ i : Fin n, ∃ r : ℝ, 0 < r ∧ Metric.closedBall (x i) r ⊆ T := fun i ↦ by
    rcases Metric.isOpen_iff.mp isOpen_interior (x i) (hx i) with ⟨r, hr, hball⟩
    exact ⟨r / 2, half_pos hr,
      (Metric.closedBall_subset_ball (half_lt_self hr)).trans (hball.trans interior_subset)⟩
  choose r hr_pos hr_sub using hex
  exact ⟨Finset.univ.inf' Finset.univ_nonempty r,
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hr_pos i, fun i ↦
    (Metric.closedBall_subset_closedBall (Finset.inf'_le r (Finset.mem_univ i))).trans (hr_sub i)⟩

omit [NeZero d] in
/-- Continuity of the minimum-distance function `t ↦ ⨅ i : Fin n, dist t (x i)`. -/
theorem continuous_infi_dist (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    Continuous fun t : EuclideanSpace ℝ (Fin d) ↦ ⨅ i : Fin n, dist t (x i) := by
  have heq : (fun t : EuclideanSpace ℝ (Fin d) ↦ ⨅ i : Fin n, dist t (x i)) =
      fun t ↦ ⨅ i : Fin n, ModulusOfContinuity.id (dist (x i) t) := by
    ext t; simp only [ModulusOfContinuity.id_apply, dist_comm]
  exact heq ▸ continuous_of_mem_hoelderClass (infi_omega_dist_mem_hoelderClass x)

/-- On any compact `T ⊆ ℝ^d` (`d ≥ 1`) containing `x 0` in its interior, the covering-distance
function `t ↦ ⨅ i : Fin n, dist t (x i)` attains a strictly positive maximum `R > 0` at some
`xbar ∈ T`, with `dist xbar (x i₀) = R` for some index `i₀ : Fin n`. -/
theorem exists_coveringRadius_maximizer {T : Set (EuclideanSpace ℝ (Fin d))}
    (hT_comp : IsCompact T) (x : Fin n → EuclideanSpace ℝ (Fin d)) (hx0 : x 0 ∈ interior T) :
    ∃ (xbar : EuclideanSpace ℝ (Fin d)) (R : ℝ) (i₀ : Fin n),
      xbar ∈ T ∧ 0 < R ∧ R = (⨅ i : Fin n, dist xbar (x i)) ∧ dist xbar (x i₀) = R ∧
      ∀ t ∈ T, (⨅ i : Fin n, dist t (x i)) ≤ R := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  rcases hT_comp.exists_isMaxOn ⟨x 0, interior_subset hx0⟩ (continuous_infi_dist x).continuousOn
    with ⟨xbar, hxbar, hmax⟩
  let R : ℝ := ⨅ i : Fin n, dist xbar (x i)
  rcases Finset.exists_min_image Finset.univ (fun i : Fin n ↦ dist xbar (x i))
    Finset.univ_nonempty with ⟨i₀, _, hi₀⟩
  have hi₀_eq : dist xbar (x i₀) = R := le_antisymm (le_ciInf fun i ↦ hi₀ i (Finset.mem_univ i))
    (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) i₀)
  rcases Metric.isOpen_iff.mp isOpen_interior (x 0) hx0 with ⟨r, hr, hball⟩
  let δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hB0 : Metric.closedBall (x 0) δ ⊆ T :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans (hball.trans interior_subset)
  let g : Fin (n + 1) → EuclideanSpace ℝ (Fin d) :=
    fun k ↦ x 0 + (((k : ℝ) + 1)⁻¹ * δ) • EuclideanSpace.single (0 : Fin d) 1
  have hg_inj : Function.Injective g := fun k₁ k₂ hk ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v (0 : Fin d)) hk
    simp only [g, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply,
      ite_true, smul_eq_mul, mul_one, add_right_inj, mul_eq_mul_right_iff, hδ.ne', or_false] at h0
    exact Fin.ext (by exact_mod_cast add_right_cancel (inv_inj.mp h0))
  have hex_notin : ∃ k : Fin (n + 1), ∀ i : Fin n, g k ≠ x i := by
    by_contra! hall; choose idx hidx using hall
    have hcard := Fintype.card_le_of_injective idx fun k₁ k₂ h ↦
      hg_inj ((hidx k₁).trans (h ▸ (hidx k₂).symm))
    simp only [Fintype.card_fin] at hcard; omega
  rcases hex_notin with ⟨k, hk_ne⟩
  have hgk_mem : g k ∈ T := by
    refine hB0 (Metric.mem_closedBall.mpr ?_)
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
    have hle1 : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, PiLp.norm_single, norm_one, mul_one,
      Real.norm_of_nonneg (by positivity)]
    nlinarith
  rcases Finset.exists_min_image Finset.univ (fun i : Fin n ↦ dist (g k) (x i))
    Finset.univ_nonempty with ⟨j₀, _, hj₀⟩
  have hj₀_eq : (⨅ i : Fin n, dist (g k) (x i)) = dist (g k) (x j₀) :=
    le_antisymm (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) j₀)
      (le_ciInf fun i ↦ hj₀ i (Finset.mem_univ i))
  exact ⟨xbar, R, i₀, hxbar, (hj₀_eq ▸ dist_pos.mpr (hk_ne j₀)).trans_le (hmax hgk_mem),
    rfl, hi₀_eq, hmax⟩

/-- Existence of a small-radius threshold `ε₀ > 0` ensuring ball containment in `T`,
`2 * ε ≤ R`, and the `4 * ε` annulus gap separation around `xbar`. -/
theorem exists_small_radius_separation {T : Set (EuclideanSpace ℝ (Fin d))}
    (hT_comp : IsCompact T) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hx : ∀ i : Fin n, x i ∈ interior T) :
    ∃ (xbar : EuclideanSpace ℝ (Fin d)) (R : ℝ) (i₀ : Fin n) (ε₀ : ℝ),
      xbar ∈ T ∧ 0 < R ∧ dist xbar (x i₀) = R ∧
      (∀ t ∈ T, (⨅ i : Fin n, dist t (x i)) ≤ R) ∧ (∀ i : Fin n, R ≤ dist xbar (x i)) ∧
      0 < ε₀ ∧ ∀ ⦃ε : ℝ⦄, 0 < ε → ε ≤ ε₀ →
        (∀ i : Fin n, Metric.closedBall (x i) ε ⊆ T) ∧ 2 * ε ≤ R ∧
        (∀ i : Fin n, dist xbar (x i) = R ∨ R + 4 * ε ≤ dist xbar (x i)) := by
  rcases (exists_pos_closedBall_subset_iff_forall_mem_interior x).mpr hx with ⟨δ_in, hδ_in, hBin⟩
  rcases exists_coveringRadius_maximizer hT_comp x (hx 0) with
    ⟨xbar, R, i₀, hxbar, hR_pos, hR_def, hi₀, hmax⟩
  have hR_le : ∀ i : Fin n, R ≤ dist xbar (x i) := fun i ↦
    hR_def ▸ ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) i
  let S_far : Finset (Fin n) := Finset.univ.filter fun i ↦ R < dist xbar (x i)
  let gap : ℝ :=
    if h : S_far.Nonempty then (S_far.inf' h (fun i ↦ dist xbar (x i)) - R) / 4 else R
  have hgap_pos : 0 < gap := by
    dsimp only [gap]; split_ifs with h
    · linarith [(Finset.lt_inf'_iff h).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2]
    · exact hR_pos
  refine ⟨xbar, R, i₀, min δ_in (min (R / 2) gap), hxbar, hR_pos, hi₀, hmax, hR_le,
    lt_min hδ_in (lt_min (half_pos hR_pos) hgap_pos), fun ε _ hε_le ↦ ?_⟩
  have hε_δ : ε ≤ δ_in := hε_le.trans (min_le_left _ _)
  have hε_R : ε ≤ R / 2 := hε_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_gap : ε ≤ gap := hε_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨fun i ↦ (Metric.closedBall_subset_closedBall hε_δ).trans (hBin i), by linarith,
    fun i ↦ (hR_le i).eq_or_lt.imp Eq.symm fun hlt ↦ ?_⟩
  have hiS : i ∈ S_far := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
  have hneS : S_far.Nonempty := ⟨i, hiS⟩
  have hgap_eq : gap = (S_far.inf' hneS (fun j ↦ dist xbar (x j)) - R) / 4 := by simp [gap, hneS]
  linarith [Finset.inf'_le (fun j ↦ dist xbar (x j)) hiS]

/-- Whenever `xbar ∈ T` maximizes `t ↦ ⨅ i, dist t (x i)` on `T` with `dist xbar (x i₀) = R`,
`ballAvg ω ε (xbar - x i₀)` equals the global supremum of minimum ball averages over `T`. -/
theorem sSup_min_domain_ballAvg_eq_ballAvg {T : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace T]
    (ω : ModulusOfContinuity) (x : Fin n → EuclideanSpace ℝ (Fin d))
    {xbar : EuclideanSpace ℝ (Fin d)} (hxbar : xbar ∈ T) {R : ℝ} {i₀ : Fin n}
    (hi₀ : dist xbar (x i₀) = R) (hR_le : ∀ i : Fin n, R ≤ dist xbar (x i))
    (hmax : ∀ t ∈ T, (⨅ i : Fin n, dist t (x i)) ≤ R)
    {ε : ℝ} (hε : 0 < ε) (hB : ∀ i : Fin n, Metric.closedBall (x i) ε ⊆ T) :
    sSup {r : ℝ | ∃ t : T, r = ⨅ i : Fin n,
      ((Measure.comap (Subtype.val : T → EuclideanSpace ℝ (Fin d)) volume).real
          (Subtype.val ⁻¹' Metric.closedBall (x i) ε))⁻¹ *
        ∫ s in Subtype.val ⁻¹' Metric.closedBall (x i) ε, ω (dist t s)
          ∂Measure.comap Subtype.val volume} = ballAvg ω ε (xbar - x i₀) := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  let tbar : T := ⟨xbar, hxbar⟩
  rw [setOf_min_domain_ballAvg_eq_range (ω := ω) x hB]
  refine le_antisymm (csSup_le ⟨_, ⟨tbar, rfl⟩⟩ ?_) ?_
  · rintro _ ⟨t, rfl⟩
    rcases Finset.exists_min_image Finset.univ (fun i : Fin n ↦ dist t.1 (x i))
      Finset.univ_nonempty with ⟨j, _, hj⟩
    have hj_eq : dist t.1 (x j) = ⨅ i : Fin n, dist t.1 (x i) :=
      le_antisymm (le_ciInf fun i ↦ hj i (Finset.mem_univ i))
        (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) j)
    refine (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) j).trans
      (ballAvg_mono_of_norm_le ω ε ?_)
    rw [← dist_eq_norm, ← dist_eq_norm, hj_eq, hi₀]; exact hmax t.1 t.2
  · refine le_csSup (bddAbove_range_min_ballAvg (T := T) (ω := ω) x hε) ⟨tbar, ?_⟩
    exact le_antisymm (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) i₀)
      (le_ciInf fun i ↦ ballAvg_mono_of_norm_le ω ε
        (by rw [← dist_eq_norm, ← dist_eq_norm, hi₀]; exact hR_le i))

end CoveringRadiusAndSeparation

/-! ### 4. Radial Scalar Extremal Witness $\Psi \in H^\omega(\mathbb{R}^d, \mathbb{R})$ -/

section RadialWitness

private noncomputable def radialProfileArg (R ε t : ℝ) : ℝ :=
  if t ≤ R + ε then max t 0 else max (2 * (R + ε) - t) (R - ε)

/-- Univariate three-branch radial profile `φ(t)` used in the uniform recovery lower bound. -/
noncomputable def radialProfilePhi (ω : ModulusOfContinuity) (R ε t : ℝ) : ℝ :=
  if t ≤ R + ε then ω (R + ε) - ω (max t 0)
  else if t ≤ R + 3 * ε then ω (R + ε) - ω (2 * (R + ε) - t)
  else ω (R + ε) - ω (R - ε)

theorem radialProfilePhi_def (ω : ModulusOfContinuity) (R ε t : ℝ) :
    radialProfilePhi ω R ε t = if t ≤ R + ε then ω (R + ε) - ω (max t 0)
      else if t ≤ R + 3 * ε then ω (R + ε) - ω (2 * (R + ε) - t)
      else ω (R + ε) - ω (R - ε) := by rfl

private lemma radialProfilePhi_eq_sub_arg (ω : ModulusOfContinuity) (R ε t : ℝ) :
    radialProfilePhi ω R ε t = ω (R + ε) - ω (radialProfileArg R ε t) := by
  rw [radialProfilePhi_def]; dsimp only [radialProfileArg]; split_ifs
  · rfl
  · rw [max_eq_left (by linarith)]
  · rw [max_eq_right (by linarith)]

private lemma radialProfilePhi_of_nonneg_le (ω : ModulusOfContinuity) {R ε t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ R + ε) : radialProfilePhi ω R ε t = ω (R + ε) - ω t := by
  rw [radialProfilePhi_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h, max_eq_left ht0]

private lemma radialProfileArg_nonneg {R ε : ℝ} (hε : 0 < ε) (hRε : 2 * ε ≤ R) (t : ℝ) :
    0 ≤ radialProfileArg R ε t := by
  dsimp only [radialProfileArg]; split_ifs
  · exact le_max_right _ _
  · exact le_trans (by linarith) (le_max_right _ _)

private lemma abs_max_sub_max_le (a b c : ℝ) : |max a c - max b c| ≤ |a - b| := by
  rcases max_cases a c with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
    rcases max_cases b c with ⟨hb, _⟩ | ⟨hb, _⟩ <;> rw [ha, hb] <;>
    exact abs_le.mpr ⟨by linarith [le_abs_self (a - b), neg_le_abs (a - b)],
      by linarith [le_abs_self (a - b), neg_le_abs (a - b)]⟩

private lemma abs_radialProfileArg_sub_le_of_le {R ε t s : ℝ} (hε : 0 < ε) (hRε : 2 * ε ≤ R)
    (hts : t ≤ s) : |radialProfileArg R ε t - radialProfileArg R ε s| ≤ s - t := by
  have hL : ∀ {u : ℝ}, u ≤ R + ε → radialProfileArg R ε u = max u 0 :=
    fun hu ↦ ite_eq_left_iff.mpr fun h ↦ absurd hu h
  have hR : ∀ {u : ℝ}, R + ε ≤ u → radialProfileArg R ε u = max (2 * (R + ε) - u) (R - ε) := by
    intro u hu; rcases hu.eq_or_lt with rfl | hlt
    · rw [hL le_rfl, max_eq_left (by linarith), show 2 * (R + ε) - (R + ε) = R + ε by ring,
        max_eq_left (by linarith)]
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)
  have h1 : ∀ {a b : ℝ}, a ≤ R + ε → b ≤ R + ε → a ≤ b →
      |radialProfileArg R ε a - radialProfileArg R ε b| ≤ b - a := by
    intro a b ha hb hab; rw [hL ha, hL hb]
    exact (abs_max_sub_max_le a b 0).trans_eq (by rw [abs_sub_comm, abs_of_nonneg (by linarith)])
  have h2 : ∀ {a b : ℝ}, R + ε ≤ a → R + ε ≤ b → a ≤ b →
      |radialProfileArg R ε a - radialProfileArg R ε b| ≤ b - a := by
    intro a b ha hb hab; rw [hR ha, hR hb]
    exact (abs_max_sub_max_le _ _ _).trans_eq (by
      rw [show (2 * (R + ε) - a) - (2 * (R + ε) - b) = b - a by ring,
        abs_of_nonneg (sub_nonneg.mpr hab)])
  by_cases hs : s ≤ R + ε
  · exact h1 (hts.trans hs) hs hts
  · by_cases ht : R + ε ≤ t
    · exact h2 ht (le_of_not_ge hs) hts
    · push Not at hs ht
      exact (abs_sub_le _ (radialProfileArg R ε (R + ε)) _).trans
        ((add_le_add (h1 ht.le le_rfl ht.le) (h2 le_rfl hs.le hs.le)).trans_eq (by ring))

private lemma radialProfilePhi_mem_hoelderClass (ω : ModulusOfContinuity) {R ε : ℝ}
    (hε : 0 < ε) (hRε : 2 * ε ≤ R) : radialProfilePhi ω R ε ∈ hoelderClass ω ℝ ℝ := by
  rw [mem_hoelderClass_iff]
  intro t s
  have harg_lip : |radialProfileArg R ε s - radialProfileArg R ε t| ≤ |t - s| := by
    rcases le_total s t with hst | hts
    · exact (abs_radialProfileArg_sub_le_of_le hε hRε hst).trans_eq
        (abs_of_nonneg (sub_nonneg.mpr hst)).symm
    · rw [abs_sub_comm, abs_sub_comm t s]
      exact (abs_radialProfileArg_sub_le_of_le hε hRε hts).trans_eq
        (abs_of_nonneg (sub_nonneg.mpr hts)).symm
  rw [Real.dist_eq, Real.dist_eq, radialProfilePhi_eq_sub_arg, radialProfilePhi_eq_sub_arg,
    show (ω (R + ε) - ω (radialProfileArg R ε s)) - (ω (R + ε) - ω (radialProfileArg R ε t)) =
      ω (radialProfileArg R ε t) - ω (radialProfileArg R ε s) by ring, abs_sub_comm]
  exact (ω.abs_apply_sub_le (radialProfileArg_nonneg hε hRε s)
    (radialProfileArg_nonneg hε hRε t)).trans (ω.mono (abs_nonneg _) harg_lip)

private lemma continuous_radialProfilePhi (ω : ModulusOfContinuity) {R ε : ℝ}
    (hε : 0 < ε) (hRε : 2 * ε ≤ R) : Continuous (radialProfilePhi ω R ε) :=
  continuous_of_mem_hoelderClass (radialProfilePhi_mem_hoelderClass ω hε hRε)

section WitnessConstruction

variable {d : ℕ} (ω : ModulusOfContinuity)

/-- Ball average of `u ↦ radialProfilePhi ω R ε (dist xbar u)` over `closedBall x₀ ε`. -/
noncomputable def radialProfileBallAvg (xbar x₀ : EuclideanSpace ℝ (Fin d)) (R ε : ℝ) : ℝ :=
  (volume.real (Metric.closedBall x₀ ε))⁻¹ *
    ∫ u in Metric.closedBall x₀ ε, radialProfilePhi ω R ε (dist xbar u) ∂volume

theorem radialProfileBallAvg_def (xbar x₀ : EuclideanSpace ℝ (Fin d)) (R ε : ℝ) :
    radialProfileBallAvg ω xbar x₀ R ε = (volume.real (Metric.closedBall x₀ ε))⁻¹ *
      ∫ u in Metric.closedBall x₀ ε, radialProfilePhi ω R ε (dist xbar u) ∂volume := by rfl

/-- When `dist xbar x₀ = R`, `radialProfileBallAvg` is `ω (R + ε) - ballAvg ω ε (xbar - x₀)`. -/
theorem radialProfileBallAvg_eq_sub_ballAvg {xbar x₀ : EuclideanSpace ℝ (Fin d)} {R ε : ℝ}
    (hε : 0 < ε) (hx₀ : dist xbar x₀ = R) :
    radialProfileBallAvg ω xbar x₀ R ε = ω (R + ε) - ballAvg ω ε (xbar - x₀) := by
  have hcongr : ∀ u ∈ Metric.closedBall x₀ ε,
      radialProfilePhi ω R ε (dist xbar u) = ω (R + ε) - ω (dist xbar u) := fun u hu ↦
    radialProfilePhi_of_nonneg_le ω dist_nonneg
      (by linarith [dist_triangle xbar x₀ u, dist_comm u x₀, Metric.mem_closedBall.mp hu])
  rw [radialProfileBallAvg_def, setIntegral_congr_fun measurableSet_closedBall hcongr,
    integral_sub (integrableOn_const (hs := volume_closedBall_ne_top x₀ ε))
      (integrableOn_omega_dist_closedBall ω xbar x₀ ε), setIntegral_const, smul_eq_mul, mul_sub,
    ← mul_assoc, inv_mul_cancel₀ (volume_real_closedBall_ne_zero x₀ hε), one_mul,
    ball_shift_avg_eq]

/-- Existence of a truncation radius `Rbar ∈ [R + ε, R + 3 * ε]` where `radialProfilePhi` matches
`radialProfileBallAvg`. -/
theorem exists_radialProfilePhi_eq_ballAvg {xbar x₀ : EuclideanSpace ℝ (Fin d)} {R ε : ℝ}
    (hε : 0 < ε) (hRε : 2 * ε ≤ R) (hx₀ : dist xbar x₀ = R) :
    ∃ Rbar ∈ Set.Icc (R + ε) (R + 3 * ε),
      radialProfilePhi ω R ε Rbar = radialProfileBallAvg ω xbar x₀ R ε := by
  let B0 := Metric.closedBall x₀ ε
  have hvol_pos : 0 < volume.real B0 := volume_real_closedBall_pos x₀ hε
  have hdu_up : ∀ u ∈ B0, dist xbar u ≤ R + ε := fun u hu ↦ by
    linarith [dist_triangle xbar x₀ u, dist_comm u x₀, Metric.mem_closedBall.mp hu]
  have hlow_pt : ∀ u ∈ B0, 0 ≤ radialProfilePhi ω R ε (dist xbar u) := fun u hu ↦ by
    rw [radialProfilePhi_of_nonneg_le ω dist_nonneg (hdu_up u hu)]
    exact sub_nonneg.mpr (ω.mono dist_nonneg (hdu_up u hu))
  have hhigh_pt : ∀ u ∈ B0,
      radialProfilePhi ω R ε (dist xbar u) ≤ radialProfilePhi ω R ε (R + 3 * ε) := fun u hu ↦ by
    rw [radialProfilePhi_of_nonneg_le ω dist_nonneg (hdu_up u hu), radialProfilePhi_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
      ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, show 2 * (R + ε) - (R + 3 * ε) = R - ε by ring]
    exact sub_le_sub_left (ω.mono (by linarith)
      (by linarith [dist_triangle xbar u x₀, Metric.mem_closedBall.mp hu])) _
  have hint : IntegrableOn (fun u ↦ radialProfilePhi ω R ε (dist xbar u)) B0 volume :=
    ((continuous_radialProfilePhi ω hε hRε).comp
      (continuous_const.dist continuous_id)).continuousOn.integrableOn_compact
      (isCompact_closedBall x₀ ε)
  have havg_nonneg : 0 ≤ radialProfileBallAvg ω xbar x₀ R ε :=
    mul_nonneg (inv_nonneg.mpr hvol_pos.le) (setIntegral_nonneg measurableSet_closedBall hlow_pt)
  have havg_le : radialProfileBallAvg ω xbar x₀ R ε ≤ radialProfilePhi ω R ε (R + 3 * ε) := by
    rw [radialProfileBallAvg_def]
    refine (mul_le_mul_of_nonneg_left (setIntegral_mono_on hint
      (integrableOn_const (hs := volume_closedBall_ne_top x₀ ε))
      measurableSet_closedBall hhigh_pt) (inv_nonneg.mpr hvol_pos.le)).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hvol_pos.ne', one_mul]
  have hphi_left : radialProfilePhi ω R ε (R + ε) = 0 := by
    rw [radialProfilePhi_of_nonneg_le ω (by linarith) le_rfl, sub_self]
  exact intermediate_value_Icc (by linarith) (continuous_radialProfilePhi ω hε hRε).continuousOn
    (hphi_left ▸ ⟨havg_nonneg, havg_le⟩)

/-- Truncated centered radial profile `Ψ(s)` supported in `closedBall xbar Rbar`. -/
noncomputable def truncatedRadialPsi (xbar x₀ : EuclideanSpace ℝ (Fin d)) (R ε Rbar : ℝ)
    (s : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if dist xbar s ≤ Rbar then
    radialProfilePhi ω R ε (dist xbar s) - radialProfileBallAvg ω xbar x₀ R ε
  else 0

theorem truncatedRadialPsi_def (xbar x₀ : EuclideanSpace ℝ (Fin d)) (R ε Rbar : ℝ) :
    truncatedRadialPsi ω xbar x₀ R ε Rbar = fun s ↦
      if dist xbar s ≤ Rbar then
        radialProfilePhi ω R ε (dist xbar s) - radialProfileBallAvg ω xbar x₀ R ε
      else 0 := by rfl

@[simp, grind =]
theorem truncatedRadialPsi_apply (xbar x₀ : EuclideanSpace ℝ (Fin d)) (R ε Rbar : ℝ)
    (s : EuclideanSpace ℝ (Fin d)) :
    truncatedRadialPsi ω xbar x₀ R ε Rbar s =
      if dist xbar s ≤ Rbar then
        radialProfilePhi ω R ε (dist xbar s) - radialProfileBallAvg ω xbar x₀ R ε
      else 0 := by rfl

/-- Whenever `radialProfilePhi ω R ε Rbar = radialProfileBallAvg ω xbar x₀ R ε` with
`dist xbar x₀ = R`, the truncated profile `truncatedRadialPsi` belongs to `H^ω(ℝ^d, ℝ)`. -/
theorem truncatedRadialPsi_mem_hoelderClass {xbar x₀ : EuclideanSpace ℝ (Fin d)} {R ε Rbar : ℝ}
    (hε : 0 < ε) (hRε : 2 * ε ≤ R) (_hx₀ : dist xbar x₀ = R)
    (hRbar : radialProfilePhi ω R ε Rbar = radialProfileBallAvg ω xbar x₀ R ε) :
    truncatedRadialPsi ω xbar x₀ R ε Rbar ∈ hoelderClass ω (EuclideanSpace ℝ (Fin d)) ℝ := by
  let g : ℝ → ℝ := fun r ↦
    if r ≤ Rbar then radialProfilePhi ω R ε r - radialProfileBallAvg ω xbar x₀ R ε else 0
  have hphi_h := mem_hoelderClass_iff.mp (radialProfilePhi_mem_hoelderClass ω hε hRε)
  have hg_le : ∀ {r₁ r₂ : ℝ}, r₁ ≤ r₂ → |g r₁ - g r₂| ≤ ω (r₂ - r₁) := by
    intro r₁ r₂ hr₁₂; dsimp only [g]
    by_cases h2 : r₂ ≤ Rbar
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hr₁₂.trans h2) h,
        ite_eq_left_iff.mpr fun h ↦ absurd h2 h, sub_sub_sub_cancel_right, ← Real.dist_eq]
      simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr₁₂)] using hphi_h r₂ r₁
    · by_cases h1 : r₁ ≤ Rbar
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
          sub_zero, ← hRbar, ← Real.dist_eq]
        exact (by simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h1)] using hphi_h Rbar r₁ :
          dist _ _ ≤ ω (Rbar - r₁)).trans (ω.mono (sub_nonneg.mpr h1) (by linarith))
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
          sub_self, abs_zero]
        exact ω.apply_nonneg (sub_nonneg.mpr hr₁₂)
  have hg_abs : ∀ r₁ r₂ : ℝ, |g r₁ - g r₂| ≤ ω |r₁ - r₂| := fun r₁ r₂ ↦ by
    rcases le_total r₁ r₂ with h | h
    · rw [abs_sub_comm r₁ r₂, abs_of_nonneg (sub_nonneg.mpr h)]; exact hg_le h
    · rw [abs_sub_comm (g r₁) (g r₂), abs_of_nonneg (sub_nonneg.mpr h)]; exact hg_le h
  rw [mem_hoelderClass_iff]
  intro t s; rw [Real.dist_eq, truncatedRadialPsi_apply, truncatedRadialPsi_apply]
  exact (hg_abs (dist xbar s) (dist xbar t)).trans
    (ω.mono (abs_nonneg _) (by simpa [dist_comm] using abs_dist_sub_le s t xbar))

private lemma setIntegral_closedBall_radialProfilePhi_eq_of_dist_eq
    {xbar z₁ z₂ : EuclideanSpace ℝ (Fin d)} {R ε : ℝ} (hdist : dist xbar z₁ = dist xbar z₂) :
    (∫ u in Metric.closedBall z₁ ε, radialProfilePhi ω R ε (dist xbar u)) =
      ∫ u in Metric.closedBall z₂ ε, radialProfilePhi ω R ε (dist xbar u) := by
  have hshift : ∀ z : EuclideanSpace ℝ (Fin d),
      (∫ u in Metric.closedBall z ε, radialProfilePhi ω R ε (dist xbar u)) =
        ∫ w in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε,
          radialProfilePhi ω R ε ‖(xbar - z) - w‖ := fun z ↦ by
    have hpre : (fun w : EuclideanSpace ℝ (Fin d) ↦ z + w) ⁻¹' Metric.closedBall z ε =
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε := by
      ext w; simp [Metric.mem_closedBall, dist_eq_norm]
    rw [← (measurePreserving_add_left volume z).setIntegral_preimage_emb
      (Homeomorph.addLeft z).measurableEmbedding
      (fun u ↦ radialProfilePhi ω R ε (dist xbar u)) (Metric.closedBall z ε), hpre]
    exact setIntegral_congr_fun measurableSet_closedBall fun _ _ ↦ by
      rw [dist_eq_norm, sub_add_eq_sub_sub]
  rw [hshift z₁, hshift z₂]
  rcases exists_linearIsometryEquiv_map_eq
    (show ‖xbar - z₁‖ = ‖xbar - z₂‖ by simpa [dist_eq_norm] using hdist) with ⟨L, hL⟩
  have hpreL : L ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε := by
    ext w; simp [Metric.mem_closedBall, dist_eq_norm]
  rw [← hL, ← L.measurePreserving.setIntegral_preimage_emb L.toHomeomorph.measurableEmbedding
    (fun w ↦ radialProfilePhi ω R ε ‖L (xbar - z₁) - w‖) (Metric.closedBall 0 ε), hpreL]
  exact setIntegral_congr_fun measurableSet_closedBall fun _ _ ↦ by rw [← L.map_sub, L.norm_map]

/-- On every closed ball `closedBall z ε` whose center satisfies either `dist xbar z = R` or
`R + 4 * ε ≤ dist xbar z`, the integral of `truncatedRadialPsi` vanishes. -/
theorem setIntegral_closedBall_truncatedRadialPsi_eq_zero
    {xbar x₀ z : EuclideanSpace ℝ (Fin d)} {R ε Rbar : ℝ} (hε : 0 < ε) (hRε : 2 * ε ≤ R)
    (hx₀ : dist xbar x₀ = R) (hRbar_mem : Rbar ∈ Set.Icc (R + ε) (R + 3 * ε))
    (hRbar_eq : radialProfilePhi ω R ε Rbar = radialProfileBallAvg ω xbar x₀ R ε)
    (hz : dist xbar z = R ∨ R + 4 * ε ≤ dist xbar z) :
    (∫ u in Metric.closedBall z ε, truncatedRadialPsi ω xbar x₀ R ε Rbar u ∂volume) = 0 := by
  rcases hz with hz_eq | hz_far
  · have hsub : ∀ u ∈ Metric.closedBall z ε, truncatedRadialPsi ω xbar x₀ R ε Rbar u =
        radialProfilePhi ω R ε (dist xbar u) - radialProfileBallAvg ω xbar x₀ R ε := fun u hu ↦ by
      have hdu : dist xbar u ≤ Rbar := by
        linarith [dist_triangle xbar z u, dist_comm u z, Metric.mem_closedBall.mp hu, hRbar_mem.1]
      rw [truncatedRadialPsi_apply, ite_eq_left_iff.mpr fun h ↦ absurd hdu h]
    have hint : IntegrableOn (fun u ↦ radialProfilePhi ω R ε (dist xbar u))
        (Metric.closedBall z ε) volume :=
      ((continuous_radialProfilePhi ω hε hRε).comp
        (continuous_const.dist continuous_id)).continuousOn.integrableOn_compact
        (isCompact_closedBall z ε)
    have hvol_eq :
        volume.real (Metric.closedBall z ε) = volume.real (Metric.closedBall x₀ ε) := by
      simp [MeasureTheory.measureReal_def, Measure.addHaar_closedBall_center volume z ε,
        Measure.addHaar_closedBall_center volume x₀ ε]
    rw [setIntegral_congr_fun measurableSet_closedBall hsub,
      integral_sub hint (integrableOn_const (hs := volume_closedBall_ne_top z ε)),
      setIntegral_const, smul_eq_mul,
      setIntegral_closedBall_radialProfilePhi_eq_of_dist_eq ω (hz_eq.trans hx₀.symm),
      hvol_eq, radialProfileBallAvg_def, ← mul_assoc,
      mul_inv_cancel₀ (volume_real_closedBall_ne_zero x₀ hε), one_mul, sub_self]
  · refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
    have hdu : Rbar ≤ dist xbar u := by
      linarith [dist_triangle xbar u z, Metric.mem_closedBall.mp hu, hRbar_mem.2]
    rw [truncatedRadialPsi_apply]; split_ifs with hle
    · rw [le_antisymm hle hdu, hRbar_eq, sub_self]
    · rfl

/-- At the center `xbar`, `truncatedRadialPsi` evaluates to `ballAvg ω ε (xbar - x₀)`. -/
theorem truncatedRadialPsi_self {xbar x₀ : EuclideanSpace ℝ (Fin d)} {R ε Rbar : ℝ}
    (hε : 0 < ε) (hRε : 2 * ε ≤ R) (hx₀ : dist xbar x₀ = R)
    (hRbar_mem : Rbar ∈ Set.Icc (R + ε) (R + 3 * ε)) :
    truncatedRadialPsi ω xbar x₀ R ε Rbar xbar = ballAvg ω ε (xbar - x₀) := by
  have h0_le : dist xbar xbar ≤ Rbar := by rw [dist_self]; linarith [hRbar_mem.1]
  rw [truncatedRadialPsi_apply, ite_eq_left_iff.mpr fun h ↦ absurd h0_le h, dist_self,
    radialProfilePhi_of_nonneg_le ω le_rfl (by linarith), ω.map_zero, sub_zero,
    radialProfileBallAvg_eq_sub_ballAvg ω hε hx₀, sub_sub_cancel]

end WitnessConstruction

end RadialWitness

/-! ### 5. Exact Uniform Recovery Error and Small-Radius Optimality -/

section UniformOptimalRecovery

variable {d : ℕ} [NeZero d] {T : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace T]
  {X : Type*} [MetricSpace X] [AddCommMonoid X] [DistribMulAction ℝ X] [IsLSpace X]
  {ω : ModulusOfContinuity} {n : ℕ} [NeZero n]

section WithSeparation

variable (P : ConvexifyingOperator X) (x : Fin n → EuclideanSpace ℝ (Fin d))
  {xbar : EuclideanSpace ℝ (Fin d)} {R : ℝ} {i₀ : Fin n} {ε : ℝ}

omit [NeZero d] [NeZero n] in
/-- Lower bound on the optimal uniform recovery error of `P` whenever `X^inv ∩ X^c ≠ {0}` and
the radius `ε > 0` satisfies `2 * ε ≤ R` and the `4 * ε` annulus separation around `xbar ∈ T`. -/
theorem le_optimalRecoveryError_uniformRecovery_of_separation
    (hxbar : xbar ∈ T) (hi₀ : dist xbar (x i₀) = R) (hε : 0 < ε) (hRε : 2 * ε ≤ R)
    (hB : ∀ i : Fin n, Metric.closedBall (x i) ε ⊆ T)
    (hsep : ∀ i : Fin n, dist xbar (x i) = R ∨ R + 4 * ε ≤ dist xbar (x i))
    (hex : ∃ y : X, IsInvertibleElem y ∧ IsConvexElem y ∧ y ≠ 0) :
    ENNReal.ofReal (ballAvg ω ε (xbar - x i₀)) ≤
      optimalRecoveryError
        (fun f : BoundedMeasurableFun T X ↦ f.compNonexpansive P P.nonexpansive)
        (hoelderBMFSet ω T X)
        (meanValueInfo P (Measure.comap Subtype.val volume)
          (fun i ↦ Subtype.val ⁻¹' Metric.closedBall (x i) ε)) := by
  let μT : Measure T := Measure.comap Subtype.val volume
  let B : Fin n → Set T := fun i ↦ Subtype.val ⁻¹' Metric.closedBall (x i) ε
  have hT_meas := (isCompact_iff_compactSpace.mpr ‹CompactSpace T›).isClosed.measurableSet
  rcases hex with ⟨y₀, hy₀i, hy₀c, hy₀ne⟩
  rcases exists_invertible_convex_unit_of_ne_zero hy₀i hy₀c hy₀ne with ⟨y, hyi, hyc, hyd⟩
  rcases exists_radialProfilePhi_eq_ballAvg ω hε hRε hi₀ with ⟨Rbar, hRbar_mem, hRbar_eq⟩
  have hPsi_T :
      (fun t : T ↦ truncatedRadialPsi ω xbar (x i₀) R ε Rbar t.1) ∈ hoelderClass ω T ℝ :=
    mem_hoelderClass_iff.mpr fun t s ↦
      mem_hoelderClass_iff.mp (truncatedRadialPsi_mem_hoelderClass ω hε hRε hi₀ hRbar_eq) t.1 s.1
  let u : BoundedMeasurableFun T ℝ := BoundedMeasurableFun.ofHoelder hPsi_T
  have hu_eq : (u : T → ℝ) = fun t : T ↦ truncatedRadialPsi ω xbar (x i₀) R ε Rbar t.1 :=
    funext (BoundedMeasurableFun.ofHoelder_apply hPsi_T)
  have hy'i : IsInvertibleElem (invElem y) := hyi.invElem
  have hy'c : IsConvexElem (invElem y) := (hyi.isConvexElem_invElem hyc).2
  have hf : u.signedLift y ∈ hoelderBMFSet ω T X := mem_hoelderBMFSet_iff.mpr <| by
    rw [funext (u.signedLift_apply y), hu_eq]
    exact signedLift_mem_hoelderClass hPsi_T hyi hyc hyd.le
  have hg : u.signedLift (invElem y) ∈ hoelderBMFSet ω T X := mem_hoelderBMFSet_iff.mpr <| by
    rw [funext (u.signedLift_apply (invElem y)), hu_eq]
    exact signedLift_mem_hoelderClass hPsi_T hy'i hy'c ((dist_invElem_zero hyi).trans_le hyd.le)
  have hzero_u : ∀ i : Fin n, ∫ s in B i, u s ∂μT = 0 := fun i ↦ by
    simp only [u, BoundedMeasurableFun.ofHoelder_apply]
    rw [setIntegral_comap_volume_preimage_eq hT_meas measurableSet_closedBall (hB i)]
    exact setIntegral_closedBall_truncatedRadialPsi_eq_zero ω hε hRε hi₀ hRbar_mem hRbar_eq
      (hsep i)
  have hI : meanValueInfo P μT B ⟨u.signedLift y, hf⟩ =
      meanValueInfo P μT B ⟨u.signedLift (invElem y), hg⟩ := by
    ext i; rw [meanValueInfo_apply, meanValueInfo_apply, setLIntegral_signedLift P μT _ u hyi hyc,
      setLIntegral_signedLift P μT _ u hy'i hy'c, hzero_u i, posPart_of_nonneg le_rfl,
      negPart_of_nonneg le_rfl]
    simp [zero_smul_semilinear]
  have hlow := ofReal_half_dist_le_optimalRecoveryError
    (Λ := fun h : BoundedMeasurableFun T X ↦ h.compNonexpansive P P.nonexpansive)
    (W := hoelderBMFSet ω T X) (I := meanValueInfo P μT B) hf hg hI
  let tbar : T := ⟨xbar, hxbar⟩
  have hut : u tbar = ballAvg ω ε (xbar - x i₀) := by
    rw [BoundedMeasurableFun.ofHoelder_apply]
    exact truncatedRadialPsi_self ω hε hRε hi₀ hRbar_mem
  have hnn : 0 ≤ ballAvg ω ε (xbar - x i₀) := ballAvg_nonneg ω ε _
  have hdist : 2 * ballAvg ω ε (xbar - x i₀) ≤ dist
      ((u.signedLift y).compNonexpansive P P.nonexpansive)
      ((u.signedLift (invElem y)).compNonexpansive P P.nonexpansive) := by
    refine le_trans ?_ (BoundedMeasurableFun.dist_apply_le_dist _ _ tbar)
    rw [BoundedMeasurableFun.compNonexpansive_apply, BoundedMeasurableFun.compNonexpansive_apply,
      BoundedMeasurableFun.signedLift_apply, signedLift_of_nonneg (hut ▸ hnn),
      BoundedMeasurableFun.signedLift_apply, signedLift_of_nonneg (hut ▸ hnn), hut,
      P.apply_eq_self_of_isConvexElem (hyc.smul _), P.apply_eq_self_of_isConvexElem (hy'c.smul _),
      IsLSpace.dist_smul_eq, abs_of_nonneg hnn, dist_self_invElem_eq_two_mul hyi hyc, hyd]
    linarith
  exact le_trans (ENNReal.ofReal_le_ofReal (by linarith)) hlow

/-- Exact optimal uniform recovery error of `P` under the separation condition around `xbar ∈ T`.
-/
theorem optimalRecoveryError_uniformRecovery_eq_of_separation
    (hxbar : xbar ∈ T) (hi₀ : dist xbar (x i₀) = R) (hR_le : ∀ i : Fin n, R ≤ dist xbar (x i))
    (hmax : ∀ t ∈ T, (⨅ i : Fin n, dist t (x i)) ≤ R) (hε : 0 < ε) (hRε : 2 * ε ≤ R)
    (hB : ∀ i : Fin n, Metric.closedBall (x i) ε ⊆ T)
    (hsep : ∀ i : Fin n, dist xbar (x i) = R ∨ R + 4 * ε ≤ dist xbar (x i))
    (hex : ∃ y : X, IsInvertibleElem y ∧ IsConvexElem y ∧ y ≠ 0) :
    optimalRecoveryError
        (fun f : BoundedMeasurableFun T X ↦ f.compNonexpansive P P.nonexpansive)
        (hoelderBMFSet ω T X) (meanValueInfo P (Measure.comap Subtype.val volume)
          (fun i ↦ Subtype.val ⁻¹' Metric.closedBall (x i) ε)) =
      ENNReal.ofReal (sSup {r : ℝ | ∃ t : T, r = ⨅ i : Fin n,
        ((Measure.comap (Subtype.val : T → EuclideanSpace ℝ (Fin d)) volume).real
            (Subtype.val ⁻¹' Metric.closedBall (x i) ε))⁻¹ *
          ∫ s in Subtype.val ⁻¹' Metric.closedBall (x i) ε, ω (dist t s)
            ∂Measure.comap Subtype.val volume}) := by
  refine le_antisymm (optimalRecoveryError_uniformRecovery_le P x hε hB) ?_
  rw [sSup_min_domain_ballAvg_eq_ballAvg ω x hxbar hi₀ hR_le hmax hε hB]
  exact le_optimalRecoveryError_uniformRecovery_of_separation P x hxbar hi₀ hε hRε hB hsep hex

/-- Optimality of `uniformRecoveryMethod` under the separation condition around `xbar ∈ T`. -/
theorem isOptimalRecoveryMethod_uniformRecoveryMethod_of_separation
    (hxbar : xbar ∈ T) (hi₀ : dist xbar (x i₀) = R) (hR_le : ∀ i : Fin n, R ≤ dist xbar (x i))
    (hmax : ∀ t ∈ T, (⨅ i : Fin n, dist t (x i)) ≤ R) (hε : 0 < ε) (hRε : 2 * ε ≤ R)
    (hB : ∀ i : Fin n, Metric.closedBall (x i) ε ⊆ T)
    (hsep : ∀ i : Fin n, dist xbar (x i) = R ∨ R + 4 * ε ≤ dist xbar (x i))
    (hex : ∃ y : X, IsInvertibleElem y ∧ IsConvexElem y ∧ y ≠ 0) :
    IsOptimalRecoveryMethod
      (fun f : BoundedMeasurableFun T X ↦ f.compNonexpansive P P.nonexpansive)
      (hoelderBMFSet ω T X) (meanValueInfo P (Measure.comap Subtype.val volume)
        (fun i ↦ Subtype.val ⁻¹' Metric.closedBall (x i) ε))
      (uniformRecoveryMethod (fun i ↦ (⟨x i, hB i (Metric.mem_closedBall_self hε.le)⟩ : T))) := by
  refine IsOptimalRecoveryMethod.of_recoveryError_le_of_le
    (recoveryError_uniformRecoveryMethod_le P x hε hB) ?_
  rw [sSup_min_domain_ballAvg_eq_ballAvg ω x hxbar hi₀ hR_le hmax hε hB]
  exact le_optimalRecoveryError_uniformRecovery_of_separation P x hxbar hi₀ hε hRε hB hsep hex

end WithSeparation

/-- Small-radius exact optimal uniform recovery of the convexifying operator `P` on `H^ω(T, X)`
from Euclidean ball averages: for any compact `T ⊆ ℝ^d` (`d ≥ 1`), interior centers
`x : Fin n → ℝ^d` (`n ≥ 1`), and $L$-space `X` with `X^inv ∩ X^c ≠ {0}`, there exists `ε₀ > 0`
such that for every `0 < ε ≤ ε₀`, all balls `closedBall (x i) ε` lie in `T`, the optimal recovery
error equals the maximum-minimum ball average, and `uniformRecoveryMethod` is optimal. -/
theorem exists_small_radius_optimal_uniformRecovery (P : ConvexifyingOperator X)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (hx : ∀ i : Fin n, x i ∈ interior T)
    (hex : ∃ y : X, IsInvertibleElem y ∧ IsConvexElem y ∧ y ≠ 0) :
    ∃ ε₀ > 0, ∀ ⦃ε : ℝ⦄, 0 < ε → ε ≤ ε₀ →
      (∀ i : Fin n, Metric.closedBall (x i) ε ⊆ T) ∧
      optimalRecoveryError
          (fun f : BoundedMeasurableFun T X ↦ f.compNonexpansive P P.nonexpansive)
          (hoelderBMFSet ω T X) (meanValueInfo P (Measure.comap Subtype.val volume)
            (fun i ↦ Subtype.val ⁻¹' Metric.closedBall (x i) ε)) =
        ENNReal.ofReal (sSup {r : ℝ | ∃ t : T, r = ⨅ i : Fin n,
          ((Measure.comap (Subtype.val : T → EuclideanSpace ℝ (Fin d)) volume).real
              (Subtype.val ⁻¹' Metric.closedBall (x i) ε))⁻¹ *
            ∫ s in Subtype.val ⁻¹' Metric.closedBall (x i) ε, ω (dist t s)
              ∂Measure.comap Subtype.val volume}) ∧
      IsOptimalRecoveryMethod
        (fun f : BoundedMeasurableFun T X ↦ f.compNonexpansive P P.nonexpansive)
        (hoelderBMFSet ω T X) (meanValueInfo P (Measure.comap Subtype.val volume)
          (fun i ↦ Subtype.val ⁻¹' Metric.closedBall (x i) ε))
        (uniformRecoveryMethod (fun i ↦ (⟨x i, interior_subset (hx i)⟩ : T))) := by
  rcases exists_small_radius_separation (isCompact_iff_compactSpace.mpr inferInstance) x hx with
    ⟨xbar, R, i₀, ε₀, hxbar, _, hi₀, hmax, hR_le, hε₀_pos, hsep_all⟩
  refine ⟨ε₀, hε₀_pos, fun ε hε hε_le ↦ ?_⟩
  rcases hsep_all hε hε_le with ⟨hB, hRε, hsep⟩
  exact ⟨hB,
    optimalRecoveryError_uniformRecovery_eq_of_separation P x hxbar hi₀ hR_le hmax hε hRε hB hsep
      hex,
    isOptimalRecoveryMethod_uniformRecoveryMethod_of_separation P x hxbar hi₀ hR_le hmax hε hRε hB
      hsep hex⟩

/-- Concrete non-vacuity witness on `closedBall 0 2 ⊆ ℝ¹` with two interior centers and positive
optimal uniform recovery error for `ModulusOfContinuity.id`. -/
theorem nonvacuity_uniformRecovery_two_centers :
    let T : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 2
    let x : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![EuclideanSpace.single 0 (-1 / 2), EuclideanSpace.single 0 (1 / 2)]
    (∀ i : Fin 2, x i ∈ interior T) ∧ ∃ ε₀ > 0, ∀ ⦃ε : ℝ⦄, 0 < ε → ε ≤ ε₀ →
      0 < optimalRecoveryError
        (fun f : BoundedMeasurableFun T ℝ ↦ f.compNonexpansive (ConvexifyingOperator.id ℝ)
          (ConvexifyingOperator.id ℝ).nonexpansive)
        (hoelderBMFSet ModulusOfContinuity.id T ℝ)
        (meanValueInfo (ConvexifyingOperator.id ℝ) (Measure.comap Subtype.val volume)
          (fun i ↦ Subtype.val ⁻¹' Metric.closedBall (x i) ε)) := by
  intro T x
  have hx : ∀ i : Fin 2, x i ∈ interior T := fun i ↦ by
    refine mem_interior.mpr ⟨Metric.ball 0 2, Metric.ball_subset_closedBall,
      Metric.isOpen_ball, ?_⟩
    fin_cases i <;> simp [x, Metric.mem_ball, dist_zero_right, PiLp.norm_single] <;> norm_num
  rcases exists_small_radius_separation (isCompact_closedBall 0 2) x hx with
    ⟨xbar, R, i₀, ε₀, hxbar, _, hi₀, hmax, hR_le, hε₀_pos, hsep_all⟩
  refine ⟨hx, ε₀, hε₀_pos, fun ε hε hε_le ↦ ?_⟩
  rcases hsep_all hε hε_le with ⟨hB, hRε, hsep⟩
  have hex : ∃ y : ℝ, IsInvertibleElem y ∧ IsConvexElem y ∧ y ≠ 0 :=
    ⟨1, isInvertibleElem_iff.mpr ⟨-1, by norm_num⟩, isConvexElem_of_module 1, one_ne_zero⟩
  rw [optimalRecoveryError_uniformRecovery_eq_of_separation (ω := ModulusOfContinuity.id)
    (ConvexifyingOperator.id ℝ) x hxbar hi₀ hR_le hmax hε hRε hB hsep hex,
    sSup_min_domain_ballAvg_eq_ballAvg ModulusOfContinuity.id x hxbar hi₀ hR_le hmax hε hB,
    ENNReal.ofReal_pos, ballAvg_apply]
  have hlow : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) ε,
      R - ε ≤ ModulusOfContinuity.id ‖(xbar - x i₀) - u‖ := fun u hu ↦ by
    rw [ModulusOfContinuity.id_apply]
    have hu_norm : ‖u‖ ≤ ε := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have hxv : ‖xbar - x i₀‖ = R := by simpa [dist_eq_norm] using hi₀
    linarith [norm_sub_norm_le (xbar - x i₀) u]
  have hvol_pos := volume_real_closedBall_pos (0 : EuclideanSpace ℝ (Fin 1)) hε
  refine mul_pos (inv_pos.mpr hvol_pos) ((mul_pos hvol_pos (by linarith : 0 < R - ε)).trans_le ?_)
  rw [← smul_eq_mul, ← setIntegral_const]
  exact setIntegral_mono_on (integrableOn_const (hs := volume_closedBall_ne_top 0 ε))
    (integrableOn_omega_norm_sub ModulusOfContinuity.id ε (xbar - x i₀))
    measurableSet_closedBall hlow

end UniformOptimalRecovery

end Papers.arxiv_2508_18747
