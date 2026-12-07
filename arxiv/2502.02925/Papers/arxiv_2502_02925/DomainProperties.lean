module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Zoen-Git Hiew, Tongseok Lim, Brendan
   Pass, Marcelo Cruz de Souza, "Data denoising with self consistency, variance maximization,
   and the Kantorovich dominance", arXiv:2502.02925 (v2), https://arxiv.org/abs/2502.02925.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02925.Defs
public import Papers.arxiv_2502_02925.KantorovichOptimization
public import Papers.arxiv_2502_02925.SelfConsistency
import all Papers.arxiv_2502_02925.Defs

/-!
# Domain Properties and Cross-Section Syntheses (`arxiv:2502.02925`, Sections 4.2–4.3)

Formalization of the structural properties asserted for the example domains from Section 2 in
Sections 4.2 and 4.3 of Joshua Zoen-Git Hiew, Tongseok Lim, Brendan Pass, and Marcelo Cruz de
Souza, *"Data denoising with self consistency, variance maximization, and the Kantorovich
dominance"* (`arXiv:2502.02925v2`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_02925.isCone_monotoneDomain`,
  `Papers.arxiv_2502_02925.isTranslationInvariant_monotoneDomain`:
  $\mathcal{D}_{\mathrm{MON}}$ is a translation-invariant cone.
* `Papers.arxiv_2502_02925.isCone_discreteDomain`,
  `Papers.arxiv_2502_02925.isTranslationInvariant_discreteDomain`,
  `Papers.arxiv_2502_02925.isCone_fixedWeightDiscreteDomain`,
  `Papers.arxiv_2502_02925.isTranslationInvariant_fixedWeightDiscreteDomain`:
  $\mathcal{D}^m$ and $\mathcal{D}^m_u$ are translation-invariant cones.
* `Papers.arxiv_2502_02925.not_isCone_lipschitzCurveDomain`:
  bounded Lipschitz curve domains $\mathcal{D}_L$ on compact convex $\Omega$ need not be cones.
* `Papers.arxiv_2502_02925.isClosedUnderWeakOptimizers_discreteDomain`,
  `Papers.arxiv_2502_02925.isClosedUnderWeakOptimizers_fixedWeightDiscreteDomain`,
  `Papers.arxiv_2502_02925.kdrOptSet_mem_selfConsistOptSet_discreteDomain`,
  `Papers.arxiv_2502_02925.kdrOptSet_mem_selfConsistOptSet_fixedWeightDiscreteDomain`:
  $\mathcal{D}^m$ and $\mathcal{D}^m_u$ are closed under weak optimizers, so KDR optimizers on
  $\mathcal{D}^m$ and $\mathcal{D}^m_u$ satisfy convex order and solve problems `(2)`, `(4)`,
  and `(5)`.

## Source correspondence & errata

`KantorovichOrder-SIMODS-ver3.tex`, lines 898 and 992
(`arXiv:2502.02925v2`). Errata: None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
open scoped Papers.arxiv_2502_02925

namespace Papers.arxiv_2502_02925

section DomainStructure

private lemma isSupportedIn_univ_local {d : ℕ} (μ : W2Space d) : isSupportedIn Set.univ μ := by
  rw [isSupportedIn_iff, measure_univ]

/-- The monotone planar domain $\mathcal{D}_{\mathrm{MON}}$ is a cone (Section 4.2). -/
theorem isCone_monotoneDomain : IsCone monotoneDomain := by
  intro μ hμ c _hc
  have hmono := isMonotoneSet_iff.mp (mem_monotoneDomain_iff.mp hμ)
  rw [mem_monotoneDomain_iff, isMonotoneSet_iff]
  rcases eq_or_ne c 0 with rfl | hc0
  · have hzero : w2Measure (dilation (0 : ℝ) μ) = Measure.dirac 0 := by
      rw [w2Measure_dilation, show (fun x : Euc 2 ↦ (0 : ℝ) • x) = fun _ ↦ 0 from
        funext fun x ↦ zero_smul ℝ x, Measure.map_const, measure_univ, one_smul]
    have hsub : (w2Measure (dilation (0 : ℝ) μ)).support ⊆ ({0} : Set (Euc 2)) := by
      rw [hzero]; exact Measure.support_subset_of_isClosed isClosed_singleton (by simp)
    intro x hx y hy
    rcases hsub hx, hsub hy with ⟨rfl, rfl⟩
    simp
  · let Γ : Set (Euc 2) := {z : Euc 2 | c⁻¹ • z ∈ (w2Measure μ).support}
    have hΓ_closed : IsClosed Γ :=
      Measure.isClosed_support.preimage (continuous_const_smul c⁻¹)
    have hpre : (fun x : Euc 2 ↦ c • x) ⁻¹' Γ = (w2Measure μ).support := by
      ext x; simp [Γ, smul_smul, inv_mul_cancel₀ hc0]
    have hsupp : (w2Measure (dilation c μ)).support ⊆ Γ := by
      refine support_subset_of_isSupportedIn hΓ_closed ?_
      rw [isSupportedIn_iff, w2Measure_dilation,
        Measure.map_apply (continuous_const_smul c).measurable hΓ_closed.measurableSet, hpre]
      exact isSupportedIn_iff.mp (isSupportedIn_of_support_subset
        (Measure.isClosed_support (μ := w2Measure μ)).measurableSet Subset.rfl)
    intro x hx y hy
    have hxy := hmono _ (hsupp hx) _ (hsupp hy)
    have hfac : (y 0 - x 0) * (y 1 - x 1) =
        c ^ 2 * (((c⁻¹ • y) 0 - (c⁻¹ • x) 0) * ((c⁻¹ • y) 1 - (c⁻¹ • x) 1)) := by
      simp only [PiLp.smul_apply, smul_eq_mul]
      field_simp [hc0]
    rw [hfac]
    exact mul_nonneg (sq_nonneg c) hxy

/-- The monotone planar domain $\mathcal{D}_{\mathrm{MON}}$ is translation invariant
(Section 4.2). -/
theorem isTranslationInvariant_monotoneDomain : IsTranslationInvariant monotoneDomain := by
  intro μ hμ k
  have hmono := isMonotoneSet_iff.mp (mem_monotoneDomain_iff.mp hμ)
  rw [mem_monotoneDomain_iff, isMonotoneSet_iff]
  let Γ : Set (Euc 2) := {z : Euc 2 | z - k ∈ (w2Measure μ).support}
  have hΓ_closed : IsClosed Γ :=
    Measure.isClosed_support.preimage (continuous_sub_right k)
  have hpre : (fun x : Euc 2 ↦ x + k) ⁻¹' Γ = (w2Measure μ).support := by
    ext x; simp [Γ]
  have hsupp : (w2Measure (translate k μ)).support ⊆ Γ := by
    refine support_subset_of_isSupportedIn hΓ_closed ?_
    rw [isSupportedIn_iff, w2Measure_translate,
      Measure.map_apply (continuous_add_const k).measurable hΓ_closed.measurableSet, hpre]
    exact isSupportedIn_iff.mp (isSupportedIn_of_support_subset
      (Measure.isClosed_support (μ := w2Measure μ)).measurableSet Subset.rfl)
  intro x hx y hy
  have hxy := hmono _ (hsupp hx) _ (hsupp hy)
  simpa only [PiLp.sub_apply, sub_sub_sub_cancel_right] using hxy

private lemma w2Measure_dilation_finset_sum_dirac {d m : ℕ} (c : ℝ) {μ : W2Space d}
    (x : Fin m → Euc d) (u : Fin m → ℝ)
    (hμ : w2Measure μ = ∑ i, ENNReal.ofReal (u i) • Measure.dirac (x i)) :
    w2Measure (dilation c μ) = ∑ i, ENNReal.ofReal (u i) • Measure.dirac (c • x i) := by
  rw [w2Measure_dilation, hμ,
    Measure.map_finset_sum' (continuous_const_smul c).measurable.aemeasurable]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Measure.map_smul _ (continuous_const_smul c).measurable.aemeasurable,
      Measure.map_dirac' (continuous_const_smul c).measurable]

private lemma w2Measure_translate_finset_sum_dirac {d m : ℕ} (k : Euc d) {μ : W2Space d}
    (x : Fin m → Euc d) (u : Fin m → ℝ)
    (hμ : w2Measure μ = ∑ i, ENNReal.ofReal (u i) • Measure.dirac (x i)) :
    w2Measure (translate k μ) = ∑ i, ENNReal.ofReal (u i) • Measure.dirac (x i + k) := by
  rw [w2Measure_translate, hμ,
    Measure.map_finset_sum' (continuous_add_const k).measurable.aemeasurable]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Measure.map_smul _ (continuous_add_const k).measurable.aemeasurable,
      Measure.map_dirac' (continuous_add_const k).measurable]

/-- The bounded-cardinality discrete domain $\mathcal{D}^m$ is a cone (Section 4.2). -/
theorem isCone_discreteDomain (d m : ℕ) : IsCone (discreteDomain d m) := by
  intro μ hμ c _hc
  obtain ⟨x, u, hu0, hu1, hμeq⟩ := mem_discreteDomain_iff.mp hμ
  exact mem_discreteDomain_iff.mpr
    ⟨fun i ↦ c • x i, u, hu0, hu1, w2Measure_dilation_finset_sum_dirac c x u hμeq⟩

/-- The bounded-cardinality discrete domain $\mathcal{D}^m$ is translation invariant
(Section 4.2). -/
theorem isTranslationInvariant_discreteDomain (d m : ℕ) :
    IsTranslationInvariant (discreteDomain d m) := by
  intro μ hμ k
  obtain ⟨x, u, hu0, hu1, hμeq⟩ := mem_discreteDomain_iff.mp hμ
  exact mem_discreteDomain_iff.mpr
    ⟨fun i ↦ x i + k, u, hu0, hu1, w2Measure_translate_finset_sum_dirac k x u hμeq⟩

/-- The fixed-weight discrete domain $\mathcal{D}^m_u$ is a cone (Section 4.2). -/
theorem isCone_fixedWeightDiscreteDomain {d m : ℕ} (u : Fin m → ℝ) :
    IsCone (fixedWeightDiscreteDomain (d := d) u) := by
  intro μ hμ c _hc
  obtain ⟨x, hμeq⟩ := mem_fixedWeightDiscreteDomain_iff.mp hμ
  exact mem_fixedWeightDiscreteDomain_iff.mpr
    ⟨fun i ↦ c • x i, w2Measure_dilation_finset_sum_dirac c x u hμeq⟩

/-- The fixed-weight discrete domain $\mathcal{D}^m_u$ is translation invariant (Section 4.2). -/
theorem isTranslationInvariant_fixedWeightDiscreteDomain {d m : ℕ} (u : Fin m → ℝ) :
    IsTranslationInvariant (fixedWeightDiscreteDomain (d := d) u) := by
  intro μ hμ k
  obtain ⟨x, hμeq⟩ := mem_fixedWeightDiscreteDomain_iff.mp hμ
  exact mem_fixedWeightDiscreteDomain_iff.mpr
    ⟨fun i ↦ x i + k, w2Measure_translate_finset_sum_dirac k x u hμeq⟩

/-- Bounded Lipschitz curve domains $\mathcal{D}_L$ on compact convex $\Omega$ are in general not
cones (Section 4.2 remark). -/
theorem not_isCone_lipschitzCurveDomain :
    ∃ (Ω : Set (Euc 1)) (L T : ℝ),
      IsCompact Ω ∧ Convex ℝ Ω ∧ 0 < L ∧ 0 < T ∧ ¬ IsCone (lipschitzCurveDomain Ω L T) := by
  refine ⟨Metric.closedBall (0 : Euc 1) 1, 1, 1, isCompact_closedBall 0 1,
    convex_closedBall 0 1, zero_lt_one, zero_lt_one, fun hcone ↦ ?_⟩
  let x₁ : Euc 1 := WithLp.toLp 2 ![1]
  have hx₁_norm : ‖x₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [x₁]
  have hx₁_mem : diracW2 x₁ ∈ lipschitzCurveDomain (Metric.closedBall (0 : Euc 1) 1) 1 1 := by
    refine mem_lipschitzCurveDomain_iff.mpr ⟨fun _ ↦ x₁,
      mem_lipschitzCurves_iff.mpr ⟨fun _ ↦ by simpa [Metric.mem_closedBall, dist_zero_right]
          using hx₁_norm.le,
        fun s t ↦ by simp⟩,
      fun y hy ↦ ?_⟩
    have hsub : (w2Measure (diracW2 x₁)).support ⊆ ({x₁} : Set (Euc 1)) := by
      rw [w2Measure_diracW2]
      exact Measure.support_subset_of_isClosed isClosed_singleton (by simp)
    rcases hsub hy with rfl
    exact ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, rfl⟩
  have hdil : dilation 2 (diracW2 x₁) ∈
      lipschitzCurveDomain (Metric.closedBall (0 : Euc 1) 1) 1 1 :=
    hcone (diracW2 x₁) hx₁_mem 2 (by norm_num)
  obtain ⟨α, hα, hsupp⟩ := mem_lipschitzCurveDomain_iff.mp hdil
  have h2x₁ : w2Measure (dilation 2 (diracW2 x₁)) = Measure.dirac ((2 : ℝ) • x₁) := by
    rw [w2Measure_dilation, w2Measure_diracW2,
      Measure.map_dirac' (continuous_const_smul 2).measurable]
  have hmem : (2 : ℝ) • x₁ ∈ (w2Measure (dilation 2 (diracW2 x₁))).support := by
    rw [h2x₁, Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU
    refine lt_of_lt_of_le ?_ (measure_mono hVU)
    rw [Measure.dirac_apply' _ hVopen.measurableSet, Set.indicator_of_mem hxV]
    exact zero_lt_one
  obtain ⟨t, ht⟩ := hsupp hmem
  have hball := (mem_lipschitzCurves_iff.mp hα).1 t
  rw [ht, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_ofNat, hx₁_norm,
    mul_one] at hball
  linarith

end DomainStructure

section WeakOptimizerClosednessExamples

private lemma couplingInnerIntegral_eq_secondMoment_of_kdr_eq_zero {d : ℕ}
    {μ ν : W2Space d} {π : Measure (Euc d × Euc d)} (hπ : isCoupling π μ ν)
    (h0 : ∫ z : Euc d × Euc d, ⟪z.1, z.2 - z.1⟫ ∂π = 0) :
    couplingInnerIntegral π = w2SecondMoment μ := by
  have hπ' := isCoupling_iff.mp hπ
  have heq : (fun z : Euc d × Euc d ↦ ⟪z.1, z.2 - z.1⟫) = fun z ↦ ⟪z.1, z.2⟫ - ‖z.1‖ ^ 2 := by
    ext z; rw [inner_sub_right, real_inner_self_eq_norm_sq]
  have hint_sq : Integrable (fun z : Euc d × Euc d ↦ ‖z.1‖ ^ 2) π :=
    hπ'.integrable_comp_fst (w2Measure_integrable_norm_sq μ)
  rw [heq, integral_sub (integrable_inner_coupling hπ) hint_sq,
    hπ'.integral_comp_fst (w2Measure_integrable_norm_sq μ).aestronglyMeasurable,
    ← w2SecondMoment_apply, ← couplingInnerIntegral_apply] at h0
  linarith

/-- The bounded-cardinality discrete domain $\mathcal{D}^m$ is closed under weak optimizers for
any centered $\nu$ (Section 4.3, remark on `ex: discrete`). -/
theorem isClosedUnderWeakOptimizers_discreteDomain {d m : ℕ} {ν : W2Space d} {Ω : Set (Euc d)}
    (hν : isCentered ν) : IsClosedUnderWeakOptimizers (discreteDomain d m) ν Ω := by
  intro μ hμ
  obtain ⟨hμD, _, hμK, _⟩ := mem_kdrOptSet_iff.mp hμ
  obtain ⟨π, hπ, h0⟩ := (kdr_iff_centered hν).mp hμK
  exact ⟨π, hπ, (couplingInnerIntegral_eq_secondMoment_of_kdr_eq_zero hπ h0).ge,
    barycentricMarginal_mem_discreteDomain hμD hπ⟩

/-- The fixed-weight discrete domain $\mathcal{D}^m_u$ is closed under weak optimizers for any
centered $\nu$ (Section 4.3, remark on `ex: discrete`). -/
theorem isClosedUnderWeakOptimizers_fixedWeightDiscreteDomain {d m : ℕ} (u : Fin m → ℝ)
    {ν : W2Space d} {Ω : Set (Euc d)} (hν : isCentered ν) :
    IsClosedUnderWeakOptimizers (fixedWeightDiscreteDomain (d := d) u) ν Ω := by
  intro μ hμ
  obtain ⟨hμD, _, hμK, _⟩ := mem_kdrOptSet_iff.mp hμ
  obtain ⟨π, hπ, h0⟩ := (kdr_iff_centered hν).mp hμK
  exact ⟨π, hπ, (couplingInnerIntegral_eq_secondMoment_of_kdr_eq_zero hπ h0).ge,
    barycentricMarginal_mem_fixedWeightDiscreteDomain hμD hπ⟩

/-- On $\mathcal{D}^m$, problem `(12)` coincides with the relaxed problem `(5)` and every KDR
optimizer satisfies convex order and solves problems `(2)` and `(4)` (Sections 4.2–4.3). -/
theorem kdrOptSet_discreteDomain_eq_relaxedOptSet {d m : ℕ} {ν : W2Space d} (hν : isCentered ν) :
    kdrOptSet (discreteDomain d m) ν Set.univ = relaxedOptSet (discreteDomain d m) ν :=
  kdrOptSet_eq_relaxedOptSet hν (isCone_discreteDomain d m)
    (Or.inl (isTranslationInvariant_discreteDomain d m))

theorem kdrOptSet_mem_selfConsistOptSet_discreteDomain {d m : ℕ} {ν μ : W2Space d}
    (hν : isCentered ν) (hμ : μ ∈ kdrOptSet (discreteDomain d m) ν Set.univ) :
    convexOrder μ ν ∧ μ ∈ maxVarOptSet (discreteDomain d m) ν ∧
      μ ∈ selfConsistOptSet (discreteDomain d m) ν :=
  ⟨kdrOptSet_convexOrder_of_isClosedUnderWeakOptimizers hν (isSupportedIn_univ_local ν)
      isClosed_univ convex_univ (isClosedUnderWeakOptimizers_discreteDomain hν) hμ,
    kdrOptSet_mem_maxVarOptSet_of_isClosedUnderWeakOptimizers hν (isSupportedIn_univ_local ν)
      isClosed_univ convex_univ (fun ξ _ ↦ isSupportedIn_univ_local ξ)
      (isClosedUnderWeakOptimizers_discreteDomain hν) hμ,
    kdrOptSet_mem_selfConsistOptSet_of_isClosedUnderWeakOptimizers hν (isSupportedIn_univ_local ν)
      isClosed_univ convex_univ (fun ξ _ ↦ isSupportedIn_univ_local ξ)
      (isClosedUnderWeakOptimizers_discreteDomain hν) hμ⟩

/-- On $\mathcal{D}^m_u$, problem `(12)` coincides with the relaxed problem `(5)` and every KDR
optimizer satisfies convex order and solves problems `(2)` and `(4)` (Sections 4.2–4.3). -/
theorem kdrOptSet_fixedWeightDiscreteDomain_eq_relaxedOptSet {d m : ℕ} (u : Fin m → ℝ)
    {ν : W2Space d} (hν : isCentered ν) :
    kdrOptSet (fixedWeightDiscreteDomain (d := d) u) ν Set.univ =
      relaxedOptSet (fixedWeightDiscreteDomain (d := d) u) ν :=
  kdrOptSet_eq_relaxedOptSet hν (isCone_fixedWeightDiscreteDomain u)
    (Or.inl (isTranslationInvariant_fixedWeightDiscreteDomain u))

theorem kdrOptSet_mem_selfConsistOptSet_fixedWeightDiscreteDomain {d m : ℕ} (u : Fin m → ℝ)
    {ν μ : W2Space d} (hν : isCentered ν)
    (hμ : μ ∈ kdrOptSet (fixedWeightDiscreteDomain (d := d) u) ν Set.univ) :
    convexOrder μ ν ∧ μ ∈ maxVarOptSet (fixedWeightDiscreteDomain (d := d) u) ν ∧
      μ ∈ selfConsistOptSet (fixedWeightDiscreteDomain (d := d) u) ν :=
  ⟨kdrOptSet_convexOrder_of_isClosedUnderWeakOptimizers hν (isSupportedIn_univ_local ν)
      isClosed_univ convex_univ (isClosedUnderWeakOptimizers_fixedWeightDiscreteDomain u hν) hμ,
    kdrOptSet_mem_maxVarOptSet_of_isClosedUnderWeakOptimizers hν (isSupportedIn_univ_local ν)
      isClosed_univ convex_univ (fun ξ _ ↦ isSupportedIn_univ_local ξ)
      (isClosedUnderWeakOptimizers_fixedWeightDiscreteDomain u hν) hμ,
    kdrOptSet_mem_selfConsistOptSet_of_isClosedUnderWeakOptimizers hν (isSupportedIn_univ_local ν)
      isClosed_univ convex_univ (fun ξ _ ↦ isSupportedIn_univ_local ξ)
      (isClosedUnderWeakOptimizers_fixedWeightDiscreteDomain u hν) hμ⟩

end WeakOptimizerClosednessExamples

end Papers.arxiv_2502_02925
