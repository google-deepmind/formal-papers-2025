module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyue Cheng, Yalu Feng, "Concentration and
   relevant properties of Finsler metric measure manifolds", arXiv:2512.00703,
   https://arxiv.org/abs/2512.00703v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Finsler.ManifoldMetric
public import PaperLib.Geometry.Finsler.SmoothMeasure
public import PaperLib.Geometry.Finsler.WeightedRicci
public import Papers.arxiv_2512_00703.IrreversibleMetric
public import Papers.arxiv_2512_00703.ObservableDiameter
public import Papers.arxiv_2512_00703.FinslerIsoperimetricProfile
public import Papers.arxiv_2512_00703.FirstEigenvalue
public import Papers.arxiv_2512_00703.ChengEigenvalueBound
public import TauCeti.Geometry.Euclidean.Circle
public import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import PaperLib.Geometry.Riemannian.WarpedSphereDiameter
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry

/-!
# Counterexamples and Boundary Degeneracy Witnesses for `arXiv:2512.00703v1`

This module formalizes compiling Lean 4 witnesses for the statement-boundary discrepancies and
implicit dimension restrictions identified in Xinyue Cheng and Yalu Feng, *Concentration and
relevant properties of Finsler metric measure manifolds* (`arXiv:2512.00703v1`), all under
standard Lean axioms:

1. `eq_4_4_4_5_unguarded_counterexample`: on the genuine irreversible metric probability space
   `(ℝ, asymmetricLineDist 1 2, Measure.dirac 0)` with normal and exponential concentration
   constants `C = 1 / 4`, `c = 1`, and threshold `ε = 3 / 4 ∈ (0, 1)`, the unguarded formulas in
   eqs. (4.4)–(4.5) produce a strictly negative radicand
   `(1 / c) * log (2 * C / ε) < 0` and strictly negative bound
   `(2 / c) * log (2 * C / ε) < 0 ≤ observableDiam`, showing the necessity of `ε ≤ 2 * C` or
   `1 / 2 ≤ C`.
2. `lemma_5_1_unguarded_counterexample_unitCircle`: on the round unit circle
   `(S¹, riemannianFinsler 1, normalizedRiemannianVolume 1 S¹)`, exhibits a smooth strictly
   increasing profile `φ : [-L, L] → [0, 1]` satisfying `I_𝔪 ≥ φ' ∘ φ⁻¹` everywhere on `[0, 1]`
   that violates the unguarded Lemma 5.1 inequality both at `E = ∅` and at a
   semicircle `E` of measure `1 / 2` in the saturated regime.
3. `cor_6_2_zero_dim_degeneracy`: on the connected `0`-dimensional closed Riemannian/Finsler
   probability manifold `(EuclideanSpace ℝ (Fin 0), riemannianFinsler 0, Measure.dirac 0)` (where
   `IsSmoothPositiveMeasure 0 (Measure.dirac 0)` holds), shows `λ₁(M) = 0`, `D = 0`, and
   vanishing of the `1 / √(λ₁(M))` denominator in Corollary 6.2 (requiring `1 ≤ n`).
4. `thm_6_3_circle_dim_one_degeneracy`: on the closed connected `1`-dimensional Finsler probability
   manifold `(S¹, riemannianFinsler 1, normalizedRiemannianVolume 1 S¹)`, verifies all standing
   hypotheses of Theorem 6.3 (`Ric_∞ ≥ 0`, `Ric_∞ ≥ -1`, bounded distortion, `0 < D`, `0 < λ₁`)
   while showing `√((1 : ℝ) - 1) = 0`, causing the `(√|K| / (√(n - 1) log 2))` term in
   `chengEigenvalueConst` to divide by zero and collapse dependence on `|K|` (requiring `2 ≤ n`).
-/

public section

namespace Papers.arxiv_2512_00703

open Set Filter Topology MeasureTheory FinslerGeometry
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal

/-! ### 1. Observable diameter eqs. (4.4)–(4.5) counterexample when `0 < C < 1 / 2` -/

section ObservableDiamCounterexample

/-- On the genuinely irreversible metric probability space
`(ℝ, asymmetricLineDist 1 2, Measure.dirac 0)`, taking `C = 1 / 4`, `c = 1`, and `ε = 3 / 4`
satisfies `0 < ε < 1`, normal concentration `HasNormalConcentrationWith d μ (1 / 4) 1`, and
exponential concentration `HasExponentialConcentrationWith d μ (1 / 4) 1`, yet
`(1 / c) * log (2 * C / ε) < 0` (negative radicand in eq. (4.4)) and
`(2 / c) * log (2 * C / ε) < 0 ≤ observableDiam d μ ε`
(refuting eq. (4.5) without `ε ≤ 2 * C` or `1 / 2 ≤ C`). -/
theorem eq_4_4_4_5_unguarded_counterexample :
    let d := asymmetricLineDist 1 2
    let μ : Measure ℝ := Measure.dirac 0
    let C : ℝ := 1 / 4
    let c : ℝ := 1
    let ε : ℝ := 3 / 4
    IsIrreversibleMetricMeasureSpace d μ ∧
      ¬ IsReversibleMetric d ∧
      HasNormalConcentrationWith d μ C c ∧
      HasExponentialConcentrationWith d μ C c ∧
      0 < ε ∧ ε < 1 ∧
      (1 / c) * Real.log (2 * C / ε) < 0 ∧
      (2 / c) * Real.log (2 * C / ε) < 0 ∧
      (0 : ℝ) ≤ observableDiam d μ ε := by
  let d := asymmetricLineDist 1 2
  let μ : Measure ℝ := Measure.dirac 0
  let C : ℝ := 1 / 4
  let c : ℝ := 1
  let ε : ℝ := 3 / 4
  have hX : IsIrreversibleMetricMeasureSpace d μ :=
    ⟨isIrreversibleMetric_asymmetricLineDist zero_lt_one zero_lt_two,
      continuous_uncurry_asymmetricLineDist 1 2, inferInstance, inferInstance⟩
  have hconc_zero : ∀ r : ℝ, 0 < r → concentrationFunction d μ r = 0 := by
    intro r hr
    refine le_antisymm ?_ (concentrationFunction_nonneg d μ r)
    rw [concentrationFunction_le_iff]
    intro A hA hμA
    have h0A : (0 : ℝ) ∈ A := by
      by_contra h0n
      have hzero : μ.real A = 0 := by
        simp [μ, Measure.real, Measure.dirac_apply' _ hA, h0n]
      linarith
    have hf : (1 : ℝ) ≤ μ.real (forwardThickening d A r) := by
      have hmem : (0 : ℝ) ∈ forwardThickening d A r :=
        (mem_forwardThickening_iff hX.isIrreversibleMetric.nonneg).mpr
          ⟨0, h0A, by dsimp [d]; rw [asymmetricLineDist_self]; exact hr⟩
      have hopen := isOpen_forwardThickening hX.isIrreversibleMetric.nonneg
        hX.continuous_dist A r
      simp [μ, Measure.real, Measure.dirac_apply' _ hopen.measurableSet, hmem]
    have hb : (1 : ℝ) ≤ μ.real (backwardThickening d A r) := by
      have hmem : (0 : ℝ) ∈ backwardThickening d A r :=
        (mem_backwardThickening_iff hX.isIrreversibleMetric.nonneg).mpr
          ⟨0, h0A, by dsimp [d]; rw [asymmetricLineDist_self]; exact hr⟩
      have hopen := isOpen_backwardThickening hX.isIrreversibleMetric.nonneg
        hX.continuous_dist A r
      simp [μ, Measure.real, Measure.dirac_apply' _ hopen.measurableSet, hmem]
    linarith [le_min hf hb]
  have hnorm : HasNormalConcentrationWith d μ C c := by
    refine hasNormalConcentrationWith_iff.mpr ⟨by norm_num, zero_lt_one, fun r hr ↦ ?_⟩
    rw [hconc_zero r hr]
    positivity
  have hexp : HasExponentialConcentrationWith d μ C c := by
    refine hasExponentialConcentrationWith_iff.mpr ⟨by norm_num, zero_lt_one, fun r hr ↦ ?_⟩
    rw [hconc_zero r hr]
    positivity
  have hlog : Real.log (2 * C / ε) < 0 := by
    refine Real.log_neg (by dsimp [C, ε]; norm_num) (by dsimp [C, ε]; norm_num)
  have h1 : (1 / c) * Real.log (2 * C / ε) < 0 := by
    simpa [c] using hlog
  have h2 : (2 / c) * Real.log (2 * C / ε) < 0 := by
    dsimp [c]
    linarith
  have hobs : (0 : ℝ) ≤ observableDiam d μ ε := by
    rw [observableDiam_def]
    exact ENNReal.toReal_nonneg
  exact ⟨hX, not_isReversibleMetric_asymmetricLineDist (by norm_num),
    hnorm, hexp, by norm_num, by norm_num, h1, h2, hobs⟩

end ObservableDiamCounterexample

/-! ### 2. Unit-circle counterexample on compact intervals (Lemma 5.1) -/

section UnitCircleCounterexample
attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- Round unit circle `S¹ = {x ∈ ℝ² | ‖x‖ = 1}` modeled as a `1`-dimensional smooth manifold. -/
abbrev unitCircleSphere : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- Standard angle parametrization `t ↦ (cos t, sin t)` of the round unit circle `S¹`. -/
noncomputable def circleParam (t : ℝ) : unitCircleSphere :=
  TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm (Circle.exp t)
theorem circleParam_def (t : ℝ) :
    circleParam t = TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm (Circle.exp t) := by rfl

private instance instNonemptyUnitCircleSphere : Nonempty unitCircleSphere := ⟨circleParam 0⟩
private noncomputable abbrev unitCircleVol : Measure unitCircleSphere :=
  normalizedRiemannianVolume 1 unitCircleSphere
private instance instIsProbUnitCircleVol : IsProbabilityMeasure unitCircleVol :=
  isProbabilityMeasure_normalizedRiemannianVolume
private lemma continuous_circleParam : Continuous circleParam :=
  TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm.continuous.comp Circle.exp.continuous
private lemma circleParam_surjective : Function.Surjective circleParam :=
  TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm.surjective.comp fun z ↦
    ⟨Complex.arg z, Circle.exp_arg z⟩
private instance instPreconnectedSpaceUnitCircleSphere : PreconnectedSpace unitCircleSphere :=
  ⟨by rw [← Set.range_eq_univ.mpr circleParam_surjective]
      exact isPreconnected_range continuous_circleParam⟩

private noncomputable def complexRot (θ : ℝ) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := (Circle.exp θ : ℂ) * z
  invFun z := (Circle.exp (-θ) : ℂ) * z
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := by simp [Complex.real_smul, mul_left_comm]
  left_inv _ := by simp
  right_inv _ := by simp
  norm_map' _ := by simp

private noncomputable def planeRot (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr.symm.trans
    ((complexRot θ).trans Complex.orthonormalBasisOneI.repr)
private noncomputable def circleRotIsom (θ : ℝ) :
    TauCeti.RiemannianIsometry (𝓡 1) (𝓡 1) unitCircleSphere unitCircleSphere :=
  LinearIsometryEquiv.unitSphereRiemannianIsometry (n := 1) (k := 1) (planeRot θ)

private lemma isOpen_image_circleParam {s : Set ℝ} (hs : IsOpen s) :
    IsOpen (circleParam '' s) := by
  rw [show circleParam '' s =
    TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm '' (Circle.exp '' s) by
      ext; simp [circleParam_def]]
  exact TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm.isOpenMap _
    (isLocalHomeomorph_circleExp.isOpenMap s hs)

private lemma measurableSet_image_Ioc (a b : ℝ) : MeasurableSet (circleParam '' Ioc a b) := by
  rcases lt_or_ge a b with hab | hba
  · rw [← Ioo_union_right hab, image_union, image_singleton]
    exact (isOpen_image_circleParam isOpen_Ioo).measurableSet.union (measurableSet_singleton _)
  · rw [Ioc_eq_empty_of_le hba, image_empty]; exact MeasurableSet.empty

private lemma circleRotIsom_circleParam (θ t : ℝ) :
    circleRotIsom θ (circleParam t) = circleParam (θ + t) := by
  apply Subtype.ext
  rw [circleRotIsom, LinearIsometryEquiv.coe_unitSphereRiemannianIsometry_apply, circleParam_def,
    circleParam_def, TauCeti.EuclideanSpace.coe_sphereHomeomorphCircle_symm_apply,
    TauCeti.EuclideanSpace.coe_sphereHomeomorphCircle_symm_apply]
  simp [planeRot, complexRot, Circle.exp_add]

private lemma measurePreserving_circleRotIsom (θ : ℝ) :
    MeasurePreserving (circleRotIsom θ) unitCircleVol unitCircleVol := by
  dsimp [unitCircleVol]; rw [normalizedRiemannianVolume_def]
  exact (circleRotIsom θ).measurePreserving_riemannianVolume.smul_measure _

private lemma measure_image_circleRotIsom (θ : ℝ) {A : Set unitCircleSphere}
    (hA : MeasurableSet A) : unitCircleVol (circleRotIsom θ '' A) = unitCircleVol A := by
  let e := (circleRotIsom θ).toDiffeomorph.toHomeomorph
  have hinv : (e.symm : unitCircleSphere → unitCircleSphere) = circleRotIsom (-θ) := by
    funext p; apply e.injective; rw [e.apply_symm_apply]
    obtain ⟨t, rfl⟩ := circleParam_surjective p
    change circleParam t = circleRotIsom θ (circleRotIsom (-θ) (circleParam t))
    rw [circleRotIsom_circleParam, circleRotIsom_circleParam, add_neg_cancel_left]
  rw [show (circleRotIsom θ : unitCircleSphere → unitCircleSphere) '' A = e.symm ⁻¹' A from
    e.image_eq_preimage_symm A, hinv]
  exact (measurePreserving_circleRotIsom (-θ)).measure_preimage hA.nullMeasurableSet

private lemma finslerDist_unitCircle_eq_arccos (p q : unitCircleSphere) :
    finslerDist 1 (riemannianFinsler 1) p q =
      Real.arccos ⟪(p : EuclideanSpace ℝ (Fin 2)), (q : EuclideanSpace ℝ (Fin 2))⟫_ℝ := by
  rw [finslerDist_def, finslerEDist_riemannianFinsler_eq,
    TauCeti.Manifold.riemannianEDist_sphere_eq_arccos le_rfl,
    ENNReal.toReal_ofReal (Real.arccos_nonneg _)]

private lemma finslerDist_circleParam_eq_abs {t₁ t₂ : ℝ} (h : |t₂ - t₁| ≤ Real.pi) :
    finslerDist 1 (riemannianFinsler 1) (circleParam t₁) (circleParam t₂) = |t₂ - t₁| := by
  rw [finslerDist_unitCircle_eq_arccos]
  have hcoe : ∀ t : ℝ, (circleParam t : EuclideanSpace ℝ (Fin 2)) =
      (TauCeti.circleSphereHomeomorph (t : AddCircle (2 * Real.pi)) :
        EuclideanSpace ℝ (Fin 2)) := fun t ↦ by
    rw [circleParam_def, TauCeti.EuclideanSpace.coe_sphereHomeomorphCircle_symm_exp,
      TauCeti.circleSphereHomeomorph_coe]
  rw [hcoe t₁, hcoe t₂, TauCeti.inner_circleSphereHomeomorph, ← AddCircle.coe_sub,
    Function.Periodic.lift_coe, ← Real.cos_abs, Real.arccos_cos (abs_nonneg _) h]

private lemma image_circleParam_Ioc_univ (a : ℝ) :
    circleParam '' Ioc a (a + 2 * Real.pi) = Set.univ := by
  have hexp : Circle.exp '' Ioc a (a + 2 * Real.pi) = Set.univ := by
    rw [Circle.periodic_exp.image_Ioc Real.two_pi_pos a]
    exact Set.range_eq_univ.mpr fun z ↦ ⟨Complex.arg z, Circle.exp_arg z⟩
  ext p; simp only [mem_image, mem_univ, iff_true]
  obtain ⟨t, ht, htexp⟩ : ∃ t ∈ Ioc a (a + 2 * Real.pi),
      Circle.exp t = TauCeti.EuclideanSpace.sphereHomeomorphCircle p := by
    rw [← mem_image, hexp]; exact mem_univ _
  exact ⟨t, ht, by rw [circleParam_def, htexp, Homeomorph.symm_apply_apply]⟩

private lemma image_circleParam_Ioo_univ {a b : ℝ} (hab : 2 * Real.pi < b - a) :
    circleParam '' Ioo a b = Set.univ := by
  refine Set.eq_univ_of_subset (fun p hp ↦ ?_) (image_circleParam_Ioc_univ a)
  rcases hp with ⟨t, ht, rfl⟩; exact ⟨t, ⟨ht.1, by linarith [ht.2]⟩, rfl⟩

private lemma circleRotIsom_image_circleParam (θ : ℝ) (s : Set ℝ) :
    circleRotIsom θ '' (circleParam '' s) = circleParam '' ((θ + ·) '' s) := by
  rw [image_image, image_image]; congr 1; funext a; exact circleRotIsom_circleParam θ a

private lemma measureReal_arc_ge {a δ : ℝ} (hδ0 : 0 < δ) (hδ_pi : δ ≤ Real.pi) :
    δ / (5 * Real.pi) ≤ unitCircleVol.real (circleParam '' Ioo a (a + δ)) := by
  let N : ℕ := Nat.floor (4 * Real.pi / δ) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hcover : (Set.univ : Set unitCircleSphere) ⊆
      ⋃ k ∈ Finset.range N, circleParam '' Ioo (a + (k : ℝ) * (δ / 2) - δ / 4)
        (a + (k : ℝ) * (δ / 2) + 3 * δ / 4) := by
    have huniv : circleParam '' Ioo a (a + (N : ℝ) * (δ / 2)) = Set.univ := by
      refine image_circleParam_Ioo_univ ?_
      have hgt : 4 * Real.pi / δ < (N : ℝ) := by
        dsimp [N]; push_cast; exact Nat.lt_floor_add_one _
      linarith [(div_lt_iff₀ hδ0).mp hgt]
    rw [← huniv]; rintro _ ⟨t, ⟨hta, htb⟩, rfl⟩
    let j : ℕ := Nat.floor ((t - a) / (δ / 2))
    have hdiv_lt : (t - a) / (δ / 2) < (N : ℝ) := (div_lt_iff₀ (half_pos hδ0)).mpr (by linarith)
    refine mem_biUnion (Finset.mem_range.mpr ((Nat.floor_lt (by positivity)).mpr hdiv_lt))
      ⟨t, ⟨?_, ?_⟩, rfl⟩
    · linarith [(le_div_iff₀ (half_pos hδ0)).mp (Nat.floor_le (by positivity) :
        (j : ℝ) ≤ (t - a) / (δ / 2))]
    · linarith [(div_lt_iff₀ (half_pos hδ0)).mp (Nat.lt_floor_add_one ((t - a) / (δ / 2)))]
  have hmeas_base : MeasurableSet (circleParam '' Ioo a (a + δ)) :=
    (isOpen_image_circleParam isOpen_Ioo).measurableSet
  have heq_k : ∀ k : ℕ, unitCircleVol (circleParam '' Ioo (a + (k : ℝ) * (δ / 2) - δ / 4)
      (a + (k : ℝ) * (δ / 2) + 3 * δ / 4)) = unitCircleVol (circleParam '' Ioo a (a + δ)) := by
    intro k
    have himg : circleParam '' Ioo (a + (k : ℝ) * (δ / 2) - δ / 4)
        (a + (k : ℝ) * (δ / 2) + 3 * δ / 4) =
        circleRotIsom ((k : ℝ) * (δ / 2) - δ / 4) '' (circleParam '' Ioo a (a + δ)) := by
      rw [circleRotIsom_image_circleParam]; congr 1; ext t; simp only [mem_image, mem_Ioo]
      exact ⟨fun ht ↦ ⟨t - ((k : ℝ) * (δ / 2) - δ / 4), ⟨by linarith, by linarith⟩, by ring⟩,
        fun ⟨s, hs, hst⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rw [himg]; exact measure_image_circleRotIsom _ hmeas_base
  have h1 : (1 : ℝ≥0∞) ≤ (N : ℝ≥0∞) * unitCircleVol (circleParam '' Ioo a (a + δ)) := by
    calc
      (1 : ℝ≥0∞) = unitCircleVol Set.univ := measure_univ.symm
      _ ≤ unitCircleVol (⋃ k ∈ Finset.range N, circleParam ''
            Ioo (a + (k : ℝ) * (δ / 2) - δ / 4) (a + (k : ℝ) * (δ / 2) + 3 * δ / 4)) :=
          measure_mono hcover
      _ ≤ ∑ k ∈ Finset.range N, unitCircleVol (circleParam ''
            Ioo (a + (k : ℝ) * (δ / 2) - δ / 4) (a + (k : ℝ) * (δ / 2) + 3 * δ / 4)) :=
          measure_biUnion_finset_le _ _
      _ = (N : ℝ≥0∞) * unitCircleVol (circleParam '' Ioo a (a + δ)) := by simp_rw [heq_k]; simp
  have hreal : (1 : ℝ) ≤ (N : ℝ) * unitCircleVol.real (circleParam '' Ioo a (a + δ)) := by
    simpa [ENNReal.toReal_mul, measureReal_def] using ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) (measure_ne_top _ _)) h1
  have hN_le : (N : ℝ) ≤ 5 * Real.pi / δ := by
    have hfl : (Nat.floor (4 * Real.pi / δ) : ℝ) ≤ 4 * Real.pi / δ := Nat.floor_le (by positivity)
    have h1_le : (1 : ℝ) ≤ Real.pi / δ := (one_le_div hδ0).mpr hδ_pi
    have hring : 4 * Real.pi / δ + Real.pi / δ = 5 * Real.pi / δ := by ring
    dsimp [N]; push_cast; linarith
  have hN_pos_r : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  calc
    δ / (5 * Real.pi) = 1 / (5 * Real.pi / δ) := by field_simp [hδ0.ne', Real.pi_ne_zero]
    _ ≤ 1 / (N : ℝ) := one_div_le_one_div_of_le hN_pos_r hN_le
    _ ≤ unitCircleVol.real (circleParam '' Ioo a (a + δ)) :=
      (div_le_iff₀ hN_pos_r).mpr (by linarith)

/-- Uniform positive lower bound `1 / (10 * π)` for the Finsler isoperimetric profile of `S¹`
across all interior volumes `u ∈ (0, 1)`. -/
theorem finslerIsoperimetricProfile_unitCircle_ge {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (1 / (10 * Real.pi)) ≤
      finslerIsoperimetricProfile 1 (riemannianFinsler 1)
        (normalizedRiemannianVolume 1 unitCircleSphere) u := by
  let F := riemannianFinsler (M := unitCircleSphere) 1
  have hF : IsFinslerStructure 1 F := isFinslerStructure_riemannianFinsler
  change ENNReal.ofReal (1 / (10 * Real.pi)) ≤ finslerIsoperimetricProfile 1 F unitCircleVol u
  rw [finslerIsoperimetricProfile_eq_iInf hF]
  refine le_iInf fun E ↦ le_iInf fun hE ↦ le_iInf fun hEu ↦ ?_
  rw [finslerBackwardMinkowskiContent_eq_forward_reverseFinsler hF,
    isReversibleStructure_riemannianFinsler.reverseFinsler_eq, min_self]
  have hE_pos : 0 < unitCircleVol.real E := hEu ▸ hu.1
  have hE_lt1 : unitCircleVol.real E < 1 := hEu ▸ hu.2
  by_cases hcl : closure E = Set.univ
  · have hth_univ : ∀ {ε : ℝ}, 0 < ε → finslerForwardThickening 1 F E ε = Set.univ := by
      intro ε hε; ext x; simp only [mem_finslerForwardThickening_iff, mem_univ, iff_true]
      have hx_ball : x ∈ finslerBackwardBall 1 F x ε := by
        rw [mem_finslerBackwardBall, finslerDist_self hF]; exact hε
      obtain ⟨z, hz_ball, hzE⟩ :=
        mem_closure_iff.mp (hcl ▸ mem_univ x) _ (isOpen_finslerBackwardBall hF x ε) hx_ball
      exact ⟨z, hzE, mem_finslerBackwardBall.mp hz_ball⟩
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ENNReal.ofReal (1 / (10 * Real.pi)) ≤
        (unitCircleVol (finslerForwardThickening 1 F E ε) - unitCircleVol E) /
          ENNReal.ofReal ε := by
      have hsub_pos : 0 < 1 - unitCircleVol.real E := sub_pos.mpr hE_lt1
      filter_upwards [Ioo_mem_nhdsGT (mul_pos hsub_pos (by positivity : 0 < 10 * Real.pi))] with
        ε hε
      rw [hth_univ hε.1, show unitCircleVol Set.univ - unitCircleVol E =
          ENNReal.ofReal (1 - unitCircleVol.real E) by
        rw [measure_univ, ← ENNReal.ofReal_one, ← ENNReal.ofReal_toReal (measure_ne_top _ E),
          ← measureReal_def, ← ENNReal.ofReal_sub 1 measureReal_nonneg],
        ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hε.1).ne')
          (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpos_pi : (0 : ℝ) < 10 * Real.pi := by positivity
      exact (mul_le_mul_of_nonneg_left hε.2.le (by positivity)).trans_eq
        (by field_simp [hpos_pi.ne'])
    rw [finslerForwardMinkowskiContent_def, Filter.liminf_eq]; exact le_sSup hev
  · have hE_ne : E.Nonempty := by
      by_contra hempty; rw [not_nonempty_iff_eq_empty.mp hempty, measureReal_empty] at hE_pos
      exact lt_irrefl 0 hE_pos
    obtain ⟨x₀, hx₀E⟩ := hE_ne
    obtain ⟨y₀, hy₀⟩ : (closure E)ᶜ.Nonempty := nonempty_compl.mpr hcl
    obtain ⟨θ₀, rfl⟩ := circleParam_surjective x₀
    obtain ⟨θ₁, hθ₁_mem, rfl⟩ : ∃ θ₁ ∈ Ioc θ₀ (θ₀ + 2 * Real.pi), circleParam θ₁ = y₀ := by
      rw [← mem_image, image_circleParam_Ioc_univ]; exact mem_univ _
    let A : Set ℝ := Icc θ₀ θ₁ ∩ circleParam ⁻¹' closure E
    have hA_closed : IsClosed A :=
      isClosed_Icc.inter (isClosed_closure.preimage continuous_circleParam)
    have hθ₀A : θ₀ ∈ A := ⟨⟨le_rfl, hθ₁_mem.1.le⟩, subset_closure hx₀E⟩
    have hA_bdd : BddAbove A := ⟨θ₁, fun t ht ↦ ht.1.2⟩
    let tStar : ℝ := sSup A
    have htStar_mem : tStar ∈ A := hA_closed.csSup_mem ⟨θ₀, hθ₀A⟩ hA_bdd
    have htStar_lt : tStar < θ₁ :=
      lt_of_le_of_ne htStar_mem.1.2 fun heq ↦ hy₀ (heq ▸ htStar_mem.2)
    have hdisj : ∀ t ∈ Ioo tStar θ₁, circleParam t ∉ E := fun t ht htE ↦ by
      linarith [le_csSup hA_bdd (⟨⟨htStar_mem.1.1.trans ht.1.le, ht.2.le⟩, subset_closure htE⟩ :
        t ∈ A), ht.1]
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ENNReal.ofReal (1 / (10 * Real.pi)) ≤
        (unitCircleVol (finslerForwardThickening 1 F E ε) - unitCircleVol E) /
          ENNReal.ofReal ε := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min (by linarith : 0 < 2 * (θ₁ - tStar))
        Real.two_pi_pos)] with ε hε
      let J : Set unitCircleSphere := circleParam '' Ioo tStar (tStar + ε / 2)
      have hε2_lt_diff : ε / 2 < θ₁ - tStar := by
        have : ε < 2 * (θ₁ - tStar) := hε.2.trans_le (min_le_left _ _); linarith
      have hε2_le_pi : ε / 2 ≤ Real.pi := by
        have : ε < 2 * Real.pi := hε.2.trans_le (min_le_right _ _); linarith
      have hJ_disj : Disjoint J E := by
        rw [Set.disjoint_left]; rintro _ ⟨t, ht, rfl⟩ htE
        exact hdisj t ⟨ht.1, by linarith [ht.2]⟩ htE
      have hself_b : circleParam tStar ∈ finslerBackwardBall 1 F (circleParam tStar) (ε / 2) := by
        rw [mem_finslerBackwardBall, finslerDist_self hF]; exact half_pos hε.1
      obtain ⟨z₀, hz₀_ball, hz₀E⟩ :=
        mem_closure_iff.mp htStar_mem.2 _ (isOpen_finslerBackwardBall hF _ _) hself_b
      have hz₀_dist : finslerDist 1 F z₀ (circleParam tStar) < ε / 2 :=
        mem_finslerBackwardBall.mp hz₀_ball
      have hJ_sub : J ⊆ finslerForwardThickening 1 F E ε := by
        rintro _ ⟨t, ht, rfl⟩; refine mem_finslerForwardThickening_iff.mpr ⟨z₀, hz₀E, ?_⟩
        have habs : |t - tStar| = t - tStar := abs_of_pos (sub_pos.mpr ht.1)
        have hd_arc : finslerDist 1 F (circleParam tStar) (circleParam t) = t - tStar := by
          rw [finslerDist_circleParam_eq_abs (by rw [habs]; linarith [ht.2]), habs]
        exact (finslerDist_triangle hF _ _ _).trans_lt
          (by rw [hd_arc]; linarith [ht.2, add_halves ε])
      have hdiff_ge : unitCircleVol J ≤
          unitCircleVol (finslerForwardThickening 1 F E ε) - unitCircleVol E := by
        rw [← measure_sdiff (subset_finslerForwardThickening hF E hε.1) hE.nullMeasurableSet
          (measure_ne_top _ _)]
        exact measure_mono (subset_sdiff.mpr ⟨hJ_sub, hJ_disj⟩)
      have hJ_ge : ENNReal.ofReal ((ε / 2) / (5 * Real.pi)) ≤ unitCircleVol J := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ J), ← measureReal_def]
        exact ENNReal.ofReal_le_ofReal (measureReal_arc_ge (half_pos hε.1) hε2_le_pi)
      rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hε.1).ne')
        (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul (by positivity)]
      exact (ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)).trans (hJ_ge.trans hdiff_ge)
    rw [finslerForwardMinkowskiContent_def, Filter.liminf_eq]; exact le_sSup hev

/-- Interval half-width `L = 10 * π²` for the unit-circle counterexample profile. -/
noncomputable def unitCircleCounterexampleLen : ℝ := 10 * Real.pi ^ 2
theorem unitCircleCounterexampleLen_def : unitCircleCounterexampleLen = 10 * Real.pi ^ 2 := by rfl

/-- Smooth strictly increasing profile `φ(t) = (sin(π t / (2 L)) + 1) / 2` on `[-L, L]`. -/
noncomputable def unitCircleCounterexamplePhi (t : ℝ) : ℝ :=
  (Real.sin (Real.pi * t / (2 * unitCircleCounterexampleLen)) + 1) / 2
theorem unitCircleCounterexamplePhi_def (t : ℝ) : unitCircleCounterexamplePhi t =
    (Real.sin (Real.pi * t / (2 * unitCircleCounterexampleLen)) + 1) / 2 := by rfl
@[simp, grind =] theorem unitCircleCounterexamplePhi_apply (t : ℝ) :
    unitCircleCounterexamplePhi t =
      (Real.sin (Real.pi * t / (2 * unitCircleCounterexampleLen)) + 1) / 2 := by rfl

/-- Inverse profile `φ⁻¹(u) = (2 L / π) * arcsin(2 u - 1)` mapping `[0, 1]` onto `[-L, L]`. -/
noncomputable def unitCircleCounterexamplePhiInv (u : ℝ) : ℝ :=
  (2 * unitCircleCounterexampleLen / Real.pi) * Real.arcsin (2 * u - 1)
theorem unitCircleCounterexamplePhiInv_def (u : ℝ) : unitCircleCounterexamplePhiInv u =
    (2 * unitCircleCounterexampleLen / Real.pi) * Real.arcsin (2 * u - 1) := by rfl
@[simp, grind =] theorem unitCircleCounterexamplePhiInv_apply (u : ℝ) :
    unitCircleCounterexamplePhiInv u =
      (2 * unitCircleCounterexampleLen / Real.pi) * Real.arcsin (2 * u - 1) := by rfl

/-- Upper semicircle `circleParam '' (0, π]` on `S¹` of normalized measure `1 / 2`. -/
noncomputable def unitCircleUpperSemicircle : Set unitCircleSphere := circleParam '' Ioc 0 Real.pi
theorem unitCircleUpperSemicircle_def :
    unitCircleUpperSemicircle = circleParam '' Ioc 0 Real.pi := by rfl

private lemma measurableSet_unitCircleUpperSemicircle :
    MeasurableSet unitCircleUpperSemicircle := by
  rw [unitCircleUpperSemicircle_def]; exact measurableSet_image_Ioc 0 Real.pi

private lemma measureReal_unitCircleUpperSemicircle :
    unitCircleVol.real unitCircleUpperSemicircle = 1 / 2 := by
  let U₂ : Set unitCircleSphere := circleParam '' Ioc Real.pi (2 * Real.pi)
  have hU₂_img : U₂ = circleRotIsom Real.pi '' unitCircleUpperSemicircle := by
    dsimp [U₂]; rw [unitCircleUpperSemicircle_def, circleRotIsom_image_circleParam]
    congr 1; ext t; simp only [mem_Ioc, mem_image]
    exact ⟨fun ht ↦ ⟨t - Real.pi, ⟨by linarith, by linarith⟩, by ring⟩,
      fun ⟨s, hs, hst⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hU₂_meas : MeasurableSet U₂ := measurableSet_image_Ioc Real.pi (2 * Real.pi)
  have hU₂_eq : unitCircleVol U₂ = unitCircleVol unitCircleUpperSemicircle := by
    rw [hU₂_img]
    exact measure_image_circleRotIsom Real.pi measurableSet_unitCircleUpperSemicircle
  have hdisj : Disjoint unitCircleUpperSemicircle U₂ := by
    rw [unitCircleUpperSemicircle_def, Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, heq⟩
    have hexp := TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm.injective heq
    have hinj := Circle.exp_injOn_Ioc (a := 0) (b := 2 * Real.pi) (by linarith)
    have hts : t = s := hinj ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
      ⟨hs.1, by linarith [hs.2, Real.pi_pos]⟩ hexp
    linarith [hs.2, ht.1]
  have hcover : (Set.univ : Set unitCircleSphere) = unitCircleUpperSemicircle ∪ U₂ := by
    rw [unitCircleUpperSemicircle_def, ← image_union,
      Ioc_union_Ioc_eq_Ioc Real.pi_pos.le (by linarith [Real.pi_pos])]
    simpa [zero_add] using (image_circleParam_Ioc_univ 0).symm
  have h1 : (1 : ℝ≥0∞) =
      unitCircleVol unitCircleUpperSemicircle + unitCircleVol unitCircleUpperSemicircle := by
    rw [← measure_univ (μ := unitCircleVol), hcover, measure_union hdisj hU₂_meas, hU₂_eq]
  have hto := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ← measureReal_def] at hto
  linarith

/-- On `(S¹, riemannianFinsler 1, normalizedRiemannianVolume 1 S¹)`, `φ` is smooth and strictly
increasing on `[-L, L]` onto `[0, 1]` with inverse `φInv` and `I_𝔪(u) ≥ φ'(φInv(u))` for all
`u ∈ [0, 1]`, yet the unguarded compact-interval differential comparison fails both at `E = ∅`
(`r = 1`) and at the semicircle `E` of measure `1 / 2` (`r = 2 * L + 4`). -/
theorem lemma_5_1_unguarded_counterexample_unitCircle :
    let F := riemannianFinsler (M := unitCircleSphere) 1
    let 𝔪 := normalizedRiemannianVolume 1 unitCircleSphere
    let L := unitCircleCounterexampleLen; let I := Icc (-L) L
    let φ := unitCircleCounterexamplePhi; let φInv := unitCircleCounterexamplePhiInv
    let E := unitCircleUpperSemicircle
    IsFinslerStructure 1 F ∧ IsSmoothPositiveMeasure 1 𝔪 ∧ IsProbabilityMeasure 𝔪 ∧
      Differentiable ℝ φ ∧ StrictMonoOn φ I ∧
      (∀ t ∈ I, φ t ∈ Icc (0 : ℝ) 1 ∧ φInv (φ t) = t) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, φInv u ∈ I ∧ φ (φInv u) = u) ∧
      (∀ u ∈ Icc (0 : ℝ) 1,
        ENNReal.ofReal (deriv φ (φInv u)) ≤ finslerIsoperimetricProfile 1 F 𝔪 u) ∧
      MeasurableSet E ∧ 𝔪.real E = 1 / 2 ∧
      min (φInv (𝔪.real (finslerForwardThickening 1 F ∅ 1)))
        (φInv (𝔪.real (finslerBackwardThickening 1 F ∅ 1))) < φInv (𝔪.real ∅) + 1 ∧
      min (φInv (𝔪.real (finslerForwardThickening 1 F E (2 * L + 4))))
        (φInv (𝔪.real (finslerBackwardThickening 1 F E (2 * L + 4)))) <
          φInv (𝔪.real E) + (2 * L + 4) := by
  let F := riemannianFinsler (M := unitCircleSphere) 1
  let 𝔪 := normalizedRiemannianVolume 1 unitCircleSphere
  let L := unitCircleCounterexampleLen; let I := Icc (-L) L
  let φ := unitCircleCounterexamplePhi; let φInv := unitCircleCounterexamplePhiInv
  let E := unitCircleUpperSemicircle
  have hlen_pos : 0 < unitCircleCounterexampleLen := by
    rw [unitCircleCounterexampleLen_def]; positivity
  have hlen_ne : unitCircleCounterexampleLen ≠ 0 := hlen_pos.ne'
  have h2L_pos : 0 < 2 * L := mul_pos zero_lt_two hlen_pos
  have hφ_eq : φ = fun s ↦ (Real.sin (Real.pi * s / (2 * L)) + 1) / 2 :=
    funext unitCircleCounterexamplePhi_def
  have hdiff : Differentiable ℝ φ := by rw [hφ_eq]; fun_prop
  have hderiv : ∀ t : ℝ, deriv φ t = (Real.pi / (4 * L)) * Real.cos (Real.pi * t / (2 * L)) := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.pi * s / (2 * L)) (Real.pi / (2 * L)) t := by
      simpa [mul_div_right_comm] using ((hasDerivAt_id t).const_mul Real.pi).div_const (2 * L)
    have h2 : HasDerivAt φ ((Real.cos (Real.pi * t / (2 * L)) * (Real.pi / (2 * L))) / 2) t := by
      rw [hφ_eq]; exact ((h1.sin).add_const 1).div_const 2
    rw [h2.deriv]; ring
  have harg_mem : ∀ {t : ℝ}, t ∈ I → Real.pi * t / (2 * L) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    fun ht ↦ ⟨(le_div_iff₀ h2L_pos).mpr (by nlinarith [ht.1, Real.pi_pos]),
      (div_le_iff₀ h2L_pos).mpr (by nlinarith [ht.2, Real.pi_pos])⟩
  have hmono : StrictMonoOn φ I := fun t₁ ht₁ t₂ ht₂ hlt ↦ by
    dsimp [φ]; rw [unitCircleCounterexamplePhi_apply, unitCircleCounterexamplePhi_apply]
    linarith [Real.strictMonoOn_sin (harg_mem ht₁) (harg_mem ht₂)
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt Real.pi_pos) h2L_pos)]
  have hleft : ∀ t ∈ I, φ t ∈ Icc (0 : ℝ) 1 ∧ φInv (φ t) = t := by
    intro t ht; dsimp [φ, φInv]
    rw [unitCircleCounterexamplePhi_apply, unitCircleCounterexamplePhiInv_apply]
    refine ⟨⟨by linarith [Real.neg_one_le_sin (Real.pi * t / (2 * L))],
      by linarith [Real.sin_le_one (Real.pi * t / (2 * L))]⟩, ?_⟩
    rw [show 2 * ((Real.sin (Real.pi * t / (2 * L)) + 1) / 2) - 1 =
      Real.sin (Real.pi * t / (2 * L)) by ring, Real.arcsin_sin (harg_mem ht).1 (harg_mem ht).2]
    dsimp [L]; field_simp [Real.pi_ne_zero, hlen_ne]
  have hright : ∀ u ∈ Icc (0 : ℝ) 1, φInv u ∈ I ∧ φ (φInv u) = u := by
    intro u hu; dsimp [φ, φInv, I]
    rw [unitCircleCounterexamplePhiInv_apply, unitCircleCounterexamplePhi_apply]
    have hasin := Real.arcsin_mem_Icc (2 * u - 1)
    have hfac_nn : 0 ≤ 2 * unitCircleCounterexampleLen / Real.pi := by positivity
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · linarith [mul_le_mul_of_nonneg_left hasin.1 hfac_nn,
        show 2 * unitCircleCounterexampleLen / Real.pi * -(Real.pi / 2) =
          -unitCircleCounterexampleLen by field_simp [Real.pi_ne_zero]]
    · linarith [mul_le_mul_of_nonneg_left hasin.2 hfac_nn,
        show 2 * unitCircleCounterexampleLen / Real.pi * (Real.pi / 2) =
          unitCircleCounterexampleLen by field_simp [Real.pi_ne_zero]]
    · rw [show Real.pi * (2 * unitCircleCounterexampleLen / Real.pi * Real.arcsin (2 * u - 1)) /
        (2 * unitCircleCounterexampleLen) = Real.arcsin (2 * u - 1) by
          field_simp [Real.pi_ne_zero, hlen_ne],
        Real.sin_arcsin (by linarith [hu.1]) (by linarith [hu.2])]; ring
  have hiso : ∀ u ∈ Icc (0 : ℝ) 1,
      ENNReal.ofReal (deriv φ (φInv u)) ≤ finslerIsoperimetricProfile 1 F 𝔪 u := by
    intro u hu; rcases hu.1.eq_or_lt with rfl | hu0
    · rw [hderiv]; dsimp [φInv, L]; rw [unitCircleCounterexamplePhiInv_apply,
        show Real.pi * (2 * unitCircleCounterexampleLen / Real.pi *
          Real.arcsin (2 * (0 : ℝ) - 1)) / (2 * unitCircleCounterexampleLen) = -(Real.pi / 2) by
          rw [show (2 : ℝ) * 0 - 1 = -1 by ring, Real.arcsin_neg_one]
          field_simp [Real.pi_ne_zero, hlen_ne],
        Real.cos_neg, Real.cos_pi_div_two, mul_zero, ENNReal.ofReal_zero]; exact zero_le
    · rcases hu.2.eq_or_lt with rfl | hu1
      · rw [hderiv]; dsimp [φInv, L]; rw [unitCircleCounterexamplePhiInv_apply,
          show Real.pi * (2 * unitCircleCounterexampleLen / Real.pi *
            Real.arcsin (2 * (1 : ℝ) - 1)) / (2 * unitCircleCounterexampleLen) = Real.pi / 2 by
            rw [show (2 : ℝ) * 1 - 1 = 1 by ring, Real.arcsin_one]
            field_simp [Real.pi_ne_zero, hlen_ne],
          Real.cos_pi_div_two, mul_zero, ENNReal.ofReal_zero]; exact zero_le
      · refine (ENNReal.ofReal_le_ofReal ?_).trans
          (finslerIsoperimetricProfile_unitCircle_ge ⟨hu0, hu1⟩)
        have hstep : Real.pi / (4 * L) * 1 = 1 / (40 * Real.pi) := by
          dsimp [L]; rw [unitCircleCounterexampleLen_def]; field_simp [Real.pi_ne_zero]; ring
        rw [hderiv]
        exact (mul_le_mul_of_nonneg_left (Real.cos_le_one _) (by dsimp [L]; positivity)).trans
          (hstep.le.trans (one_div_le_one_div_of_le (by positivity) (by linarith [Real.pi_pos])))
  have hempty_refute : min (φInv (𝔪.real (finslerForwardThickening 1 F ∅ 1)))
      (φInv (𝔪.real (finslerBackwardThickening 1 F ∅ 1))) < φInv (𝔪.real ∅) + 1 := by
    rw [show finslerForwardThickening 1 F ∅ 1 = ∅ by ext; simp,
      show finslerBackwardThickening 1 F ∅ 1 = ∅ by ext; simp, measureReal_empty, min_self]
    linarith
  have hsemi_refute : min (φInv (𝔪.real (finslerForwardThickening 1 F E (2 * L + 4))))
      (φInv (𝔪.real (finslerBackwardThickening 1 F E (2 * L + 4)))) <
      φInv (𝔪.real E) + (2 * L + 4) := by
    let r : ℝ := 2 * L + 4
    have hr_gt_pi : Real.pi < r := by
      dsimp [r, L]; rw [unitCircleCounterexampleLen_def]; nlinarith [Real.pi_gt_three]
    have he_pi : circleParam Real.pi ∈ E := by
      dsimp [E]; rw [unitCircleUpperSemicircle_def]; exact ⟨Real.pi, ⟨Real.pi_pos, le_rfl⟩, rfl⟩
    have hf_univ : finslerForwardThickening 1 F E r = Set.univ :=
      eq_univ_of_forall fun _ ↦ mem_finslerForwardThickening_iff.mpr ⟨circleParam Real.pi, he_pi,
        (finslerDist_unitCircle_eq_arccos _ _).trans_lt ((Real.arccos_le_pi _).trans_lt hr_gt_pi)⟩
    have hb_univ : finslerBackwardThickening 1 F E r = Set.univ :=
      eq_univ_of_forall fun _ ↦ mem_finslerBackwardThickening_iff.mpr ⟨circleParam Real.pi, he_pi,
        (finslerDist_unitCircle_eq_arccos _ _).trans_lt ((Real.arccos_le_pi _).trans_lt hr_gt_pi)⟩
    have hphiInv1 : φInv 1 = L := by
      dsimp [φInv, L]; rw [unitCircleCounterexamplePhiInv_apply,
        show (2 : ℝ) * 1 - 1 = 1 by ring, Real.arcsin_one]; field_simp [Real.pi_ne_zero]
    have hphiInv_half : φInv (1 / 2) = 0 := by
      dsimp [φInv]; rw [unitCircleCounterexamplePhiInv_apply,
        show (2 : ℝ) * (1 / 2) - 1 = 0 by ring, Real.arcsin_zero, mul_zero]
    change min (φInv (𝔪.real (finslerForwardThickening 1 F E r)))
        (φInv (𝔪.real (finslerBackwardThickening 1 F E r))) < φInv (𝔪.real E) + r
    rw [hf_univ, hb_univ, (probReal_univ : 𝔪.real Set.univ = 1), min_self,
      (measureReal_unitCircleUpperSemicircle : 𝔪.real E = 1 / 2), hphiInv1, hphiInv_half]
    dsimp [r]; linarith
  exact ⟨isFinslerStructure_riemannianFinsler, isSmoothPositiveMeasure_normalizedRiemannianVolume,
    instIsProbUnitCircleVol, hdiff, hmono, hleft, hright, hiso,
    measurableSet_unitCircleUpperSemicircle, measureReal_unitCircleUpperSemicircle,
    hempty_refute, hsemi_refute⟩
end UnitCircleCounterexample


/-! ### 3. Zero-dimensional Corollary 6.2 degeneracy and 1-dimensional Theorem 6.3 degeneracy -/

section DimensionDegeneracyWitnesses
attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private local instance instConnectedSpaceUnitCircleDeg : ConnectedSpace unitCircleSphere :=
  { isPreconnected_univ := isPreconnected_univ
    toNonempty := instNonemptyUnitCircleSphere }

/-- On the `0`-dimensional closed connected smooth Riemannian/Finsler probability manifold
`(EuclideanSpace ℝ (Fin 0), riemannianFinsler 0, Measure.dirac 0)`, all smoothness, probability,
and curvature hypotheses hold unconditionally, yet `firstClosedEigenvalue 0 F 𝔪 = 0` and
`finslerManifoldDiam 0 F = 0`, so the Corollary 6.2 denominator `√(λ₁(M))` vanishes (and the
right-hand side collapses to `0` under Lean division by zero). -/
theorem cor_6_2_zero_dim_degeneracy (ε : ℝ) :
    let M := EuclideanSpace ℝ (Fin 0)
    let F := riemannianFinsler (M := M) 0
    let 𝔪 : Measure M := Measure.dirac 0
    IsFinslerStructure 0 F ∧
      IsProbabilityMeasure 𝔪 ∧
      HasWeightedRicciInftyLowerBound 0 F 𝔪 1 ∧
      firstClosedEigenvalue 0 F 𝔪 = 0 ∧
      finslerManifoldDiam 0 F = 0 ∧
      (2 * Real.sqrt 2 / Real.log 2) * Real.log (2 / ε) *
        (1 / Real.sqrt (firstClosedEigenvalue 0 F 𝔪)) = 0 := by
  let M := EuclideanSpace ℝ (Fin 0)
  let F := riemannianFinsler (M := M) 0
  let 𝔪 : Measure M := Measure.dirac 0
  have hF : IsFinslerStructure 0 F := isFinslerStructure_riemannianFinsler
  have hRic : HasWeightedRicciInftyLowerBound 0 F 𝔪 1 := by
    rw [hasWeightedRicciInftyLowerBound_iff]
    intro x y hy
    let e : TangentSpace (𝓡 0) x ≃L[ℝ] EuclideanSpace ℝ (Fin 0) :=
      trivializationAt (EuclideanSpace ℝ (Fin 0)) (TangentSpace (𝓡 0)) x |>.continuousLinearEquivAt
        ℝ x (mem_chart_source _ x)
    have hy0 : y = 0 := e.injective (Subsingleton.elim (e y) (e 0))
    exact absurd hy0 hy
  have hlam : firstClosedEigenvalue 0 F 𝔪 = 0 := by
    have hS : {u : M → ℝ | ContMDiff (𝓡 0) 𝓘(ℝ, ℝ) ∞ u ∧ 0 < finslerVariance 𝔪 u} = ∅ := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro _
      refine (finslerVariance_le 𝔪 u (u 0)).trans_eq ?_
      have h0 : (fun x : M ↦ |u x - u 0| ^ 2) = fun _ ↦ (0 : ℝ) := by
        ext x
        rw [Subsingleton.elim x 0]
        simp
      rw [h0]
      simp
    rw [firstClosedEigenvalue_def, hS, Set.image_empty, Real.sInf_empty]
  have hD : finslerManifoldDiam 0 F = 0 := by
    have hset : {finslerDist 0 F x z | (x : M) (z : M)} = {0} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, z, rfl⟩
        rw [Subsingleton.elim x z, finslerDist_self hF]
      · rintro rfl
        exact ⟨0, 0, finslerDist_self hF 0⟩
    rw [finslerManifoldDiam_def, hset, csSup_singleton]
  refine ⟨hF, inferInstance, hRic, hlam, hD, ?_⟩
  rw [hlam, Real.sqrt_zero, div_zero, mul_zero]

/-- On the `1`-dimensional closed connected smooth Finsler probability manifold
`(S¹, riemannianFinsler 1, normalizedRiemannianVolume 1 S¹)`, all hypotheses of Theorem 6.3 hold
for `K = 0` and `K = -1` (including `0 < D` and `0 < λ₁(S¹)`), yet `Real.sqrt ((1 : ℝ) - 1) = 0`,
causing the `D * √|K| / (√(n - 1) * log 2)` term in `chengEigenvalueConst 1` to divide by zero and
lose its dependence on `K < 0`. -/
theorem thm_6_3_circle_dim_one_degeneracy :
    let F := riemannianFinsler (M := unitCircleSphere) 1
    let 𝔪 := normalizedRiemannianVolume 1 unitCircleSphere
    let a := |Real.log ((TauCeti.riemannianVolume (𝓡 1) unitCircleSphere).real Set.univ)|
    let D := finslerManifoldDiam 1 F
    IsFinslerStructure 1 F ∧
      IsSmoothPositiveMeasure 1 𝔪 ∧
      IsProbabilityMeasure 𝔪 ∧
      HasWeightedRicciInftyLowerBound 1 F 𝔪 0 ∧
      HasWeightedRicciInftyLowerBound 1 F 𝔪 (-1) ∧
      (∀ (p : unitCircleSphere) (v : TangentSpace (𝓡 1) p),
        |manifoldDistortion 1 F 𝔪 p v| ≤ a) ∧
      0 < D ∧
      0 < firstClosedEigenvalue 1 F 𝔪 ∧
      Real.sqrt ((1 : ℝ) - 1) = 0 ∧
      chengEigenvalueConst 1 a (-1) D = chengEigenvalueConst 1 a 0 D := by
  let F := riemannianFinsler (M := unitCircleSphere) 1
  let 𝔪 := normalizedRiemannianVolume 1 unitCircleSphere
  let a := |Real.log ((TauCeti.riemannianVolume (𝓡 1) unitCircleSphere).real Set.univ)|
  let D := finslerManifoldDiam 1 F
  have hF : IsFinslerStructure 1 F := isFinslerStructure_riemannianFinsler
  have h𝔪 : IsSmoothPositiveMeasure 1 𝔪 := isSmoothPositiveMeasure_normalizedRiemannianVolume
  have hRic0 : HasWeightedRicciInftyLowerBound 1 F 𝔪 0 := by
    have hsp := hasWeightedRicciInftyLowerBound_sphere (E := EuclideanSpace ℝ (Fin 2)) (n := 1)
    rwa [show ((1 : ℕ) : ℝ) - 1 = 0 by norm_num] at hsp
  have hRicNeg : HasWeightedRicciInftyLowerBound 1 F 𝔪 (-1) := hRic0.mono (by norm_num)
  have hτ : ∀ (p : unitCircleSphere) (v : TangentSpace (𝓡 1) p),
      |manifoldDistortion 1 F 𝔪 p v| ≤ a := fun p v ↦
    abs_manifoldDistortion_sphere_le (E := EuclideanSpace ℝ (Fin 2)) p v
  have hD : 0 < D := finslerManifoldDiam_pos le_rfl hF
  have hlam : 0 < firstClosedEigenvalue 1 F 𝔪 := firstClosedEigenvalue_pos le_rfl hF h𝔪
  refine ⟨hF, h𝔪, instIsProbUnitCircleVol, hRic0, hRicNeg, hτ, hD, hlam,
    by norm_num, ?_⟩
  simp [chengEigenvalueConst_apply]

end DimensionDegeneracyWitnesses

end Papers.arxiv_2512_00703
