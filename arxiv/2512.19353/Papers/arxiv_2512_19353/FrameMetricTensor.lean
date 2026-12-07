module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiyun Xu, Ming Xu, "Left invariant complex
   Finsler metrics on a complex Lie group", arXiv:2512.19353v2, https://arxiv.org/abs/2512.19353v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_19353.ChartFrameTensor
public import Papers.arxiv_2512_19353.InvariantFrames
public import PaperLib.Geometry.Finsler.Complex.ChernConnection

import PaperLib.Geometry.Finsler.Complex.NonHermitianNorm
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# Invariant Frame Metric Tensor and Homogeneity Identities for `arXiv:2512.19353`

Formalization of $\mathcal{G}_{i\overline{j}}$, $\mathcal{G}^{\overline{i}j}$, smoothness,
positive definiteness, chart transition formulas, Cartan homogeneity identities, complete-lift
annihilation by right-invariant fields, and vertical derivative bridges in
`Papers.arxiv_2512_19353` under standard Lean axioms.
-/

public section

open Bundle Complex ComplexConjugate Filter Function Manifold Matrix Set TauCeti Topology
  VectorField
open scoped Bundle ComplexOrder ContDiff Manifold TauCeti.ComplexManifold

noncomputable section

namespace Papers.arxiv_2512_19353

section PrivateFrameModel

private lemma wirtingerDeriv_finset_sum {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] {ι : Type*} (s : Finset ι) (f : ι → V → W)
    (x v : V) (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    TauCeti.wirtingerDeriv (fun y ↦ ∑ i ∈ s, f i y) x v =
      ∑ i ∈ s, TauCeti.wirtingerDeriv (f i) x v := by
  rw [TauCeti.wirtingerDeriv_apply, fderiv_fun_sum hf]
  simp only [sum_apply, TauCeti.wirtingerDeriv_apply, smul_sub, Finset.smul_sum,
    Finset.sum_sub_distrib]

private lemma wirtingerDeriv_const_mul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (c : ℂ) (f : V → ℂ) (x v : V) :
    TauCeti.wirtingerDeriv (fun y ↦ c * f y) x v = c * TauCeti.wirtingerDeriv f x v := by
  simp only [TauCeti.wirtingerDeriv_apply, show (fun y ↦ c * f y) = c • f from rfl,
    fderiv_const_smul_field c, Pi.smul_apply, smul_apply, smul_eq_mul]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]

private def basisAtOne {n : ℕ} (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)) :
    Module.Basis (Fin n) ℂ E :=
  b.map (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).toLinearEquiv

private def frameMinkowskiNorm (F : TangentBundle 𝓘(ℂ, E) G → ℝ)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)) (u : Fin n → ℂ) : ℝ :=
  F ⟨(1 : G), ∑ i : Fin n, u i • b i⟩

private lemma isComplexMinkowskiNorm_frameMinkowskiNorm [LieGroup 𝓘(ℂ, E) ∞ G]
    {F : TangentBundle 𝓘(ℂ, E) G → ℝ} (hF : IsLeftInvariantComplexFinsler F)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)) :
    ComplexFinsler.IsComplexMinkowskiNorm (frameMinkowskiNorm F b) := by
  let bE := basisAtOne b; let _ : FiniteDimensional ℂ E := bE.finiteDimensional_of_finite
  let T : (Fin n → ℂ) ≃L[ℂ] E := bE.equivFun.symm.toContinuousLinearEquiv
  let F₁ : E → ℝ := fun v ↦ F ⟨(1 : G), (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).symm v⟩
  have hF₁ := isComplexMinkowskiNorm_one_of_isLeftInvariant hF
  have hEq : frameMinkowskiNorm F b = F₁ ∘ T := funext fun u ↦
    congrArg (fun v ↦ F ⟨(1 : G), v⟩) <| (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).injective <| by
      dsimp only [T, bE, basisAtOne]
      change (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)) (∑ i : Fin n, u i • b i) = bE.equivFun.symm u
      rw [Module.Basis.equivFun_symm_apply, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]; rfl
  rw [hEq, ComplexFinsler.isComplexMinkowskiNorm_iff]
  refine ⟨fun u ↦ hF₁.nonneg (T u), hF₁.continuous.comp T.continuous,
    hF₁.contDiffOn.comp (T.toContinuousLinearMap.restrictScalars ℝ).contDiff.contDiffOn
      fun u hu ↦ T.map_ne_zero_iff.mpr hu,
    fun u hu ↦ hF₁.pos (T.map_ne_zero_iff.mpr hu),
    fun c u ↦ by dsimp only [Function.comp_apply, F₁]; rw [map_smul]; exact hF₁.homog c (T u),
    fun u hu ↦ (hF₁.strictlyPlurisubharmonicAt (T.map_ne_zero_iff.mpr hu)).comp
      (((hF₁.contDiffOn.pow 2).contDiffAt (isOpen_ne.mem_nhds
        (T.map_ne_zero_iff.mpr hu))).of_le (by simp))
      T.toContinuousLinearMap.contDiff.contDiffAt
      (by change Injective (fderiv ℂ (T : (Fin n → ℂ) →L[ℂ] E) u)
          rw [ContinuousLinearMap.fderiv]; exact T.injective)⟩

private abbrev stdChart (n : ℕ) := OpenPartialHomeomorph.refl (Fin n → ℂ)

private lemma stdChart_mem (n : ℕ) :
    stdChart n ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin n → ℂ) ∞ (Fin n → ℂ) :=
  IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, Fin n → ℂ)) (n := ∞) (0 : Fin n → ℂ)

private abbrev stdB (n : ℕ) := Pi.basisFun ℂ (Fin n)

private abbrev frameConstMetric (F : TangentBundle 𝓘(ℂ, E) G → ℝ)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)) :=
  ComplexFinsler.constantComplexFinslerMetric (frameMinkowskiNorm F b)

private abbrev frameSq (F : TangentBundle 𝓘(ℂ, E) G → ℝ)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)) :=
  ComplexFinsler.coordSqNorm (frameConstMetric F b) (stdChart n) (stdChart_mem n)

private lemma isComplexFinslerMetric_frameConstMetric [LieGroup 𝓘(ℂ, E) ∞ G]
    {F : TangentBundle 𝓘(ℂ, E) G → ℝ} (hF : IsLeftInvariantComplexFinsler F)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)) :
    ComplexFinsler.IsComplexFinslerMetric (frameConstMetric F b) :=
  ComplexFinsler.isComplexFinslerMetric_constantComplexFinslerMetric
    (isComplexMinkowskiNorm_frameMinkowskiNorm hF b)

private lemma coordSqNorm_frameConstMetric (F : TangentBundle 𝓘(ℂ, E) G → ℝ)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)) (z u : Fin n → ℂ) :
    frameSq F b z u = frameSqNorm F b 1 u := by
  dsimp only [frameSq]
  rw [ComplexFinsler.coordSqNorm_apply, ComplexFinsler.tangentHolomorphicChart_symm_apply]
  have hid : (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
      ((stdChart n).symm : (Fin n → ℂ) → Fin n → ℂ) z u : Fin n → ℂ) = u := by
    rw [show ((stdChart n).symm : (Fin n → ℂ) → Fin n → ℂ) = id from rfl, mfderiv_id]; rfl
  dsimp only [frameConstMetric]
  rw [ComplexFinsler.constantComplexFinslerMetric_apply]
  change (((frameMinkowskiNorm F b
    (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ((stdChart n).symm : (Fin n → ℂ) → Fin n → ℂ)
      z u : Fin n → ℂ) ^ 2 : ℝ) : ℂ)) = _
  rw [hid]
  simp only [frameMinkowskiNorm, frameSqNorm_apply, TauCeti.leftTrivializationMap_one]

private lemma metricTensor_frameConstMetric (F : TangentBundle 𝓘(ℂ, E) G → ℝ)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)) (z u : Fin n → ℂ) :
    ComplexFinsler.metricTensor (frameConstMetric F b) (stdChart n) (stdChart_mem n)
        (stdB n) z u = frameMetricTensor F b 1 u := by
  ext i j
  simp only [ComplexFinsler.metricTensor_apply, frameMetricTensor_apply,
    show frameSq F b = fun _ u' ↦ frameSqNorm F b 1 u' from
      funext₂ (coordSqNorm_frameConstMetric F b)]
  rfl

private lemma contDiffAt_frameConstMetric_coordSqNorm [LieGroup 𝓘(ℂ, E) ∞ G]
    {F : TangentBundle 𝓘(ℂ, E) G → ℝ} (hF : IsLeftInvariantComplexFinsler F)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G))
    {u : Fin n → ℂ} (hu : u ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry (frameSq F b)) (0, u) :=
  ComplexFinsler.contDiffAt_coordSqNorm (isComplexFinslerMetric_frameConstMetric hF b)
    (stdChart n) (stdChart_mem n) (Set.mem_univ (0 : Fin n → ℂ)) hu

private def chart_leftFrameCoord_clm
    {n : ℕ} (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G))
    (e : OpenPartialHomeomorph G E) (be : Module.Basis (Fin n) ℂ E) (z : E) :
    E →L[ℂ] (Fin n → ℂ) :=
  let _ : FiniteDimensional ℂ E := be.finiteDimensional_of_finite
  LinearMap.toContinuousLinearMap
    { toFun := fun w' p ↦ ∑ k : Fin n, leftFrameInvMat b e be z p k * be.repr w' k
      map_add' := fun x y ↦ by
        ext p; simp only [map_add, Finsupp.add_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext p
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, Pi.smul_apply,
          Finset.mul_sum, mul_left_comm] }

private lemma chart_leftFrameCoord_clm_apply {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)) (e : OpenPartialHomeomorph G E)
    (be : Module.Basis (Fin n) ℂ E) (z w' : E) (p : Fin n) :
    chart_leftFrameCoord_clm b e be z w' p =
      ∑ k : Fin n, leftFrameInvMat b e be z p k * be.repr w' k := rfl

private lemma chart_leftFrameCoord_clm_basis {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)) (e : OpenPartialHomeomorph G E)
    (be : Module.Basis (Fin n) ℂ E) (z : E) (j p : Fin n) :
    chart_leftFrameCoord_clm b e be z (be j) p = leftFrameInvMat b e be z p j := by
  simp [chart_leftFrameCoord_clm_apply, be.repr_self, Finsupp.single_apply]

private lemma wirtingerDeriv_comp_chart_leftFrameCoord_clm {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)) (e : OpenPartialHomeomorph G E)
    (be : Module.Basis (Fin n) ℂ E) (z : E) {g : (Fin n → ℂ) → ℂ} {w : E}
    (hg : DifferentiableAt ℝ g (chart_leftFrameCoord_clm b e be z w)) (i : Fin n) :
    TauCeti.wirtingerDeriv (g ∘ chart_leftFrameCoord_clm b e be z) w (be i) =
      ∑ p : Fin n, leftFrameInvMat b e be z p i * ComplexFinsler.partialW (stdB n)
        p (fun _ u' ↦ g u') 0 (chart_leftFrameCoord_clm b e be z w) := by
  let T := chart_leftFrameCoord_clm b e be z
  rw [ComplexFinsler.wirtingerDeriv_comp_holomorphic hg T.differentiableAt (be i), T.fderiv]
  nth_rw 1 [← (stdB n).sum_repr (T (be i))]; rw [map_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [map_smul, smul_eq_mul, Pi.basisFun_repr, chart_leftFrameCoord_clm_basis,
      ComplexFinsler.partialW_apply]

private lemma conjWirtingerDeriv_comp_chart_leftFrameCoord_clm {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)) (e : OpenPartialHomeomorph G E)
    (be : Module.Basis (Fin n) ℂ E) (z : E) {g : (Fin n → ℂ) → ℂ} {w : E}
    (hg : DifferentiableAt ℝ g (chart_leftFrameCoord_clm b e be z w)) (j : Fin n) :
    TauCeti.conjWirtingerDeriv (g ∘ chart_leftFrameCoord_clm b e be z) w (be j) =
      ∑ q : Fin n, conj (leftFrameInvMat b e be z q j) * ComplexFinsler.partialWBar
        (stdB n) q (fun _ u' ↦ g u') 0 (chart_leftFrameCoord_clm b e be z w) := by
  let T := chart_leftFrameCoord_clm b e be z
  rw [ComplexFinsler.conjWirtingerDeriv_comp_holomorphic hg T.differentiableAt (be j), T.fderiv]
  nth_rw 1 [← (stdB n).sum_repr (T (be j))]; rw [map_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by
    rw [map_smulₛₗ, smul_eq_mul, Pi.basisFun_repr, chart_leftFrameCoord_clm_basis,
      ComplexFinsler.partialWBar_apply]

end PrivateFrameModel

section FrameMetricTensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ∞ G]
  {F : TangentBundle 𝓘(ℂ, E) G → ℝ}
  {n : ℕ} (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G))

/-! ### Left-Invariance, Smoothness, and Invertibility -/

/-- Left invariance of the frame squared norm: $\mathrm{G}(g, u) = \mathrm{G}(1, u)$. -/
theorem frameSqNorm_eq_one (hF : IsLeftInvariantComplexFinsler F) (g : G) (u : Fin n → ℂ) :
    frameSqNorm F b g u = frameSqNorm F b 1 u := by
  have hinv := (isLeftInvariantComplexFinsler_iff F).mp hF |>.2 g
    (TauCeti.leftTrivializationMap 𝓘(ℂ, E) G (1, ∑ i : Fin n, u i • b i))
  rw [TauCeti.tangentMap_mul_left_leftTrivializationMap, mul_one] at hinv
  simp only [frameSqNorm_apply, hinv]

/-- Left invariance of the frame metric tensor: $\mathcal{G}(g, u) = \mathcal{G}(1, u)$. -/
theorem frameMetricTensor_eq_one (hF : IsLeftInvariantComplexFinsler F) (g : G) (u : Fin n → ℂ) :
    frameMetricTensor F b g u = frameMetricTensor F b 1 u := by
  ext i j; simp only [frameMetricTensor_apply, frameSqNorm_eq_one b hF g]

/-- Left invariance of the inverse frame metric tensor. -/
theorem frameInvMetricTensor_eq_one (hF : IsLeftInvariantComplexFinsler F) (g : G) (u : Fin n → ℂ) :
    frameInvMetricTensor F b g u = frameInvMetricTensor F b 1 u := by
  simp only [frameInvMetricTensor_def, frameMetricTensor_eq_one b hF g]

/-- Frame squared norm at $\Phi_e^{-1}(z, w)$ equals `coordSqNorm F e he z w`. -/
theorem frameSqNorm_eq_coordSqNorm (e : OpenPartialHomeomorph G E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G) (z w : E) :
    frameSqNorm F b (e.symm z)
        (fun p ↦ leftFrameCoord b p ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w))) =
      ComplexFinsler.coordSqNorm F e he z w := by
  let q := (ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)
  have hq : TauCeti.leftTrivializationMap 𝓘(ℂ, E) G
      (e.symm z, ∑ p : Fin n, leftFrameCoord b p q • b p) = q := by
    simp only [leftFrameCoord_apply, b.sum_repr]
    exact TauCeti.leftTrivializationMap_leftTrivializationInvMap 𝓘(ℂ, E) G q
  rw [frameSqNorm_apply, hq, ComplexFinsler.coordSqNorm_apply]

/-- Chart `coordSqNorm` expressed via `frameSqNorm F b 1` and `leftFrameInvMat`. -/
theorem coordSqNorm_eq_frameSqNorm_one (hF : IsLeftInvariantComplexFinsler F)
    (e : OpenPartialHomeomorph G E) (be : Module.Basis (Fin n) ℂ E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G) {z : E} (hz : z ∈ e.target) (w : E) :
    ComplexFinsler.coordSqNorm F e he z w =
      frameSqNorm F b 1 (fun p ↦ ∑ i : Fin n, leftFrameInvMat b e be z p i * be.repr w i) := by
  rw [← frameSqNorm_eq_coordSqNorm b e he z w, frameSqNorm_eq_one b hF (e.symm z)]
  congr 1; ext p; exact leftFrameCoord_symm_eq b e be he hz w p

/-- Nonvanishing of the fiber tangent vector of $\Phi_e^{-1}(z, w)$ for `w ≠ 0`. -/
theorem tangentHolomorphicChart_symm_snd_ne_zero (e : OpenPartialHomeomorph G E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G) {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0) :
    ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)).2 ≠ 0 := by
  intro h0
  have h2 := congrArg Prod.snd
    ((ComplexFinsler.tangentHolomorphicChart e he).right_inv (x := (z, w)) ⟨hz, mem_univ w⟩)
  change (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e (e.symm z) : E →L[ℂ] E)
    (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z w) = w at h2
  rw [show mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z w = 0 from h0, map_zero] at h2; exact hw h2.symm

/-- Nonvanishing of the left-frame coordinate tuple `(u^r(p))_r` whenever `p.2 ≠ 0`. -/
theorem leftFrameCoord_ne_zero {p : TangentBundle 𝓘(ℂ, E) G} (hp : p.2 ≠ 0) :
    (fun r : Fin n ↦ leftFrameCoord b r p) ≠ 0 := fun h0 ↦ hp <| by
  rw [← sum_leftFrameCoord_smul_leftFrameVec b p]
  exact Finset.sum_eq_zero fun r _ ↦ by rw [congrFun h0 r, Pi.zero_apply, zero_smul]

/-- Nonvanishing of the left-frame coordinates at $\Phi_e^{-1}(z, w)$ for `w ≠ 0`. -/
theorem leftFrameCoord_symm_ne_zero (e : OpenPartialHomeomorph G E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G) {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0) :
    (fun r : Fin n ↦
      leftFrameCoord b r ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w))) ≠ 0 :=
  leftFrameCoord_ne_zero b (tangentHolomorphicChart_symm_snd_ne_zero e he hz hw)

/-- Smoothness of `frameSqNorm F b g` away from `0`. -/
theorem contDiffAt_frameSqNorm (hF : IsLeftInvariantComplexFinsler F) (g : G)
    {u : Fin n → ℂ} (hu : u ≠ 0) : ContDiffAt ℝ ∞ (frameSqNorm F b g) u := by
  rw [show frameSqNorm F b g = frameSq F b 0 from
    funext fun u' ↦ by rw [frameSqNorm_eq_one b hF g, coordSqNorm_frameConstMetric]]
  exact (contDiffAt_frameConstMetric_coordSqNorm hF b hu).comp u
    (contDiffAt_const.prodMk contDiffAt_id)

/-- Smoothness of each entry of `frameMetricTensor F b g` away from `0`. -/
theorem contDiffAt_frameMetricTensor_entry (hF : IsLeftInvariantComplexFinsler F) (g : G)
    {u : Fin n → ℂ} (hu : u ≠ 0) (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun u' ↦ frameMetricTensor F b g u' i j) u := by
  rw [show (fun u' ↦ frameMetricTensor F b g u' i j) = fun u' ↦ ComplexFinsler.metricTensor
      (frameConstMetric F b) (stdChart n) (stdChart_mem n) (stdB n) 0 u' i j from
    funext fun u' ↦ by rw [frameMetricTensor_eq_one b hF g, metricTensor_frameConstMetric]]
  exact (ComplexFinsler.contDiffAt_metricTensor_entry (isComplexFinslerMetric_frameConstMetric
    hF b) (stdChart n) (stdChart_mem n) (stdB n) (Set.mem_univ (0 : Fin n → ℂ)) hu i j).comp u
    (contDiffAt_const.prodMk contDiffAt_id)

/-- Smoothness of each entry of `frameInvMetricTensor F b g` away from `0`. -/
theorem contDiffAt_frameInvMetricTensor_entry (hF : IsLeftInvariantComplexFinsler F) (g : G)
    {u : Fin n → ℂ} (hu : u ≠ 0) (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun u' ↦ frameInvMetricTensor F b g u' i j) u := by
  rw [show (fun u' ↦ frameInvMetricTensor F b g u' i j) = fun u' ↦ ComplexFinsler.invMetricTensor
      (frameConstMetric F b) (stdChart n) (stdChart_mem n) (stdB n) 0 u' i j from
    funext fun u' ↦ by
      rw [frameInvMetricTensor_eq_one b hF g, frameInvMetricTensor_def,
        ← metricTensor_frameConstMetric F b 0 u', ← ComplexFinsler.invMetricTensor_def]]
  exact (ComplexFinsler.contDiffAt_invMetricTensor_entry (isComplexFinslerMetric_frameConstMetric
    hF b) (stdChart n) (stdChart_mem n) (stdB n) (Set.mem_univ (0 : Fin n → ℂ)) hu i j).comp u
    (contDiffAt_const.prodMk contDiffAt_id)

/-- Positive definiteness of `frameMetricTensor F b g u` for `u ≠ 0`. -/
theorem frameMetricTensor_posDef (hF : IsLeftInvariantComplexFinsler F) (g : G)
    {u : Fin n → ℂ} (hu : u ≠ 0) : (frameMetricTensor F b g u).PosDef := by
  rw [frameMetricTensor_eq_one b hF g, ← metricTensor_frameConstMetric F b 0 u]
  exact ComplexFinsler.metricTensor_posDef (isComplexFinslerMetric_frameConstMetric hF b)
    (stdChart n) (stdChart_mem n) (stdB n) (Set.mem_univ (0 : Fin n → ℂ)) hu

/-- Hermitian symmetry of `frameMetricTensor F b g u` for `u ≠ 0`. -/
theorem frameMetricTensor_isHermitian (hF : IsLeftInvariantComplexFinsler F) (g : G)
    {u : Fin n → ℂ} (hu : u ≠ 0) : (frameMetricTensor F b g u).IsHermitian :=
  (frameMetricTensor_posDef b hF g hu).isHermitian

/-- Conjugate symmetry $\overline{\mathcal{G}_{i\overline{j}}} = \mathcal{G}_{j\overline{i}}$. -/
theorem conj_frameMetricTensor (hF : IsLeftInvariantComplexFinsler F) (g : G)
    {u : Fin n → ℂ} (hu : u ≠ 0) (i j : Fin n) :
    conj (frameMetricTensor F b g u i j) = frameMetricTensor F b g u j i :=
  (frameMetricTensor_isHermitian b hF g hu).apply j i

/-- Invertibility of `frameMetricTensor F b g u` for `u ≠ 0`. -/
theorem frameMetricTensor_isUnit (hF : IsLeftInvariantComplexFinsler F) (g : G)
    {u : Fin n → ℂ} (hu : u ≠ 0) : IsUnit (frameMetricTensor F b g u) :=
  (frameMetricTensor_posDef b hF g hu).isUnit

/-- Positive definiteness of `frameInvMetricTensor F b g u` for `u ≠ 0`. -/
theorem frameInvMetricTensor_posDef (hF : IsLeftInvariantComplexFinsler F) (g : G)
    {u : Fin n → ℂ} (hu : u ≠ 0) : (frameInvMetricTensor F b g u).PosDef := by
  rw [frameInvMetricTensor_def]; exact (frameMetricTensor_posDef b hF g hu).inv

/-- Hermitian symmetry of `frameInvMetricTensor F b g u` for `u ≠ 0`. -/
theorem frameInvMetricTensor_isHermitian (hF : IsLeftInvariantComplexFinsler F) (g : G)
    {u : Fin n → ℂ} (hu : u ≠ 0) : (frameInvMetricTensor F b g u).IsHermitian :=
  (frameInvMetricTensor_posDef b hF g hu).isHermitian

/-- Conjugate symmetry $\overline{\mathcal{G}^{\overline{i}j}} = \mathcal{G}^{\overline{j}i}$. -/
theorem conj_frameInvMetricTensor (hF : IsLeftInvariantComplexFinsler F) (g : G)
    {u : Fin n → ℂ} (hu : u ≠ 0) (i j : Fin n) :
    conj (frameInvMetricTensor F b g u i j) = frameInvMetricTensor F b g u j i :=
  (frameInvMetricTensor_isHermitian b hF g hu).apply j i

/-- Right inverse matrix identity $\mathcal{G} \mathcal{G}^{-1} = I$. -/
theorem frameMetricTensor_mul_frameInvMetricTensor (hF : IsLeftInvariantComplexFinsler F)
    (g : G) {u : Fin n → ℂ} (hu : u ≠ 0) :
    frameMetricTensor F b g u * frameInvMetricTensor F b g u = 1 := by
  rw [frameInvMetricTensor_def]
  exact Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (frameMetricTensor_isUnit b hF g hu))

/-- Left inverse matrix identity $\mathcal{G}^{-1} \mathcal{G} = I$. -/
theorem frameInvMetricTensor_mul_frameMetricTensor (hF : IsLeftInvariantComplexFinsler F)
    (g : G) {u : Fin n → ℂ} (hu : u ≠ 0) :
    frameInvMetricTensor F b g u * frameMetricTensor F b g u = 1 := by
  rw [frameInvMetricTensor_def]
  exact Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (frameMetricTensor_isUnit b hF g hu))

/-- Entrywise right contraction for `frameMetricTensor * frameInvMetricTensor`. -/
theorem sum_frameMetricTensor_mul_frameInvMetricTensor (hF : IsLeftInvariantComplexFinsler F)
    (g : G) {u : Fin n → ℂ} (hu : u ≠ 0) (c q : Fin n) :
    ∑ r : Fin n, frameMetricTensor F b g u c r * frameInvMetricTensor F b g u r q =
      if c = q then 1 else 0 := by
  simpa only [Matrix.mul_apply, Matrix.one_apply] using
    congrFun (congrFun (frameMetricTensor_mul_frameInvMetricTensor b hF g hu) c) q

/-- Entrywise left contraction for `frameInvMetricTensor * frameMetricTensor`. -/
theorem sum_frameInvMetricTensor_mul_frameMetricTensor (hF : IsLeftInvariantComplexFinsler F)
    (g : G) {u : Fin n → ℂ} (hu : u ≠ 0) (c q : Fin n) :
    ∑ r : Fin n, frameInvMetricTensor F b g u c r * frameMetricTensor F b g u r q =
      if c = q then 1 else 0 := by
  simpa only [Matrix.mul_apply, Matrix.one_apply] using
    congrFun (congrFun (frameInvMetricTensor_mul_frameMetricTensor b hF g hu) c) q

/-- Commuted entrywise right contraction for `frameInvMetricTensor` and `frameMetricTensor`. -/
theorem sum_frameInvMetricTensor_mul_frameMetricTensor' (hF : IsLeftInvariantComplexFinsler F)
    (g : G) {u : Fin n → ℂ} (hu : u ≠ 0) (q c : Fin n) :
    ∑ r : Fin n, frameInvMetricTensor F b g u r q * frameMetricTensor F b g u c r =
      if q = c then 1 else 0 := by
  simp_rw [mul_comm (frameInvMetricTensor F b g u _ q) (frameMetricTensor F b g u c _),
    sum_frameMetricTensor_mul_frameInvMetricTensor b hF g hu c q, eq_comm]

/-! ### Chart Transition Formulas for the Metric Tensor and Inverse -/

/-- Chart-to-frame transition for the fundamental metric tensor. -/
theorem metricTensor_eq_frameMetricTensor (hF : IsLeftInvariantComplexFinsler F)
    (e : OpenPartialHomeomorph G E) (be : Module.Basis (Fin n) ℂ E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0) (i j : Fin n) :
    ComplexFinsler.metricTensor F e he be z w i j =
      ∑ p : Fin n, ∑ q : Fin n, leftFrameInvMat b e be z p i * conj (leftFrameInvMat b e be z q j) *
        frameMetricTensor F b (e.symm z)
          (fun r ↦ leftFrameCoord b r ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)))
          p q := by
  let _ : FiniteDimensional ℂ E := be.finiteDimensional_of_finite
  let T : E →L[ℂ] (Fin n → ℂ) := chart_leftFrameCoord_clm b e be z
  have hT_inj : Injective T := fun w₁ w₂ h ↦ sub_eq_zero.mp <|
    be.repr.injective <| Finsupp.ext fun r ↦ by
      have h0 : ∑ k : Fin n, leftFrameMat b e be z r k * T (w₁ - w₂) k = 0 := by
        rw [map_sub, h, sub_self]; simp
      simp only [T, chart_leftFrameCoord_clm_apply, Finset.mul_sum, ← mul_assoc] at h0
      rw [Finset.sum_comm] at h0
      simp_rw [← Finset.sum_mul, leftFrameMat_mul_leftFrameInvMat b e be he hz r] at h0
      simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        map_zero, Finsupp.coe_zero, Pi.zero_apply] using h0
  have hT_ne {w' : E} (hw' : w' ≠ 0) : T w' ≠ 0 :=
    fun h0 ↦ hw' (hT_inj (h0.trans (map_zero T).symm))
  have hG_eq (w' : E) : ComplexFinsler.coordSqNorm F e he z w' = frameSq F b 0 (T w') := by
    rw [coordSqNorm_eq_frameSqNorm_one b hF e be he hz w', coordSqNorm_frameConstMetric]; rfl
  have hfirst : (fun w' ↦ ComplexFinsler.partialWBar be j (ComplexFinsler.coordSqNorm F e he) z w')
      =ᶠ[𝓝 w] fun w' ↦ ∑ q : Fin n, conj (leftFrameInvMat b e be z q j) *
        ComplexFinsler.partialWBar (stdB n) q (frameSq F b) 0 (T w') := by
    filter_upwards [isOpen_ne.mem_nhds hw] with w' hw'
    rw [ComplexFinsler.partialWBar_apply,
      show (fun w'' ↦ ComplexFinsler.coordSqNorm F e he z w'') = (frameSq F b 0) ∘ T from
        funext hG_eq]
    exact conjWirtingerDeriv_comp_chart_leftFrameCoord_clm b e be z
      ((contDiffAt_frameConstMetric_coordSqNorm hF b (hT_ne hw')).differentiableAt (by simp)
        |>.comp (T w') (differentiableAt_const (0 : Fin n → ℂ) |>.prodMk differentiableAt_id)) j
  have hg_cd (q : Fin n) : ContDiffAt ℝ ∞
      (fun u' ↦ ComplexFinsler.partialWBar (stdB n) q (frameSq F b) 0 u') (T w) :=
    (ComplexFinsler.contDiffAt_partialWBar (stdB n) q (m := ∞)
      (contDiffAt_frameConstMetric_coordSqNorm hF b (hT_ne hw)) (by simp)).comp
      (T w) (contDiffAt_const.prodMk contDiffAt_id)
  have hTw : T w = fun r ↦
      leftFrameCoord b r ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)) :=
    funext fun r ↦ (leftFrameCoord_symm_eq b e be he hz w r).symm
  rw [ComplexFinsler.metricTensor_apply, ComplexFinsler.partialW_apply, hfirst.wirtingerDeriv_eq,
    wirtingerDeriv_finset_sum Finset.univ (fun q w' ↦ conj (leftFrameInvMat b e be z q j) *
      ComplexFinsler.partialWBar (stdB n) q (frameSq F b) 0 (T w')) w (be i)
      fun q _ ↦ (differentiableAt_const _).mul
        (((hg_cd q).differentiableAt (by simp)).comp w (T.restrictScalars ℝ).differentiableAt)]
  have hterm (q : Fin n) : TauCeti.wirtingerDeriv (fun w' ↦ conj (leftFrameInvMat b e be z q j) *
      ComplexFinsler.partialWBar (stdB n) q (frameSq F b) 0 (T w')) w (be i) =
      ∑ p : Fin n, leftFrameInvMat b e be z p i * conj (leftFrameInvMat b e be z q j) *
        frameMetricTensor F b (e.symm z) (T w) p q := by
    rw [wirtingerDeriv_const_mul, show (fun w' ↦ ComplexFinsler.partialWBar (stdB n) q
        (frameSq F b) 0 (T w')) = (fun u' ↦ ComplexFinsler.partialWBar (stdB n) q
        (frameSq F b) 0 u') ∘ T from rfl,
      wirtingerDeriv_comp_chart_leftFrameCoord_clm b e be z ((hg_cd q).differentiableAt (by simp))
        i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [show ComplexFinsler.partialW (stdB n) p (fun _ u' ↦ ComplexFinsler.partialWBar
          (stdB n) q (frameSq F b) 0 u') 0 (T w) = frameMetricTensor F b (e.symm z) (T w) p q from
        by rw [frameMetricTensor_eq_one b hF (e.symm z), frameMetricTensor_apply]
           simp_rw [ComplexFinsler.partialWBar_apply, coordSqNorm_frameConstMetric]; rfl]
      ring
  simp_rw [hterm, ← hTw]; exact Finset.sum_comm

/-- Chart-to-frame transition for the inverse fundamental metric tensor. -/
theorem invMetricTensor_eq_frameInvMetricTensor (hF : IsLeftInvariantComplexFinsler F)
    (e : OpenPartialHomeomorph G E) (be : Module.Basis (Fin n) ℂ E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0) (i j : Fin n) :
    ComplexFinsler.invMetricTensor F e he be z w i j =
      ∑ p : Fin n, ∑ q : Fin n, conj (leftFrameMat b e be z i p) * leftFrameMat b e be z j q *
        frameInvMetricTensor F b (e.symm z)
          (fun r ↦ leftFrameCoord b r ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)))
          p q := by
  let u : Fin n → ℂ :=
    fun r ↦ leftFrameCoord b r ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w))
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of (leftFrameMat b e be z)
  let B : Matrix (Fin n) (Fin n) ℂ := Matrix.of (leftFrameInvMat b e be z)
  let Gf := frameMetricTensor F b (e.symm z) u; let Ginv := frameInvMetricTensor F b (e.symm z) u
  have hM : ComplexFinsler.metricTensor F e he be z w = Bᵀ * Gf * B.map conj := by
    ext a c; rw [metricTensor_eq_frameMetricTensor b hF e be he hz hw, Finset.sum_comm]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply,
      Finset.sum_mul, B, Gf]
    exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
  have hBA_conj : B.map conj * A.map conj = 1 := by
    ext a c; simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, Matrix.one_apply, B, A]
    simp_rw [← map_mul conj]; rw [← map_sum, leftFrameInvMat_mul_leftFrameMat b e be he hz a c]
    split_ifs <;> simp
  have hBtAt : Bᵀ * Aᵀ = 1 := by
    ext a c
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, B, A]
    simpa only [mul_comm, eq_comm] using leftFrameMat_mul_leftFrameInvMat b e be he hz c a
  have hmul : ComplexFinsler.metricTensor F e he be z w * (A.map conj * Ginv * Aᵀ) = 1 := by
    calc ComplexFinsler.metricTensor F e he be z w * (A.map conj * Ginv * Aᵀ)
      _ = (Bᵀ * Gf * B.map conj) * (A.map conj * Ginv * Aᵀ) := by rw [hM]
      _ = Bᵀ * (Gf * ((B.map conj * A.map conj) * Ginv)) * Aᵀ := by
        simp only [Matrix.mul_assoc]
      _ = Bᵀ * (Gf * Ginv) * Aᵀ := by rw [hBA_conj, Matrix.one_mul]
      _ = Bᵀ * Aᵀ := by
        rw [frameMetricTensor_mul_frameInvMetricTensor b hF (e.symm z)
          (leftFrameCoord_symm_ne_zero b e he hz hw), Matrix.mul_one]
      _ = 1 := hBtAt
  rw [ComplexFinsler.invMetricTensor_apply, congrFun (congrFun (Matrix.inv_eq_right_inv hmul) i) j]
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply,
    Finset.sum_mul, A, Ginv]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

/-! ### Cartan Homogeneity Identities -/

/-- Symmetry of holomorphic vertical derivatives of `frameMetricTensor`. -/
theorem partialW_frameMetricTensor_comm (hF : IsLeftInvariantComplexFinsler F) (g : G)
    {u : Fin n → ℂ} (hu : u ≠ 0) (i j k : Fin n) :
    ComplexFinsler.partialW (Pi.basisFun ℂ (Fin n)) i
        (fun _ u' ↦ frameMetricTensor F b g u' j k) 0 u =
      ComplexFinsler.partialW (Pi.basisFun ℂ (Fin n)) j
        (fun _ u' ↦ frameMetricTensor F b g u' i k) 0 u := by
  have hG : ContDiffAt ℝ ∞
      (Function.uncurry (fun _ u' : Fin n → ℂ ↦ frameSqNorm F b g u')) (0, u) :=
    (contDiffAt_frameSqNorm b hF g hu).comp (0, u) contDiffAt_snd
  have hcomm := ComplexFinsler.partialW_comm (stdB n) i j
    (ComplexFinsler.contDiffAt_partialWBar (stdB n) k (m := 2) hG (by simp))
  simp only [frameMetricTensor_apply, ComplexFinsler.partialW_apply] at hcomm ⊢
  exact hcomm

/-- Symmetry of antiholomorphic vertical derivatives of `frameMetricTensor`. -/
theorem partialWBar_frameMetricTensor_comm (hF : IsLeftInvariantComplexFinsler F) (g : G)
    {u : Fin n → ℂ} (hu : u ≠ 0) (i j k : Fin n) :
    ComplexFinsler.partialWBar (Pi.basisFun ℂ (Fin n)) i
        (fun _ u' ↦ frameMetricTensor F b g u' j k) 0 u =
      ComplexFinsler.partialWBar (Pi.basisFun ℂ (Fin n)) k
        (fun _ u' ↦ frameMetricTensor F b g u' j i) 0 u := by
  have hG : ContDiffAt ℝ 3 (Function.uncurry (fun _ u' : Fin n → ℂ ↦ frameSqNorm F b g u'))
      (0, u) := ((contDiffAt_frameSqNorm b hF g hu).of_le (by simp)).comp (0, u) contDiffAt_snd
  have hev (a : Fin n) : (fun u' ↦ frameMetricTensor F b g u' j a) =ᶠ[𝓝 u] fun u' ↦
      ComplexFinsler.partialWBar (stdB n) a
        (ComplexFinsler.partialW (stdB n) j (fun _ u'' ↦ frameSqNorm F b g u'')) 0 u' := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
      ((hG.of_le (m := 2) (by norm_num)).eventually (by norm_num))] with u' hu'
    rw [frameMetricTensor_apply]; exact ComplexFinsler.partialW_partialWBar_comm (stdB n) j a hu'
  simp only [ComplexFinsler.partialWBar_apply]
  rw [(hev k).conjWirtingerDeriv_eq, (hev i).conjWirtingerDeriv_eq]
  exact ComplexFinsler.partialWBar_comm (stdB n) i k
    (ComplexFinsler.contDiffAt_partialW (stdB n) j (m := 2) hG (by norm_num))

/-- Cartan homogeneity identity $\sum_j u^j \partial_{u^i} \mathcal{G}_{j\overline{k}} = 0$. -/
theorem sum_mul_partialW_frameMetricTensor_snd (hF : IsLeftInvariantComplexFinsler F) (g : G)
    {u : Fin n → ℂ} (hu : u ≠ 0) (i k : Fin n) :
    ∑ j : Fin n, u j * ComplexFinsler.partialW (Pi.basisFun ℂ (Fin n)) i
        (fun _ u' ↦ frameMetricTensor F b g u' j k) 0 u = 0 := by
  have hsum := ComplexFinsler.sum_repr_mul_partialW_metricTensor
    (isComplexFinslerMetric_frameConstMetric hF b) (stdChart n) (stdChart_mem n)
    (stdB n) (Set.mem_univ (0 : Fin n → ℂ)) hu k i
  simp only [Pi.basisFun_repr, ComplexFinsler.partialW_apply] at hsum ⊢
  simp_rw [metricTensor_frameConstMetric, ← frameMetricTensor_eq_one b hF g] at hsum
  exact hsum

/-- Cartan homogeneity identity $\sum_i u^i \partial_{u^i} \mathcal{G}_{j\overline{k}} = 0$. -/
theorem sum_mul_partialW_frameMetricTensor_fst (hF : IsLeftInvariantComplexFinsler F) (g : G)
    {u : Fin n → ℂ} (hu : u ≠ 0) (j k : Fin n) :
    ∑ i : Fin n, u i * ComplexFinsler.partialW (Pi.basisFun ℂ (Fin n)) i
        (fun _ u' ↦ frameMetricTensor F b g u' j k) 0 u = 0 := by
  simp_rw [partialW_frameMetricTensor_comm b hF g hu _ j k]
  exact sum_mul_partialW_frameMetricTensor_snd b hF g hu j k

/-- Antiholomorphic Cartan homogeneity identity
$\sum_k \overline{u}^k \partial_{\overline{u}^i} \mathcal{G}_{j\overline{k}} = 0$. -/
theorem sum_conj_mul_partialWBar_frameMetricTensor_snd (hF : IsLeftInvariantComplexFinsler F)
    (g : G) {u : Fin n → ℂ} (hu : u ≠ 0) (i j : Fin n) :
    ∑ k : Fin n, conj (u k) * ComplexFinsler.partialWBar (Pi.basisFun ℂ (Fin n)) i
        (fun _ u' ↦ frameMetricTensor F b g u' j k) 0 u = 0 := by
  have hsum := ComplexFinsler.sum_conj_repr_mul_partialWBar_metricTensor
    (isComplexFinslerMetric_frameConstMetric hF b) (stdChart n) (stdChart_mem n)
    (stdB n) (Set.mem_univ (0 : Fin n → ℂ)) hu j i
  simp only [Pi.basisFun_repr, ComplexFinsler.partialWBar_apply] at hsum ⊢
  simp_rw [metricTensor_frameConstMetric, ← frameMetricTensor_eq_one b hF g] at hsum
  exact hsum

/-- Antiholomorphic Cartan homogeneity identity
$\sum_i \overline{u}^i \partial_{\overline{u}^i} \mathcal{G}_{j\overline{k}} = 0$. -/
theorem sum_conj_mul_partialWBar_frameMetricTensor_fst (hF : IsLeftInvariantComplexFinsler F)
    (g : G) {u : Fin n → ℂ} (hu : u ≠ 0) (j k : Fin n) :
    ∑ i : Fin n, conj (u i) * ComplexFinsler.partialWBar (Pi.basisFun ℂ (Fin n)) i
        (fun _ u' ↦ frameMetricTensor F b g u' j k) 0 u = 0 := by
  simp_rw [partialWBar_frameMetricTensor_comm b hF g hu _ j k]
  exact sum_conj_mul_partialWBar_frameMetricTensor_snd b hF g hu k j

/-! ### Manifold Smoothness, Right-Frame Annihilation, and Vertical Bridges -/

private lemma contMDiff_leftFrameCoord_tuple_real [FiniteDimensional ℂ E] :
    ContMDiff (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ, Fin n → ℂ) ∞
      (fun q : TangentBundle 𝓘(ℂ, E) G ↦ fun r : Fin n ↦ leftFrameCoord b r q) := by
  simpa only [modelWithCornersSelf_restrictScalars] using
    ((ContMDiff.sum (t := Finset.univ) fun r _ ↦
      ((ContinuousLinearMap.id ℂ ℂ).smulRight (Pi.single r (1 : ℂ) : Fin n → ℂ)
        ).contDiff.contMDiff.comp (leftFrameCoord_contMDiff b r)).congr
      fun q ↦ by ext s; simp [Finset.sum_apply, Pi.single_apply]).restrictScalars ℝ

private lemma contMDiffAt_comp_leftFrameCoord {f : (Fin n → ℂ) → ℂ}
    {p : TangentBundle 𝓘(ℂ, E) G} (hf : ContDiffAt ℝ ∞ f (fun r ↦ leftFrameCoord b r p)) :
    ContMDiffAt (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ, ℂ) ∞
      (fun q ↦ f (fun r ↦ leftFrameCoord b r q)) p := by
  let _ : FiniteDimensional ℂ E := (basisAtOne b).finiteDimensional_of_finite
  exact hf.contMDiffAt.comp p (contMDiff_leftFrameCoord_tuple_real b p)

/-- Smoothness of `q ↦ (F q)^2` on the slit tangent bundle. -/
theorem contMDiffAt_sqNorm_comp (hF : IsLeftInvariantComplexFinsler F)
    {p : TangentBundle 𝓘(ℂ, E) G} (hp : p.2 ≠ 0) :
    ContMDiffAt (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ, ℂ) ∞
      (fun q ↦ (((F q) ^ 2 : ℝ) : ℂ)) p :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_id.pow 2)).contDiffAt.contMDiffAt.comp p
    (((isLeftInvariantComplexFinsler_iff F).mp hF).1.contMDiffOn.contMDiffAt
      ((ComplexFinsler.slitTangentOpens E G).isOpen.mem_nhds hp))

/-- Real differentiability of `q ↦ (F q)^2` on the slit tangent bundle. -/
theorem mdifferentiableAt_sqNorm_comp (hF : IsLeftInvariantComplexFinsler F)
    {p : TangentBundle 𝓘(ℂ, E) G} (hp : p.2 ≠ 0) :
    MDifferentiableAt (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ, ℂ)
      (fun q ↦ (((F q) ^ 2 : ℝ) : ℂ)) p :=
  (contMDiffAt_sqNorm_comp hF hp).mdifferentiableAt (by simp)

/-- Smoothness of `q ↦ frameMetricTensor F b q.1 (fun r ↦ leftFrameCoord b r q) j k` away
from the zero section. -/
theorem contMDiffAt_frameMetricTensor_comp (hF : IsLeftInvariantComplexFinsler F)
    {p : TangentBundle 𝓘(ℂ, E) G} (hp : p.2 ≠ 0) (j k : Fin n) :
    ContMDiffAt (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ, ℂ) ∞
      (fun q ↦ frameMetricTensor F b q.1 (fun r ↦ leftFrameCoord b r q) j k) p := by
  rw [show (fun q ↦ frameMetricTensor F b q.1 (fun r ↦ leftFrameCoord b r q) j k) =
      fun q ↦ frameMetricTensor F b 1 (fun r ↦ leftFrameCoord b r q) j k from
    funext fun q ↦ by rw [frameMetricTensor_eq_one b hF q.1]]
  exact contMDiffAt_comp_leftFrameCoord b
    (contDiffAt_frameMetricTensor_entry b hF 1 (leftFrameCoord_ne_zero b hp) j k)

/-- Real differentiability of `q ↦ frameMetricTensor F b q.1 (fun r ↦ leftFrameCoord b r q) j k`
away from the zero section. -/
theorem mdifferentiableAt_frameMetricTensor_comp (hF : IsLeftInvariantComplexFinsler F)
    {p : TangentBundle 𝓘(ℂ, E) G} (hp : p.2 ≠ 0) (j k : Fin n) :
    MDifferentiableAt (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ, ℂ)
      (fun q ↦ frameMetricTensor F b q.1 (fun r ↦ leftFrameCoord b r q) j k) p :=
  (contMDiffAt_frameMetricTensor_comp b hF hp j k).mdifferentiableAt (by simp)

/-- Smoothness of `q ↦ frameInvMetricTensor F b q.1 (fun r ↦ leftFrameCoord b r q) j k` away
from the zero section. -/
theorem contMDiffAt_frameInvMetricTensor_comp (hF : IsLeftInvariantComplexFinsler F)
    {p : TangentBundle 𝓘(ℂ, E) G} (hp : p.2 ≠ 0) (j k : Fin n) :
    ContMDiffAt (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ, ℂ) ∞
      (fun q ↦ frameInvMetricTensor F b q.1 (fun r ↦ leftFrameCoord b r q) j k) p := by
  rw [show (fun q ↦ frameInvMetricTensor F b q.1 (fun r ↦ leftFrameCoord b r q) j k) =
      fun q ↦ frameInvMetricTensor F b 1 (fun r ↦ leftFrameCoord b r q) j k from
    funext fun q ↦ by rw [frameInvMetricTensor_eq_one b hF q.1]]
  exact contMDiffAt_comp_leftFrameCoord b
    (contDiffAt_frameInvMetricTensor_entry b hF 1 (leftFrameCoord_ne_zero b hp) j k)

/-- Real differentiability of
`q ↦ frameInvMetricTensor F b q.1 (fun r ↦ leftFrameCoord b r q) j k` away from `0`. -/
theorem mdifferentiableAt_frameInvMetricTensor_comp (hF : IsLeftInvariantComplexFinsler F)
    {p : TangentBundle 𝓘(ℂ, E) G} (hp : p.2 ≠ 0) (j k : Fin n) :
    MDifferentiableAt (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ, ℂ)
      (fun q ↦ frameInvMetricTensor F b q.1 (fun r ↦ leftFrameCoord b r q) j k) p :=
  (contMDiffAt_frameInvMetricTensor_comp b hF hp j k).mdifferentiableAt (by simp)

private lemma holoDirDeriv_completeLift_rightFrameVec_comp_leftFrameCoord
    {f : (Fin n → ℂ) → ℂ} {p : TangentBundle 𝓘(ℂ, E) G}
    (hf : MDifferentiableAt (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ, ℂ)
      (fun q ↦ f (fun r ↦ leftFrameCoord b r q)) p) (i : Fin n) :
    holoDirDeriv (Manifold.completeLift (rightFrameVec b i))
      (fun q ↦ f (fun r ↦ leftFrameCoord b r q)) p = 0 := by
  let _ : FiniteDimensional ℂ E := (basisAtOne b).finiteDimensional_of_finite
  rw [rightFrameVec_def]
  exact holoDirDeriv_completeLift_eq_zero_of_isLeftInvariant
    (isRightInvariantVectorField_mulRightInvariantVectorField (b i)) hf fun g q ↦ by
      simp only [leftFrameCoord_apply, TauCeti.leftTrivializationInvMap_tangentMap_mul_left]

/-- Annihilation of $\mathcal{G}_{j\overline{k}}$ by complete lifts $\widetilde{V}_i$. -/
theorem holoDirDeriv_completeLift_rightFrameVec_frameMetricTensor
    (hF : IsLeftInvariantComplexFinsler F) {p : TangentBundle 𝓘(ℂ, E) G} (hp : p.2 ≠ 0)
    (i j k : Fin n) :
    holoDirDeriv (Manifold.completeLift (rightFrameVec b i))
      (fun q ↦ frameMetricTensor F b q.1 (fun r ↦ leftFrameCoord b r q) j k) p = 0 := by
  rw [show (fun q ↦ frameMetricTensor F b q.1 (fun r ↦ leftFrameCoord b r q) j k) =
      fun q ↦ frameMetricTensor F b 1 (fun r ↦ leftFrameCoord b r q) j k from
    funext fun q ↦ by rw [frameMetricTensor_eq_one b hF q.1]]
  exact holoDirDeriv_completeLift_rightFrameVec_comp_leftFrameCoord b
    (f := fun u' ↦ frameMetricTensor F b 1 u' j k) (by
      simpa only [frameMetricTensor_eq_one b hF] using
        mdifferentiableAt_frameMetricTensor_comp b hF hp j k) i

/-- Annihilation of $\mathcal{G}^{\overline{j}k}$ by complete lifts $\widetilde{V}_i$. -/
theorem holoDirDeriv_completeLift_rightFrameVec_frameInvMetricTensor
    (hF : IsLeftInvariantComplexFinsler F) {p : TangentBundle 𝓘(ℂ, E) G} (hp : p.2 ≠ 0)
    (i j k : Fin n) :
    holoDirDeriv (Manifold.completeLift (rightFrameVec b i))
      (fun q ↦ frameInvMetricTensor F b q.1 (fun r ↦ leftFrameCoord b r q) j k) p = 0 := by
  rw [show (fun q ↦ frameInvMetricTensor F b q.1 (fun r ↦ leftFrameCoord b r q) j k) =
      fun q ↦ frameInvMetricTensor F b 1 (fun r ↦ leftFrameCoord b r q) j k from
    funext fun q ↦ by rw [frameInvMetricTensor_eq_one b hF q.1]]
  exact holoDirDeriv_completeLift_rightFrameVec_comp_leftFrameCoord b
    (f := fun u' ↦ frameInvMetricTensor F b 1 u' j k) (by
      simpa only [frameInvMetricTensor_eq_one b hF] using
        mdifferentiableAt_frameInvMetricTensor_comp b hF hp j k) i

private lemma holoDirDeriv_leftFrameVert_comp_leftFrameCoord
    {g : (Fin n → ℂ) → ℂ} {p : TangentBundle 𝓘(ℂ, E) G}
    (hg : DifferentiableAt ℝ g (fun r ↦ leftFrameCoord b r p)) (c : Fin n) :
    holoDirDeriv (leftFrameVert b c) (fun q ↦ g (fun r ↦ leftFrameCoord b r q)) p =
      ComplexFinsler.partialW (stdB n) c (fun _ u' ↦ g u') 0 (fun r ↦ leftFrameCoord b r p) := by
  let be := basisAtOne b; let _ : FiniteDimensional ℂ E := be.finiteDimensional_of_finite
  let e := chartAt E p.1
  let he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) p.1
  let Φ := ComplexFinsler.tangentHolomorphicChart e he; let z := (Φ p).1; let w := (Φ p).2
  have hp_src : p ∈ Φ.source :=
    ComplexFinsler.tangentHolomorphicChart_source e he ▸ mem_chart_source E p.1
  have hz : z ∈ e.target := (Φ.map_source hp_src).1
  have hΦp : Φ.symm (z, w) = p := Φ.left_inv hp_src
  let u_fn : TangentBundle 𝓘(ℂ, E) G → (Fin n → ℂ) := fun q r ↦ leftFrameCoord b r q
  have hf_md : MDifferentiableAt (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ, ℂ)
      (fun q ↦ g (u_fn q)) (Φ.symm (z, w)) := hΦp.symm ▸ hg.mdifferentiableAt.comp p
    ((contMDiff_leftFrameCoord_tuple_real b p).mdifferentiableAt (by simp))
  let T := chart_leftFrameCoord_clm b e be z
  have hTw : T w = u_fn p := funext fun r ↦ by
    rw [chart_leftFrameCoord_clm_apply, ← leftFrameCoord_symm_eq b e be he hz w r, hΦp]
  have hL : (fun w' ↦ g (u_fn (Φ.symm (z, w')))) = g ∘ T :=
    funext fun w' ↦ congrArg g (funext fun r ↦ leftFrameCoord_symm_eq b e be he hz w' r)
  rw [← hΦp, holoDirDeriv_leftFrameVert_eq_sum_partialW b e be he hz w c hf_md, hΦp]
  have hterm (i : Fin n) : ComplexFinsler.partialW be i
      (fun z' w' ↦ g (u_fn ((ComplexFinsler.tangentHolomorphicChart e he).symm (z', w')))) z w =
      ∑ r : Fin n, leftFrameInvMat b e be z r i *
        ComplexFinsler.partialW (stdB n) r (fun _ u' ↦ g u') 0 (u_fn p) := by
    rw [ComplexFinsler.partialW_apply]
    change TauCeti.wirtingerDeriv (fun w' ↦ g (u_fn (Φ.symm (z, w')))) w (be i) = _
    rw [hL, wirtingerDeriv_comp_chart_leftFrameCoord_clm b e be z (hTw ▸ hg) i, hTw]
  simp_rw [hterm, Finset.mul_sum]; rw [Finset.sum_comm]
  have hcol (r : Fin n) : ∑ i : Fin n, leftFrameMat b e be z i c *
      (leftFrameInvMat b e be z r i *
        ComplexFinsler.partialW (stdB n) r (fun _ u' ↦ g u') 0 (u_fn p)) =
      (if r = c then 1 else 0) *
        ComplexFinsler.partialW (stdB n) r (fun _ u' ↦ g u') 0 (u_fn p) := by
    rw [← leftFrameInvMat_mul_leftFrameMat b e be he hz r c, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [hcol, ite_mul, one_mul, zero_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl

/-- Vertical derivative of the squared Finsler norm in the left-invariant frame. -/
theorem holoDirDeriv_leftFrameVert_frameSqNorm (hF : IsLeftInvariantComplexFinsler F) (c : Fin n)
    {p : TangentBundle 𝓘(ℂ, E) G} (hp : p.2 ≠ 0) :
    holoDirDeriv (leftFrameVert b c) (fun q ↦ (((F q) ^ 2 : ℝ) : ℂ)) p =
      ComplexFinsler.partialW (Pi.basisFun ℂ (Fin n)) c (fun _ u' ↦ frameSqNorm F b 1 u') 0
        (fun r ↦ leftFrameCoord b r p) := by
  rw [show (fun q ↦ (((F q) ^ 2 : ℝ) : ℂ)) =
      fun q ↦ frameSqNorm F b 1 (fun r ↦ leftFrameCoord b r q) from funext fun q ↦ by
    rw [← frameSqNorm_eq_one b hF q.1, frameSqNorm_apply]
    simp only [leftFrameCoord_apply, b.sum_repr]
    exact congrArg (fun x ↦ (((F x ^ 2 : ℝ) : ℂ)))
      (TauCeti.leftTrivializationMap_leftTrivializationInvMap 𝓘(ℂ, E) G q).symm]
  exact holoDirDeriv_leftFrameVert_comp_leftFrameCoord b
    ((contDiffAt_frameSqNorm b hF 1 (leftFrameCoord_ne_zero b hp)).differentiableAt (by simp)) c

/-- Vertical derivative of the frame metric tensor in the left-invariant frame. -/
theorem holoDirDeriv_leftFrameVert_frameMetricTensor (hF : IsLeftInvariantComplexFinsler F)
    (t j k : Fin n) {p : TangentBundle 𝓘(ℂ, E) G} (hp : p.2 ≠ 0) :
    holoDirDeriv (leftFrameVert b t)
        (fun q ↦ frameMetricTensor F b q.1 (fun r ↦ leftFrameCoord b r q) j k) p =
      ComplexFinsler.partialW (Pi.basisFun ℂ (Fin n)) t
        (fun _ u' ↦ frameMetricTensor F b 1 u' j k) 0 (fun r ↦ leftFrameCoord b r p) := by
  rw [show (fun q ↦ frameMetricTensor F b q.1 (fun r ↦ leftFrameCoord b r q) j k) =
      fun q ↦ frameMetricTensor F b 1 (fun r ↦ leftFrameCoord b r q) j k from
    funext fun q ↦ by rw [frameMetricTensor_eq_one b hF q.1]]
  exact holoDirDeriv_leftFrameVert_comp_leftFrameCoord b
    ((contDiffAt_frameMetricTensor_entry b hF 1 (leftFrameCoord_ne_zero b hp) j k
      ).differentiableAt (by simp)) t

/-- Antiholomorphic chart fiber derivative of the left-frame vertical derivative of $F^2$. -/
theorem partialWBar_leftFrameVert_sqNorm (hF : IsLeftInvariantComplexFinsler F)
    (e : OpenPartialHomeomorph G E) (be : Module.Basis (Fin n) ℂ E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0) (l c : Fin n) :
    ComplexFinsler.partialWBar be l (fun z' w' ↦ holoDirDeriv (leftFrameVert b c)
        (fun q ↦ (((F q) ^ 2 : ℝ) : ℂ))
        ((ComplexFinsler.tangentHolomorphicChart e he).symm (z', w'))) z w =
      ∑ r : Fin n, conj (leftFrameInvMat b e be z r l) * frameMetricTensor F b (e.symm z)
        (fun r' ↦ leftFrameCoord b r' ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)))
        c r := by
  let _ : FiniteDimensional ℂ E := be.finiteDimensional_of_finite
  let T := chart_leftFrameCoord_clm b e be z
  let g_c : (Fin n → ℂ) → ℂ := fun u' ↦ ComplexFinsler.partialW (stdB n) c (frameSq F b) 0 u'
  have hTw : T w = fun r' ↦
      leftFrameCoord b r' ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)) :=
    funext fun r' ↦ (leftFrameCoord_symm_eq b e be he hz w r').symm
  have hu : T w ≠ 0 := hTw ▸ leftFrameCoord_symm_ne_zero b e he hz hw
  have hev : (fun w' ↦ holoDirDeriv (leftFrameVert b c) (fun q ↦ (((F q) ^ 2 : ℝ) : ℂ))
      ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w'))) =ᶠ[𝓝 w] g_c ∘ T := by
    filter_upwards [isOpen_ne.mem_nhds hw] with w' hw'
    rw [holoDirDeriv_leftFrameVert_frameSqNorm b hF c
      (tangentHolomorphicChart_symm_snd_ne_zero e he hz hw')]
    dsimp only [Function.comp_apply, g_c, ComplexFinsler.partialW_apply]
    rw [show (fun u'' ↦ frameSqNorm F b 1 u'') = frameSq F b 0 from
      funext fun u'' ↦ (coordSqNorm_frameConstMetric F b 0 u'').symm]
    exact congrArg (fun x ↦ TauCeti.wirtingerDeriv (frameSq F b 0) x (stdB n c))
      (funext fun r' ↦ leftFrameCoord_symm_eq b e be he hz w' r')
  have hgc_d : DifferentiableAt ℝ g_c (T w) :=
    ((ComplexFinsler.contDiffAt_partialW (stdB n) c (m := ∞)
      (contDiffAt_frameConstMetric_coordSqNorm hF b hu) (by simp)).differentiableAt (by simp)
    ).comp (T w) (differentiableAt_const (0 : Fin n → ℂ) |>.prodMk differentiableAt_id)
  rw [ComplexFinsler.partialWBar_apply, hev.conjWirtingerDeriv_eq,
    conjWirtingerDeriv_comp_chart_leftFrameCoord_clm b e be z hgc_d l]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  change conj (leftFrameInvMat b e be z r l) * ComplexFinsler.partialWBar (stdB n) r
      (ComplexFinsler.partialW (stdB n) c (frameSq F b)) 0 (T w) = _
  rw [(ComplexFinsler.partialW_partialWBar_comm (stdB n) c r
      ((contDiffAt_frameConstMetric_coordSqNorm hF b hu).of_le (by simp))).symm,
    ← ComplexFinsler.metricTensor_apply, metricTensor_frameConstMetric,
    ← frameMetricTensor_eq_one b hF (e.symm z), hTw]

end FrameMetricTensor

end Papers.arxiv_2512_19353

end
