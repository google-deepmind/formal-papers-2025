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

public import Papers.arxiv_2512_19353.Defs
public import Papers.arxiv_2512_19353.ChartFrameTensor
public import Papers.arxiv_2512_19353.FrameMetricTensor
public import Papers.arxiv_2512_19353.HolomorphicFrames
public import Papers.arxiv_2512_19353.InvariantFrames
public import Papers.arxiv_2512_19353.InvariantVectors
public import PaperLib.Geometry.Finsler.Complex.ChernConnection
public import PaperLib.Geometry.Manifold.RealCompleteLift
public import PaperLib.Geometry.Manifold.TangentAlmostComplex
public import TauCeti.Geometry.Lie.RestrictScalars

import PaperLib.Geometry.Finsler.Complex.CoordChange
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.Geometry.Lie.RightInvariantVectorField
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# Complex Berwald Property and Geodesic Spray for `arXiv:2512.19353`

Section 4.1 (Equations (4.10)–(4.11), Theorems 1.1–1.2) of `arXiv:2512.19353` inside
`namespace Papers.arxiv_2512_19353`: connection coefficients, complex Berwald property
(`isComplexBerwald_of_isLeftInvariant`), and global holomorphic/realified bi-invariant spray
(`complexSpray_eq_complexSprayRight`, `tangentBundleComplexToReal_complexSpray`). Proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Bundle Complex ComplexConjugate Filter Function Manifold Matrix Set TauCeti Topology
  VectorField
open scoped Bundle ContDiff Manifold TauCeti.ComplexManifold

noncomputable section

namespace Papers.arxiv_2512_19353

section PrivateHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G]

private def basisAtOne [Group G] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)) : Module.Basis (Fin n) ℂ E :=
  b.map (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).toLinearEquiv

private def basisAtLieAlg [Group G] {n : ℕ} (be : Module.Basis (Fin n) ℂ E) :
    Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G) :=
  be.map (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).symm.toLinearEquiv

private lemma real_mfderiv_of_eq {f : G → G} {x₀ y : G}
    (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) f x₀) (hfg : f x₀ = y)
    (v : TangentSpace 𝓘(ℂ, E) x₀) :
    (tangentSpaceCastModel 𝓘(ℝ, E) y).symm
        (tangentSpaceCastModel 𝓘(ℂ, E) y (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f x₀ v)) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x₀
        ((tangentSpaceCastModel 𝓘(ℝ, E) x₀).symm (tangentSpaceCastModel 𝓘(ℂ, E) x₀ v)) := by
  subst hfg; simpa only [TauCeti.tangentSpaceRestrictScalarsSelfLinearEquiv_apply,
    AddEquiv.apply_symm_apply] using hf.mfderiv_restrictScalarsSelf_apply ℝ
    ((RestrictScalars.addEquiv ℝ ℂ (TangentSpace 𝓘(ℂ, E) x₀)).symm v)

private lemma realVectorField_mulInvariantVectorField [Group G] [LieGroup 𝓘(ℂ, E) ∞ G]
    (v : GroupLieAlgebra 𝓘(ℂ, E) G) :
    Manifold.realVectorField (mulInvariantVectorField (I := 𝓘(ℂ, E)) (G := G) v) =
      mulInvariantVectorField (I := 𝓘(ℝ, E)) (G := G) ((tangentSpaceCastModel 𝓘(ℝ, E) (1 : G)).symm
        (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G) v)) := funext fun g ↦ by
  rw [Manifold.realVectorField_apply, GroupLieAlgebra.mulInvariantVectorField_apply,
    GroupLieAlgebra.mulInvariantVectorField_apply]
  exact real_mfderiv_of_eq ((contMDiff_mul_left (I := 𝓘(ℂ, E)) (n := ∞)
    (a := g)).mdifferentiable (by simp) 1) (mul_one g) v

private lemma wirtingerDeriv_finset_sum {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] {ι : Type*} (s : Finset ι) (f : ι → V → W)
    (x v : V) (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    TauCeti.wirtingerDeriv (fun y ↦ ∑ i ∈ s, f i y) x v =
      ∑ i ∈ s, TauCeti.wirtingerDeriv (f i) x v := by
  rw [TauCeti.wirtingerDeriv_apply, fderiv_fun_sum hf]
  simp only [sum_apply, TauCeti.wirtingerDeriv_apply, smul_sub, Finset.smul_sum,
    Finset.sum_sub_distrib]

private lemma holoDirDeriv_eq_sum_smul_vec {E' H' M' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℂ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℂ E' H'} [I'.Boundaryless]
    [TopologicalSpace M'] [ChartedSpace H' M'] {n : ℕ} {U : ∀ x : M', TangentSpace I' x}
    (V : Fin n → ∀ x : M', TangentSpace I' x) (c : Fin n → ℂ) (f : M' → ℂ) (p : M')
    (hU : U p = ∑ i : Fin n, c i • V i p) :
    holoDirDeriv U f p = ∑ i : Fin n, c i * holoDirDeriv (V i) f p := by
  rw [show holoDirDeriv U f p = holoDirDeriv (fun q ↦ ∑ i : Fin n, c i • V i q) f p from by
    simp only [holoDirDeriv_apply, hU]]
  suffices ∀ s : Finset (Fin n), holoDirDeriv (fun q ↦ ∑ i ∈ s, c i • V i q) f p =
      ∑ i ∈ s, c i * holoDirDeriv (V i) f p from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, holoDirDeriv_apply, smul_zero, map_zero, mul_zero,
      sub_zero]
  | insert a s ha ih =>
    have hadd (A B : ∀ q : M', TangentSpace I' q) : holoDirDeriv (fun q ↦ A q + B q) f p =
        holoDirDeriv A f p + holoDirDeriv B f p := by
      simp only [holoDirDeriv_apply, smul_add, map_add]; ring
    simp_rw [Finset.sum_insert ha]; rw [hadd (fun q ↦ c a • V a q) _, ih, holoDirDeriv_smul_vec]

private lemma conjWirtingerDeriv_holo_const_mul {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {f g : V → ℂ} (c : ℂ) {x : V} (hf : DifferentiableAt ℂ f x)
    (hg : DifferentiableAt ℝ g x) (v : V) :
    TauCeti.conjWirtingerDeriv (fun y ↦ f y * (c * g y)) x v =
      f x * c * TauCeti.conjWirtingerDeriv g x v := by
  have h1 := TauCeti.conjWirtingerDeriv_smul_apply (c := f) (g := fun y ↦ c * g y)
    (hf.restrictScalars ℝ) ((differentiableAt_const (x := x) c).mul hg) v
  have h2 := TauCeti.conjWirtingerDeriv_smul_apply (c := fun _ ↦ c) (g := g)
    (differentiableAt_const (x := x) c) hg v
  rw [hf.conjWirtingerDeriv_eq_zero] at h1
  rw [show TauCeti.conjWirtingerDeriv (fun _ : V ↦ c) x v = 0 by simp] at h2
  simp only [smul_eq_mul, zero_apply, zero_mul, add_zero] at h1 h2; rw [h1, h2]; ring

private lemma wirtingerDeriv_const_mul_clm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (a : ℂ) (ℓ : V →L[ℂ] ℂ) (x v : V) : TauCeti.wirtingerDeriv (fun y ↦ a * ℓ y) x v = a * ℓ v := by
  have h1 := TauCeti.wirtingerDeriv_smul_apply (c := fun _ ↦ a) (g := ℓ)
    (differentiableAt_const (x := x) a) (ℓ.differentiableAt.restrictScalars ℝ) v
  have hc : TauCeti.wirtingerDeriv (fun _ : V ↦ a) x v = 0 := by simp
  have hℓ : TauCeti.wirtingerDeriv ℓ x v = ℓ v := by
    have hR : fderiv ℝ ℓ x = ℓ.restrictScalars ℝ := (ℓ.restrictScalars ℝ).fderiv
    rw [TauCeti.wirtingerDeriv_apply, hR]
    simp only [ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul]
    rw [← mul_assoc Complex.I, Complex.I_mul_I]; ring
  simpa [smul_eq_mul, hc, hℓ] using h1

private def rightCoordFunctional [Group G] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)) (e : OpenPartialHomeomorph G E)
    (be : Module.Basis (Fin n) ℂ E) (z : E) (a : Fin n) : E →L[ℂ] ℂ :=
  let _ : FiniteDimensional ℂ E := be.finiteDimensional_of_finite
  LinearMap.toContinuousLinearMap
    { toFun := fun w' ↦ ∑ r : Fin n, rightFrameInvMat b e be z a r * be.repr w' r
      map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by ring }

private lemma rightCoordFunctional_apply [Group G] [LieGroup 𝓘(ℂ, E) ∞ G] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)) (e : OpenPartialHomeomorph G E)
    (be : Module.Basis (Fin n) ℂ E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z : E} (hz : z ∈ e.target) (w' : E) (a : Fin n) : rightCoordFunctional b e be z a w' =
      rightFrameCoord b a ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w')) :=
  (rightFrameCoord_symm_eq b e be he hz w' a).symm

end PrivateHelpers

section ConnectionFormulas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ∞ G]
  {F : TangentBundle 𝓘(ℂ, E) G → ℝ}
  {n : ℕ} (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G))

/-- **Equation (4.10)** (`\label{014}`): invariant-frame expansion of the Chern–Finsler nonlinear
connection coefficients $N^i_k = \sum_{a,b,c} A^i_c v^a V_a(D^b_k) \psi^c_b$. -/
theorem nonlinearConn_eq_sum_leftMat_adInvMat (hF : IsLeftInvariantComplexFinsler F)
    (e : OpenPartialHomeomorph G E) (be : Module.Basis (Fin n) ℂ E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0) (i k : Fin n) :
    ComplexFinsler.nonlinearConn F e he be z w i k =
      ∑ a : Fin n, ∑ b_idx : Fin n, ∑ c : Fin n,
        leftFrameMat b e be z i c *
          rightFrameCoord b a ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)) *
          holoDirDeriv (rightFrameVec b a)
            (fun g ↦ rightFrameInvMat b e be (e g) b_idx k) (e.symm z) *
          adInvMat b (e.symm z) c b_idx := by
  let _ : FiniteDimensional ℂ E := be.finiteDimensional_of_finite
  let Φ := ComplexFinsler.tangentHolomorphicChart e he
  let Dmat (a b_idx : Fin n) : ℂ :=
    holoDirDeriv (rightFrameVec b a) (fun g ↦ rightFrameInvMat b e be (e g) b_idx k) (e.symm z)
  let gVert (c : Fin n) (w' : E) : ℂ :=
    holoDirDeriv (leftFrameVert b c) (fun q ↦ (((F q) ^ 2 : ℝ) : ℂ)) (Φ.symm (z, w'))
  let linSum (b_idx : Fin n) (w' : E) : ℂ :=
    ∑ a : Fin n, rightCoordFunctional b e be z a w' * Dmat a b_idx
  have hlin_diff (b_idx : Fin n) : DifferentiableAt ℂ (linSum b_idx) w :=
    DifferentiableAt.fun_sum fun a _ ↦
      (rightCoordFunctional b e be z a).differentiableAt.mul_const (Dmat a b_idx)
  have hg_diff (c : Fin n) : DifferentiableAt ℝ (gVert c) w :=
    (DifferentiableAt.fun_sum fun r _ ↦ (differentiableAt_const _).mul
      (((ComplexFinsler.contDiffAt_partialW be r (m := ∞) (ComplexFinsler.contDiffAt_coordSqNorm
        ((isLeftInvariantComplexFinsler_iff F).mp hF).1 e he hz hw) (by simp)).differentiableAt
        (by simp)).comp w
        (differentiableAt_const z |>.prodMk differentiableAt_id))).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hw) fun w' hw' ↦
        holoDirDeriv_leftFrameVert_eq_sum_partialW b e be he hz w' c
          (mdifferentiableAt_sqNorm_comp hF (tangentHolomorphicChart_symm_snd_ne_zero e he hz hw')))
  have hz_ev : (fun w' ↦ ComplexFinsler.partialZ be k (ComplexFinsler.coordSqNorm F e he) z w')
      =ᶠ[𝓝 w] fun w' ↦ ∑ b_idx : Fin n, ∑ c : Fin n,
        linSum b_idx w' * (adInvMat b (e.symm z) c b_idx * gVert c w') := by
    filter_upwards [isOpen_ne.mem_nhds hw] with w' hw'
    have hq_ne := tangentHolomorphicChart_symm_snd_ne_zero e he hz hw'
    have hpz := partialZ_eq_completeLift_rightFrame b e be he hz w' k
      (mdifferentiableAt_sqNorm_comp hF hq_ne)
    change ComplexFinsler.partialZ be k (ComplexFinsler.coordSqNorm F e he) z w' = _ at hpz
    have hzero : ∑ a : Fin n, rightFrameInvMat b e be z a k *
        holoDirDeriv (Manifold.completeLift (rightFrameVec b a))
          (fun q ↦ (((F q) ^ 2 : ℝ) : ℂ)) (Φ.symm (z, w')) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by
        simp_rw [Complex.ofReal_pow]
        rw [rightFrameVec_def, holoDirDeriv_completeLift_sqNorm_eq_zero_of_isRightInvariant hF
          (isRightInvariantVectorField_mulRightInvariantVectorField (b a)) hq_ne, mul_zero]
    rw [hpz, hzero, zero_add]; refine Finset.sum_congr rfl fun b_idx _ ↦ ?_
    have hrv : holoDirDeriv (rightFrameVert b b_idx) (fun q ↦ (((F q) ^ 2 : ℝ) : ℂ))
        (Φ.symm (z, w')) = ∑ c : Fin n, adInvMat b (e.symm z) c b_idx * gVert c w' := by
      have hr := rightFrameVert_eq_sum_leftFrameVert b b_idx (Φ.symm (z, w'))
      rw [ComplexFinsler.tangentHolomorphicChart_symm_apply] at hr
      exact holoDirDeriv_eq_sum_smul_vec (leftFrameVert b) _ _ _ hr
    rw [hrv, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp_rw [← rightCoordFunctional_apply b e be he hz w']; rfl
  let u : Fin n → ℂ := fun r' ↦ leftFrameCoord b r' (Φ.symm (z, w))
  have hu_ne : u ≠ 0 := leftFrameCoord_symm_ne_zero b e he hz hw
  let X (r : Fin n) : ℂ := ∑ b_idx : Fin n, ∑ c : Fin n,
    linSum b_idx w * adInvMat b (e.symm z) c b_idx * frameMetricTensor F b (e.symm z) u c r
  have hwb (l : Fin n) : ComplexFinsler.partialWBar be l
      (ComplexFinsler.partialZ be k (ComplexFinsler.coordSqNorm F e he)) z w =
      ∑ r : Fin n, conj (leftFrameInvMat b e be z r l) * X r := by
    have hdiff (b_idx c : Fin n) : DifferentiableAt ℝ
        (fun w' ↦ linSum b_idx w' * (adInvMat b (e.symm z) c b_idx * gVert c w')) w :=
      ((hlin_diff b_idx).restrictScalars ℝ).mul ((differentiableAt_const _).mul (hg_diff c))
    rw [ComplexFinsler.partialWBar_apply, hz_ev.conjWirtingerDeriv_eq,
      TauCeti.conjWirtingerDeriv_fun_sum (fun b_idx _ ↦
        DifferentiableAt.fun_sum fun c _ ↦ hdiff b_idx c), sum_apply]
    trans ∑ b_idx : Fin n, ∑ c : Fin n, ∑ r : Fin n,
        conj (leftFrameInvMat b e be z r l) * (linSum b_idx w *
          adInvMat b (e.symm z) c b_idx * frameMetricTensor F b (e.symm z) u c r)
    · refine Finset.sum_congr rfl fun b_idx _ ↦ ?_
      rw [TauCeti.conjWirtingerDeriv_fun_sum (fun c _ ↦ hdiff b_idx c), sum_apply]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hpb := partialWBar_leftFrameVert_sqNorm b hF e be he hz hw l c
      rw [ComplexFinsler.partialWBar_apply] at hpb
      rw [conjWirtingerDeriv_holo_const_mul _ (hlin_diff b_idx) (hg_diff c)]
      change _ * TauCeti.conjWirtingerDeriv (gVert c) w (be l) = _
      rw [hpb, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
    · rw [Finset.sum_comm]; refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ by simp only [X, Finset.mul_sum]; exact Finset.sum_comm
  rw [ComplexFinsler.nonlinearConn_apply]
  let Y (p : Fin n) : ℂ :=
    ∑ q : Fin n, leftFrameMat b e be z i q * frameInvMetricTensor F b (e.symm z) u p q
  have hYG (c : Fin n) : ∑ p : Fin n, Y p * frameMetricTensor F b (e.symm z) u c p =
      leftFrameMat b e be z i c := by
    simp only [Y, Finset.sum_mul]; rw [Finset.sum_comm]
    trans ∑ q : Fin n, leftFrameMat b e be z i q * ∑ p : Fin n,
        frameMetricTensor F b (e.symm z) u c p * frameInvMetricTensor F b (e.symm z) u p q
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
    · simp_rw [sum_frameMetricTensor_mul_frameInvMetricTensor b hF (e.symm z) hu_ne c]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hexp (b_idx c : Fin n) : leftFrameMat b e be z i c * linSum b_idx w *
      adInvMat b (e.symm z) c b_idx = ∑ a : Fin n, leftFrameMat b e be z i c *
        rightFrameCoord b a (Φ.symm (z, w)) * Dmat a b_idx * adInvMat b (e.symm z) c b_idx := by
    simp only [linSum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [rightCoordFunctional_apply b e be he hz w a]; ring
  trans ∑ p : Fin n, Y p * X p
  · trans ∑ l : Fin n, ∑ p : Fin n, ∑ r : Fin n,
        (conj (leftFrameInvMat b e be z r l) * conj (leftFrameMat b e be z l p)) * (Y p * X r)
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [invMetricTensor_eq_frameInvMetricTensor b hF e be he hz hw l i, hwb l]
      trans (∑ p : Fin n, conj (leftFrameMat b e be z l p) * Y p) *
          ∑ r : Fin n, conj (leftFrameInvMat b e be z r l) * X r
      · congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [Y, Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
      · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Finset.sum_comm]
      trans ∑ r : Fin n, if r = p then Y p * X r else 0
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← Finset.sum_mul]; simp_rw [← map_mul conj]; rw [← map_sum]
        rw [leftFrameInvMat_mul_leftFrameMat b e be he hz r p]; split_ifs <;> simp
      · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · trans ∑ b_idx : Fin n, ∑ c : Fin n,
        leftFrameMat b e be z i c * linSum b_idx w * adInvMat b (e.symm z) c b_idx
    · simp only [X, Finset.mul_sum]; rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans
        (Finset.sum_congr rfl fun b_idx _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_)
      trans linSum b_idx w * adInvMat b (e.symm z) c b_idx *
          ∑ p : Fin n, Y p * frameMetricTensor F b (e.symm z) u c p
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
      · rw [hYG c]; ring
    · simp_rw [hexp]; exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

/-- **Equation (4.11)** (nonlinear connection):
$N^i_k = \sum_{a, b} C^i_b v^a V_a(D^b_k \circ e)$. -/
theorem nonlinearConn_eq_sum_rightFrame (hF : IsLeftInvariantComplexFinsler F)
    (e : OpenPartialHomeomorph G E) (be : Module.Basis (Fin n) ℂ E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0) (i k : Fin n) :
    ComplexFinsler.nonlinearConn F e he be z w i k =
      ∑ a : Fin n, ∑ b_idx : Fin n,
        rightFrameMat b e be z i b_idx *
          rightFrameCoord b a ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)) *
          holoDirDeriv (rightFrameVec b a)
            (fun g ↦ rightFrameInvMat b e be (e g) b_idx k) (e.symm z) := by
  rw [nonlinearConn_eq_sum_leftMat_adInvMat b hF e be he hz hw i k]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun b_idx _ ↦ ?_
  rw [← leftFrameMat_mul_adInvMat b e be he hz i b_idx, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ ↦ by ring

/-- **Equation (4.11)** (Chern–Finsler linear connection coefficients):
$\Gamma^i_{j;k} = \sum_{a, b} C^i_b D^a_j V_a(D^b_k \circ e)$, independent of `w`. -/
theorem chernConnCoeff_eq_sum_rightFrame (hF : IsLeftInvariantComplexFinsler F)
    (e : OpenPartialHomeomorph G E) (be : Module.Basis (Fin n) ℂ E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0) (i j k : Fin n) :
    ComplexFinsler.chernConnCoeff F e he be z w i j k =
      ∑ a : Fin n, ∑ b_idx : Fin n,
        rightFrameMat b e be z i b_idx * rightFrameInvMat b e be z a j *
          holoDirDeriv (rightFrameVec b a)
            (fun g ↦ rightFrameInvMat b e be (e g) b_idx k) (e.symm z) := by
  let Dmat (a b_idx : Fin n) : ℂ :=
    holoDirDeriv (rightFrameVec b a) (fun g ↦ rightFrameInvMat b e be (e g) b_idx k) (e.symm z)
  have hev : (fun w' ↦ ComplexFinsler.nonlinearConn F e he be z w' i k) =ᶠ[𝓝 w] fun w' ↦
      ∑ a : Fin n, ∑ b_idx : Fin n,
        (rightFrameMat b e be z i b_idx * Dmat a b_idx) * rightCoordFunctional b e be z a w' :=
    Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hw) fun w' hw' ↦ by
      rw [nonlinearConn_eq_sum_rightFrame b hF e be he hz hw' i k]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b_idx _ ↦ ?_
      rw [rightCoordFunctional_apply b e be he hz w' a]; ring
  have hdiff (a b_idx : Fin n) : DifferentiableAt ℝ (fun w' ↦
      (rightFrameMat b e be z i b_idx * Dmat a b_idx) * rightCoordFunctional b e be z a w') w :=
    (differentiableAt_const _).mul
      ((rightCoordFunctional b e be z a).differentiableAt.restrictScalars ℝ)
  rw [ComplexFinsler.chernConnCoeff_apply, ComplexFinsler.partialW_apply, hev.wirtingerDeriv_eq,
    wirtingerDeriv_finset_sum _ _ _ _ fun a _ ↦ DifferentiableAt.fun_sum fun b_idx _ ↦
      hdiff a b_idx]
  refine Finset.sum_congr rfl fun a _ ↦ (wirtingerDeriv_finset_sum _ _ _ _ fun b_idx _ ↦
    hdiff a b_idx).trans (Finset.sum_congr rfl fun b_idx _ ↦ ?_)
  rw [wirtingerDeriv_const_mul_clm, show rightCoordFunctional b e be z a (be j) =
    rightFrameInvMat b e be z a j by simp [rightCoordFunctional, be.repr_self,
    Finsupp.single_apply]]; ring

end ConnectionFormulas

section BerwaldAndSpray

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ∞ G]

/-- **Theorem 1.1 (`\label{main-thm-1}`)**: every left-invariant complex Finsler metric on a
complex Lie group is a complex Berwald metric. -/
theorem isComplexBerwald_of_isLeftInvariant [FiniteDimensional ℂ E]
    {F : TangentBundle 𝓘(ℂ, E) G → ℝ} (hF : IsLeftInvariantComplexFinsler F) :
    ComplexFinsler.IsComplexBerwald F := by
  let be := Module.finBasis ℂ E; let b := basisAtLieAlg (G := G) be
  refine ComplexFinsler.isComplexBerwald_of_at_each_point
    ((isLeftInvariantComplexFinsler_iff F).mp hF).1 fun x ↦ ⟨chartAt E x,
      IsManifold.chart_mem_maximalAtlas x, mem_chart_source E x, Module.finrank ℂ E, be,
      fun hw₁ hw₂ i j k ↦ ?_⟩
  have hz := (chartAt E x).map_source (mem_chart_source E x)
  rw [chernConnCoeff_eq_sum_rightFrame b hF (chartAt E x) be (IsManifold.chart_mem_maximalAtlas x)
      hz hw₁ i j k, chernConnCoeff_eq_sum_rightFrame b hF (chartAt E x) be
      (IsManifold.chart_mem_maximalAtlas x) hz hw₂ i j k]

/-- Holomorphicity of `complexSprayLeft b` on $T^{1,0}G$. -/
theorem complexSprayLeft_contMDiff {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)) :
    ContMDiff 𝓘(ℂ, E).tangent 𝓘(ℂ, E).tangent.tangent ∞ (fun p ↦ (⟨p, complexSprayLeft b p⟩ :
        TangentBundle 𝓘(ℂ, E).tangent (TangentBundle 𝓘(ℂ, E) G))) := by
  let _ : FiniteDimensional ℂ E := (basisAtOne (G := G) b).finiteDimensional_of_finite
  let _ : T2Space G := ModelWithCorners.t2Space_of_lieGroup (I := 𝓘(ℂ, E)) ∞
  exact (ContMDiff.sum_section fun i _ ↦ (leftFrameCoord_contMDiff b i).smul_section
    (Manifold.contMDiff_completeLift (leftFrameVec_contMDiff b i))).congr fun p ↦ by
      rw [complexSprayLeft_apply]; rfl

/-- Holomorphicity of `complexSprayRight b` on $T^{1,0}G$. -/
theorem complexSprayRight_contMDiff {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)) :
    ContMDiff 𝓘(ℂ, E).tangent 𝓘(ℂ, E).tangent.tangent ∞ (fun p ↦ (⟨p, complexSprayRight b p⟩ :
        TangentBundle 𝓘(ℂ, E).tangent (TangentBundle 𝓘(ℂ, E) G))) := by
  let _ : FiniteDimensional ℂ E := (basisAtOne (G := G) b).finiteDimensional_of_finite
  let _ : T2Space G := ModelWithCorners.t2Space_of_lieGroup (I := 𝓘(ℂ, E)) ∞
  exact (ContMDiff.sum_section fun i _ ↦ (rightFrameCoord_contMDiff b i).smul_section
    (Manifold.contMDiff_completeLift (rightFrameVec_contMDiff b i))).congr fun p ↦ by
      rw [complexSprayRight_apply]; rfl

/-- Equality of left-invariant and right-invariant frame presentations of the global holomorphic
spray: $\sum_i u^i \widetilde{U}_i = \sum_i v^i \widetilde{V}_i$. -/
theorem complexSprayLeft_eq_complexSprayRight {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)) (p : TangentBundle 𝓘(ℂ, E) G) :
    complexSprayLeft b p = complexSprayRight b p := by
  let _ : FiniteDimensional ℂ E := (basisAtOne (G := G) b).finiteDimensional_of_finite
  symm; rw [complexSprayRight_apply]
  simp_rw [completeLift_rightFrameVec_eq b _ p, smul_sub, Finset.smul_sum, Finset.sum_sub_distrib]
  trans complexSprayLeft b p - 0
  · refine congrArg₂ (· - ·) ?_ ?_
    · rw [Finset.sum_comm, complexSprayLeft_apply]; exact Finset.sum_congr rfl fun j _ ↦ by
        simp_rw [smul_smul, mul_comm (rightFrameCoord b _ p), ← Finset.sum_smul]
        rw [← leftFrameCoord_eq_sum_rightFrameCoord b j p]
    · simp_rw [smul_smul]
      rw [Finset.sum_comm, (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ ↦ ?_; simp_rw [← Finset.sum_smul]
      suffices hk0 : (∑ l : Fin n, ∑ i : Fin n,
          rightFrameCoord b i p * (bracketCoeff b l i k * rightFrameCoord b l p)) = 0 by
        rw [hk0, zero_smul]
      have hneg : (∑ l : Fin n, ∑ i : Fin n, rightFrameCoord b i p * (bracketCoeff b l i k *
          rightFrameCoord b l p)) = -(∑ l, ∑ i, rightFrameCoord b i p * (bracketCoeff b l i k *
          rightFrameCoord b l p)) := by
        conv_lhs => rw [Finset.sum_comm]
        simp_rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by
          rw [bracketCoeff_antisymm b i l k]; ring
      exact (mul_eq_zero.mp (by linear_combination hneg : (2 : ℂ) * _ = 0)).resolve_left
        two_ne_zero
  · exact sub_zero _

/-- Basis-independent complete-lift representation of `complexSprayLeft`:
$\sum_i u^i \widetilde{U}_i = \widetilde{U_\xi}(p)$ for $\xi = (L_{p.1^{-1}})_* p.2$. -/
theorem complexSprayLeft_eq_completeLift {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)) (p : TangentBundle 𝓘(ℂ, E) G) :
    complexSprayLeft b p =
      Manifold.completeLift (mulInvariantVectorField (I := 𝓘(ℂ, E)) (G := G)
        (TauCeti.leftTrivializationInvMap 𝓘(ℂ, E) G p).2) p := by
  let _ : FiniteDimensional ℂ E := (basisAtOne (G := G) b).finiteDimensional_of_finite
  let _ : T2Space G := ModelWithCorners.t2Space_of_lieGroup (I := 𝓘(ℂ, E)) ∞
  rw [show mulInvariantVectorField (I := 𝓘(ℂ, E)) (G := G)
      (TauCeti.leftTrivializationInvMap 𝓘(ℂ, E) G p).2 =
      fun g ↦ ∑ i : Fin n, leftFrameCoord b i p • leftFrameVec b i g from funext fun g ↦ by
    rw [show (TauCeti.leftTrivializationInvMap 𝓘(ℂ, E) G p).2 =
        ∑ i : Fin n, leftFrameCoord b i p • b i by simp only [leftFrameCoord_apply, b.sum_repr],
      GroupLieAlgebra.mulInvariantVectorField_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, leftFrameVec_apply, GroupLieAlgebra.mulInvariantVectorField_apply]; rfl,
    complexSprayLeft_apply]
  simpa only [mfderiv_const, zero_apply, map_zero, zero_smul, add_zero] using
    (Manifold.completeLift_sum_smul Finset.univ (fun i _ ↦ leftFrameCoord b i p)
      (fun _ _ ↦ contMDiff_const) (leftFrameVec b) (fun i _ ↦ leftFrameVec_contMDiff b i) p).symm

/-- Basis-independent complete-lift representation of `complexSprayRight`:
$\sum_i v^i \widetilde{V}_i = \widetilde{V_\eta}(p)$ for $\eta = (R_{p.1^{-1}})_* p.2$. -/
theorem complexSprayRight_eq_completeLift {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)) (p : TangentBundle 𝓘(ℂ, E) G) :
    complexSprayRight b p =
      Manifold.completeLift (mulRightInvariantVectorField (I := 𝓘(ℂ, E)) (G := G)
        (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (· * p.1⁻¹) p.1 p.2)) p := by
  let _ : FiniteDimensional ℂ E := (basisAtOne (G := G) b).finiteDimensional_of_finite
  let _ : T2Space G := ModelWithCorners.t2Space_of_lieGroup (I := 𝓘(ℂ, E)) ∞
  let η : GroupLieAlgebra 𝓘(ℂ, E) G := mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (· * p.1⁻¹) p.1 p.2
  rw [show mulRightInvariantVectorField (I := 𝓘(ℂ, E)) (G := G) η =
      fun g ↦ ∑ i : Fin n, rightFrameCoord b i p • rightFrameVec b i g from funext fun g ↦ by
    rw [show η = ∑ i : Fin n, rightFrameCoord b i p • b i by
        simpa only [rightFrameCoord_apply] using (b.sum_repr η).symm,
      mulRightInvariantVectorField_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, rightFrameVec_apply, mulRightInvariantVectorField_apply]; rfl,
    complexSprayRight_apply]
  simpa only [mfderiv_const, zero_apply, map_zero, zero_smul, add_zero] using
    (Manifold.completeLift_sum_smul Finset.univ (fun i _ ↦ rightFrameCoord b i p)
      (fun _ _ ↦ contMDiff_const) (rightFrameVec b)
      (fun i _ ↦ rightFrameVec_contMDiff b i) p).symm

private lemma tangentHolomorphicChart_mfderiv_inverses (e : OpenPartialHomeomorph G E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G) {z : E} (hz : z ∈ e.target) (w : E) :
    let Φ := ComplexFinsler.tangentHolomorphicChart e he
    let q₀ : ModelProd E E := (z, w); let p₀ := Φ.symm q₀
    let P := (tangentSpaceCast (𝓘(ℂ, E).prod 𝓘(ℂ, E)) (Φ p₀) q₀).toContinuousLinearMap.comp
      (mfderiv 𝓘(ℂ, E).tangent (𝓘(ℂ, E).prod 𝓘(ℂ, E)) Φ p₀)
    let DΦs := mfderiv (𝓘(ℂ, E).prod 𝓘(ℂ, E)) 𝓘(ℂ, E).tangent Φ.symm q₀
    P.comp DΦs = ContinuousLinearMap.id ℂ (TangentSpace (𝓘(ℂ, E).prod 𝓘(ℂ, E)) q₀) ∧
      DΦs.comp P = ContinuousLinearMap.id ℂ (TangentSpace 𝓘(ℂ, E).tangent p₀) := by
  intro Φ q₀ p₀ P DΦs; have hmem := ComplexFinsler.tangentHolomorphicChart_mem_maximalAtlas e he
  have hq₀ : q₀ ∈ Φ.target := ⟨hz, Set.mem_univ _⟩; have hp₀ : p₀ ∈ Φ.source := Φ.map_target hq₀
  have hd_to := ((contMDiffOn_of_mem_maximalAtlas hmem).contMDiffAt
    (Φ.open_source.mem_nhds hp₀)).mdifferentiableAt (by simp)
  have hd_inv := ((contMDiffOn_symm_of_mem_maximalAtlas hmem).contMDiffAt
    (Φ.open_target.mem_nhds hq₀)).mdifferentiableAt (by simp)
  refine ⟨?_, ?_⟩
  · ext u; exact DFunLike.congr_fun
      ((hd_to.hasMFDerivAt.comp q₀ hd_inv.hasMFDerivAt).mfderiv.symm.trans
        ((hasMFDerivAt_id (I := 𝓘(ℂ, E).prod 𝓘(ℂ, E)) q₀).congr_of_eventuallyEq_abuse
          (Filter.eventuallyEq_of_mem (Φ.open_target.mem_nhds hq₀) fun _ hq ↦
            Φ.right_inv hq)).mfderiv : (_ : E × E →L[ℂ] E × E) = _) u
  · have hstep : ∀ y, y = Φ p₀ → ((mfderiv (𝓘(ℂ, E).prod 𝓘(ℂ, E)) 𝓘(ℂ, E).tangent Φ.symm y).comp
        ((tangentSpaceCast (𝓘(ℂ, E).prod 𝓘(ℂ, E)) (Φ p₀) y).toContinuousLinearMap.comp
          (mfderiv 𝓘(ℂ, E).tangent (𝓘(ℂ, E).prod 𝓘(ℂ, E)) Φ p₀)) : E × E →L[ℂ] E × E) =
        (ContinuousLinearMap.id ℂ (TangentSpace 𝓘(ℂ, E).tangent p₀) : E × E →L[ℂ] E × E) := by
      rintro y rfl; exact ((Φ.right_inv hq₀ ▸ hd_inv).hasMFDerivAt.comp p₀
        hd_to.hasMFDerivAt).mfderiv.symm.trans ((hasMFDerivAt_id (I := 𝓘(ℂ, E).tangent)
          p₀).congr_of_eventuallyEq_abuse (Filter.eventuallyEq_of_mem
            (Φ.open_source.mem_nhds hp₀) fun _ hq ↦ Φ.left_inv hq)).mfderiv
    ext u; exact DFunLike.congr_fun (hstep q₀ (Φ.right_inv hq₀).symm) u

private lemma mfderiv_tangentHolomorphicChart_symm_snd {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)) (e : OpenPartialHomeomorph G E)
    (be : Module.Basis (Fin n) ℂ E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z : E} (hz : z ∈ e.target) (w : E) (m : Fin n) :
    let Φ := ComplexFinsler.tangentHolomorphicChart e he; let q₀ : ModelProd E E := (z, w)
    mfderiv (𝓘(ℂ, E).prod 𝓘(ℂ, E)) 𝓘(ℂ, E).tangent Φ.symm q₀
        (((0 : E), be m) : TangentSpace (𝓘(ℂ, E).prod 𝓘(ℂ, E)) q₀) =
      ∑ c : Fin n, rightFrameInvMat b e be z c m • rightFrameVert b c (Φ.symm q₀) := by
  intro Φ q₀; obtain ⟨h1, h2⟩ := tangentHolomorphicChart_mfderiv_inverses e he hz w
  let DΦs := mfderiv (𝓘(ℂ, E).prod 𝓘(ℂ, E)) 𝓘(ℂ, E).tangent Φ.symm q₀
  let cast := tangentSpaceCastModel (𝓘(ℂ, E).prod 𝓘(ℂ, E)) q₀
  let vc (c : Fin n) : TangentSpace (𝓘(ℂ, E).prod 𝓘(ℂ, E)) q₀ :=
    (((0 : E), ∑ i : Fin n, rightFrameMat b e be z i c • be i) :
      TangentSpace (𝓘(ℂ, E).prod 𝓘(ℂ, E)) q₀)
  have hpull (c : Fin n) : DΦs (vc c) = rightFrameVert b c (Φ.symm q₀) := by
    dsimp only [vc]; rw [← mpullback_rightFrameVert b e be he hz w c, VectorField.mpullback_apply,
      ContinuousLinearMap.inverse_eq h2 h1]
    exact DFunLike.congr_fun h2 (rightFrameVert b c (Φ.symm q₀))
  have hzero_pair : (((0 : E), be m) : TangentSpace (𝓘(ℂ, E).prod 𝓘(ℂ, E)) q₀) =
      ∑ c : Fin n, rightFrameInvMat b e be z c m • vc c := by
    apply cast.injective; rw [map_sum]; simp_rw [map_smul]; refine Prod.ext ?_ ?_
    · change (0 : E) = (∑ c : Fin n, rightFrameInvMat b e be z c m •
          ((0 : E), ∑ i : Fin n, rightFrameMat b e be z i c • be i)).1
      rw [Prod.fst_sum]; simp only [Prod.smul_mk, smul_zero, Finset.sum_const_zero]
    · change be m = (∑ c : Fin n, rightFrameInvMat b e be z c m •
          ((0 : E), ∑ i : Fin n, rightFrameMat b e be z i c • be i)).2
      rw [Prod.snd_sum]; simp only [Prod.smul_mk, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      have hcol (i : Fin n) : (∑ c : Fin n, (rightFrameInvMat b e be z c m *
          rightFrameMat b e be z i c) • be i) = (if i = m then (1 : ℂ) else 0) • be i := by
        rw [← Finset.sum_smul, ← rightFrameMat_mul_rightFrameInvMat b e be he hz i m]
        exact congrArg (· • be i) (Finset.sum_congr rfl fun c _ ↦ mul_comm _ _)
      simp only [hcol, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
  rw [congrArg DΦs hzero_pair, map_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [map_smul, hpull]

private lemma complexSprayInChart_eq_complexSprayRight_aux
    {F : TangentBundle 𝓘(ℂ, E) G → ℝ} (hF : IsLeftInvariantComplexFinsler F)
    (e : OpenPartialHomeomorph G E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {n : ℕ} (be : Module.Basis (Fin n) ℂ E)
    {p : ComplexFinsler.SlitTangentBundle E G} (hp : p.1.1 ∈ e.source) :
    TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℂ, E).tangent) p
        (ComplexFinsler.complexSprayInChart F e he be p) =
      complexSprayRight (basisAtLieAlg (G := G) be) p.1 := by
  let b := basisAtLieAlg (G := G) be; let Φ := ComplexFinsler.tangentHolomorphicChart e he
  let z := (Φ p.1).1; let w := (Φ p.1).2; let q₀ : ModelProd E E := (z, w)
  have hp_src : p.1 ∈ Φ.source := by rw [ComplexFinsler.tangentHolomorphicChart_source]; exact hp
  have hz : z ∈ e.target := (Φ.map_source hp_src).1; have hp₀ : Φ.symm q₀ = p.1 := Φ.left_inv hp_src
  have hw : w ≠ 0 := fun h0 ↦ p.2 <| by
    have h2 : (Φ.symm (z, (0 : E))).2 = 0 := by
      rw [ComplexFinsler.tangentHolomorphicChart_symm_apply]; exact map_zero _
    rwa [← h0, hp₀] at h2
  let p₀ := Φ.symm q₀; let DΦs := mfderiv (𝓘(ℂ, E).prod 𝓘(ℂ, E)) 𝓘(ℂ, E).tangent Φ.symm q₀
  let cast := tangentSpaceCastModel (𝓘(ℂ, E).prod 𝓘(ℂ, E)) q₀
  let b₁ (k : Fin n) : TangentSpace (𝓘(ℂ, E).prod 𝓘(ℂ, E)) q₀ :=
    ((be k, (0 : E)) : TangentSpace (𝓘(ℂ, E).prod 𝓘(ℂ, E)) q₀)
  let b₂ (i : Fin n) : TangentSpace (𝓘(ℂ, E).prod 𝓘(ℂ, E)) q₀ :=
    (((0 : E), be i) : TangentSpace (𝓘(ℂ, E).prod 𝓘(ℂ, E)) q₀)
  have hdec : (tangentSpaceCastModel 𝓘(ℂ, E).tangent q₀).symm
      (ComplexFinsler.sprayCoord F e he be z w) = (∑ k : Fin n, be.repr w k • b₁ k) -
      ∑ i : Fin n, (∑ k : Fin n, ComplexFinsler.nonlinearConn F e he be z w i k * be.repr w k) •
        b₂ i := by
    apply cast.injective; rw [ContinuousLinearEquiv.apply_symm_apply, map_sub, map_sum, map_sum]
    simp_rw [map_smul]; rw [ComplexFinsler.sprayCoord_def]; refine Prod.ext ?_ ?_
    · change w = ((∑ k : Fin n, be.repr w k • (be k, (0 : E))) - ∑ i : Fin n, (∑ k : Fin n,
          ComplexFinsler.nonlinearConn F e he be z w i k * be.repr w k) • ((0 : E), be i)).1
      rw [Prod.fst_sub, Prod.fst_sum, Prod.fst_sum]; simp [Prod.smul_mk, be.sum_repr]
    · change (- ∑ i : Fin n, (∑ k : Fin n, ComplexFinsler.nonlinearConn F e he be z w i k *
          be.repr w k) • be i) = ((∑ k : Fin n, be.repr w k • (be k, (0 : E))) - ∑ i : Fin n,
          (∑ k : Fin n, ComplexFinsler.nonlinearConn F e he be z w i k * be.repr w k) •
            ((0 : E), be i)).2
      rw [Prod.snd_sub, Prod.snd_sum, Prod.snd_sum]; simp [Prod.smul_mk]
  have hb₁ (k : Fin n) : DΦs (b₁ k) =
      ∑ a : Fin n, rightFrameInvMat b e be z a k • Manifold.completeLift (rightFrameVec b a) p₀ +
      ∑ c : Fin n, (∑ a : Fin n, rightFrameCoord b a p₀ *
        holoDirDeriv (rightFrameVec b a)
          (fun g ↦ rightFrameInvMat b e be (e g) c k) (e.symm z)) • rightFrameVert b c p₀ :=
    chartBasisVec_eq_completeLift_rightFrame b e be he hz w k
  have hb₂ (i : Fin n) : DΦs (b₂ i) =
      ∑ c : Fin n, rightFrameInvMat b e be z c i • rightFrameVert b c p₀ :=
    mfderiv_tangentHolomorphicChart_symm_snd b e be he hz w i
  let vertTerm : TangentSpace 𝓘(ℂ, E).tangent p₀ := ∑ c : Fin n, (∑ k : Fin n, ∑ a : Fin n,
    be.repr w k * rightFrameCoord b a p₀ * holoDirDeriv (rightFrameVec b a)
      (fun g ↦ rightFrameInvMat b e be (e g) c k) (e.symm z)) • rightFrameVert b c p₀
  have hterm1 : DΦs (∑ k : Fin n, be.repr w k • b₁ k) = complexSprayRight b p₀ + vertTerm := by
    rw [map_sum]; simp_rw [map_smul, hb₁, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
    congr 1
    · rw [Finset.sum_comm, complexSprayRight_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp_rw [smul_smul, ← Finset.sum_smul]; rw [rightFrameCoord_symm_eq b e be he hz w a]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp_rw [smul_smul, ← Finset.sum_smul]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hterm2 : DΦs (∑ i : Fin n, (∑ k : Fin n,
      ComplexFinsler.nonlinearConn F e he be z w i k * be.repr w k) • b₂ i) = vertTerm := by
    rw [map_sum]; simp_rw [map_smul, hb₂, Finset.smul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_; simp_rw [smul_smul, ← Finset.sum_smul]; congr 1
    simp_rw [Finset.sum_mul, nonlinearConn_eq_sum_rightFrame b hF e be he hz hw, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_; rw [Finset.sum_comm]
    trans ∑ b_idx : Fin n, (∑ i : Fin n, rightFrameInvMat b e be z c i *
        rightFrameMat b e be z i b_idx) * ∑ a : Fin n, be.repr w k * rightFrameCoord b a p₀ *
        holoDirDeriv (rightFrameVec b a) (fun g ↦ rightFrameInvMat b e be (e g) b_idx k) (e.symm z)
    · refine Finset.sum_congr rfl fun b_idx _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
    · simp_rw [rightFrameInvMat_mul_rightFrameMat b e be he hz c]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hspray_val : DΦs ((tangentSpaceCastModel 𝓘(ℂ, E).tangent q₀).symm
      (ComplexFinsler.sprayCoord F e he be z w)) = complexSprayRight b p₀ := by
    rw [congrArg DΦs hdec, map_sub, hterm1, hterm2, add_sub_cancel_right]
  rw [ComplexFinsler.complexSprayInChart_def]; simp only [ContinuousLinearEquiv.apply_symm_apply]
  have hcast_eq : ∀ (r : TangentBundle 𝓘(ℂ, E) G) (_ : r = p.1)
      (v : TangentSpace 𝓘(ℂ, E).tangent r), v = complexSprayRight b r →
      tangentSpaceCast 𝓘(ℂ, E).tangent r p.1 v = complexSprayRight b p.1 := by
    rintro r rfl v rfl; rfl
  exact hcast_eq p₀ hp₀ _ hspray_val

/-- Chart matching for the complex geodesic spray on $G$ (Theorem 1.2):
`ComplexFinsler.complexSprayInChart F e he be p` coincides with `complexSprayRight b p.1`. -/
theorem complexSprayInChart_eq_complexSprayRight
    {F : TangentBundle 𝓘(ℂ, E) G → ℝ} (hF : IsLeftInvariantComplexFinsler F)
    (e : OpenPartialHomeomorph G E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {m n : ℕ} (be : Module.Basis (Fin m) ℂ E)
    (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G))
    {p : ComplexFinsler.SlitTangentBundle E G} (hp : p.1.1 ∈ e.source) :
    TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℂ, E).tangent) p
        (ComplexFinsler.complexSprayInChart F e he be p) =
      complexSprayRight b p.1 := by
  rw [complexSprayInChart_eq_complexSprayRight_aux hF e he be hp,
    complexSprayRight_eq_completeLift, ← complexSprayRight_eq_completeLift b p.1]

/-- **Theorem 1.2 (`\label{main-thm-4}`, right-frame presentation)**:
for any left-invariant complex Finsler metric $F$ on a complex Lie group $G$,
`ComplexFinsler.complexSpray F p` coincides with `complexSprayRight b p.1`. -/
theorem complexSpray_eq_complexSprayRight [FiniteDimensional ℂ E]
    {F : TangentBundle 𝓘(ℂ, E) G → ℝ} (hF : IsLeftInvariantComplexFinsler F)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G))
    (p : ComplexFinsler.SlitTangentBundle E G) :
    TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℂ, E).tangent) p
        (ComplexFinsler.complexSpray F p) =
      complexSprayRight b p.1 := by
  rw [ComplexFinsler.complexSpray_def]
  exact complexSprayInChart_eq_complexSprayRight hF (chartAt E p.1.1)
    (IsManifold.chart_mem_maximalAtlas p.1.1) (Module.finBasis ℂ E) b (mem_chart_source E p.1.1)

/-- **Theorem 1.2 (`\label{main-thm-4}`, left-frame presentation)**:
`ComplexFinsler.complexSpray F p` coincides with `complexSprayLeft b p.1`. -/
theorem complexSpray_eq_complexSprayLeft [FiniteDimensional ℂ E]
    {F : TangentBundle 𝓘(ℂ, E) G → ℝ} (hF : IsLeftInvariantComplexFinsler F)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G))
    (p : ComplexFinsler.SlitTangentBundle E G) :
    TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℂ, E).tangent) p
        (ComplexFinsler.complexSpray F p) =
      complexSprayLeft b p.1 :=
  (complexSpray_eq_complexSprayRight hF b p).trans
    (complexSprayLeft_eq_complexSprayRight b p.1).symm

private lemma realify_frame_spray {n : ℕ} (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G))
    (V : Fin n → ∀ g : G, TangentSpace 𝓘(ℂ, E) g)
    (hV : ∀ i, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun g ↦ (⟨g, V i g⟩ : TangentBundle 𝓘(ℂ, E) G)))
    (c : Fin n → ℂ) (p : TangentBundle 𝓘(ℂ, E) G) :
    let q := TangentBundle.restrictScalarsHomeomorph ℝ G p
    (tangentBundleComplexToReal p (∑ i : Fin n, c i • Manifold.completeLift (V i) p) =
      ∑ i : Fin n, ((c i).re • Manifold.completeLiftReal (Manifold.realVectorField (V i)) q +
        (c i).im • Manifold.tangentBundleAlmostComplexStructure E G q
          (Manifold.completeLiftReal (Manifold.realVectorField (V i)) q))) ∧
    (tangentBundleComplexToReal p (∑ i : Fin n, c i • Manifold.completeLift (V i) p) =
      ∑ i : Fin n, ((c i).re • Manifold.completeLiftReal (Manifold.realVectorField (V i)) q +
        (c i).im • Manifold.completeLiftReal (fun x ↦
          TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E G x
            (Manifold.realVectorField (V i) x)) q)) := by
  let _ : FiniteDimensional ℂ E := (basisAtOne (G := G) b).finiteDimensional_of_finite
  let _ : T2Space G := ModelWithCorners.t2Space_of_lieGroup (I := 𝓘(ℂ, E)) ∞; intro q
  have hbase : tangentBundleComplexToReal p (∑ i : Fin n, c i • Manifold.completeLift (V i) p) =
      ∑ i : Fin n, ((c i).re • Manifold.completeLiftReal (Manifold.realVectorField (V i)) q +
        (c i).im • Manifold.tangentBundleAlmostComplexStructure E G q
          (Manifold.completeLiftReal (Manifold.realVectorField (V i)) q)) := by
    apply (tangentSpaceCastModel 𝓘(ℝ, E).tangent q).injective; rw [tangentBundleComplexToReal_coe]
    change tangentSpaceCastModel 𝓘(ℂ, E).tangent p _ = tangentSpaceCastModel 𝓘(ℝ, E).tangent q _
    rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_add, map_smul, map_smul]
    have h1 : tangentSpaceCastModel 𝓘(ℝ, E).tangent q
        (Manifold.completeLiftReal (Manifold.realVectorField (V i)) q) =
        tangentSpaceCastModel 𝓘(ℂ, E).tangent p (Manifold.completeLift (V i) p) :=
      (Manifold.completeLift_eq_completeLiftReal (V i) p).symm
    have hJ : tangentSpaceCastModel 𝓘(ℝ, E).tangent q
        (Manifold.tangentBundleAlmostComplexStructure E G q
          (Manifold.completeLiftReal (Manifold.realVectorField (V i)) q)) =
        Complex.I • tangentSpaceCastModel 𝓘(ℂ, E).tangent p (Manifold.completeLift (V i) p) := by
      rw [(tangentSpaceCastModel 𝓘(ℝ, E).tangent q).eq_symm_apply.mpr h1]
      exact (congrArg (tangentSpaceCastModel 𝓘(ℂ, E).tangent p)
        (lemma3_tangentBundleJ_completeLift (hV i) p)).trans
        (by rw [Manifold.completeLift_smul Complex.I (hV i) p, map_smul])
    rw [h1, hJ]; nth_rw 1 [← Complex.re_add_im (c i)]
    rw [add_smul, Complex.coe_smul, mul_smul, Complex.coe_smul]
  refine ⟨hbase, hbase.trans (Finset.sum_congr rfl fun i _ ↦ ?_)⟩
  rw [(lemma3_completeLift_J_comm (hV i) q p).1]

/-- Realified right-frame formula (Section 4.1, TeX lines 808–810):
$(v^i \widetilde{V}_i)^\circ = \sum_i (v^i_\Re \widetilde{V_i^\circ} +
v^i_\Im J_{TG}(\widetilde{V_i^\circ}))$. -/
theorem complexSprayRight_real_eq {n : ℕ} (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G))
    (p : TangentBundle 𝓘(ℂ, E) G) :
    let q := TangentBundle.restrictScalarsHomeomorph ℝ G p
    tangentBundleComplexToReal p (complexSprayRight b p) = ∑ i : Fin n,
      ((rightFrameCoord b i p).re •
          Manifold.completeLiftReal (Manifold.realVectorField (rightFrameVec b i)) q +
        (rightFrameCoord b i p).im • Manifold.tangentBundleAlmostComplexStructure E G q
          (Manifold.completeLiftReal (Manifold.realVectorField (rightFrameVec b i)) q)) := by
  rw [complexSprayRight_apply]
  exact (realify_frame_spray b (rightFrameVec b) (rightFrameVec_contMDiff b)
    (fun i ↦ rightFrameCoord b i p) p).1

/-- Realified right-frame formula in terms of $\widetilde{J_G(V_i^\circ)}$ (TeX line 809):
$(v^i \widetilde{V}_i)^\circ = \sum_i (v^i_\Re \widetilde{V_i^\circ} +
v^i_\Im \widetilde{J_G(V_i^\circ)})$. -/
theorem complexSprayRight_real_eq_completeLiftReal {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)) (p : TangentBundle 𝓘(ℂ, E) G) :
    let q := TangentBundle.restrictScalarsHomeomorph ℝ G p
    tangentBundleComplexToReal p (complexSprayRight b p) = ∑ i : Fin n,
      ((rightFrameCoord b i p).re •
          Manifold.completeLiftReal (Manifold.realVectorField (rightFrameVec b i)) q +
        (rightFrameCoord b i p).im • Manifold.completeLiftReal (fun x ↦
          TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E G x
            (Manifold.realVectorField (rightFrameVec b i) x)) q) := by
  rw [complexSprayRight_apply]
  exact (realify_frame_spray b (rightFrameVec b) (rightFrameVec_contMDiff b)
    (fun i ↦ rightFrameCoord b i p) p).2

/-- Realified left-frame formula (Section 4.1, TeX lines 812–813):
$(u^i \widetilde{U}_i)^\circ = \sum_i (u^i_\Re \widetilde{U_i^\circ} +
u^i_\Im J_{TG}(\widetilde{U_i^\circ}))$. -/
theorem complexSprayLeft_real_eq {n : ℕ} (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G))
    (p : TangentBundle 𝓘(ℂ, E) G) :
    let q := TangentBundle.restrictScalarsHomeomorph ℝ G p
    tangentBundleComplexToReal p (complexSprayLeft b p) = ∑ i : Fin n,
      ((leftFrameCoord b i p).re •
          Manifold.completeLiftReal (Manifold.realVectorField (leftFrameVec b i)) q +
        (leftFrameCoord b i p).im • Manifold.tangentBundleAlmostComplexStructure E G q
          (Manifold.completeLiftReal (Manifold.realVectorField (leftFrameVec b i)) q)) := by
  rw [complexSprayLeft_apply]
  exact (realify_frame_spray b (leftFrameVec b) (leftFrameVec_contMDiff b)
    (fun i ↦ leftFrameCoord b i p) p).1

/-- Realified left-frame formula in terms of $\widetilde{J_G(U_i^\circ)}$ (TeX line 813):
$(u^i \widetilde{U}_i)^\circ = \sum_i (u^i_\Re \widetilde{U_i^\circ} +
u^i_\Im \widetilde{J_G(U_i^\circ)})$. -/
theorem complexSprayLeft_real_eq_completeLiftReal {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)) (p : TangentBundle 𝓘(ℂ, E) G) :
    let q := TangentBundle.restrictScalarsHomeomorph ℝ G p
    tangentBundleComplexToReal p (complexSprayLeft b p) = ∑ i : Fin n,
      ((leftFrameCoord b i p).re •
          Manifold.completeLiftReal (Manifold.realVectorField (leftFrameVec b i)) q +
        (leftFrameCoord b i p).im • Manifold.completeLiftReal (fun x ↦
          TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E G x
            (Manifold.realVectorField (leftFrameVec b i) x)) q) := by
  rw [complexSprayLeft_apply]
  exact (realify_frame_spray b (leftFrameVec b) (leftFrameVec_contMDiff b)
    (fun i ↦ leftFrameCoord b i p) p).2

/-- Realification of `complexSprayLeft b p` coincides with `canonicalBiInvariantSpray` on $TG$. -/
theorem tangentBundleComplexToReal_complexSprayLeft {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)) (p : TangentBundle 𝓘(ℂ, E) G) :
    let _ : LieGroup 𝓘(ℝ, E) ∞ G := LieGroup.restrictScalars_self ℝ (𝕜 := ℂ)
    tangentBundleComplexToReal p (complexSprayLeft b p) =
      canonicalBiInvariantSpray (TangentBundle.restrictScalarsHomeomorph ℝ G p) := by
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := LieGroup.restrictScalars_self ℝ (𝕜 := ℂ)
  let _ : FiniteDimensional ℂ E := (basisAtOne (G := G) b).finiteDimensional_of_finite
  let _ : T2Space G := ModelWithCorners.t2Space_of_lieGroup (I := 𝓘(ℂ, E)) ∞
  rcases p with ⟨x, v⟩; let q := TangentBundle.restrictScalarsHomeomorph ℝ G ⟨x, v⟩
  have hξ_real : (tangentSpaceCastModel 𝓘(ℝ, E) (1 : G)).symm
      (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)
        (TauCeti.leftTrivializationInvMap 𝓘(ℂ, E) G ⟨x, v⟩).2) =
      (TauCeti.leftTrivializationInvMap 𝓘(ℝ, E) G q).2 := by
    rw [TauCeti.leftTrivializationInvMap_def, TauCeti.leftTrivializationInvMap_def]
    dsimp only [q]; rw [TangentBundle.restrictScalarsHomeomorph_apply]
    exact real_mfderiv_of_eq ((contMDiff_mul_left (I := 𝓘(ℂ, E)) (n := ∞)
      (a := x⁻¹)).mdifferentiable (by simp) x) (inv_mul_cancel x) v
  apply (tangentSpaceCastModel 𝓘(ℝ, E).tangent q).injective
  rw [tangentBundleComplexToReal_coe, complexSprayLeft_eq_completeLift b ⟨x, v⟩,
    Manifold.completeLift_eq_completeLiftReal, realVectorField_mulInvariantVectorField,
    hξ_real, canonicalBiInvariantSpray_apply]

/-- **Theorem 1.2 (`\label{main-thm-4}`, canonical bi-invariant spray)**:
when viewed as a real tangent vector field on $TG$, the complex geodesic spray
`ComplexFinsler.complexSpray F` coincides with the canonical bi-invariant spray
`canonicalBiInvariantSpray` on $G$. -/
theorem tangentBundleComplexToReal_complexSpray [FiniteDimensional ℂ E]
    {F : TangentBundle 𝓘(ℂ, E) G → ℝ} (hF : IsLeftInvariantComplexFinsler F)
    (p : ComplexFinsler.SlitTangentBundle E G) :
    let _ : LieGroup 𝓘(ℝ, E) ∞ G := LieGroup.restrictScalars_self ℝ (𝕜 := ℂ)
    tangentBundleComplexToReal p.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℂ, E).tangent) p
          (ComplexFinsler.complexSpray F p)) =
      canonicalBiInvariantSpray (TangentBundle.restrictScalarsHomeomorph ℝ G p.1) := by
  let b := basisAtLieAlg (G := G) (Module.finBasis ℂ E)
  rw [complexSpray_eq_complexSprayLeft hF b p]
  exact tangentBundleComplexToReal_complexSprayLeft b p.1

end BerwaldAndSpray

end Papers.arxiv_2512_19353

end
