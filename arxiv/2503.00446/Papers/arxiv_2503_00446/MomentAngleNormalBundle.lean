module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolai Erokhovets, Elena Erokhovets, "On
   uniqueness of the equivariant smooth structure on a real moment-angle manifold",
   arXiv:2503.00446, https://arxiv.org/abs/2503.00446. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.ToricTopology.QuadricManifold
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Topology.VectorBundle.Basic
public import Papers.arxiv_2503_00446.MomentAngleQuadrics
public import TauCeti.Geometry.Manifold.RegularValue
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Basic
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Map
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Topology

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Level
import TauCeti.Topology.Instances.Matrix

/-!
# Moment-Angle Quadrics: Exactness, Splittings, and Normal Bundles (`arXiv:2503.00446`, Thm. 2.4)

Formalizes Theorem 2.4 (`[BP15, Thm. 6.1.5]`, `main.tex` lines 253–274) under standard Lean
axioms: quadric zero-locus presentation, linear independence of gradients and differentials,
regularity of the quadric map, tangent-normal direct-sum splittings, and global equivariant
vector-bundle trivialisations of the normal bundles of `P.QuadricRealMomentAngle ↪ (F → ℝ)` and
`P.QuadricComplexMomentAngle ↪ (F → ℂ)`.

## Formalization notes

None in Section 2.
-/

public section
noncomputable section

namespace Papers.arxiv_2503_00446

open Bundle Filter Function Matrix Metric Set Topology
open scoped ContDiff Manifold RealInnerProductSpace

/-! ### 5. Theorem 2.4 (`[BP15, Thm. 6.1.5]`) -/

section Theorem24

section QuadricGen
variable {F ι 𝕂 : Type*} [NormedAddCommGroup 𝕂] [InnerProductSpace ℝ 𝕂] {n : ℕ}

private noncomputable def quadricPolyGen [Fintype F] (P : GeomHPolytope F n) (C : Matrix ι F ℝ)
    (k : ι) (w : F → 𝕂) : ℝ := ∑ f : F, C k f * ‖w f‖ ^ 2 - ∑ f : F, C k f * P.bound f
private noncomputable def quadricMapGen [Fintype F] (P : GeomHPolytope F n) (C : Matrix ι F ℝ)
    (w : F → 𝕂) (k : ι) : ℝ := quadricPolyGen P C k w
private noncomputable def quadricGradGen (C : Matrix ι F ℝ) (w : F → 𝕂) (k : ι) (f : F) : 𝕂 :=
  (2 * C k f) • w f

private lemma contDiff_quadricPolyGen [Fintype F] (P : GeomHPolytope F n) (C : Matrix ι F ℝ)
    (k : ι) : ContDiff ℝ ∞ (quadricPolyGen (𝕂 := 𝕂) P C k) :=
  (ContDiff.sum fun f _ ↦
    contDiff_const.mul ((contDiff_apply ℝ (fun _ : F ↦ 𝕂) f).norm_sq ℝ)).sub contDiff_const

private lemma fderiv_quadricPolyGen_apply [Fintype F] (P : GeomHPolytope F n) (C : Matrix ι F ℝ)
    (k : ι) (w h : F → 𝕂) :
    fderiv ℝ (quadricPolyGen P C k) w h = ∑ f : F, ⟪quadricGradGen C w k f, h f⟫ := by
  let p (f : F) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : F ↦ 𝕂) f
  have hfd : HasFDerivAt (quadricPolyGen P C k)
      (∑ f : F, (2 * C k f) • (innerSL ℝ (w f)).comp (p f)) w :=
    ((HasFDerivAt.fun_sum (u := Finset.univ) fun f _ ↦
      (((p f).hasFDerivAt (x := w)).norm_sq.const_mul (C k f)).congr_fderiv
        (by ext v; simp [p]; ring)).fun_sub (hasFDerivAt_const _ w)).congr_fderiv (sub_zero _)
  rw [hfd.fderiv]; simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, innerSL_apply_apply, smul_eq_mul, p]
  exact Finset.sum_congr rfl fun f _ ↦ by rw [quadricGradGen, real_inner_smul_left]

private lemma fderiv_quadricMapGen_apply [Fintype F] [Finite ι] (P : GeomHPolytope F n)
    (C : Matrix ι F ℝ) (w h : F → 𝕂) (k : ι) :
    fderiv ℝ (quadricMapGen P C) w h k = fderiv ℝ (quadricPolyGen P C k) w h := by
  let := Fintype.ofFinite ι
  have hpi := hasFDerivAt_pi.mpr fun j ↦
    ((contDiff_quadricPolyGen (𝕂 := 𝕂) P C j).differentiable (by simp) w).hasFDerivAt
  exact congr_fun (congrArg (fun L : (F → 𝕂) →L[ℝ] (ι → ℝ) ↦ L h) hpi.fderiv) k

private lemma linearIndependent_quadricGradGen [Fintype F] [Fintype ι] {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {C : Matrix ι F ℝ} (hC : IsGaleMatrix P C)
    {w : F → 𝕂} {x : Fin n → ℝ} (hx : x ∈ P.carrier)
    (hwx : ∀ f : F, ‖w f‖ ^ 2 = P.slack x f) : LinearIndependent ℝ (quadricGradGen C w) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro μ hμ k
  let lam : F → ℝ := fun f ↦ ∑ l : ι, μ l * C l f
  have hzero (f : F) : lam f * P.slack x f = 0 := by
    have hi : ⟪∑ l : ι, μ l • quadricGradGen C w l f, w f⟫ = 0 := by
      rw [show ∑ l : ι, μ l • quadricGradGen C w l f = 0 from by simpa using congr_fun hμ f,
        inner_zero_left]
    simp only [sum_inner, real_inner_smul_left, quadricGradGen,
      real_inner_self_eq_norm_sq] at hi
    have hs : 2 * (lam f * ‖w f‖ ^ 2) = ∑ l : ι, μ l * (2 * C l f * ‖w f‖ ^ 2) := by
      simp_rw [lam, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [← hwx f]; linarith
  have hout (f) (hf : f ∉ P.activeFacets x) : lam f = 0 :=
    (mul_eq_zero.mp (hzero f)).resolve_right
      ((GeomHPolytope.slack_pos_iff_notMem_activeFacets hx).mpr hf).ne'
  have hsum_all : ∑ f : F, lam f • P.normal f = 0 := by
    ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, lam,
      Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hm : (C * aMatrix P) l j = 0 := by rw [hC.mul_aMatrix]; rfl
    rw [← neg_zero, ← mul_zero (μ l), ← hm, Matrix.mul_apply, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun f _ ↦ by simp [aMatrix_apply, mul_assoc]
  have hsum_act : ∑ f : P.activeFacets x, lam f.1 • P.normal f.1 = 0 := by
    rwa [Finset.sum_coe_sort (P.activeFacets x) (fun f ↦ lam f • P.normal f),
      Finset.sum_subset (Finset.subset_univ _) fun f _ hf ↦ by simp [hout f hf]]
  have hin := Fintype.linearIndependent_iff.mp (hP.geomSimple (P.activeFacets x)
    ⟨x, (GeomHPolytope.subset_activeFacets_iff_mem_faceSet hx).mp Subset.rfl⟩) _ hsum_act
  have hall : ∑ l : ι, μ l • C.row l = 0 := by
    ext f; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Pi.zero_apply]
    change lam f = 0; by_cases hf : f ∈ P.activeFacets x <;> [exact hin ⟨f, hf⟩; exact hout f hf]
  exact Fintype.linearIndependent_iff.mp hC.linearIndependent_rows μ hall k

private noncomputable def quadricGramGen [Fintype F] (C : Matrix ι F ℝ) (w : F → 𝕂) :
    Matrix ι ι ℝ := fun k l ↦ ∑ f : F, ⟪quadricGradGen C w k f, quadricGradGen C w l f⟫

private lemma fderiv_quadricMapGen_mulVec [Fintype F] [Fintype ι] (P : GeomHPolytope F n)
    (C : Matrix ι F ℝ) (w : F → 𝕂) (v : ι → ℝ) :
    fderiv ℝ (quadricMapGen P C) w (∑ l : ι, v l • quadricGradGen C w l) =
      quadricGramGen C w *ᵥ v := by
  ext k; rw [fderiv_quadricMapGen_apply, fderiv_quadricPolyGen_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, inner_sum, real_inner_smul_right, mulVec,
    dotProduct, quadricGramGen, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun f _ ↦ by ring

private lemma det_quadricGramGen_ne_zero [Fintype F] [Fintype ι] [DecidableEq ι]
    (C : Matrix ι F ℝ) {w : F → 𝕂} (hli : LinearIndependent ℝ (quadricGradGen C w)) :
    (quadricGramGen C w).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := quadricGramGen C w)).mpr hdet
  have hsq : ∑ f : F, ‖∑ l : ι, v l • quadricGradGen C w l f‖ ^ 2 = 0 := by
    simp_rw [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right]
    rw [Finset.sum_comm, show ∑ k : ι, ∑ f : F, ∑ l : ι,
        v k * (v l * ⟪quadricGradGen C w k f, quadricGradGen C w l f⟫) =
        v ⬝ᵥ (quadricGramGen C w *ᵥ v) by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]; simp only [dotProduct, mulVec, quadricGramGen, Finset.mul_sum,
        Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      exact Finset.sum_congr rfl fun f _ ↦ by ring]
    rw [hv, dotProduct_zero]
  have hlin : ∑ l : ι, v l • quadricGradGen C w l = 0 := by
    ext f; have hf := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsq f
      (Finset.mem_univ f)
    simpa [Finset.sum_apply] using norm_eq_zero.mp (sq_eq_zero_iff.mp hf)
  exact hv0 (funext (Fintype.linearIndependent_iff.mp hli v hlin))

private lemma hinj_quadricGradGen [Fintype F] [Fintype ι] (P : GeomHPolytope F n)
    (C : Matrix ι F ℝ) {w : F → 𝕂} (hli : LinearIndependent ℝ (quadricGradGen C w)) (v : ι → ℝ)
    (hv : fderiv ℝ (quadricMapGen P C) w (∑ k : ι, v k • quadricGradGen C w k) = 0) : v = 0 := by
  classical
  rw [fderiv_quadricMapGen_mulVec] at hv
  simpa [Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (Ne.isUnit (det_quadricGramGen_ne_zero C hli))] using
    congrArg (fun u ↦ (quadricGramGen C w)⁻¹ *ᵥ u) hv

private noncomputable def quadricRightInvGen [Fintype F] [Fintype ι] [DecidableEq ι]
    (C : Matrix ι F ℝ) (w : F → 𝕂) (v : ι → ℝ) : F → 𝕂 :=
  ∑ l : ι, ((quadricGramGen C w)⁻¹ *ᵥ v) l • quadricGradGen C w l

private lemma fderiv_quadricMapGen_rightInv [Fintype F] [Fintype ι] [DecidableEq ι]
    (P : GeomHPolytope F n) (C : Matrix ι F ℝ) {w : F → 𝕂}
    (hli : LinearIndependent ℝ (quadricGradGen C w)) (v : ι → ℝ) :
    fderiv ℝ (quadricMapGen P C) w (quadricRightInvGen C w v) = v := by
  dsimp only [quadricRightInvGen]; rw [fderiv_quadricMapGen_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (Ne.isUnit (det_quadricGramGen_ne_zero C hli)), Matrix.one_mulVec]

private lemma continuous_quadricRightInvGen [Fintype F] [Fintype ι] [DecidableEq ι]
    (C : Matrix ι F ℝ) {X : Type*} [TopologicalSpace X] (val : X → (F → 𝕂))
    (hval : Continuous val) (hdet : ∀ x : X, (quadricGramGen C (val x)).det ≠ 0) :
    Continuous (fun p : X × (ι → ℝ) ↦ quadricRightInvGen C (val p.1) p.2) := by
  have hgram : Continuous (quadricGramGen (𝕂 := 𝕂) C) :=
    continuous_matrix fun _ _ ↦ continuous_finsetSum Finset.univ fun f _ ↦ Continuous.inner
      (continuous_const.smul (continuous_apply f)) (continuous_const.smul (continuous_apply f))
  have hinv : Continuous fun x : X ↦ (quadricGramGen C (val x))⁻¹ :=
    continuous_iff_continuousAt.mpr fun x ↦
      ContinuousAt.matrix_inv (hgram.continuousAt.comp hval.continuousAt) (hdet x)
  refine continuous_pi fun g ↦ ?_; simp only [quadricRightInvGen, Finset.sum_apply, Pi.smul_apply]
  refine continuous_finsetSum Finset.univ fun l _ ↦ continuous_smul.comp (Continuous.prodMk ?_ ?_)
  · exact continuous_finsetSum Finset.univ fun j _ ↦ ((continuous_apply j).comp
      ((continuous_apply l).comp (hinv.comp continuous_fst))).mul
      ((continuous_apply j).comp continuous_snd)
  · exact (continuous_const (y := 2 * C l g)).smul
      ((continuous_apply g).comp (hval.comp continuous_fst))
end QuadricGen

section LevelHelpers
variable {E E' H M ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} [TopologicalSpace M] [ChartedSpace H M]

private lemma range_mvfderiv_eq_ker_of_tangentRange {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (emb : TauCeti.SmoothEmbedding I 𝓘(ℝ, E) ∞ M E)
    (x : M) (g : E → V)
    (htan : emb.tangentRange x (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) g (emb x)).ker) :
    LinearMap.range (mvfderiv I (emb : M → E) x).toLinearMap =
      LinearMap.ker (fderiv ℝ g (emb x)).toLinearMap := by
  ext h
  have hmem : h ∈ LinearMap.range (mvfderiv I (emb : M → E) x).toLinearMap ↔
      (NormedSpace.fromTangentSpace (emb x)).symm h ∈
        emb.tangentRange x (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) := by
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe,
      TauCeti.SmoothEmbedding.mem_tangentRange_iff]
    refine ⟨fun ⟨ξ, hξ⟩ ↦ ⟨ξ, ?_⟩, fun ⟨ξ, hξ⟩ ↦ ⟨ξ, ?_⟩⟩
    · change mfderiv I 𝓘(ℝ, E) (emb : M → E) x ξ = (NormedSpace.fromTangentSpace (emb x)).symm h
      rw [NormedSpace.fromTangentSpace_symm_apply, ← hξ, mvfderiv_apply_eq_mfderiv_apply]
    · simpa [mvfderiv_apply_eq_mfderiv_apply, NormedSpace.fromTangentSpace_apply] using
        congrArg (NormedSpace.fromTangentSpace (emb x)) hξ
  rw [hmem, htan, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, show (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) g (emb x))
      ((NormedSpace.fromTangentSpace (emb x)).symm h) = fderiv ℝ g (emb x) h by
      rw [← mvfderiv_apply_eq_mfderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply]; rfl]
  exact Iff.rfl

private lemma isCompl_of_splitFun [Fintype ι] {T : Type*} [AddCommGroup T] [Module ℝ T]
    [TopologicalSpace T] (d : T →L[ℝ] E) (grad : ι → E) (e : (T × (ι → ℝ)) ≃L[ℝ] E)
    (he : ∀ ξ v, e (ξ, v) = d ξ + ∑ k : ι, v k • grad k) :
    IsCompl (LinearMap.range d.toLinearMap) (Submodule.span ℝ (Set.range grad)) := by
  rw [isCompl_iff]; refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun w hw ↦ ?_),
    codisjoint_iff.mpr (eq_top_iff.mpr fun w _ ↦ ?_)⟩
  · obtain ⟨⟨ξ, hξ⟩, hw⟩ := hw
    obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
    have h0 : e (ξ, -v) = 0 := by rw [he, show d ξ = w from hξ, ← hv]; simp
    have hξ0 : ξ = 0 := congrArg Prod.fst (e.injective (h0.trans (map_zero e).symm))
    rw [← hξ, hξ0, map_zero]; rfl
  · obtain ⟨⟨ξ, v⟩, rfl⟩ := e.surjective w; rw [he, Submodule.mem_sup]
    exact ⟨_, ⟨ξ, rfl⟩, _, Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩), rfl⟩

private lemma mvfderiv_comp_clm_eq (emb : TauCeti.SmoothEmbedding I 𝓘(ℝ, E) ∞ M E) (σ : M → M)
    (hσ : ContMDiff I I ∞ σ) (T : E →L[ℝ] E) (hcomm : ∀ y : M, emb (σ y) = T (emb y))
    (x : M) (ξ : TangentSpace I x) :
    mvfderiv I (emb : M → E) (σ x) (mfderiv I I σ x ξ) = T (mvfderiv I (emb : M → E) x ξ) := by
  have hd1 := hσ.mdifferentiable (by simp) x
  have hd2 := emb.contMDiff.mdifferentiable (by simp) (σ x)
  have hd3 := emb.contMDiff.mdifferentiable (by simp) x
  rw [← mvfderiv_comp_apply x hd2 hd1, show (emb : M → E) ∘ σ = (T : E → E) ∘ (emb : M → E) from
    funext hcomm, ContinuousLinearMap.mvfderiv_comp_apply T hd3 ξ]

section FiniteDim
variable [Fintype ι] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

private noncomputable def levelSplitEquiv
    (emb : TauCeti.SmoothEmbedding I 𝓘(ℝ, E) ∞ M E) (x : M) (g : E → (ι → ℝ)) (grad : ι → E)
    (hrange : LinearMap.range (mvfderiv I (emb : M → E) x).toLinearMap =
      LinearMap.ker (fderiv ℝ g (emb x)).toLinearMap)
    (hinj_grad : ∀ v : ι → ℝ, fderiv ℝ g (emb x) (∑ k : ι, v k • grad k) = 0 → v = 0)
    (hfin : Module.finrank ℝ (TangentSpace I x × (ι → ℝ)) = Module.finrank ℝ E) :
    (TangentSpace I x × (ι → ℝ)) ≃L[ℝ] E := by
  let d := mvfderiv I (emb : M → E) x
  let L : (TangentSpace I x × (ι → ℝ)) →ₗ[ℝ] E :=
    { toFun := fun p ↦ d p.1 + ∑ k : ι, p.2 k • grad k
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]; abel
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, smul_smul] }
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]; rintro ⟨ξ, v⟩ h0
    have hker : fderiv ℝ g (emb x) (d ξ) = 0 := by
      have hmem : d ξ ∈ LinearMap.range (mvfderiv I (emb : M → E) x).toLinearMap := ⟨ξ, rfl⟩
      rw [hrange, LinearMap.mem_ker] at hmem
      exact hmem
    have hdf0 : fderiv ℝ g (emb x) (d ξ + ∑ k : ι, v k • grad k) = 0 := by
      change fderiv ℝ g (emb x) (L (ξ, v)) = 0; rw [h0, map_zero]
    have hv : v = 0 := hinj_grad v (by rwa [map_add, hker, zero_add] at hdf0)
    have hξ0 : ξ = 0 :=
      emb.isImmersion.mfderiv_injective (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x (by
        rw [map_zero]
        have hdx : mvfderiv I (emb : M → E) x ξ = 0 := by
          have h0' : d ξ + ∑ k : ι, v k • grad k = 0 := h0
          simp only [hv, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at h0'
          exact h0'
        apply (NormedSpace.fromTangentSpace (emb x)).injective
        rw [map_zero, ← mvfderiv_apply_eq_mfderiv_apply]
        exact hdx)
    exact Prod.ext hξ0 hv
  exact (LinearEquiv.ofInjectiveOfFinrankEq L hinj hfin).toContinuousLinearEquiv

private noncomputable def levelNormalBundleTriv
    (emb : TauCeti.SmoothEmbedding I 𝓘(ℝ, E) ∞ M E)
    (g : E → (ι → ℝ)) (hg_smooth : ContDiff ℝ ∞ g) (hg_zero : ∀ x : M, g (emb x) = 0)
    (hg_reg : ∀ x : M, TauCeti.IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) g (emb x))
    (hdim : Module.finrank ℝ E' + Module.finrank ℝ (ι → ℝ) = Module.finrank ℝ E)
    (s : M → (ι → ℝ) → E) (hs_cont : Continuous fun p : M × (ι → ℝ) ↦ s p.1 p.2)
    (hs_inv : ∀ (x : M) (v : ι → ℝ), fderiv ℝ g (emb x) (s x v) = v) :
    Trivialization (ι → ℝ) (π (ι → ℝ) (fun x : M ↦
      emb.NormalSpace x (WithTop.coe_ne_zero.mpr ENat.top_ne_zero))) := by
  let hn : (∞ : ℕ∞ω) ≠ 0 := WithTop.coe_ne_zero.mpr ENat.top_ne_zero
  let φ (x : M) : emb.NormalSpace x hn ≃L[ℝ] (ι → ℝ) :=
    emb.normalSpaceEquivOfLevel x hn (Eventually.of_forall hg_zero) (hg_reg x) hdim
  have hcont_to : Continuous (fun p : TotalSpace (ι → ℝ) (fun x : M ↦ emb.NormalSpace x hn) ↦
      (p.proj, φ p.proj p.2)) := by
    have hcomp_eq :
        (fun p : TotalSpace (ι → ℝ) (fun x : M ↦ emb.NormalSpace x hn) ↦
            (p.proj, φ p.proj p.2)) ∘
          emb.normalQuotientMap (F := E) (K := ι → ℝ) hn =
        fun q : TotalSpace E ((emb : M → E) *ᵖ (TangentSpace 𝓘(ℝ, E))) ↦ (q.proj,
          ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ι → ℝ)).toFun
            (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) g (Pullback.lift (emb : M → E) q))).2) := by
      funext q
      rw [Function.comp_apply, emb.normalQuotientMap_apply]
      refine Prod.ext rfl ?_
      let v : TangentSpace 𝓘(ℝ, E) (emb q.proj) := q.2
      change φ q.proj (emb.normalClass q.proj hn v) = _
      dsimp only [φ]
      rw [TauCeti.SmoothEmbedding.normalSpaceEquivOfLevel_normalClass]
      rfl
    rw [emb.continuous_normalBundle_iff (F := E) (K := ι → ℝ) hn, hcomp_eq]
    exact (Pullback.continuous_proj _ _ _).prodMk (continuous_snd.comp
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ι → ℝ)).continuous.comp
        ((hg_smooth.contMDiff.continuous_tangentMap (by simp)).comp
          (Pullback.continuous_lift _ _ _))))
  have hcont_inv : Continuous (fun p : M × (ι → ℝ) ↦ (⟨p.1, (φ p.1).symm p.2⟩ :
      TotalSpace (ι → ℝ) (fun x : M ↦ emb.NormalSpace x hn))) := by
    let σ : M × (ι → ℝ) → TotalSpace E ((emb : M → E) *ᵖ (TangentSpace 𝓘(ℝ, E))) :=
      fun p ↦ ⟨p.1, (NormedSpace.fromTangentSpace (emb p.1)).symm (s p.1 p.2)⟩
    rw [show (fun p : M × (ι → ℝ) ↦ (⟨p.1, (φ p.1).symm p.2⟩ :
          TotalSpace (ι → ℝ) (fun x : M ↦ emb.NormalSpace x hn))) =
        emb.normalQuotientMap (F := E) (K := ι → ℝ) hn ∘ σ from funext fun p ↦ by
      rw [Function.comp_apply, emb.normalQuotientMap_apply]
      refine congrArg (TotalSpace.mk p.1) ((φ p.1).injective ?_)
      rw [ContinuousLinearEquiv.apply_symm_apply]
      dsimp only [φ, σ]; rw [TauCeti.SmoothEmbedding.normalSpaceEquivOfLevel_normalClass]
      change p.2 = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) g (emb p.1)
        ((NormedSpace.fromTangentSpace (emb p.1)).symm (s p.1 p.2))
      rw [← mvfderiv_apply_eq_mfderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply,
        NormedSpace.fromTangentSpace_symm_apply]; exact (hs_inv p.1 p.2).symm]
    refine (emb.isQuotientMap_normalQuotientMap (F := E) hn).continuous.comp ?_
    rw [(inducing_pullbackTotalSpaceEmbedding E (TangentSpace 𝓘(ℝ, E))
      (emb : M → E)).continuous_iff,
      show pullbackTotalSpaceEmbedding (emb : M → E) ∘ σ = fun p : M × (ι → ℝ) ↦
        (p.1, (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).symm (emb p.1, s p.1 p.2)) from
      funext fun p ↦ by
        simp [σ, tangentBundleModelSpaceHomeomorph_coe_symm,
          NormedSpace.fromTangentSpace_symm_apply]; rfl]
    exact continuous_fst.prodMk ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).symm.continuous.comp
      ((emb.contMDiff.continuous.comp continuous_fst).prodMk hs_cont))
  exact
    { toFun := fun p ↦ (p.proj, φ p.proj p.2), invFun := fun p ↦ ⟨p.1, (φ p.1).symm p.2⟩
      source := Set.univ, target := Set.univ, baseSet := Set.univ, open_baseSet := isOpen_univ
      source_eq := by simp, target_eq := by simp, proj_toFun := fun _ _ ↦ rfl
      map_source' := fun _ _ ↦ Set.mem_univ _, map_target' := fun _ _ ↦ Set.mem_univ _
      left_inv' := fun _ _ ↦ TotalSpace.ext rfl (by simp), right_inv' := fun _ _ ↦ by ext <;> simp
      open_source := isOpen_univ, open_target := isOpen_univ
      continuousOn_toFun := hcont_to.continuousOn, continuousOn_invFun := hcont_inv.continuousOn }

section LevelBundle
variable {emb : TauCeti.SmoothEmbedding I 𝓘(ℝ, E) ∞ M E} {g : E → (ι → ℝ)}
  {hg_smooth : ContDiff ℝ ∞ g} {hg_zero : ∀ x : M, g (emb x) = 0}
  {hg_reg : ∀ x : M, TauCeti.IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) g (emb x)}
  {hdim : Module.finrank ℝ E' + Module.finrank ℝ (ι → ℝ) = Module.finrank ℝ E}
  {s : M → (ι → ℝ) → E} {hs_cont : Continuous fun p : M × (ι → ℝ) ↦ s p.1 p.2}
  {hs_inv : ∀ (x : M) (v : ι → ℝ), fderiv ℝ g (emb x) (s x v) = v}

omit [FiniteDimensional ℝ E'] in
private lemma levelNormalBundleTriv_isLinear :
    (levelNormalBundleTriv emb g hg_smooth hg_zero hg_reg hdim s hs_cont hs_inv).IsLinear ℝ :=
  ⟨fun x _ ↦ (emb.normalSpaceEquivOfLevel x (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
    (Eventually.of_forall hg_zero) (hg_reg x) hdim).toLinearMap.isLinear⟩

omit [FiniteDimensional ℝ E'] in
private lemma levelNormalBundleTriv_equivariant
    {σ : M → M} {T : E →L[ℝ] E}
    {hcomm : (T : E → E) ∘ (emb : M → E) = (emb : M → E) ∘ σ}
    (p : TotalSpace (ι → ℝ) (fun x : M ↦
      emb.NormalSpace x (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)))
    (hg_inv : g ∘ (T : E → E) = g) :
    levelNormalBundleTriv emb g hg_smooth hg_zero hg_reg hdim s hs_cont hs_inv
      (emb.normalBundleMap emb (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
        (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) hcomm p) =
      (σ (levelNormalBundleTriv emb g hg_smooth hg_zero hg_reg hdim s hs_cont hs_inv p).1,
        (levelNormalBundleTriv emb g hg_smooth hg_zero hg_reg hdim s hs_cont hs_inv p).2) := by
  let hn : (∞ : ℕ∞ω) ≠ 0 := WithTop.coe_ne_zero.mpr ENat.top_ne_zero
  obtain ⟨⟨x, w⟩, rfl⟩ := emb.normalQuotientMap_surjective (F := E) (K := ι → ℝ) hn p
  rw [TauCeti.SmoothEmbedding.normalBundleMap_normalQuotientMap,
    emb.normalQuotientMap_apply, emb.normalQuotientMap_apply]
  dsimp only [levelNormalBundleTriv]; refine congrArg (Prod.mk (σ x)) ?_
  let v : TangentSpace 𝓘(ℝ, E) (emb x) := w
  change emb.normalSpaceEquivOfLevel (σ x) hn _ _ hdim (emb.normalClass (σ x) hn
      (tangentSpaceCast 𝓘(ℝ, E) (T (emb x)) (emb (σ x))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (T : E → E) (emb x) v))) =
    emb.normalSpaceEquivOfLevel x hn _ _ hdim (emb.normalClass x hn v)
  rw [TauCeti.SmoothEmbedding.normalSpaceEquivOfLevel_normalClass,
    TauCeti.SmoothEmbedding.normalSpaceEquivOfLevel_normalClass]
  have hxy : T (emb x) = emb (σ x) := congrFun hcomm x
  have hcast : (tangentSpaceCast 𝓘(ℝ, E) (T (emb x)) (emb (σ x))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (T : E → E) (emb x) v) : E) = T v := by
    rw [show (tangentSpaceCast 𝓘(ℝ, E) (T (emb x)) (emb (σ x))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (T : E → E) (emb x) v) : E) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (T : E → E) (emb x) v from
      eq_of_heq (TauCeti.heq_tangentSpaceCast hxy _), ← mvfderiv_apply_eq_mfderiv_apply,
      TauCeti.mvfderiv_eq_fderiv_apply, T.hasFDerivAt.fderiv]
  have hL : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) g (emb (σ x))
      (tangentSpaceCast 𝓘(ℝ, E) (T (emb x)) (emb (σ x))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (T : E → E) (emb x) v)) = fderiv ℝ g (T (emb x)) (T v) := by
    rw [← mvfderiv_apply_eq_mfderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply, hcast, ← hxy]
  have hR : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) g (emb x) v = fderiv ℝ g (emb x) v := by
    rw [← mvfderiv_apply_eq_mfderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply]
  rw [hL, hR]
  have hchain := congrArg (fun L : E →L[ℝ] (ι → ℝ) ↦ L v)
    (((hg_smooth.differentiable (by simp)).differentiableAt).hasFDerivAt.comp
      (emb x) T.hasFDerivAt).fderiv
  rw [hg_inv] at hchain; exact hchain.symm
end LevelBundle
end FiniteDim
end LevelHelpers

variable {F ι : Type*} {n : ℕ}

/-- Complex quadric polynomial `Φ_k(z) = ∑ f, C k f * ‖z f‖^2 - ∑ f, C k f * P.bound f`. -/
def quadricComplexPoly [Fintype F] (P : GeomHPolytope F n) (C : Matrix ι F ℝ) (k : ι)
    (z : F → ℂ) : ℝ := ∑ f : F, C k f * ‖z f‖ ^ 2 - ∑ f : F, C k f * P.bound f
lemma quadricComplexPoly_def [Fintype F] (P : GeomHPolytope F n) (C : Matrix ι F ℝ) (k : ι) :
    quadricComplexPoly P C k =
      fun z ↦ ∑ f : F, C k f * ‖z f‖ ^ 2 - ∑ f : F, C k f * P.bound f := by rfl
@[simp] lemma quadricComplexPoly_apply [Fintype F] (P : GeomHPolytope F n) (C : Matrix ι F ℝ)
    (k : ι) (z : F → ℂ) :
    quadricComplexPoly P C k z = ∑ f : F, C k f * ‖z f‖ ^ 2 - ∑ f : F, C k f * P.bound f := by rfl

/-- Real quadric polynomial `Φ_k(u) = ∑ f, C k f * (u f)^2 - ∑ f, C k f * P.bound f`. -/
def quadricRealPoly [Fintype F] (P : GeomHPolytope F n) (C : Matrix ι F ℝ) (k : ι)
    (u : F → ℝ) : ℝ := ∑ f : F, C k f * (u f) ^ 2 - ∑ f : F, C k f * P.bound f
lemma quadricRealPoly_def [Fintype F] (P : GeomHPolytope F n) (C : Matrix ι F ℝ) (k : ι) :
    quadricRealPoly P C k =
      fun u ↦ ∑ f : F, C k f * (u f) ^ 2 - ∑ f : F, C k f * P.bound f := by rfl
@[simp] lemma quadricRealPoly_apply [Fintype F] (P : GeomHPolytope F n) (C : Matrix ι F ℝ)
    (k : ι) (u : F → ℝ) :
    quadricRealPoly P C k u = ∑ f : F, C k f * (u f) ^ 2 - ∑ f : F, C k f * P.bound f := by rfl

/-- Bundled complex quadric map `Φ : (F → ℂ) → (ι → ℝ)`. -/
def quadricComplexMap [Fintype F] (P : GeomHPolytope F n) (C : Matrix ι F ℝ) (z : F → ℂ)
    (k : ι) : ℝ := quadricComplexPoly P C k z
lemma quadricComplexMap_def [Fintype F] (P : GeomHPolytope F n) (C : Matrix ι F ℝ) :
    quadricComplexMap P C = fun z k ↦ quadricComplexPoly P C k z := by rfl
@[simp] lemma quadricComplexMap_apply [Fintype F] (P : GeomHPolytope F n) (C : Matrix ι F ℝ)
    (z : F → ℂ) (k : ι) : quadricComplexMap P C z k = quadricComplexPoly P C k z := by rfl

/-- Bundled real quadric map `Φ|_ℝ : (F → ℝ) → (ι → ℝ)`. -/
def quadricRealMap [Fintype F] (P : GeomHPolytope F n) (C : Matrix ι F ℝ) (u : F → ℝ)
    (k : ι) : ℝ := quadricRealPoly P C k u
lemma quadricRealMap_def [Fintype F] (P : GeomHPolytope F n) (C : Matrix ι F ℝ) :
    quadricRealMap P C = fun u k ↦ quadricRealPoly P C k u := by rfl
@[simp] lemma quadricRealMap_apply [Fintype F] (P : GeomHPolytope F n) (C : Matrix ι F ℝ)
    (u : F → ℝ) (k : ι) : quadricRealMap P C u k = quadricRealPoly P C k u := by rfl

private lemma quadricRealPoly_eq_gen [Fintype F] (P : GeomHPolytope F n) (C : Matrix ι F ℝ)
    (k : ι) : quadricRealPoly P C k = quadricPolyGen (𝕂 := ℝ) P C k :=
  funext fun _ ↦ by simp [quadricPolyGen, Real.norm_eq_abs, sq_abs]
private lemma quadricRealMap_eq_gen [Fintype F] (P : GeomHPolytope F n) (C : Matrix ι F ℝ) :
    quadricRealMap P C = quadricMapGen (𝕂 := ℝ) P C :=
  funext fun _ ↦ funext fun _ ↦ by simp [quadricMapGen, quadricPolyGen, sq_abs]

lemma contDiff_quadricComplexPoly [Fintype F] (P : GeomHPolytope F n) (C : Matrix ι F ℝ)
    (k : ι) : ContDiff ℝ ∞ (quadricComplexPoly P C k) := contDiff_quadricPolyGen (𝕂 := ℂ) P C k
lemma contDiff_quadricRealPoly [Fintype F] (P : GeomHPolytope F n) (C : Matrix ι F ℝ) (k : ι) :
    ContDiff ℝ ∞ (quadricRealPoly P C k) :=
  quadricRealPoly_eq_gen P C k ▸ contDiff_quadricPolyGen (𝕂 := ℝ) P C k
lemma contDiff_quadricComplexMap [Fintype F] [Fintype ι] (P : GeomHPolytope F n)
    (C : Matrix ι F ℝ) : ContDiff ℝ ∞ (quadricComplexMap P C) :=
  contDiff_pi.mpr fun k ↦ contDiff_quadricComplexPoly P C k
lemma contDiff_quadricRealMap [Fintype F] [Fintype ι] (P : GeomHPolytope F n)
    (C : Matrix ι F ℝ) : ContDiff ℝ ∞ (quadricRealMap P C) :=
  contDiff_pi.mpr fun k ↦ contDiff_quadricRealPoly P C k

lemma quadricComplexPoly_circleAction [Fintype F] (P : GeomHPolytope F n)
    (C : Matrix ι F ℝ) (k : ι) (t : F → Circle) (z : F → ℂ) :
    quadricComplexPoly P C k (circleAction t z) = quadricComplexPoly P C k z := by
  simp [Circle.norm_coe]
lemma quadricRealPoly_signAction [Fintype F] (P : GeomHPolytope F n) (C : Matrix ι F ℝ)
    (k : ι) (ε : F → ℤˣ) (u : F → ℝ) :
    quadricRealPoly P C k (signAction ε u) = quadricRealPoly P C k u := by
  simp only [quadricRealPoly_apply, signAction_apply]; congr 1
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rcases Int.units_eq_one_or (ε f) with h | h <;> simp [h]
@[simp] lemma quadricComplexMap_circleAction [Fintype F] (P : GeomHPolytope F n)
    (C : Matrix ι F ℝ) (t : F → Circle) (z : F → ℂ) :
    quadricComplexMap P C (circleAction t z) = quadricComplexMap P C z := by
  ext k; rw [quadricComplexMap_apply, quadricComplexMap_apply, quadricComplexPoly_circleAction]
@[simp] lemma quadricRealMap_signAction [Fintype F] (P : GeomHPolytope F n) (C : Matrix ι F ℝ)
    (ε : F → ℤˣ) (u : F → ℝ) :
    quadricRealMap P C (signAction ε u) = quadricRealMap P C u := by
  ext k; rw [quadricRealMap_apply, quadricRealMap_apply, quadricRealPoly_signAction]

/-- Quadric zero-locus presentation of `P.quadricComplexMomentAngleSet` via a Gale matrix `C`. -/
theorem quadricComplexMomentAngleSet_eq_zeroLocus [Fintype F] [Fintype ι] {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {C : Matrix ι F ℝ} (hC : IsGaleMatrix P C) :
    P.quadricComplexMomentAngleSet =
      {z : F → ℂ | ∀ k : ι, quadricComplexPoly P C k z = 0} := by
  rw [quadricComplexMomentAngleSet_eq_preimage, slack_image_eq_of_isGaleMatrix hP hC]
  ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, rhoComplex_apply,
    quadricComplexPoly_apply, sub_eq_zero]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun _ ↦ sq_nonneg _, h⟩⟩

/-- Quadric zero-locus presentation of `P.quadricRealMomentAngleSet` via a Gale matrix `C`. -/
theorem quadricRealMomentAngleSet_eq_zeroLocus [Fintype F] [Fintype ι] {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {C : Matrix ι F ℝ} (hC : IsGaleMatrix P C) :
    P.quadricRealMomentAngleSet = {u : F → ℝ | ∀ k : ι, quadricRealPoly P C k u = 0} := by
  rw [quadricRealMomentAngleSet_eq_preimage, slack_image_eq_of_isGaleMatrix hP hC]
  ext u; simp only [Set.mem_preimage, Set.mem_ofPred_eq, rhoReal_apply, quadricRealPoly_apply,
    sub_eq_zero]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun _ ↦ sq_nonneg _, h⟩⟩

private lemma quadricComplexMap_eq_zero [Fintype F] [Fintype ι] {P : GeomHPolytope F n}
    [hP : Fact P.IsCompactSimpleHPolytope] {C : Matrix ι F ℝ} (hC : IsGaleMatrix P C)
    (z : P.QuadricComplexMomentAngle) : quadricComplexMap P C z.1 = 0 := funext fun k ↦
  (Set.ext_iff.mp (quadricComplexMomentAngleSet_eq_zeroLocus hP.out hC) z.1).mp z.2 k
private lemma quadricRealMap_eq_zero [Fintype F] [Fintype ι] {P : GeomHPolytope F n}
    [hP : Fact P.IsCompactSimpleHPolytope] {C : Matrix ι F ℝ} (hC : IsGaleMatrix P C)
    (u : P.QuadricRealMomentAngle) : quadricRealMap P C u.1 = 0 := funext fun k ↦
  (Set.ext_iff.mp (quadricRealMomentAngleSet_eq_zeroLocus hP.out hC) u.1).mp u.2 k

/-- Euclidean gradient of `quadricRealPoly P C k` at `u : F → ℝ`. -/
def quadricRealGrad (C : Matrix ι F ℝ) (u : F → ℝ) (k : ι) (f : F) : ℝ := 2 * C k f * u f
lemma quadricRealGrad_def (C : Matrix ι F ℝ) (u : F → ℝ) (k : ι) :
    quadricRealGrad C u k = fun f ↦ 2 * C k f * u f := by rfl
@[simp] lemma quadricRealGrad_apply (C : Matrix ι F ℝ) (u : F → ℝ) (k : ι) (f : F) :
    quadricRealGrad C u k f = 2 * C k f * u f := by rfl

/-- Real Euclidean gradient of `quadricComplexPoly P C k` at `z : F → ℂ`. -/
def quadricComplexGrad (C : Matrix ι F ℝ) (z : F → ℂ) (k : ι) (f : F) : ℂ :=
  ((2 * C k f : ℝ) : ℂ) * z f
lemma quadricComplexGrad_def (C : Matrix ι F ℝ) (z : F → ℂ) (k : ι) :
    quadricComplexGrad C z k = fun f ↦ ((2 * C k f : ℝ) : ℂ) * z f := by rfl
@[simp] lemma quadricComplexGrad_apply (C : Matrix ι F ℝ) (z : F → ℂ) (k : ι) (f : F) :
    quadricComplexGrad C z k f = ((2 * C k f : ℝ) : ℂ) * z f := by rfl

private lemma quadricRealGrad_eq_gen (C : Matrix ι F ℝ) (u : F → ℝ) :
    quadricRealGrad C u = quadricGradGen C u := by ext k f; simp [quadricGradGen, smul_eq_mul]
private lemma quadricComplexGrad_eq_gen (C : Matrix ι F ℝ) (z : F → ℂ) :
    quadricComplexGrad C z = quadricGradGen C z := by
  ext k f; simp [quadricGradGen, Complex.real_smul]

@[simp] lemma quadricRealGrad_signAction (C : Matrix ι F ℝ) (ε : F → ℤˣ) (u : F → ℝ) (k : ι) :
    quadricRealGrad C (signAction ε u) k = signAction ε (quadricRealGrad C u k) := by
  ext f; simp; ring
@[simp] lemma quadricComplexGrad_circleAction (C : Matrix ι F ℝ) (t : F → Circle) (z : F → ℂ)
    (k : ι) : quadricComplexGrad C (circleAction t z) k =
      circleAction t (quadricComplexGrad C z k) := by ext f; simp; ring

theorem fderiv_quadricRealPoly_apply [Fintype F] (P : GeomHPolytope F n) (C : Matrix ι F ℝ)
    (k : ι) (u h : F → ℝ) :
    fderiv ℝ (quadricRealPoly P C k) u h = ∑ f : F, quadricRealGrad C u k f * h f := by
  rw [quadricRealPoly_eq_gen, fderiv_quadricPolyGen_apply, quadricRealGrad_eq_gen]
  exact Finset.sum_congr rfl fun f _ ↦ by simp [mul_comm]
theorem fderiv_quadricComplexPoly_apply [Fintype F] (P : GeomHPolytope F n) (C : Matrix ι F ℝ)
    (k : ι) (z h : F → ℂ) :
    fderiv ℝ (quadricComplexPoly P C k) z h = ∑ f : F, ⟪quadricComplexGrad C z k f, h f⟫ := by
  rw [quadricComplexGrad_eq_gen]; exact fderiv_quadricPolyGen_apply P C k z h
theorem fderiv_quadricRealMap_apply [Fintype F] [Finite ι] (P : GeomHPolytope F n)
    (C : Matrix ι F ℝ) (u h : F → ℝ) (k : ι) :
    fderiv ℝ (quadricRealMap P C) u h k = fderiv ℝ (quadricRealPoly P C k) u h := by
  rw [quadricRealMap_eq_gen, quadricRealPoly_eq_gen]; exact fderiv_quadricMapGen_apply P C u h k
theorem fderiv_quadricComplexMap_apply [Fintype F] [Finite ι] (P : GeomHPolytope F n)
    (C : Matrix ι F ℝ) (z h : F → ℂ) (k : ι) :
    fderiv ℝ (quadricComplexMap P C) z h k = fderiv ℝ (quadricComplexPoly P C k) z h :=
  fderiv_quadricMapGen_apply P C z h k

/-- Linear independence of the real quadric gradients `quadricRealGrad C u` on
`P.quadricRealMomentAngleSet`. -/
theorem linearIndependent_quadricRealGrad [Fintype F] [Fintype ι] {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {C : Matrix ι F ℝ} (hC : IsGaleMatrix P C)
    {u : F → ℝ} (hu : u ∈ P.quadricRealMomentAngleSet) :
    LinearIndependent ℝ (quadricRealGrad C u) := by
  obtain ⟨x, hx, hux⟩ := GeomHPolytope.mem_quadricRealMomentAngleSet_iff.mp hu
  rw [quadricRealGrad_eq_gen]
  exact linearIndependent_quadricGradGen hP hC hx fun f ↦ by rw [Real.norm_eq_abs, sq_abs, hux f]

/-- Linear independence of the real quadric differentials `fderiv ℝ (quadricRealPoly P C k) u` on
`P.quadricRealMomentAngleSet`. -/
theorem linearIndependent_fderiv_quadricRealPoly [Fintype F] [Fintype ι] {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {C : Matrix ι F ℝ} (hC : IsGaleMatrix P C)
    {u : F → ℝ} (hu : u ∈ P.quadricRealMomentAngleSet) :
    LinearIndependent ℝ (fun k : ι ↦ fderiv ℝ (quadricRealPoly P C k) u) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro μ hμ
  refine Fintype.linearIndependent_iff.mp (linearIndependent_quadricRealGrad hP hC hu) μ ?_; ext f
  simpa [sum_apply, smul_apply, smul_eq_mul, fderiv_quadricRealPoly_apply, Pi.single_apply] using
    congrArg (fun L : (F → ℝ) →L[ℝ] ℝ ↦ L (Pi.single f (1 : ℝ))) hμ

/-- Linear independence of the complex quadric gradients `quadricComplexGrad C z` over `ℝ` on
`P.quadricComplexMomentAngleSet`. -/
theorem linearIndependent_quadricComplexGrad [Fintype F] [Fintype ι] {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {C : Matrix ι F ℝ} (hC : IsGaleMatrix P C)
    {z : F → ℂ} (hz : z ∈ P.quadricComplexMomentAngleSet) :
    LinearIndependent ℝ (quadricComplexGrad C z) := by
  obtain ⟨x, hx, hzx⟩ := GeomHPolytope.mem_quadricComplexMomentAngleSet_iff.mp hz
  rw [quadricComplexGrad_eq_gen]; exact linearIndependent_quadricGradGen hP hC hx hzx

/-- Linear independence of the complex quadric differentials `fderiv ℝ (quadricComplexPoly P C k) z`
on `P.quadricComplexMomentAngleSet`. -/
theorem linearIndependent_fderiv_quadricComplexPoly [Fintype F] [Fintype ι]
    {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope) {C : Matrix ι F ℝ}
    (hC : IsGaleMatrix P C) {z : F → ℂ} (hz : z ∈ P.quadricComplexMomentAngleSet) :
    LinearIndependent ℝ (fun k : ι ↦ fderiv ℝ (quadricComplexPoly P C k) z) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro μ hμ
  refine Fintype.linearIndependent_iff.mp (linearIndependent_quadricComplexGrad hP hC hz) μ ?_
  have hpart (f : F) (c : ℂ) :
      ∑ k : ι, μ k * ∑ g : F, ⟪quadricComplexGrad C z k g, (Pi.single f c : F → ℂ) g⟫ = 0 := by
    simpa [sum_apply, smul_apply, smul_eq_mul, fderiv_quadricComplexPoly_apply] using
      congrArg (fun L : (F → ℂ) →L[ℝ] ℝ ↦ L (Pi.single f c)) hμ
  have hsum (f : F) (c : ℂ) (k : ι) :
      ∑ g : F, ⟪quadricComplexGrad C z k g, (Pi.single f c : F → ℂ) g⟫ =
        ⟪quadricComplexGrad C z k f, c⟫ := by
    rw [Finset.sum_eq_single f (fun g _ hg ↦ by simp [Pi.single_eq_of_ne hg]) (by simp)]; simp
  refine funext fun f ↦ Complex.ext ?_ ?_
  · have h1 := hpart f 1
    simp_rw [hsum f 1] at h1
    simpa [Complex.inner, Finset.sum_apply, Pi.smul_apply, Complex.real_smul] using h1
  · have h1 := hpart f Complex.I
    simp_rw [hsum f Complex.I] at h1
    simpa [Complex.inner, Finset.sum_apply, Pi.smul_apply, Complex.real_smul] using h1

theorem surjective_fderiv_quadricRealMap [Fintype F] [Fintype ι] {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {C : Matrix ι F ℝ} (hC : IsGaleMatrix P C)
    {u : F → ℝ} (hu : u ∈ P.quadricRealMomentAngleSet) :
    Function.Surjective (fderiv ℝ (quadricRealMap P C) u) := fun v ↦ by
  classical
  rw [quadricRealMap_eq_gen]; exact ⟨quadricRightInvGen C u v, fderiv_quadricMapGen_rightInv P C
    (quadricRealGrad_eq_gen C u ▸ linearIndependent_quadricRealGrad hP hC hu) v⟩
theorem isRegularPoint_quadricRealMap [Fintype F] [Fintype ι] {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {C : Matrix ι F ℝ} (hC : IsGaleMatrix P C)
    {u : F → ℝ} (hu : u ∈ P.quadricRealMomentAngleSet) :
    TauCeti.IsRegularPoint 𝓘(ℝ, F → ℝ) 𝓘(ℝ, ι → ℝ) (quadricRealMap P C) u :=
  TauCeti.isRegularPoint_iff_surjective_fderiv.mpr (surjective_fderiv_quadricRealMap hP hC hu)

theorem surjective_fderiv_quadricComplexMap [Fintype F] [Fintype ι] {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {C : Matrix ι F ℝ} (hC : IsGaleMatrix P C)
    {z : F → ℂ} (hz : z ∈ P.quadricComplexMomentAngleSet) :
    Function.Surjective (fderiv ℝ (quadricComplexMap P C) z) := fun v ↦ by
  classical
  exact ⟨quadricRightInvGen C z v, fderiv_quadricMapGen_rightInv P C
    (quadricComplexGrad_eq_gen C z ▸ linearIndependent_quadricComplexGrad hP hC hz) v⟩
theorem isRegularPoint_quadricComplexMap [Fintype F] [Fintype ι] {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {C : Matrix ι F ℝ} (hC : IsGaleMatrix P C)
    {z : F → ℂ} (hz : z ∈ P.quadricComplexMomentAngleSet) :
    TauCeti.IsRegularPoint 𝓘(ℝ, F → ℂ) 𝓘(ℝ, ι → ℝ) (quadricComplexMap P C) z :=
  TauCeti.isRegularPoint_iff_surjective_fderiv.mpr (surjective_fderiv_quadricComplexMap hP hC hz)

/-- Bundled smooth embedding `P.QuadricRealMomentAngle ↪ (F → ℝ)`. -/
def quadricRealSmoothEmbedding [Fintype F] (P : GeomHPolytope F n)
    [Fact P.IsCompactSimpleHPolytope] :
    TauCeti.SmoothEmbedding (𝓡 n) 𝓘(ℝ, F → ℝ) ∞ P.QuadricRealMomentAngle (F → ℝ) :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (fun u : P.QuadricRealMomentAngle ↦ (u.1 : F → ℝ))
    (GeomHPolytope.isSmoothEmbedding_quadricReal_val P)
lemma coe_quadricRealSmoothEmbedding [Fintype F] (P : GeomHPolytope F n)
    [Fact P.IsCompactSimpleHPolytope] :
    ⇑(quadricRealSmoothEmbedding P) = fun u : P.QuadricRealMomentAngle ↦ (u.1 : F → ℝ) :=
  TauCeti.SmoothEmbedding.coe_ofIsSmoothEmbedding _ _
@[simp] lemma quadricRealSmoothEmbedding_apply [Fintype F] (P : GeomHPolytope F n)
    [Fact P.IsCompactSimpleHPolytope] (u : P.QuadricRealMomentAngle) :
    quadricRealSmoothEmbedding P u = u.1 :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding_apply _ _ u

/-- Bundled smooth embedding `P.QuadricComplexMomentAngle ↪ (F → ℂ)`. -/
def quadricComplexSmoothEmbedding [Fintype F] (P : GeomHPolytope F n)
    [Fact P.IsCompactSimpleHPolytope] :
    TauCeti.SmoothEmbedding (𝓡 (Fintype.card F + n)) 𝓘(ℝ, F → ℂ) ∞
      P.QuadricComplexMomentAngle (F → ℂ) :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding
    (fun z : P.QuadricComplexMomentAngle ↦ (z.1 : F → ℂ))
    (GeomHPolytope.isSmoothEmbedding_quadricComplex_val P)
lemma coe_quadricComplexSmoothEmbedding [Fintype F] (P : GeomHPolytope F n)
    [Fact P.IsCompactSimpleHPolytope] :
    ⇑(quadricComplexSmoothEmbedding P) =
      fun z : P.QuadricComplexMomentAngle ↦ (z.1 : F → ℂ) :=
  TauCeti.SmoothEmbedding.coe_ofIsSmoothEmbedding _ _
@[simp] lemma quadricComplexSmoothEmbedding_apply [Fintype F] (P : GeomHPolytope F n)
    [Fact P.IsCompactSimpleHPolytope] (z : P.QuadricComplexMomentAngle) :
    quadricComplexSmoothEmbedding P z = z.1 :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding_apply _ _ z

private lemma finrank_real_add [Fintype F] [Fintype ι] (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] {C : Matrix ι F ℝ} (hC : IsGaleMatrix P C) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) + Module.finrank ℝ (ι → ℝ) =
      Module.finrank ℝ (F → ℝ) := by
  rw [finrank_euclideanSpace_fin, Module.finrank_pi, Module.finrank_pi, hC.card_rows]
  have hle := GeomHPolytope.dim_le_card_facets hP.out; omega
private lemma finrank_complex_add [Fintype F] [Fintype ι] (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] {C : Matrix ι F ℝ} (hC : IsGaleMatrix P C) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin (Fintype.card F + n))) + Module.finrank ℝ (ι → ℝ) =
      Module.finrank ℝ (F → ℂ) := by
  rw [finrank_euclideanSpace_fin, Module.finrank_pi, Module.finrank_pi_fintype,
    Complex.finrank_real_complex, hC.card_rows]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hle := GeomHPolytope.dim_le_card_facets hP.out; omega

/-- Exactness `range(mfderiv val u) = ker(dΦ_u)` for `P.QuadricRealMomentAngle ↪ (F → ℝ)`. -/
theorem tangentRange_quadricReal_eq_ker [Fintype F] [Fintype ι] (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] (C : Matrix ι F ℝ) (hC : IsGaleMatrix P C)
    (u : P.QuadricRealMomentAngle) :
    (quadricRealSmoothEmbedding P).tangentRange u (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) =
      (mfderiv 𝓘(ℝ, F → ℝ) 𝓘(ℝ, ι → ℝ) (quadricRealMap P C)
        (quadricRealSmoothEmbedding P u)).ker :=
  TauCeti.SmoothEmbedding.tangentRange_eq_ker_mfderiv (quadricRealSmoothEmbedding P) u
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
    (Eventually.of_forall fun w ↦ by simpa using quadricRealMap_eq_zero hC w)
    (by simpa using isRegularPoint_quadricRealMap hP.out hC u.2) (finrank_real_add P hC)
theorem range_mvfderiv_quadricReal_eq_ker [Fintype F] [Fintype ι] (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] (C : Matrix ι F ℝ) (hC : IsGaleMatrix P C)
    (u : P.QuadricRealMomentAngle) :
    LinearMap.range (mvfderiv (𝓡 n)
        (fun w : P.QuadricRealMomentAngle ↦ (w.1 : F → ℝ)) u).toLinearMap =
      LinearMap.ker (fderiv ℝ (quadricRealMap P C) u.1).toLinearMap := by
  simpa [coe_quadricRealSmoothEmbedding] using range_mvfderiv_eq_ker_of_tangentRange
    (quadricRealSmoothEmbedding P) u (quadricRealMap P C)
    (tangentRange_quadricReal_eq_ker P C hC u)
theorem exact_mfderiv_quadricReal [Fintype F] [Fintype ι] (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] (C : Matrix ι F ℝ) (hC : IsGaleMatrix P C)
    (u : P.QuadricRealMomentAngle) :
    Function.Exact (mvfderiv (𝓡 n) (fun w : P.QuadricRealMomentAngle ↦ (w.1 : F → ℝ)) u)
      (fderiv ℝ (quadricRealMap P C) u.1) :=
  LinearMap.exact_iff.mpr (range_mvfderiv_quadricReal_eq_ker P C hC u).symm

/-- Exactness `range(mfderiv val z) = ker(dΦ_z)` for
`P.QuadricComplexMomentAngle ↪ (F → ℂ)`. -/
theorem tangentRange_quadricComplex_eq_ker [Fintype F] [Fintype ι] (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] (C : Matrix ι F ℝ) (hC : IsGaleMatrix P C)
    (z : P.QuadricComplexMomentAngle) :
    (quadricComplexSmoothEmbedding P).tangentRange z (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) =
      (mfderiv 𝓘(ℝ, F → ℂ) 𝓘(ℝ, ι → ℝ) (quadricComplexMap P C)
        (quadricComplexSmoothEmbedding P z)).ker :=
  TauCeti.SmoothEmbedding.tangentRange_eq_ker_mfderiv (quadricComplexSmoothEmbedding P) z
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
    (Eventually.of_forall fun w ↦ by simpa using quadricComplexMap_eq_zero hC w)
    (by simpa using isRegularPoint_quadricComplexMap hP.out hC z.2) (finrank_complex_add P hC)
theorem range_mvfderiv_quadricComplex_eq_ker [Fintype F] [Fintype ι] (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] (C : Matrix ι F ℝ) (hC : IsGaleMatrix P C)
    (z : P.QuadricComplexMomentAngle) :
    LinearMap.range (mvfderiv (𝓡 (Fintype.card F + n))
          (fun w : P.QuadricComplexMomentAngle ↦ (w.1 : F → ℂ)) z).toLinearMap =
      LinearMap.ker (fderiv ℝ (quadricComplexMap P C) z.1).toLinearMap := by
  simpa [coe_quadricComplexSmoothEmbedding] using range_mvfderiv_eq_ker_of_tangentRange
    (quadricComplexSmoothEmbedding P) z (quadricComplexMap P C)
    (tangentRange_quadricComplex_eq_ker P C hC z)
theorem exact_mfderiv_quadricComplex [Fintype F] [Fintype ι] (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] (C : Matrix ι F ℝ) (hC : IsGaleMatrix P C)
    (z : P.QuadricComplexMomentAngle) :
    Function.Exact (mvfderiv (𝓡 (Fintype.card F + n))
        (fun w : P.QuadricComplexMomentAngle ↦ (w.1 : F → ℂ)) z)
      (fderiv ℝ (quadricComplexMap P C) z.1) :=
  LinearMap.exact_iff.mpr (range_mvfderiv_quadricComplex_eq_ker P C hC z).symm

/-- Explicit tangent-normal direct-sum splitting `T_u ℝZ_P ⊕ (ι → ℝ) ≃L[ℝ] (F → ℝ)`. -/
def quadricRealSplitEquiv [Fintype F] [Fintype ι] (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] (C : Matrix ι F ℝ) (hC : IsGaleMatrix P C)
    (u : P.QuadricRealMomentAngle) : (TangentSpace (𝓡 n) u × (ι → ℝ)) ≃L[ℝ] (F → ℝ) :=
  levelSplitEquiv (quadricRealSmoothEmbedding P) u (quadricRealMap P C) (quadricRealGrad C u.1)
    (by rw [coe_quadricRealSmoothEmbedding]; exact range_mvfderiv_quadricReal_eq_ker P C hC u)
    (fun v hv ↦ hinj_quadricGradGen P C
      (quadricRealGrad_eq_gen C u.1 ▸ linearIndependent_quadricRealGrad hP.out hC u.2) v
      (by simpa [quadricRealMap_eq_gen, quadricRealGrad_eq_gen] using hv))
    (by rw [Module.finrank_prod]; exact finrank_real_add P hC)
@[simp] lemma quadricRealSplitEquiv_apply [Fintype F] [Fintype ι] (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] (C : Matrix ι F ℝ) (hC : IsGaleMatrix P C)
    (u : P.QuadricRealMomentAngle) (ξ : TangentSpace (𝓡 n) u) (v : ι → ℝ) :
    quadricRealSplitEquiv P C hC u (ξ, v) =
      mvfderiv (𝓡 n) (fun w : P.QuadricRealMomentAngle ↦ (w.1 : F → ℝ)) u ξ +
        ∑ k : ι, v k • quadricRealGrad C u.1 k := by
  change mvfderiv (𝓡 n) (quadricRealSmoothEmbedding P) u ξ +
      ∑ k : ι, v k • quadricRealGrad C u.1 k = _
  rw [coe_quadricRealSmoothEmbedding]

private noncomputable def signActionCLM [Fintype F] (ε : F → ℤˣ) : (F → ℝ) →L[ℝ] (F → ℝ) :=
  ({ toFun := signAction ε, map_add' := fun _ _ ↦ by ext f; simp [mul_add]
     map_smul' := fun _ _ ↦ by ext f; simp; ring } :
    (F → ℝ) →ₗ[ℝ] (F → ℝ)).toContinuousLinearMap
private lemma signActionCLM_comm [Fintype F] (P : GeomHPolytope F n)
    [Fact P.IsCompactSimpleHPolytope] (ε : F → ℤˣ) :
    ((signActionCLM ε : (F → ℝ) → (F → ℝ)) ∘ quadricRealSmoothEmbedding P) =
      quadricRealSmoothEmbedding P ∘ (fun w : P.QuadricRealMomentAngle ↦ ε • w) :=
  funext fun u ↦ by
    simp only [Function.comp_apply, quadricRealSmoothEmbedding_apply]
    dsimp [signActionCLM]; exact (val_smul_quadricReal P ε u).symm

/-- `(F → ℤˣ)`-equivariance of `quadricRealSplitEquiv`. -/
theorem quadricRealSplitEquiv_equivariant [Fintype F] [Fintype ι] (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] (C : Matrix ι F ℝ) (hC : IsGaleMatrix P C)
    (ε : F → ℤˣ) (u : P.QuadricRealMomentAngle) (ξ : TangentSpace (𝓡 n) u) (v : ι → ℝ) :
    quadricRealSplitEquiv P C hC (ε • u)
        (mfderiv (𝓡 n) (𝓡 n) (fun w : P.QuadricRealMomentAngle ↦ ε • w) u ξ, v) =
      signAction ε (quadricRealSplitEquiv P C hC u (ξ, v)) := by
  have hcomp := mvfderiv_comp_clm_eq (quadricRealSmoothEmbedding P) (fun w ↦ ε • w)
    (GeomHPolytope.contMDiff_smul_quadricReal P ε) (signActionCLM ε)
    (fun w ↦ (congrFun (signActionCLM_comm P ε) w).symm) u ξ
  rw [coe_quadricRealSmoothEmbedding] at hcomp
  rw [quadricRealSplitEquiv_apply, quadricRealSplitEquiv_apply, hcomp]; ext f
  simp only [signActionCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, signAction_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    quadricRealGrad_apply, GeomHPolytope.smul_quadricReal_val]
  rw [mul_add, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring

theorem isCompl_tangent_normal_quadricReal [Fintype F] [Fintype ι] (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] (C : Matrix ι F ℝ) (hC : IsGaleMatrix P C)
    (u : P.QuadricRealMomentAngle) :
    IsCompl (LinearMap.range
        (mvfderiv (𝓡 n) (fun w : P.QuadricRealMomentAngle ↦ (w.1 : F → ℝ)) u).toLinearMap)
      (Submodule.span ℝ (Set.range (quadricRealGrad C u.1))) :=
  isCompl_of_splitFun _ (quadricRealGrad C u.1) (quadricRealSplitEquiv P C hC u)
    (quadricRealSplitEquiv_apply P C hC u)

private lemma quadricComplexMap_eq_gen [Fintype F] (P : GeomHPolytope F n) (C : Matrix ι F ℝ) :
    quadricComplexMap P C = quadricMapGen (𝕂 := ℂ) P C := by rfl

/-- Explicit tangent-normal direct-sum splitting `T_z Z_P ⊕ (ι → ℝ) ≃L[ℝ] (F → ℂ)`. -/
def quadricComplexSplitEquiv [Fintype F] [Fintype ι] (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] (C : Matrix ι F ℝ) (hC : IsGaleMatrix P C)
    (z : P.QuadricComplexMomentAngle) :
    (TangentSpace (𝓡 (Fintype.card F + n)) z × (ι → ℝ)) ≃L[ℝ] (F → ℂ) :=
  levelSplitEquiv (quadricComplexSmoothEmbedding P) z (quadricComplexMap P C)
    (quadricComplexGrad C z.1)
    (by
      rw [coe_quadricComplexSmoothEmbedding]
      exact range_mvfderiv_quadricComplex_eq_ker P C hC z)
    (fun v hv ↦ hinj_quadricGradGen P C
      (quadricComplexGrad_eq_gen C z.1 ▸ linearIndependent_quadricComplexGrad hP.out hC z.2) v
      (by simpa [quadricComplexMap_eq_gen, quadricComplexGrad_eq_gen] using hv))
    (by rw [Module.finrank_prod]; exact finrank_complex_add P hC)
@[simp] lemma quadricComplexSplitEquiv_apply [Fintype F] [Fintype ι] (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] (C : Matrix ι F ℝ) (hC : IsGaleMatrix P C)
    (z : P.QuadricComplexMomentAngle) (ξ : TangentSpace (𝓡 (Fintype.card F + n)) z)
    (v : ι → ℝ) :
    quadricComplexSplitEquiv P C hC z (ξ, v) =
      mvfderiv (𝓡 (Fintype.card F + n))
        (fun w : P.QuadricComplexMomentAngle ↦ (w.1 : F → ℂ)) z ξ +
        ∑ k : ι, v k • quadricComplexGrad C z.1 k := by
  change mvfderiv (𝓡 (Fintype.card F + n)) (quadricComplexSmoothEmbedding P) z ξ +
      ∑ k : ι, v k • quadricComplexGrad C z.1 k = _
  rw [coe_quadricComplexSmoothEmbedding]

private noncomputable def circleActionCLM [Fintype F] (t : F → Circle) : (F → ℂ) →L[ℝ] (F → ℂ) :=
  ({ toFun := circleAction t, map_add' := fun _ _ ↦ by ext f; simp [mul_add]
     map_smul' := fun _ _ ↦ by ext f; simp [Complex.real_smul]; ring } :
    (F → ℂ) →ₗ[ℝ] (F → ℂ)).toContinuousLinearMap
private lemma circleActionCLM_comm [Fintype F] (P : GeomHPolytope F n)
    [Fact P.IsCompactSimpleHPolytope] (t : F → Circle) :
    ((circleActionCLM t : (F → ℂ) → (F → ℂ)) ∘ quadricComplexSmoothEmbedding P) =
      quadricComplexSmoothEmbedding P ∘ (fun w : P.QuadricComplexMomentAngle ↦ t • w) :=
  funext fun z ↦ by
    simp only [Function.comp_apply, quadricComplexSmoothEmbedding_apply]
    dsimp [circleActionCLM]; exact (val_smul_quadricComplex P t z).symm

/-- `(F → Circle)`-equivariance of `quadricComplexSplitEquiv`. -/
theorem quadricComplexSplitEquiv_equivariant [Fintype F] [Fintype ι] (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] (C : Matrix ι F ℝ) (hC : IsGaleMatrix P C)
    (t : F → Circle) (z : P.QuadricComplexMomentAngle)
    (ξ : TangentSpace (𝓡 (Fintype.card F + n)) z) (v : ι → ℝ) :
    quadricComplexSplitEquiv P C hC (t • z)
        (mfderiv (𝓡 (Fintype.card F + n)) (𝓡 (Fintype.card F + n))
          (fun w : P.QuadricComplexMomentAngle ↦ t • w) z ξ, v) =
      circleAction t (quadricComplexSplitEquiv P C hC z (ξ, v)) := by
  have hcomp := mvfderiv_comp_clm_eq (quadricComplexSmoothEmbedding P) (fun w ↦ t • w)
    (GeomHPolytope.contMDiff_smul_quadricComplex P t) (circleActionCLM t)
    (fun w ↦ (congrFun (circleActionCLM_comm P t) w).symm) z ξ
  rw [coe_quadricComplexSmoothEmbedding] at hcomp
  rw [quadricComplexSplitEquiv_apply, quadricComplexSplitEquiv_apply, hcomp]; ext f
  simp only [circleActionCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, circleAction_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    Complex.real_smul, quadricComplexGrad_apply, GeomHPolytope.smul_quadricComplex_val]
  rw [mul_add, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring

theorem isCompl_tangent_normal_quadricComplex [Fintype F] [Fintype ι] (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] (C : Matrix ι F ℝ) (hC : IsGaleMatrix P C)
    (z : P.QuadricComplexMomentAngle) :
    IsCompl (LinearMap.range (mvfderiv (𝓡 (Fintype.card F + n))
          (fun w : P.QuadricComplexMomentAngle ↦ (w.1 : F → ℂ)) z).toLinearMap)
      (Submodule.span ℝ (Set.range (quadricComplexGrad C z.1))) :=
  isCompl_of_splitFun _ (quadricComplexGrad C z.1) (quadricComplexSplitEquiv P C hC z)
    (quadricComplexSplitEquiv_apply P C hC z)

/-- `(F → ℤˣ)`-action on the intrinsic normal bundle of `P.QuadricRealMomentAngle ↪ (F → ℝ)`. -/
def quadricRealNormalBundleAction [Fintype F] (P : GeomHPolytope F n)
    [Fact P.IsCompactSimpleHPolytope] (ε : F → ℤˣ)
    (p : TotalSpace (ι → ℝ) (fun u : P.QuadricRealMomentAngle ↦
      (quadricRealSmoothEmbedding P).NormalSpace u (WithTop.coe_ne_zero.mpr ENat.top_ne_zero))) :
    TotalSpace (ι → ℝ) (fun u : P.QuadricRealMomentAngle ↦
      (quadricRealSmoothEmbedding P).NormalSpace u (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)) :=
  (quadricRealSmoothEmbedding P).normalBundleMap (quadricRealSmoothEmbedding P)
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
    (signActionCLM_comm P ε) p

/-- Global `(F → ℤˣ)`-equivariant vector-bundle trivialisation of the normal bundle of
`P.QuadricRealMomentAngle ↪ (F → ℝ)` (`[BP15, Thm. 6.1.5]`). -/
def quadricRealNormalBundleTriv [Fintype F] [Fintype ι] (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] (C : Matrix ι F ℝ) (hC : IsGaleMatrix P C) :
    Trivialization (ι → ℝ) (π (ι → ℝ) (fun u : P.QuadricRealMomentAngle ↦
      (quadricRealSmoothEmbedding P).NormalSpace u
        (WithTop.coe_ne_zero.mpr ENat.top_ne_zero))) := by
  classical
  have hli (u : P.QuadricRealMomentAngle) : LinearIndependent ℝ (quadricGradGen C u.1) :=
    quadricRealGrad_eq_gen C u.1 ▸ linearIndependent_quadricRealGrad hP.out hC u.2
  refine levelNormalBundleTriv (quadricRealSmoothEmbedding P) (quadricRealMap P C)
    (contDiff_quadricRealMap P C) (fun u ↦ by simpa using quadricRealMap_eq_zero hC u)
    (fun u ↦ by simpa using isRegularPoint_quadricRealMap hP.out hC u.2) (finrank_real_add P hC)
    (fun u v ↦ quadricRightInvGen C u.1 v)
    (continuous_quadricRightInvGen C Subtype.val continuous_subtype_val fun u ↦
      det_quadricGramGen_ne_zero C (hli u))
    (fun u v ↦ by
      rw [quadricRealSmoothEmbedding_apply, quadricRealMap_eq_gen]
      exact fderiv_quadricMapGen_rightInv P C (hli u) v)
@[simp] lemma quadricRealNormalBundleTriv_baseSet [Fintype F] [Fintype ι] (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] (C : Matrix ι F ℝ) (hC : IsGaleMatrix P C) :
    (quadricRealNormalBundleTriv P C hC).baseSet = Set.univ := by rfl
instance instIsLinearQuadricRealNormalBundleTriv [Fintype F] [Fintype ι] (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] (C : Matrix ι F ℝ) (hC : IsGaleMatrix P C) :
    (quadricRealNormalBundleTriv P C hC).IsLinear ℝ := by
  classical
  dsimp only [quadricRealNormalBundleTriv]; exact levelNormalBundleTriv_isLinear
theorem quadricRealNormalBundleTriv_equivariant [Fintype F] [Fintype ι] (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] (C : Matrix ι F ℝ) (hC : IsGaleMatrix P C)
    (ε : F → ℤˣ) (p : TotalSpace (ι → ℝ) (fun u : P.QuadricRealMomentAngle ↦
      (quadricRealSmoothEmbedding P).NormalSpace u
        (WithTop.coe_ne_zero.mpr ENat.top_ne_zero))) :
    quadricRealNormalBundleTriv P C hC (quadricRealNormalBundleAction P ε p) =
      (ε • (quadricRealNormalBundleTriv P C hC p).1,
        (quadricRealNormalBundleTriv P C hC p).2) := by
  classical
  dsimp only [quadricRealNormalBundleTriv, quadricRealNormalBundleAction]
  exact levelNormalBundleTriv_equivariant p (funext fun x ↦ quadricRealMap_signAction P C ε x)

/-- `(F → Circle)`-action on the intrinsic normal bundle of
`P.QuadricComplexMomentAngle ↪ (F → ℂ)`. -/
def quadricComplexNormalBundleAction [Fintype F] (P : GeomHPolytope F n)
    [Fact P.IsCompactSimpleHPolytope] (t : F → Circle)
    (p : TotalSpace (ι → ℝ) (fun z : P.QuadricComplexMomentAngle ↦
      (quadricComplexSmoothEmbedding P).NormalSpace z
        (WithTop.coe_ne_zero.mpr ENat.top_ne_zero))) :
    TotalSpace (ι → ℝ) (fun z : P.QuadricComplexMomentAngle ↦
      (quadricComplexSmoothEmbedding P).NormalSpace z
        (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)) :=
  (quadricComplexSmoothEmbedding P).normalBundleMap (quadricComplexSmoothEmbedding P)
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
    (circleActionCLM_comm P t) p

/-- Global `(F → Circle)`-equivariant vector-bundle trivialisation of the normal bundle of
`P.QuadricComplexMomentAngle ↪ (F → ℂ)` (`[BP15, Thm. 6.1.5]`). -/
def quadricComplexNormalBundleTriv [Fintype F] [Fintype ι] (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] (C : Matrix ι F ℝ) (hC : IsGaleMatrix P C) :
    Trivialization (ι → ℝ) (π (ι → ℝ) (fun z : P.QuadricComplexMomentAngle ↦
      (quadricComplexSmoothEmbedding P).NormalSpace z
        (WithTop.coe_ne_zero.mpr ENat.top_ne_zero))) := by
  classical
  have hli (z : P.QuadricComplexMomentAngle) : LinearIndependent ℝ (quadricGradGen C z.1) :=
    quadricComplexGrad_eq_gen C z.1 ▸ linearIndependent_quadricComplexGrad hP.out hC z.2
  refine levelNormalBundleTriv (quadricComplexSmoothEmbedding P) (quadricComplexMap P C)
    (contDiff_quadricComplexMap P C) (fun z ↦ by simpa using quadricComplexMap_eq_zero hC z)
    (fun z ↦ by simpa using isRegularPoint_quadricComplexMap hP.out hC z.2)
    (finrank_complex_add P hC) (fun z v ↦ quadricRightInvGen C z.1 v)
    (continuous_quadricRightInvGen C Subtype.val continuous_subtype_val fun z ↦
      det_quadricGramGen_ne_zero C (hli z))
    (fun z v ↦ by
      rw [quadricComplexSmoothEmbedding_apply]
      exact fderiv_quadricMapGen_rightInv P C (hli z) v)
@[simp] lemma quadricComplexNormalBundleTriv_baseSet [Fintype F] [Fintype ι]
    (P : GeomHPolytope F n) [hP : Fact P.IsCompactSimpleHPolytope] (C : Matrix ι F ℝ)
    (hC : IsGaleMatrix P C) :
    (quadricComplexNormalBundleTriv P C hC).baseSet = Set.univ := by rfl
instance instIsLinearQuadricComplexNormalBundleTriv [Fintype F] [Fintype ι]
    (P : GeomHPolytope F n) [hP : Fact P.IsCompactSimpleHPolytope] (C : Matrix ι F ℝ)
    (hC : IsGaleMatrix P C) :
    (quadricComplexNormalBundleTriv P C hC).IsLinear ℝ := by
  classical
  dsimp only [quadricComplexNormalBundleTriv]; exact levelNormalBundleTriv_isLinear
theorem quadricComplexNormalBundleTriv_equivariant [Fintype F] [Fintype ι]
    (P : GeomHPolytope F n) [hP : Fact P.IsCompactSimpleHPolytope] (C : Matrix ι F ℝ)
    (hC : IsGaleMatrix P C) (t : F → Circle)
    (p : TotalSpace (ι → ℝ) (fun z : P.QuadricComplexMomentAngle ↦
      (quadricComplexSmoothEmbedding P).NormalSpace z
        (WithTop.coe_ne_zero.mpr ENat.top_ne_zero))) :
    quadricComplexNormalBundleTriv P C hC (quadricComplexNormalBundleAction P t p) =
      (t • (quadricComplexNormalBundleTriv P C hC p).1,
        (quadricComplexNormalBundleTriv P C hC p).2) := by
  classical
  dsimp only [quadricComplexNormalBundleTriv, quadricComplexNormalBundleAction]
  exact levelNormalBundleTriv_equivariant p (funext fun x ↦ quadricComplexMap_circleAction P C t x)

end Theorem24
end Papers.arxiv_2503_00446
