module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arian L. von Blanckenburg, Domenico
   Giulini, Philip K. Schwartz, "The trace-free Einstein tensor is not variational for the
   metric as field variable", arXiv:2509.02490 (v2), https://arxiv.org/abs/2509.02490v2, DOI:
   https://doi.org/10.1088/1361-6382/ae4709. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import PaperLib.Geometry.PseudoRiemannian.VolumeDensity
public import Papers.arxiv_2509_02490.SymmetricMatrix
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic

import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Intrinsic Einstein Tensor, Trace-Free Einstein Tensor, and Bianchi Divergence

Defines the Einstein tensor, trace-free Einstein tensor, densitised covariant and contravariant
trace-free Einstein tensors on pseudo-Riemannian manifolds, and proves trace-freeness, the
contracted second Bianchi divergence identity, vanishing in dimension `n ≤ 2`, and the
equivalence between the trace-free Einstein equations (with energy--momentum conservation on a
connected manifold) and the standard Einstein equations with a cosmological constant.

## Main declarations

* `einsteinTensor`, `traceFreeEinsteinTensor`, `densitisedTraceFreeEinsteinTensor`.
* `contravariantRicciTensor`, `contravariantTraceFreeEinsteinTensor`,
  `contravariantDensitisedTraceFreeEinsteinTensor`.
* `metricTrace_traceFreeEinsteinTensor`, `traceFreeEinsteinTensor_sub_einsteinTensor`,
  `traceFreeEinsteinTensor_comm`.
* `divBilin_einsteinTensor_eq_zero`, `divBilin_traceFreeEinsteinTensor_eq`,
  `traceFreeEinsteinTensor_eq_zero_of_finrank_eq_two`,
  `traceFreeEinsteinTensor_eq_zero_of_finrank_le_two`.
* `traceFreeEinsteinEquation_of_einsteinEquation`,
  `exists_einsteinEquation_of_traceFreeEinsteinEquation`,
  `traceFreeEinsteinEquation_iff_exists_einsteinEquation`.

## Source correspondence

* `arXiv:2509.02490v2`, `trace-free_Einstein_not_variational.tex`, lines 139--206 and 378--381:
  covariant, densitised, and contravariant trace-free Einstein tensors, divergence identities,
  and the two-way equivalence between trace-free and standard Einstein equations up to a
  cosmological constant.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_02490

open Bundle CovariantDerivative FiberBundle Filter Manifold Module Set TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

section Tensors

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

local instance instContMDiffCovariantDerivativeLeviCivita
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
  g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative (le_refl ∞)

/-- The **Einstein tensor** `G = Ric - (R / 2) • g` of a smooth nondegenerate metric `g`. -/
def einsteinTensor (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (g.leviCivitaConnection.ricciTensor x).toContinuousBilinearMap -
    (g.scalarCurvature g.leviCivitaConnection x / 2) • g x

theorem einsteinTensor_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    einsteinTensor g x = (g.leviCivitaConnection.ricciTensor x).toContinuousBilinearMap -
      (g.scalarCurvature g.leviCivitaConnection x / 2) • g x := by rfl

@[simp] theorem einsteinTensor_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (u v : TangentSpace I x) :
    einsteinTensor g x u v = g.leviCivitaConnection.ricciTensor x u v -
      (g.scalarCurvature g.leviCivitaConnection x / 2) * g x u v := by rfl

/-- The **trace-free Einstein tensor** `G^{tf} = Ric - (R / n) • g`, where `n = finrank ℝ E`. -/
def traceFreeEinsteinTensor (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (g.leviCivitaConnection.ricciTensor x).toContinuousBilinearMap -
    (g.scalarCurvature g.leviCivitaConnection x / (Module.finrank ℝ E : ℝ)) • g x

theorem traceFreeEinsteinTensor_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    traceFreeEinsteinTensor g x = (g.leviCivitaConnection.ricciTensor x).toContinuousBilinearMap -
      (g.scalarCurvature g.leviCivitaConnection x / (Module.finrank ℝ E : ℝ)) • g x := by rfl

@[simp] theorem traceFreeEinsteinTensor_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) (u v : TangentSpace I x) :
    traceFreeEinsteinTensor g x u v = g.leviCivitaConnection.ricciTensor x u v -
      (g.scalarCurvature g.leviCivitaConnection x / (Module.finrank ℝ E : ℝ)) * g x u v := by rfl

/-- The metric trace of `traceFreeEinsteinTensor` vanishes in positive dimension. -/
theorem metricTrace_traceFreeEinsteinTensor
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) (hn : 0 < Module.finrank ℝ E) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x)
      (traceFreeEinsteinTensor g x).toBilinForm = 0 := by
  have hbil : (traceFreeEinsteinTensor g x).toBilinForm = g.leviCivitaConnection.ricciTensor x -
      (g.scalarCurvature g.leviCivitaConnection x / (Module.finrank ℝ E : ℝ)) •
        (g x).toBilinForm := by ext u v; simp [traceFreeEinsteinTensor_apply]
  have hdim : (Module.finrank ℝ (TangentSpace I x) : ℝ) = (Module.finrank ℝ E : ℝ) := by
    rw [(VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) x).toLinearEquiv.finrank_eq]
  rw [hbil, LinearMap.BilinForm.metricTrace_sub, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_self, ← g.scalarCurvature_def, hdim,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'), sub_self]

/-- Difference between the trace-free Einstein tensor and the Einstein tensor. -/
theorem traceFreeEinsteinTensor_sub_einsteinTensor
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) (u v : TangentSpace I x) :
    traceFreeEinsteinTensor g x u v - einsteinTensor g x u v =
      (((Module.finrank ℝ E : ℝ) - 2) / (2 * (Module.finrank ℝ E : ℝ))) *
        (g.scalarCurvature g.leviCivitaConnection x * g x u v) := by
  by_cases hn : (Module.finrank ℝ E : ℝ) = 0
  · have hsub : Subsingleton E := Module.finrank_zero_iff.mp (Nat.cast_eq_zero.mp hn)
    have hu : u = 0 := (VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) x).injective
      (Subsingleton.elim _ _)
    subst hu; simp
  · simp only [traceFreeEinsteinTensor_apply, einsteinTensor_apply]; field_simp [hn]; ring

/-- The **densitised trace-free Einstein tensor** `\tilde{G}^{tf} = √|det G| G^{tf}` in the chart
frame centred at `x₀`. -/
def densitisedTraceFreeEinsteinTensor (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x₀ x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  g.chartVolumeDensity x₀ x • traceFreeEinsteinTensor g x

theorem densitisedTraceFreeEinsteinTensor_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x₀ x : M) :
    densitisedTraceFreeEinsteinTensor g x₀ x =
      g.chartVolumeDensity x₀ x • traceFreeEinsteinTensor g x := by rfl

@[simp] theorem densitisedTraceFreeEinsteinTensor_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x₀ x : M) (u v : TangentSpace I x) :
    densitisedTraceFreeEinsteinTensor g x₀ x u v =
      g.chartVolumeDensity x₀ x * traceFreeEinsteinTensor g x u v := by rfl

/-- The **contravariant Ricci tensor** `R^{μν} = Ric(g♯ α, g♯ β)`. -/
def contravariantRicciTensor (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    StrongDual ℝ (TangentSpace I x) →L[ℝ] StrongDual ℝ (TangentSpace I x) →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ (fun α β : StrongDual ℝ (TangentSpace I x) ↦
      g.leviCivitaConnection.ricciTensor x (g.sharp x α.toLinearMap) (g.sharp x β.toLinearMap))
    (fun _ _ _ ↦ by simp only [ContinuousLinearMap.toLinearMap_add, map_add, LinearMap.add_apply])
    (fun _ _ _ ↦ by
      simp only [ContinuousLinearMap.toLinearMap_smul, map_smul, LinearMap.smul_apply,
        smul_eq_mul])
    (fun _ _ _ ↦ by simp only [ContinuousLinearMap.toLinearMap_add, map_add])
    (fun _ _ _ ↦ by simp only [ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul])
    ).toContinuousBilinearMap

theorem contravariantRicciTensor_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    contravariantRicciTensor g x =
      (LinearMap.mk₂ ℝ (fun α β : StrongDual ℝ (TangentSpace I x) ↦
          g.leviCivitaConnection.ricciTensor x (g.sharp x α.toLinearMap)
            (g.sharp x β.toLinearMap))
        (fun _ _ _ ↦ by
          simp only [ContinuousLinearMap.toLinearMap_add, map_add, LinearMap.add_apply])
        (fun _ _ _ ↦ by
          simp only [ContinuousLinearMap.toLinearMap_smul, map_smul, LinearMap.smul_apply,
            smul_eq_mul])
        (fun _ _ _ ↦ by simp only [ContinuousLinearMap.toLinearMap_add, map_add])
        (fun _ _ _ ↦ by simp only [ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul])
        ).toContinuousBilinearMap := by rfl

@[simp] theorem contravariantRicciTensor_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (α β : StrongDual ℝ (TangentSpace I x)) :
    contravariantRicciTensor g x α β =
      g.leviCivitaConnection.ricciTensor x (g.sharp x α.toLinearMap)
        (g.sharp x β.toLinearMap) := by rfl

/-- The **contravariant trace-free Einstein tensor** `G^{tf μν} = R^{μν} - (R / n) g^{μν}`. -/
def contravariantTraceFreeEinsteinTensor (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) : StrongDual ℝ (TangentSpace I x) →L[ℝ] StrongDual ℝ (TangentSpace I x) →L[ℝ] ℝ :=
  contravariantRicciTensor g x -
    (g.scalarCurvature g.leviCivitaConnection x / (Module.finrank ℝ E : ℝ)) • inverseMetric g x

theorem contravariantTraceFreeEinsteinTensor_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    contravariantTraceFreeEinsteinTensor g x = contravariantRicciTensor g x -
      (g.scalarCurvature g.leviCivitaConnection x / (Module.finrank ℝ E : ℝ)) •
        inverseMetric g x := by rfl

@[simp] theorem contravariantTraceFreeEinsteinTensor_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (α β : StrongDual ℝ (TangentSpace I x)) :
    contravariantTraceFreeEinsteinTensor g x α β = contravariantRicciTensor g x α β -
      (g.scalarCurvature g.leviCivitaConnection x / (Module.finrank ℝ E : ℝ)) *
        inverseMetric g x α β := by rfl

/-- The **contravariant densitised trace-free Einstein tensor**
`\tilde{G}^{tf μν} = √|det G| G^{tf μν}`. -/
def contravariantDensitisedTraceFreeEinsteinTensor
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x₀ x : M) :
    StrongDual ℝ (TangentSpace I x) →L[ℝ] StrongDual ℝ (TangentSpace I x) →L[ℝ] ℝ :=
  g.chartVolumeDensity x₀ x • contravariantTraceFreeEinsteinTensor g x

theorem contravariantDensitisedTraceFreeEinsteinTensor_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x₀ x : M) :
    contravariantDensitisedTraceFreeEinsteinTensor g x₀ x =
      g.chartVolumeDensity x₀ x • contravariantTraceFreeEinsteinTensor g x := by rfl

@[simp] theorem contravariantDensitisedTraceFreeEinsteinTensor_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x₀ x : M)
    (α β : StrongDual ℝ (TangentSpace I x)) :
    contravariantDensitisedTraceFreeEinsteinTensor g x₀ x α β =
      g.chartVolumeDensity x₀ x * contravariantTraceFreeEinsteinTensor g x α β := by rfl

/-- The trace-free Einstein tensor is symmetric. -/
theorem traceFreeEinsteinTensor_comm
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) (u v : TangentSpace I x) :
    traceFreeEinsteinTensor g x u v = traceFreeEinsteinTensor g x v u := by
  simp only [traceFreeEinsteinTensor_apply,
    g.isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm x u v, g.apply_comm x u v]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Existence of a pseudo-orthonormal basis for any symmetric nondegenerate bilinear form on a
finite-dimensional real vector space. -/
theorem exists_pseudoOrthonormalBasis {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (B : LinearMap.BilinForm ℝ V) (hB : B.IsSymm)
    (hnd : B.Nondegenerate) :
    ∃ (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V) (ε : Fin (Module.finrank ℝ V) → ℝ),
      (∀ i, ε i ^ 2 = 1) ∧ ∀ i j, B (b i) (b j) = if i = j then ε i else 0 := by
  classical
  obtain ⟨v, hv⟩ :=
    LinearMap.BilinForm.exists_orthogonal_basis (LinearMap.BilinForm.isSymm_iff.mp hB)
  have hvv := LinearMap.BilinForm.iIsOrtho.not_isOrtho_basis_self_of_nondegenerate hv hnd
  let s (i) := Real.sqrt |B (v i) (v i)|
  have hs0 (i) : s i ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr (hvv i))).ne'
  let b := v.isUnitSMul (w := fun i ↦ (s i)⁻¹) fun i ↦ (inv_ne_zero (hs0 i)).isUnit
  let ε (i) : ℝ := if 0 < B (v i) (v i) then 1 else -1
  refine ⟨b, ε, fun i ↦ by dsimp [ε]; split_ifs <;> norm_num, fun i j ↦ ?_⟩
  rcases eq_or_ne i j with rfl | hij
  · simp only [b, Module.Basis.isUnitSMul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      ↓reduceIte, s, ε]
    rcases lt_or_gt_of_ne (hvv i) with hneg | hpos
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneg.not_gt, abs_of_neg hneg]
      have hsq : Real.sqrt (-B (v i) (v i)) ^ 2 = -B (v i) (v i) := Real.sq_sqrt (by linarith)
      rw [show (Real.sqrt (-B (v i) (v i)))⁻¹ *
          ((Real.sqrt (-B (v i) (v i)))⁻¹ * B (v i) (v i)) =
          B (v i) (v i) / (Real.sqrt (-B (v i) (v i))) ^ 2 by ring, hsq]
      field_simp [hneg.ne]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h, abs_of_pos hpos]
      have hsq : Real.sqrt (B (v i) (v i)) ^ 2 = B (v i) (v i) := Real.sq_sqrt hpos.le
      rw [show (Real.sqrt (B (v i) (v i)))⁻¹ * ((Real.sqrt (B (v i) (v i)))⁻¹ * B (v i) (v i)) =
          B (v i) (v i) / (Real.sqrt (B (v i) (v i))) ^ 2 by ring, hsq]
      field_simp [hpos.ne']
  · simp [b, Module.Basis.isUnitSMul_apply, LinearMap.BilinForm.iIsOrtho_def.mp hv i j hij, hij]

private theorem apply_derivCurvatureTensor_swap_pairs
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (d u v w z : TangentSpace I x) :
    g x (g.leviCivitaConnection.derivCurvatureTensor g.leviCivitaConnection x d u v w) z =
      g x (g.leviCivitaConnection.derivCurvatureTensor g.leviCivitaConnection x d w z u) v := by
  set cov := g.leviCivitaConnection
  have hcov := g.isLeviCivitaConnection_leviCivitaConnection
  obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  obtain ⟨Z, hZ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ z
  have hpair (A B C D : Π y : M, TangentSpace I y) (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B))
      (hC : CMDiff ∞ (T% C)) (hD : CMDiff ∞ (T% D)) :
      g x (cov.derivCurvatureTensor cov x d (A x) (B x) (C x)) (D x) =
        mvfderiv I (fun y ↦ g y (cov.curvatureTensor y (A y) (B y) (C y)) (D y)) x d -
          g x (cov.curvatureTensor x (cov A x d) (B x) (C x)) (D x) -
          g x (cov.curvatureTensor x (A x) (cov B x d) (C x)) (D x) -
          g x (cov.curvatureTensor x (A x) (B x) (cov C x d)) (D x) -
          g x (cov.curvatureTensor x (A x) (B x) (C x)) (cov D x d) := by
    have hd := hcov.isMetricCompatible.mvfderiv_eq
      ((cov.contMDiff_curvatureOperator hA hB hC).mdifferentiableAt (by simp))
      (hD.mdifferentiableAt (by simp)) d
    rw [cov.derivCurvatureTensor_apply cov x d hA hB hC,
      show (fun y ↦ g y (cov.curvatureTensor y (A y) (B y) (C y)) (D y)) =
        fun y ↦ g y (cov.curvatureOperator A B C y) (D y) from
        funext fun y ↦ by rw [cov.curvatureTensor_apply y hA hB hC],
      hd, ← cov.curvatureTensor_apply x hA hB hC]; simp only [map_sub, sub_apply]; ring
  have hs := hcov.apply_curvatureTensor_swap_pairs
  rw [hpair U V W Z hU hV hW hZ, hpair W Z U V hW hZ hU hV,
    show (fun y ↦ g y (cov.curvatureTensor y (U y) (V y) (W y)) (Z y)) =
      fun y ↦ g y (cov.curvatureTensor y (W y) (Z y) (U y)) (V y) from
      funext fun y ↦ hs y _ _ _ _,
    hs x (cov U x d), hs x (U x) (cov V x d), hs x (U x) (V x) (cov W x d),
    hs x (U x) (V x) (W x) (cov Z x d)]; ring

omit [T2Space M] in
private theorem contMDiffOn_localFrameCoeff_const (x : M)
    (e : Trivialization E (π E (TangentSpace I : M → Type _))) [MemTrivializationAtlas e]
    {ι : Type*} (b : Module.Basis ι ℝ E) (i : ι) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y
        ((e.localFrameCoeff I b i y).toContinuousLinearMap)) e.baseSet := by
  classical
  let := FiniteDimensional.fintypeBasisIndex b
  refine contMDiffOn_hom_of_localFrame (e := e) (e' := trivializationAt ℝ (Trivial M ℝ) x)
    b contMDiffOn_id (fun y hy ↦ ⟨hy, by simp [Trivial.eq_trivialization]⟩) fun j ↦ ?_
  have hcon : ContMDiff I (I.prod 𝓘(ℝ)) ∞
      (fun y ↦ TotalSpace.mk' ℝ (E := Trivial M ℝ) y (if i = j then (1 : ℝ) else 0)) := fun y ↦
    contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_id, by
      simpa [Trivial.fiberBundle_trivializationAt'] using
        (contMDiffAt_const (c := if i = j then (1 : ℝ) else 0))⟩
  exact hcon.contMDiffOn.congr fun y hy ↦ by congr 1; exact localFrameCoeff_localFrame b hy i j

private theorem contMDiffAt_scalarCurvature
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    ContMDiffAt I 𝓘(ℝ) ∞ (g.scalarCurvature g.leviCivitaConnection) x := by
  classical
  let cov := g.leviCivitaConnection
  let e := trivializationAt E (TangentSpace I) x; let b := Module.finBasis ℝ E
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  obtain ⟨F, hF, hFeq⟩ := Trivialization.exists_contMDiff_eventuallyEq_localFrame (I := I) e b hx
  let D (i) (y : M) := g.sharp y (e.localFrameCoeff I b i y)
  have hD (i) : ContMDiffAt I I.tangent ∞ (T% (D i)) x :=
    (g.contMDiffOn_sharp (le_refl ∞)
      (contMDiffOn_localFrameCoeff_const x e b i)).contMDiffAt (e.open_baseSet.mem_nhds hx)
  refine (contMDiffAt_finsetSum (t := Finset.univ) fun i _ ↦
    cov.contMDiffAt_ricciTensor_apply (hF i).contMDiffAt (hD i)).congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx, Filter.eventually_all.2 hFeq] with y hy hFy
  symm; rw [ContMDiffNondegenerateMetric.scalarCurvature_def,
    LinearMap.BilinForm.metricTrace_eq_sum_of_dual (g.symm y) (g.nondegenerate y)
      (cov.ricciTensor y) (e.basisAt b hy) (fun i ↦ D i y)]
  · exact Finset.sum_congr rfl fun i _ ↦ by rw [hFy i, e.localFrame_apply_of_mem_baseSet b hy]
  · intro i j; rw [ContinuousLinearMap.toBilinForm_apply,
      ← e.localFrame_apply_of_mem_baseSet b hy, g.apply_comm, g.apply_sharp_apply,
      localFrameCoeff_localFrame b hy]
    by_cases h : i = j <;> simp [h, eq_comm]

private theorem pseudoOrthonormal_repr {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : LinearMap.BilinForm ℝ V) (b : Module.Basis ι ℝ V) (ε : ι → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (hb : ∀ i j, B (b i) (b j) = if i = j then ε i else 0) (w : V) :
    w = ∑ k, (ε k * B w (b k)) • b k := by
  conv_lhs => rw [← b.sum_repr w]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
  conv_rhs => rw [← b.sum_repr w]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hb,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  calc b.repr w k = (ε k ^ 2) * b.repr w k := by rw [hε k, one_mul]
    _ = ε k * (b.repr w k * ε k) := by ring

private theorem mvfderiv_scalarCurvature_eq_sum_pseudoOrthonormal
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) (ε : ι → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (hb : ∀ i j, g x (b i) (b j) = if i = j then ε i else 0)
    (v : TangentSpace I x) :
    mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x v =
      ∑ i, ε i * g.leviCivitaConnection.derivRicciTensor x (b i) (b i) v := by
  classical
  set cov := g.leviCivitaConnection
  have hcov := g.isLeviCivitaConnection_leviCivitaConnection
  let e := trivializationAt E (TangentSpace I) x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  let b₀ := b.map (e.continuousLinearEquivAt ℝ x hx).toLinearEquiv
  let F (i) (y : M) := e.localFrame b₀ i y
  let D (i) (y : M) := g.sharp y (e.localFrameCoeff I b₀ i y)
  have hF (i) : MDiffAt (T% (F i)) x := ((e.contMDiffOn_localFrame_baseSet ∞ b₀ i).contMDiffAt
    (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  have hD (i) : MDiffAt (T% (D i)) x := ((g.contMDiffOn_sharp (le_refl ∞)
    (contMDiffOn_localFrameCoeff_const x e b₀ i)).contMDiffAt
    (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  have hdual_on (y : M) (hy : y ∈ e.baseSet) (i j : ι) :
      g y (F i y) (D j y) = if i = j then 1 else 0 := by
    rw [g.apply_comm, g.apply_sharp_apply, localFrameCoeff_localFrame b₀ hy]
    by_cases h : i = j <;> simp [h, eq_comm]
  have hscal_on : g.scalarCurvature cov =ᶠ[𝓝 x]
      fun y ↦ ∑ i, cov.ricciTensor y (F i y) (D i y) := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    rw [ContMDiffNondegenerateMetric.scalarCurvature_def,
      LinearMap.BilinForm.metricTrace_eq_sum_of_dual (g.symm y) (g.nondegenerate y)
        (cov.ricciTensor y) (e.basisAt b₀ hy) (fun i ↦ D i y) (fun i j ↦ by
          rw [← e.localFrame_apply_of_mem_baseSet b₀ hy]; exact hdual_on y hy i j)]
    simp_rw [← e.localFrame_apply_of_mem_baseSet b₀ hy]; rfl
  have hFx (i) : F i x = b i := by
    rw [show F i x = e.localFrame b₀ i x from rfl, e.localFrame_apply_of_mem_baseSet b₀ hx,
      TauCeti.Manifold.basisAt_apply, e.symmL_apply hx,
      ← e.continuousLinearEquivAt_symm_apply ℝ x hx]
    exact (e.continuousLinearEquivAt ℝ x hx).symm_apply_apply (b i)
  have hDx (i) : D i x = ε i • b i := by
    change g.sharp x (e.localFrameCoeff I b₀ i x) = ε i • b i
    rw [eq_comm, g.eq_sharp_iff]; intro w
    have hcoeff : e.localFrameCoeff I b₀ i x w = (b.repr w) i := by
      conv_lhs => rw [← b.sum_repr w]
      simp only [map_sum, map_smul, smul_eq_mul]
      simp_rw [← hFx, show ∀ j, F j x = e.localFrame b₀ j x from fun _ ↦ rfl,
        localFrameCoeff_localFrame b₀ hx]; simp [Finset.sum_ite_eq]
    have hgw : g x (b i) w = (b.repr w) i * ε i := by
      conv_lhs => rw [← b.sum_repr w]
      simp only [map_sum, map_smul, smul_eq_mul, hb, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hcoeff, map_smul, smul_apply, smul_eq_mul, hgw]
    calc ε i * ((b.repr w) i * ε i) = (ε i ^ 2) * (b.repr w) i := by ring
      _ = (b.repr w) i := by rw [hε i, one_mul]
  have hdual_deriv (i j : ι) :
      g x (cov (F i) x v) (D j x) + g x (F i x) (cov (D j) x v) = 0 := by
    have hm := hcov.isMetricCompatible.mvfderiv_eq (hF i) (hD j) v
    have hdual_ev : (fun y ↦ g y (F i y) (D j y)) =ᶠ[𝓝 x] fun _ ↦ if i = j then 1 else 0 :=
      eventually_of_mem (e.open_baseSet.mem_nhds hx) fun y hy ↦ hdual_on y hy i j
    rw [hdual_ev.mvfderiv_eq, mvfderiv_const, zero_apply] at hm; exact hm.symm
  have hcancel : ∑ i, (cov.ricciTensor x (cov (F i) x v) (D i x) +
      cov.ricciTensor x (F i x) (cov (D i) x v)) = 0 := by
    have hexp1 (i) : cov.ricciTensor x (F i x) (cov (D i) x v) =
        ∑ j, ε j * g x (cov (D i) x v) (b j) * cov.ricciTensor x (b i) (b j) := by
      conv_lhs => rw [hFx i, pseudoOrthonormal_repr (g x).toBilinForm b ε hε hb (cov (D i) x v)]
      simp only [map_sum, map_smul, ContinuousLinearMap.toBilinForm_apply, smul_eq_mul, mul_assoc]
    have hexp2 (j) : cov.ricciTensor x (cov (F j) x v) (D j x) =
        ∑ i, ε j * (ε i * g x (cov (F j) x v) (b i)) * cov.ricciTensor x (b i) (b j) := by
      conv_lhs => rw [hDx j, pseudoOrthonormal_repr (g x).toBilinForm b ε hε hb (cov (F j) x v)]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        ContinuousLinearMap.toBilinForm_apply, smul_eq_mul]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcov.ricciTensor_comm x]; ring
    simp only [Finset.sum_add_distrib, hexp1, hexp2]
    rw [Finset.sum_comm (f := fun j i ↦
        ε j * (ε i * g x (cov (F j) x v) (b i)) * cov.ricciTensor x (b i) (b j)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hd := hdual_deriv j i; rw [hFx j, hDx i, map_smul, smul_eq_mul] at hd
    calc ε j * (ε i * g x (cov (F j) x v) (b i)) * cov.ricciTensor x (b i) (b j) +
          ε j * g x (cov (D i) x v) (b j) * cov.ricciTensor x (b i) (b j)
        = ε j * (ε i * g x (cov (F j) x v) (b i) + g x (b j) (cov (D i) x v)) *
            cov.ricciTensor x (b i) (b j) := by rw [g.apply_comm x (b j) (cov (D i) x v)]; ring
      _ = 0 := by rw [hd, mul_zero, zero_mul]
  rw [hscal_on.mvfderiv_eq,
    TauCeti.mvfderiv_fun_sum fun i _ ↦ cov.mdifferentiableAt_ricciTensor_apply (hF i) (hD i),
    sum_apply]
  simp_rw [show ∀ i, mvfderiv I (fun y ↦ cov.ricciTensor y (F i y) (D i y)) x v =
      cov.derivRicciTensor x (F i x) (D i x) v + (cov.ricciTensor x (cov (F i) x v) (D i x) +
        cov.ricciTensor x (F i x) (cov (D i) x v)) from
    fun i ↦ by have ha := cov.derivRicciTensor_apply (hF i) (hD i) v; linarith]
  rw [Finset.sum_add_distrib, hcancel, add_zero]; dsimp only [cov]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hFx i, hDx i, map_smul, smul_apply, smul_eq_mul]

private theorem two_mul_divBilin_ricciTensor_eq
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) (v : TangentSpace I x) :
    2 * g.divBilin g.leviCivitaConnection
        (fun y ↦ (g.leviCivitaConnection.ricciTensor y).toContinuousBilinearMap) x v =
      mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x v := by
  set cov := g.leviCivitaConnection
  have hcov := g.isLeviCivitaConnection_leviCivitaConnection
  obtain ⟨b, ε, hε, hb⟩ :=
    exists_pseudoOrthonormalBasis (g x).toBilinForm (g.symm x) (g.nondegenerate x)
  have hb' : ∀ i j, (g x).toBilinForm (b i) (b j) = if i = j then ε i else 0 := hb
  have hderivRic (u w z : TangentSpace I x) : cov.derivRicciTensor x u w z =
      ∑ i, ε i * g x (cov.derivCurvatureTensor cov x z (b i) u w) (b i) := by
    rw [cov.derivRicciTensor_eq_trace x u w z,
      ← LinearMap.BilinForm.metricTrace_compLeft (g x).toBilinForm (g.nondegenerate x),
      LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal _ (g.nondegenerate x) _ b ε hε hb']
    rfl
  have hdiff (j : Fin (Module.finrank ℝ (TangentSpace I x))) :
      cov.derivRicciTensor x (b j) (b j) v - cov.derivRicciTensor x v (b j) (b j) =
        ∑ i, ε i * g x (cov.derivCurvatureTensor cov x (b i) (b j) v (b i)) (b j) := by
    rw [← cov.trace_derivCurvatureTensor_eq_sub hcov.torsion x v (b j) (b j),
      ← LinearMap.BilinForm.metricTrace_compLeft (g x).toBilinForm (g.nondegenerate x),
      LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal _ (g.nondegenerate x) _ b ε hε hb']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ε i * g x (cov.derivCurvatureTensor cov x (b i) v (b j) (b j)) (b i) =
      ε i * g x (cov.derivCurvatureTensor cov x (b i) (b j) v (b i)) (b j)
    rw [apply_derivCurvatureTensor_swap_pairs g x (b i) v (b j) (b j) (b i),
      cov.derivCurvatureTensor_antisymm cov x (b i) (b j), LinearMap.neg_apply, map_neg,
      neg_apply, apply_derivCurvatureTensor_swap_pairs g x (b i) (b i) (b j) v (b j),
      cov.derivCurvatureTensor_antisymm cov x (b i) v (b j), LinearMap.neg_apply, map_neg,
      neg_apply]; ring
  have hsym (j : Fin (Module.finrank ℝ (TangentSpace I x))) :
      cov.derivRicciTensor x v (b j) (b j) = cov.derivRicciTensor x (b j) v (b j) := by
    simp only [cov.derivRicciTensor_def]
    exact congrArg (fun L ↦ L (b j)) (cov.derivBilinearTensor_apply_comm
      (b := fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap)
      (fun y a c ↦ hcov.ricciTensor_comm y a c) v (b j))
  have hsub : mvfderiv I (g.scalarCurvature cov) x v -
      g.divBilin cov (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x v =
      g.divBilin cov (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x v := by
    rw [mvfderiv_scalarCurvature_eq_sum_pseudoOrthonormal g x b ε hε hb v,
      g.divBilin_eq_sum_pseudoOrthonormal cov _ x b ε hε hb v, ← Finset.sum_sub_distrib,
      show (∑ j, (ε j * cov.derivRicciTensor x (b j) (b j) v -
        ε j * cov.derivBilinearTensor (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x
          (b j) v (b j))) = ∑ j, ε j * (cov.derivRicciTensor x (b j) (b j) v -
          cov.derivRicciTensor x v (b j) (b j)) from
        Finset.sum_congr rfl fun j _ ↦ by rw [← cov.derivRicciTensor_def, hsym j]; ring]
    simp_rw [hdiff, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [show ∀ j,
        ε j * (ε i * g x (cov.derivCurvatureTensor cov x (b i) (b j) v (b i)) (b j)) =
          ε i * (ε j * g x (cov.derivCurvatureTensor cov x (b i) (b j) v (b i)) (b j)) from
      fun _ ↦ by ring, ← Finset.mul_sum, ← hderivRic v (b i) (b i), hsym i,
      cov.derivRicciTensor_def]
  dsimp only [cov] at hsub; linarith

private theorem divBilin_ricci_sub_smul_metric
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (c : ℝ) (x : M) (v : TangentSpace I x) :
    g.divBilin g.leviCivitaConnection
        (fun y ↦ (g.leviCivitaConnection.ricciTensor y).toContinuousBilinearMap -
          (c * g.scalarCurvature g.leviCivitaConnection y) • g y) x v =
      (2⁻¹ - c) * mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x v := by
  set cov := g.leviCivitaConnection; let f : M → ℝ := fun y ↦ c * g.scalarCurvature cov y
  have hf : ContMDiff I 𝓘(ℝ) ∞ f :=
    fun y ↦ contMDiffAt_const.mul (contMDiffAt_scalarCurvature g y)
  have hcov := g.isLeviCivitaConnection_leviCivitaConnection
  obtain ⟨b, ε, hε, hb⟩ :=
    exists_pseudoOrthonormalBasis (g x).toBilinForm (g.symm x) (g.nondegenerate x)
  have hB₁ : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap (σ y) (τ y)) x :=
    fun _ _ hσ hτ ↦ cov.mdifferentiableAt_ricciTensor_apply hσ hτ
  have hB₂ : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ (f y • g y) (σ y) (τ y)) x := fun _ _ hσ hτ ↦ by
    change MDiffAt (fun y ↦ f y * g y _ _) x
    exact (hf.mdifferentiable (by simp) x).mul (g.mdifferentiableAt_apply hσ hτ)
  have hBsub : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ ((cov.ricciTensor y).toContinuousBilinearMap - f y • g y) (σ y) (τ y)) x :=
    fun _ _ hσ hτ ↦ (hB₁ hσ hτ).sub (hB₂ hσ hτ)
  have hsub_div :
      g.divBilin cov (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap - f y • g y) x v =
        g.divBilin cov (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x v -
          g.divBilin cov (fun y ↦ f y • g y) x v := by
    simp only [g.divBilin_eq_sum_pseudoOrthonormal cov _ x b ε hε hb v, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hd₁ := mdifferentiableAt_extend I E (b i); have hd₂ := mdifferentiableAt_extend I E v
    rw [cov.derivBilinearTensor_apply_eq_extend hBsub,
      cov.derivBilinearTensor_apply_eq_extend hB₁, cov.derivBilinearTensor_apply_eq_extend hB₂,
      show (fun y ↦ ((cov.ricciTensor y).toContinuousBilinearMap - f y • g y)
          (extend E (b i) y) (extend E v y)) =
        fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap (extend E (b i) y) (extend E v y) -
          (f y • g y) (extend E (b i) y) (extend E v y) from rfl,
      mvfderiv_fun_sub (hB₁ hd₁ hd₂) (hB₂ hd₁ hd₂)]; simp only [sub_apply]; ring
  have hsmul_div : g.divBilin cov (fun y ↦ f y • g y) x v = mvfderiv I f x v := by
    have hderiv (u w z : TangentSpace I x) :
        cov.derivBilinearTensor (fun y ↦ f y • g y) x u w z = mvfderiv I f x z * g x u w := by
      obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
      obtain ⟨W, hW, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
      have hU' := hU.mdifferentiable (by simp) x; have hW' := hW.mdifferentiable (by simp) x
      rw [cov.derivBilinearTensor_apply hB₂ hU' hW' z,
        show (fun y ↦ (f y • g y) (U y) (W y)) = fun y ↦ f y * g y (U y) (W y) from rfl,
        mvfderiv_fun_mul (hf.mdifferentiable (by simp) x) (g.mdifferentiableAt_apply hU' hW')]
      simp only [add_apply, smul_apply, smul_eq_mul,
        hcov.isMetricCompatible.mvfderiv_eq hU' hW' z]; ring
    rw [g.divBilin_eq_sum_pseudoOrthonormal cov _ x b ε hε hb v]; simp_rw [hderiv]
    conv_rhs => rw [pseudoOrthonormal_repr (g x).toBilinForm b ε hε hb v]
    simp only [map_sum, map_smul, smul_eq_mul, ContinuousLinearMap.toBilinForm_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [g.apply_comm x (b i) v]; ring
  have hf_deriv : mvfderiv I f x v = c * mvfderiv I (g.scalarCurvature cov) x v := by
    rw [show f = fun y ↦ c • g.scalarCurvature cov y from rfl, TauCeti.mvfderiv_const_smul
      ((contMDiffAt_scalarCurvature g x).mdifferentiableAt (by simp)) c, smul_apply, smul_eq_mul]
  have h2 := two_mul_divBilin_ricciTensor_eq g x v; rw [hsub_div, hsmul_div, hf_deriv]; linarith

/-- **Contracted second Bianchi identity**: `div_g G = 0`. -/
theorem divBilin_einsteinTensor_eq_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    g.divBilin g.leviCivitaConnection (einsteinTensor g) x = 0 := by
  ext v; rw [show einsteinTensor g = fun y ↦
      (g.leviCivitaConnection.ricciTensor y).toContinuousBilinearMap -
        (2⁻¹ * g.scalarCurvature g.leviCivitaConnection y) • g y from by
      ext y u w; simp [einsteinTensor_apply, div_eq_inv_mul],
    divBilin_ricci_sub_smul_metric g 2⁻¹ x v, sub_self, zero_mul, LinearMap.zero_apply]

/-- **Covariant divergence of the trace-free Einstein tensor**:
`div_g G^{tf} = ((n - 2) / (2n)) dR`. -/
theorem divBilin_traceFreeEinsteinTensor_eq
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) (v : TangentSpace I x) :
    g.divBilin g.leviCivitaConnection (traceFreeEinsteinTensor g) x v =
      (((Module.finrank ℝ E : ℝ) - 2) / (2 * (Module.finrank ℝ E : ℝ))) *
        mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x v := by
  let nR : ℝ := (Module.finrank ℝ E : ℝ)
  rw [show traceFreeEinsteinTensor g = fun y ↦
      (g.leviCivitaConnection.ricciTensor y).toContinuousBilinearMap -
        (nR⁻¹ * g.scalarCurvature g.leviCivitaConnection y) • g y from by
      ext y u w; simp [traceFreeEinsteinTensor_apply, div_eq_inv_mul, nR],
    divBilin_ricci_sub_smul_metric g nR⁻¹ x v]
  by_cases hn : nR = 0
  · have hsub : Subsingleton E := Module.finrank_zero_iff.mp (Nat.cast_eq_zero.mp hn)
    have hv : v = 0 := (VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) x).injective
      (Subsingleton.elim _ _)
    subst hv; rw [map_zero]; ring
  · congr 1; field_simp [nR, hn]; ring

/-- In dimension `2`, `traceFreeEinsteinTensor g x = 0` for every `g` and `x`. -/
theorem traceFreeEinsteinTensor_eq_zero_of_finrank_eq_two
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) (hdim : Module.finrank ℝ E = 2) :
    traceFreeEinsteinTensor g x = 0 := by
  let cov := g.leviCivitaConnection
  have hcov := g.isLeviCivitaConnection_leviCivitaConnection
  have hdim_tx : Module.finrank ℝ (TangentSpace I x) = 2 := by
    rw [(VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) x).toLinearEquiv.finrank_eq,
      hdim]
  obtain ⟨b₀, ε₀, hε₀, hb₀⟩ :=
    exists_pseudoOrthonormalBasis (g x).toBilinForm (g.symm x) (g.nondegenerate x)
  let e := finCongr hdim_tx; let b := b₀.reindex e; let ε (i) := ε₀ (e.symm i)
  have hε (i) : ε i ^ 2 = 1 := hε₀ (e.symm i)
  have hb (i j) : g x (b i) (b j) = if i = j then ε i else 0 := by
    simpa only [b, Module.Basis.reindex_apply, ContinuousLinearMap.toBilinForm_apply, ε,
      e.symm.injective.eq_iff] using hb₀ (e.symm i) (e.symm j)
  let Rm (u v w z : TangentSpace I x) : ℝ := g x (cov.curvatureTensor x u v w) z
  have hlast (u v w z : TangentSpace I x) : Rm u v w z = -Rm u v z w := by
    simpa [Rm, g.apply_comm x] using hcov.apply_curvatureTensor_eq_neg x u v w z
  let K : ℝ := Rm (b 0) (b 1) (b 1) (b 0)
  have hR00 : cov.ricciTensor x (b 0) (b 0) = ε 1 * K := by
    rw [g.ricciTensor_eq_sum_pseudoOrthonormal cov x b ε hε hb, Fin.sum_univ_two]
    change ε 0 * Rm (b 0) (b 0) (b 0) (b 0) + ε 1 * Rm (b 1) (b 0) (b 0) (b 1) = ε 1 * K
    rw [show Rm (b 0) (b 0) (b 0) (b 0) = 0 by simp [Rm],
      show Rm (b 1) (b 0) (b 0) (b 1) = -Rm (b 0) (b 1) (b 0) (b 1) by
        dsimp [Rm]; rw [cov.curvatureTensor_antisymm]; simp,
      hlast (b 0) (b 1) (b 0) (b 1)]; simp [K]
  have hR11 : cov.ricciTensor x (b 1) (b 1) = ε 0 * K := by
    rw [g.ricciTensor_eq_sum_pseudoOrthonormal cov x b ε hε hb, Fin.sum_univ_two]
    change ε 0 * Rm (b 0) (b 1) (b 1) (b 0) + ε 1 * Rm (b 1) (b 1) (b 1) (b 1) = ε 0 * K
    rw [show Rm (b 1) (b 1) (b 1) (b 1) = 0 by simp [Rm]]; simp [K]
  have hR01 : cov.ricciTensor x (b 0) (b 1) = 0 := by
    rw [g.ricciTensor_eq_sum_pseudoOrthonormal cov x b ε hε hb, Fin.sum_univ_two]
    change ε 0 * Rm (b 0) (b 0) (b 1) (b 0) + ε 1 * Rm (b 1) (b 0) (b 1) (b 1) = 0
    have hself : Rm (b 1) (b 0) (b 1) (b 1) = 0 := by
      have := hlast (b 1) (b 0) (b 1) (b 1); linarith
    rw [show Rm (b 0) (b 0) (b 1) (b 0) = 0 by simp [Rm], hself]; simp
  have hR10 : cov.ricciTensor x (b 1) (b 0) = 0 := by rw [hcov.ricciTensor_comm x, hR01]
  have hScal : g.scalarCurvature cov x = 2 * (ε 0 * ε 1 * K) := by
    rw [g.scalarCurvature_eq_sum_pseudoOrthonormal cov x b ε hε hb, Fin.sum_univ_two, hR00, hR11]
    ring
  have hbasis (i j : Fin 2) : traceFreeEinsteinTensor g x (b i) (b j) = 0 := by
    have h0sq : ε 0 * ε 0 = 1 := by simpa only [sq] using hε 0
    have h1sq : ε 1 * ε 1 = 1 := by simpa only [sq] using hε 1
    fin_cases i <;> fin_cases j <;>
      simp only [traceFreeEinsteinTensor_apply, hdim, Nat.cast_ofNat, hScal, hb, cov,
        Fin.zero_eta, Fin.mk_one, hR00, hR01, hR10, hR11, ↓reduceIte,
        Fin.reduceEq, mul_zero, sub_zero]
    · rw [show 2 * (ε 0 * ε 1 * K) / 2 * ε 0 = (ε 0 * ε 0) * (ε 1 * K) by ring, h0sq,
        one_mul, sub_self]
    · rw [show 2 * (ε 0 * ε 1 * K) / 2 * ε 1 = (ε 1 * ε 1) * (ε 0 * K) by ring, h1sq,
        one_mul, sub_self]
  ext u v; rw [zero_apply, zero_apply]; conv_lhs => rw [← b.sum_repr u, ← b.sum_repr v]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, hbasis, mul_zero,
    Finset.sum_const_zero]

/-- In dimension `n ≤ 2`, the trace-free Einstein tensor vanishes identically. -/
theorem traceFreeEinsteinTensor_eq_zero_of_finrank_le_two
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) (hdim : Module.finrank ℝ E ≤ 2) :
    traceFreeEinsteinTensor g x = 0 := by
  rcases Nat.lt_trichotomy (Module.finrank ℝ E) 2 with hlt | heq | hgt
  · have hRic := g.leviCivitaConnection.ricciTensor_eq_zero_of_finrank_le_one x
      (Nat.lt_succ_iff.mp hlt)
    have hScal : g.scalarCurvature g.leviCivitaConnection x = 0 := by
      rw [g.scalarCurvature_def, hRic, LinearMap.BilinForm.metricTrace_zero]
    ext u v; simp [traceFreeEinsteinTensor_apply, hRic, hScal]
  · exact traceFreeEinsteinTensor_eq_zero_of_finrank_eq_two g x heq
  · omega

omit [T2Space M] in
private theorem mdifferentiableAt_metricTrace
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M)
    (hT : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% σ) x → MDiffAt (T% τ) x → MDiffAt (fun y ↦ T y (σ y) (τ y)) x) :
    MDiffAt (fun y ↦ (g y).toBilinForm.metricTrace (g.nondegenerate y) (T y).toBilinForm) x := by
  classical
  let e := trivializationAt E (TangentSpace I) x
  let b := Module.finBasis ℝ E
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  let F (i) (y : M) := e.localFrame b i y
  let D (i) (y : M) := g.sharp y (e.localFrameCoeff I b i y)
  have hF (i) : MDiffAt (T% (F i)) x :=
    ((e.contMDiffOn_localFrame_baseSet ∞ b i).contMDiffAt
      (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  have hD (i) : MDiffAt (T% (D i)) x :=
    ((g.contMDiffOn_sharp (le_refl ∞)
      (contMDiffOn_localFrameCoeff_const x e b i)).contMDiffAt
      (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  have hsum : MDiffAt (fun y ↦ ∑ i, T y (F i y) (D i y)) x := by
    induction (Finset.univ : Finset (Fin (Module.finrank ℝ E))) using Finset.induction_on with
    | empty => simpa using (mdifferentiableAt_const (c := (0 : ℝ)))
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((hT (hF a) (hD a)).add ih).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  rw [LinearMap.BilinForm.metricTrace_eq_sum_of_dual (g.symm y) (g.nondegenerate y)
    (T y).toBilinForm (e.basisAt b hy) (fun i ↦ D i y)]
  · exact Finset.sum_congr rfl fun i _ ↦ by
      rw [ContinuousLinearMap.toBilinForm_apply, ← e.localFrame_apply_of_mem_baseSet b hy]
  · intro i j
    rw [ContinuousLinearMap.toBilinForm_apply, ← e.localFrame_apply_of_mem_baseSet b hy,
      g.apply_comm, g.apply_sharp_apply, localFrameCoeff_localFrame b hy]
    by_cases h : i = j <;> simp [h, eq_comm]

private theorem mdifferentiableAt_einsteinTensor_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    ⦃σ τ : Π y : M, TangentSpace I y⦄ (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) :
    MDiffAt (fun y ↦ einsteinTensor g y (σ y) (τ y)) x := by
  have hfun : (fun y ↦ einsteinTensor g y (σ y) (τ y)) =
      fun y ↦ g.leviCivitaConnection.ricciTensor y (σ y) (τ y) -
        (g.scalarCurvature g.leviCivitaConnection y * (2 : ℝ)⁻¹) * g y (σ y) (τ y) :=
    funext fun y ↦ by simp [einsteinTensor_apply, div_eq_mul_inv]
  rw [hfun]
  exact (g.leviCivitaConnection.mdifferentiableAt_ricciTensor_apply hσ hτ).sub
    ((((contMDiffAt_scalarCurvature g x).mdifferentiableAt (by simp)).mul
      mdifferentiableAt_const).mul (g.mdifferentiableAt_apply hσ hτ))

omit [T2Space M] in
private theorem divBilin_add
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (B₁ B₂ : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) (x : M)
    (hB₁ : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% σ) x → MDiffAt (T% τ) x → MDiffAt (fun y ↦ B₁ y (σ y) (τ y)) x)
    (hB₂ : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% σ) x → MDiffAt (T% τ) x → MDiffAt (fun y ↦ B₂ y (σ y) (τ y)) x)
    (v : TangentSpace I x) :
    g.divBilin cov (fun y ↦ B₁ y + B₂ y) x v =
      g.divBilin cov B₁ x v + g.divBilin cov B₂ x v := by
  obtain ⟨b, ε, hε, hb⟩ :=
    exists_pseudoOrthonormalBasis (g x).toBilinForm (g.symm x) (g.nondegenerate x)
  have hBadd : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ (B₁ y + B₂ y) (σ y) (τ y)) x :=
    fun _ _ hσ hτ ↦ (hB₁ hσ hτ).add (hB₂ hσ hτ)
  simp only [g.divBilin_eq_sum_pseudoOrthonormal cov _ x b ε hε hb v, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd₁ := mdifferentiableAt_extend I E (b i)
  have hd₂ := mdifferentiableAt_extend I E v
  rw [cov.derivBilinearTensor_apply_eq_extend hBadd,
    cov.derivBilinearTensor_apply_eq_extend hB₁, cov.derivBilinearTensor_apply_eq_extend hB₂,
    show (fun y ↦ (B₁ y + B₂ y) (extend E (b i) y) (extend E v y)) =
      fun y ↦ B₁ y (extend E (b i) y) (extend E v y) +
        B₂ y (extend E (b i) y) (extend E v y) from rfl,
    mvfderiv_fun_add (hB₁ hd₁ hd₂) (hB₂ hd₁ hd₂)]
  simp only [add_apply]; ring

omit [T2Space M] in
private theorem divBilin_const_smul
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (c : ℝ) (B : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) (x : M)
    (hB : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% σ) x → MDiffAt (T% τ) x → MDiffAt (fun y ↦ B y (σ y) (τ y)) x)
    (v : TangentSpace I x) :
    g.divBilin cov (fun y ↦ c • B y) x v = c * g.divBilin cov B x v := by
  obtain ⟨b, ε, hε, hb⟩ :=
    exists_pseudoOrthonormalBasis (g x).toBilinForm (g.symm x) (g.nondegenerate x)
  have hBc : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ (c • B y) (σ y) (τ y)) x :=
    fun _ _ hσ hτ ↦ mdifferentiableAt_const.mul (hB hσ hτ)
  simp only [g.divBilin_eq_sum_pseudoOrthonormal cov _ x b ε hε hb v, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd₁ := mdifferentiableAt_extend I E (b i)
  have hd₂ := mdifferentiableAt_extend I E v
  rw [cov.derivBilinearTensor_apply_eq_extend hBc, cov.derivBilinearTensor_apply_eq_extend hB,
    show (fun y ↦ (c • B y) (extend E (b i) y) (extend E v y)) =
      fun y ↦ c • B y (extend E (b i) y) (extend E v y) from rfl,
    TauCeti.mvfderiv_const_smul (hB hd₁ hd₂) c]
  simp only [smul_apply, smul_eq_mul]; ring

private theorem divBilin_smul_metric
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {f : M → ℝ} {x : M}
    (hf : MDiffAt f x) (v : TangentSpace I x) :
    g.divBilin g.leviCivitaConnection (fun y ↦ f y • g y) x v = mvfderiv I f x v := by
  set cov := g.leviCivitaConnection
  have hcov := g.isLeviCivitaConnection_leviCivitaConnection
  obtain ⟨b, ε, hε, hb⟩ :=
    exists_pseudoOrthonormalBasis (g x).toBilinForm (g.symm x) (g.nondegenerate x)
  have hB : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ (f y • g y) (σ y) (τ y)) x := fun _ _ hσ hτ ↦
    hf.mul (g.mdifferentiableAt_apply hσ hτ)
  have hderiv (u w z : TangentSpace I x) :
      cov.derivBilinearTensor (fun y ↦ f y • g y) x u w z = mvfderiv I f x z * g x u w := by
    obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
    obtain ⟨W, hW, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
    have hU' := hU.mdifferentiable (by simp) x
    have hW' := hW.mdifferentiable (by simp) x
    rw [cov.derivBilinearTensor_apply hB hU' hW' z,
      show (fun y ↦ (f y • g y) (U y) (W y)) = fun y ↦ f y * g y (U y) (W y) from rfl,
      mvfderiv_fun_mul hf (g.mdifferentiableAt_apply hU' hW')]
    simp only [add_apply, smul_apply, smul_eq_mul,
      hcov.isMetricCompatible.mvfderiv_eq hU' hW' z]; ring
  rw [g.divBilin_eq_sum_pseudoOrthonormal cov _ x b ε hε hb v]; simp_rw [hderiv]
  conv_rhs => rw [pseudoOrthonormal_repr (g x).toBilinForm b ε hε hb v]
  simp only [map_sum, map_smul, smul_eq_mul, ContinuousLinearMap.toBilinForm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [g.apply_comm x (b i) v]; ring

/-- **Standard Einstein equations imply the trace-free Einstein equations**: if
`G + Λ • g = κ • T` at `x`, then `G^{tf} = κ • (T - (tr_g T / n) • g)` at `x`. -/
theorem traceFreeEinsteinEquation_of_einsteinEquation
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) (κ Λ : ℝ)
    (T : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hEq : einsteinTensor g x + Λ • g x = κ • T) :
    traceFreeEinsteinTensor g x =
      κ • (T - ((g x).toBilinForm.metricTrace (g.nondegenerate x) T.toBilinForm /
        (Module.finrank ℝ E : ℝ)) • g x) := by
  by_cases hn : (Module.finrank ℝ E : ℝ) = 0
  · have hsub : Subsingleton E := Module.finrank_zero_iff.mp (Nat.cast_eq_zero.mp hn)
    ext u v
    have hu : u = 0 := (VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) x).injective
      (Subsingleton.elim _ _)
    subst hu; simp
  · have hdim : (Module.finrank ℝ (TangentSpace I x) : ℝ) = (Module.finrank ℝ E : ℝ) := by
      rw [(VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) x).toLinearEquiv.finrank_eq]
    have hbil_lhs : (einsteinTensor g x + Λ • g x).toBilinForm =
        g.leviCivitaConnection.ricciTensor x -
          (g.scalarCurvature g.leviCivitaConnection x / 2) • (g x).toBilinForm +
          Λ • (g x).toBilinForm := by
      ext u v; simp [einsteinTensor_apply]
    have hbil_rhs : (κ • T).toBilinForm = κ • T.toBilinForm := by ext u v; rfl
    have htr := congrArg (fun B ↦ (g x).toBilinForm.metricTrace (g.nondegenerate x)
      B.toBilinForm) hEq
    rw [hbil_lhs, hbil_rhs, LinearMap.BilinForm.metricTrace_add,
      LinearMap.BilinForm.metricTrace_sub, LinearMap.BilinForm.metricTrace_smul,
      LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smul,
      LinearMap.BilinForm.metricTrace_self, ← g.scalarCurvature_def, hdim] at htr
    ext u v
    have hEq_uv := congrArg (fun B ↦ B u v) hEq
    simp only [add_apply, smul_apply, sub_apply, smul_eq_mul,
      einsteinTensor_apply, traceFreeEinsteinTensor_apply] at hEq_uv ⊢
    have hdiv : κ * ((g x).toBilinForm.metricTrace (g.nondegenerate x) T.toBilinForm /
        (Module.finrank ℝ E : ℝ)) =
        g.scalarCurvature g.leviCivitaConnection x / (Module.finrank ℝ E : ℝ) -
          g.scalarCurvature g.leviCivitaConnection x / 2 + Λ := by
      rw [← mul_div_assoc, ← htr]; field_simp [hn]
    linear_combination hEq_uv + g x u v * hdiv

/-- **Trace-free Einstein equations with energy--momentum conservation imply the standard Einstein
equations with a cosmological constant**: on a preconnected manifold, if a differentiable
`(0, 2)`-tensor field `T` satisfies `div_g T = 0` and the trace-free Einstein equations
`G^{tf} = κ • (T - (tr_g T / n) • g)` everywhere, then there exists a constant `Λ : ℝ` such that
`G + Λ • g = κ • T` everywhere. -/
theorem exists_einsteinEquation_of_traceFreeEinsteinEquation [PreconnectedSpace M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (κ : ℝ)
    (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hT : ∀ (x : M) ⦃σ τ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% σ) x → MDiffAt (T% τ) x → MDiffAt (fun y ↦ T y (σ y) (τ y)) x)
    (hdivT : ∀ x : M, g.divBilin g.leviCivitaConnection T x = 0)
    (htf : ∀ x : M, traceFreeEinsteinTensor g x =
      κ • (T x - ((g x).toBilinForm.metricTrace (g.nondegenerate x) (T x).toBilinForm /
        (Module.finrank ℝ E : ℝ)) • g x)) :
    ∃ Λ : ℝ, ∀ x : M, einsteinTensor g x + Λ • g x = κ • T x := by
  let cov := g.leviCivitaConnection
  let nR : ℝ := (Module.finrank ℝ E : ℝ)
  let trT : M → ℝ := fun y ↦ (g y).toBilinForm.metricTrace (g.nondegenerate y) (T y).toBilinForm
  let f : M → ℝ := fun y ↦
    ((nR - 2) / (2 * nR)) * g.scalarCurvature cov y + (κ / nR) * trT y
  have hEq (x : M) : einsteinTensor g x + f x • g x = κ • T x := by
    ext u v
    have hsub := traceFreeEinsteinTensor_sub_einsteinTensor g x u v
    have htfx := congrArg (fun B ↦ B u v) (htf x)
    simp only [add_apply, smul_apply, sub_apply, smul_eq_mul] at htfx ⊢
    change einsteinTensor g x u v +
        (((nR - 2) / (2 * nR)) * g.scalarCurvature cov x + (κ / nR) * trT x) * g x u v =
      κ * T x u v
    have hsub' : traceFreeEinsteinTensor g x u v - einsteinTensor g x u v =
        ((nR - 2) / (2 * nR)) * (g.scalarCurvature cov x * g x u v) := hsub
    have htfx' : traceFreeEinsteinTensor g x u v = κ * (T x u v - trT x / nR * g x u v) := htfx
    linear_combination -hsub' + htfx'
  have hf : MDifferentiable I 𝓘(ℝ) f := fun x ↦
    (mdifferentiableAt_const.mul
      ((contMDiffAt_scalarCurvature g x).mdifferentiableAt (by simp))).add
      (mdifferentiableAt_const.mul (mdifferentiableAt_metricTrace g T x (hT x)))
  have hmvf (x : M) : mvfderiv I f x = 0 := by
    ext v
    have hfun : (fun y ↦ einsteinTensor g y + f y • g y) = fun y ↦ κ • T y := funext hEq
    have hdiv := congrArg (fun B ↦ g.divBilin cov B x v) hfun
    rw [divBilin_add g cov _ _ x (mdifferentiableAt_einsteinTensor_apply g x)
        (fun _ _ hσ hτ ↦ (hf x).mul (g.mdifferentiableAt_apply hσ hτ)) v,
      divBilin_einsteinTensor_eq_zero g x, LinearMap.zero_apply, zero_add,
      divBilin_smul_metric g (hf x) v,
      divBilin_const_smul g cov κ T x (hT x) v, hdivT x, LinearMap.zero_apply, mul_zero] at hdiv
    exact hdiv
  have hmf (x : M) : mfderiv I 𝓘(ℝ) f x = 0 :=
    (TauCeti.mvfderiv_eq_zero_iff (I := I) (g := f) (x := x)).mp (hmvf x)
  rcases isEmpty_or_nonempty M with _ | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x ↦ isEmptyElim x⟩
  · refine ⟨f x₀, fun x ↦ ?_⟩
    rw [← hf.apply_eq_of_mfderiv_eq_zero hmf x x₀]
    exact hEq x

/-- **Two-way equivalence between trace-free and standard Einstein equations (up to cosmological
constant)**: on a preconnected manifold with conserved differentiable energy--momentum tensor
`div_g T = 0`, the trace-free Einstein equations hold everywhere if and only if the standard
Einstein equations `G + Λ • g = κ • T` hold everywhere for some constant `Λ : ℝ`. -/
theorem traceFreeEinsteinEquation_iff_exists_einsteinEquation [PreconnectedSpace M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (κ : ℝ)
    (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hT : ∀ (x : M) ⦃σ τ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% σ) x → MDiffAt (T% τ) x → MDiffAt (fun y ↦ T y (σ y) (τ y)) x)
    (hdivT : ∀ x : M, g.divBilin g.leviCivitaConnection T x = 0) :
    (∀ x : M, traceFreeEinsteinTensor g x =
      κ • (T x - ((g x).toBilinForm.metricTrace (g.nondegenerate x) (T x).toBilinForm /
        (Module.finrank ℝ E : ℝ)) • g x)) ↔
      ∃ Λ : ℝ, ∀ x : M, einsteinTensor g x + Λ • g x = κ • T x :=
  ⟨exists_einsteinEquation_of_traceFreeEinsteinEquation g κ T hT hdivT,
    fun ⟨Λ, hEq⟩ x ↦ traceFreeEinsteinEquation_of_einsteinEquation g x κ Λ (T x) (hEq x)⟩

end Tensors

end

end Papers.arxiv_2509_02490
