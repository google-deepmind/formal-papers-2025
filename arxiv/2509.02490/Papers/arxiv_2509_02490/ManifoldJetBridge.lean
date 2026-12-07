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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2509_02490.CoordinateJets
public import Papers.arxiv_2509_02490.IntrinsicTensors
public import Papers.arxiv_2509_02490.SymmetricMatrix
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Jet

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Basic.Real.Basic
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical

/-!
# Manifold-to-Coordinate-Jet Bridges

Connects the intrinsic Ricci tensor, scalar curvature, densitised trace-free Einstein tensor, and
contravariant densitised trace-free Einstein tensor on any pseudo-Riemannian manifold `(M, g)`
to the local coordinate-jet operators `densitisedTraceFreeEinsteinInvJet` and
`contravariantDensitisedTraceFreeEinsteinJet`.

## Main declarations

* `ricciTensor_eq_ricciOfJet`, `scalarCurvature_eq_scalarCurvatureOfJet_nondegenerate`:
  coordinate-chart expressions for `Ric` and `R`.
* `densitisedTraceFreeEinstein_chart_eq_invJet`: chart bridge identifying
  `densitisedTraceFreeEinsteinTensor g x₀ y` with `densitisedTraceFreeEinsteinInvJet` of the
  inverse chart metric.
* `contravariantDensitisedTraceFreeEinstein_chart_eq_jet`: chart bridge identifying
  `contravariantDensitisedTraceFreeEinsteinTensor g x₀ y` with
  `contravariantDensitisedTraceFreeEinsteinJet` of the chart metric.

## Source correspondence

* `arXiv:2509.02490v2`, `trace-free_Einstein_not_variational.tex`, lines 196--211, 325--346,
  378--389: local coordinate representation of the covariant and contravariant densitised
  trace-free Einstein tensors as second-order differential operators.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_02490

open Bundle CovariantDerivative FiberBundle Filter Manifold Module Set TauCeti.Manifold
open scoped ContDiff Manifold Matrix Topology

noncomputable section

section ManifoldBridges

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

local instance instContMDiffCovariantDerivativeLeviCivitaBridge
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
  g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative (le_refl ∞)

/-- In a chart around `x₀` at an interior point `y`, the Ricci tensor of `g` agrees with
`ricciOfJet` of the coordinate jet of `g.chartMetric x₀`. -/
theorem ricciTensor_eq_ricciOfJet
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E) {x₀ y : M}
    (hy : y ∈ (extChartAt I x₀).source) (hint : extChartAt I x₀ y ∈ interior (range I))
    (j k : ι) :
    let e := trivializationAt E (TangentSpace I) x₀
    have hbase : y ∈ e.baseSet := by simpa [e] using hy
    g.leviCivitaConnection.ricciTensor y (e.basisAt b hbase j) (e.basisAt b hbase k) =
      ricciOfJet
        (LinearMap.toMatrix₂ b b (g.chartMetric x₀ (extChartAt I x₀ y)).toBilinForm)
        (fun a p q ↦ fderiv ℝ (fun z ↦ g.chartMetric x₀ z (b p) (b q))
          (extChartAt I x₀ y) (b a))
        (fun m a p q ↦ fderiv ℝ (fun z ↦ fderiv ℝ
          (fun z' ↦ g.chartMetric x₀ z' (b p) (b q)) z (b a))
          (extChartAt I x₀ y) (b m)) j k := by
  intro e hbase
  let _ : ContMDiffCovariantDerivative g.leviCivitaConnection 1 :=
    g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative (by decide)
  let _ : ContMDiffCovariantDerivativeOn E 1 g.leviCivitaConnection e.baseSet :=
    g.leviCivitaConnection.contMDiffCovariantDerivativeOn_of_isOpen e.open_baseSet
  rw [g.leviCivitaConnection.ricciTensor_eq_sum y (e.basisAt b hbase), ricciOfJet_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hB (a : ι) : e.basisAt b hbase a = e.localFrame b a y :=
    (e.localFrame_apply_of_mem_baseSet b hbase).symm
  rw [hB i, hB j, hB k, CovariantDerivative.curvatureTensor_apply_of_contMDiffOn _ y
      e.open_baseSet hbase (e.contMDiffOn_localFrame_baseSet ∞ b i)
      (e.contMDiffOn_localFrame_baseSet ∞ b j) (e.contMDiffOn_localFrame_baseSet ∞ b k),
    ← e.localFrameCoeff_apply_of_mem_baseSet (I := I) b hbase]
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  exact hlc.localFrameCoeff_curvatureOperator_eq_riemannOfJet b hy hint i j k i

/-- In a chart around `x₀` at an interior point `y`, the scalar curvature of any smooth
nondegenerate metric `g` agrees with `scalarCurvatureOfJet` of `g.chartMetric x₀`. -/
theorem scalarCurvature_eq_scalarCurvatureOfJet_nondegenerate
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E) {x₀ y : M}
    (hy : y ∈ (extChartAt I x₀).source) (hint : extChartAt I x₀ y ∈ interior (range I)) :
    g.scalarCurvature g.leviCivitaConnection y =
      scalarCurvatureOfJet
        (LinearMap.toMatrix₂ b b (g.chartMetric x₀ (extChartAt I x₀ y)).toBilinForm)
        (fun a p q ↦ fderiv ℝ (fun z ↦ g.chartMetric x₀ z (b p) (b q))
          (extChartAt I x₀ y) (b a))
        (fun m a p q ↦ fderiv ℝ (fun z ↦ fderiv ℝ
          (fun z' ↦ g.chartMetric x₀ z' (b p) (b q)) z (b a))
          (extChartAt I x₀ y) (b m)) := by
  let e := trivializationAt E (TangentSpace I) x₀
  have hbase : y ∈ e.baseSet := by simpa [e] using hy
  let B := e.basisAt b hbase
  let G := LinearMap.toMatrix₂ b b (g.chartMetric x₀ (extChartAt I x₀ y)).toBilinForm
  have hG_entry (i j : ι) : G i j = g y (B i) (B j) := by
    simp only [G, LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply,
      g.chartMetric_extChartAt_apply_basis b hy, B, e, e.localFrame_apply_of_mem_baseSet b hbase]
  have hGs : G.IsSymm := by
    ext a c; rw [Matrix.transpose_apply, hG_entry, hG_entry, g.apply_comm y]
  have hGdet : G.det ≠ 0 := (LinearMap.nondegenerate_iff_det_ne_zero b).1
    (g.nondegenerate_chartMetric ((extChartAt I x₀).map_source hy))
  let d (j) : TangentSpace I y := ∑ k, G⁻¹ j k • B k
  have hd (i j) : g y (B i) (d j) = if i = j then 1 else 0 := by
    simp only [d, map_sum, map_smul, smul_eq_mul, ← hG_entry]
    rw [show ∑ k, G⁻¹ j k * G i k = (G * G⁻¹) i j from by
        rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun k _ ↦ by
          rw [hGs.inv.apply j k, mul_comm],
      Matrix.mul_nonsing_inv _ (Ne.isUnit hGdet), Matrix.one_apply]
  rw [ContMDiffNondegenerateMetric.scalarCurvature_def,
    LinearMap.BilinForm.metricTrace_eq_sum_of_dual (g.symm y) (g.nondegenerate y)
      (g.leviCivitaConnection.ricciTensor y) B d hd, scalarCurvatureOfJet_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [d, map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [ricciTensor_eq_ricciOfJet g b hy hint j k, ricciOfJet_def]

end ManifoldBridges

section EuclideanBridges

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

local instance instContMDiffCovariantDerivativeLeviCivitaEucl
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
  g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative (le_refl ∞)

private theorem symMatrix_fderiv_eq {F : EuclideanSpace ℝ (Fin n) → SymMatrix n}
    {z : EuclideanSpace ℝ (Fin n)} (hF : ContDiffAt ℝ ∞ F z) :
    let e := EuclideanSpace.basisFun (Fin n) ℝ
    (∀ k i j, toMatrix (fderiv ℝ F z (e k)) i j =
      fderiv ℝ (fun w ↦ toMatrix (F w) i j) z (e k)) ∧
    (∀ m k i j, toMatrix (fderiv ℝ (fderiv ℝ F) z (e m) (e k)) i j =
      fderiv ℝ (fun w ↦ fderiv ℝ (fun w' ↦ toMatrix (F w') i j) w (e k)) z (e m)) := by
  intro e
  have h1 (w : EuclideanSpace ℝ (Fin n)) (hw : DifferentiableAt ℝ F w) (a b k : Fin n) :
      fderiv ℝ (fun w' ↦ toMatrix (F w') a b) w (e k) = toMatrix (fderiv ℝ F w (e k)) a b := by
    have hcomp := (HasFDerivAt.comp w (symMatrixEntryCLM a b).hasFDerivAt hw.hasFDerivAt).fderiv
    have heval := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (e k)) hcomp
    simpa only [Function.comp_def, symMatrixEntryCLM_apply, ContinuousLinearMap.comp_apply] using
      heval
  refine ⟨fun k i j ↦ (h1 z (hF.differentiableAt (by simp)) i j k).symm, fun m k i j ↦ ?_⟩
  have hev : (fun w ↦ fderiv ℝ (fun w' ↦ toMatrix (F w') i j) w (e k)) =ᶠ[𝓝 z]
      fun w ↦ symMatrixEntryCLM i j (fderiv ℝ F w (e k)) := by
    filter_upwards [(hF.of_le (m := (1 : ℕ∞)) (by simp)).eventually (by simp)] with w hw
    rw [symMatrixEntryCLM_apply]
    exact h1 w (hw.differentiableAt (by simp)) i j k
  have hF1 := (hF.fderiv_right (m := (1 : ℕ∞)) (by simp)).differentiableAt one_ne_zero
  have hd2 := HasFDerivAt.comp z (symMatrixEntryCLM i j).hasFDerivAt
    (hF1.hasFDerivAt.clm_apply (hasFDerivAt_const (e k) z))
  rw [hev.fderiv_eq, show (fun w ↦ symMatrixEntryCLM i j (fderiv ℝ F w (e k))) =
      symMatrixEntryCLM i j ∘ fun w ↦ fderiv ℝ F w (e k) from rfl,
    congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (e m)) hd2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_zero,
    zero_add, ContinuousLinearMap.flip_apply, symMatrixEntryCLM_apply]

private theorem matrix_mul3_apply {m : ℕ} (A B C : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    (A * B * C) i j = ∑ a, ∑ b, A i a * B a b * C b j := by
  simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]

private theorem invSymMatrix_jet_eq
    {Gfun : EuclideanSpace ℝ (Fin n) → SymMatrix n} {z : EuclideanSpace ℝ (Fin n)}
    (hG_smooth : ContDiffAt ℝ ∞ Gfun z) (hG_inv : Gfun z ∈ invertibleSymMatrixSet n) :
    let Hfun (w) := invSymMatrix (Gfun w); let e := EuclideanSpace.basisFun (Fin n) ℝ
    toMatrix (invSymMatrix (Hfun z)) = toMatrix (Gfun z) ∧
      (∀ k i j, invJetDMetric (Hfun z) (fderiv ℝ Hfun z) k i j =
        fderiv ℝ (fun w ↦ toMatrix (Gfun w) i j) z (e k)) ∧
      (∀ m k i j, invJetDDMetric (Hfun z) (fderiv ℝ Hfun z) (fderiv ℝ (fderiv ℝ Hfun) z) m k i j =
        fderiv ℝ (fun w ↦ fderiv ℝ (fun w' ↦ toMatrix (Gfun w') i j) w (e k)) z (e m)) := by
  intro Hfun e
  have hmem := hG_smooth.continuousAt.preimage_mem_nhds
    ((isOpen_invertibleSymMatrixSet n).mem_nhds hG_inv)
  have hH_smooth : ContDiffAt ℝ ∞ Hfun z := ((contDiffOn_invSymMatrix n).contDiffAt
    ((isOpen_invertibleSymMatrixSet n).mem_nhds hG_inv)).comp z hG_smooth
  have hinv_z : toMatrix (invSymMatrix (Hfun z)) = toMatrix (Gfun z) := by
    simp [Hfun, invSymMatrix_invSymMatrix hG_inv]
  have hd_near : ∀ᶠ w in 𝓝 z, ∀ k i j, fderiv ℝ (fun w' ↦ toMatrix (Gfun w') i j) w (e k) =
      -(toMatrix (Gfun w) * toMatrix (fderiv ℝ Hfun w (e k)) * toMatrix (Gfun w)) i j := by
    filter_upwards [eventually_eventually_nhds.mpr hmem,
      (hG_smooth.of_le (m := (2 : ℕ∞)) (by simp)).eventually (by simp),
      (hH_smooth.of_le (m := (2 : ℕ∞)) (by simp)).eventually (by simp)] with w hw hGw hHw k
    let dGmat := Matrix.of fun i j ↦ fderiv ℝ (fun w' ↦ toMatrix (Gfun w') i j) w (e k)
    let dHmat := toMatrix (fderiv ℝ Hfun w (e k))
    have hdH_e (a b) : fderiv ℝ (fun w' ↦ toMatrix (Hfun w') a b) w (e k) = dHmat a b := by
      have hcomp := (HasFDerivAt.comp w (symMatrixEntryCLM a b).hasFDerivAt
        (hHw.differentiableAt (by simp)).hasFDerivAt).fderiv
      have heval := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (e k)) hcomp
      simpa only [Function.comp_def, symMatrixEntryCLM_apply, ContinuousLinearMap.comp_apply] using
        heval
    have hprod : dGmat * toMatrix (Hfun w) + toMatrix (Gfun w) * dHmat = 0 := by
      ext i j
      have hconst : (fun w' ↦ ∑ l, toMatrix (Gfun w') i l * toMatrix (Hfun w') l j) =ᶠ[𝓝 w]
          fun _ ↦ if i = j then (1 : ℝ) else 0 := by
        filter_upwards [hw] with w' hw'
        have hdet' : (toMatrix (Gfun w')).det ≠ 0 := (mem_invertibleSymMatrixSet_iff _).mp hw'
        have hH' : toMatrix (Hfun w') = (toMatrix (Gfun w'))⁻¹ := toMatrix_invSymMatrix _
        simp_rw [hH']
        simpa only [Matrix.mul_apply, Matrix.one_apply] using
          congrFun (congrFun (Matrix.mul_nonsing_inv (toMatrix (Gfun w')) (Ne.isUnit hdet')) i) j
      have hterm (l : Fin n) : HasFDerivAt
          (fun w' ↦ toMatrix (Gfun w') i l * toMatrix (Hfun w') l j)
          (toMatrix (Hfun w) l j • fderiv ℝ (fun w' ↦ toMatrix (Gfun w') i l) w +
            toMatrix (Gfun w) i l • fderiv ℝ (fun w' ↦ toMatrix (Hfun w') l j) w) w := by
        have hg1 : DifferentiableAt ℝ (fun w' ↦ toMatrix (Gfun w') i l) w := by
          simpa only [Function.comp_def, symMatrixEntryCLM_apply] using
            ((symMatrixEntryCLM i l).contDiff.contDiffAt.comp w hGw).differentiableAt (by simp)
        have hh1 : DifferentiableAt ℝ (fun w' ↦ toMatrix (Hfun w') l j) w := by
          simpa only [Function.comp_def, symMatrixEntryCLM_apply] using
            ((symMatrixEntryCLM l j).contDiff.contDiffAt.comp w hHw).differentiableAt (by simp)
        have hmul := hg1.hasFDerivAt.mul hh1.hasFDerivAt
        convert hmul using 1; ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring
      have hs := HasFDerivAt.sum (u := Finset.univ) fun l _ ↦ hterm l
      rw [show (∑ l ∈ Finset.univ, fun w' ↦ toMatrix (Gfun w') i l * toMatrix (Hfun w') l j) =
        fun w' ↦ ∑ l, toMatrix (Gfun w') i l * toMatrix (Hfun w') l j from by ext w'; simp] at hs
      have hf0 := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (e k))
        ((by rw [hconst.fderiv_eq]; simp :
          fderiv ℝ (fun w' ↦ ∑ l, toMatrix (Gfun w') i l * toMatrix (Hfun w') l j) w = 0) ▸
          hs.fderiv)
      simp only [zero_apply, sum_apply, add_apply, smul_apply, smul_eq_mul, hdH_e _ j,
        Finset.sum_add_distrib] at hf0
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, dGmat, dHmat,
        Matrix.of_apply, mul_comm (fderiv ℝ _ w (e k))]; linarith
    have hmul2 : toMatrix (Hfun w) * toMatrix (Gfun w) = 1 := by
      have hdet' : (toMatrix (Gfun w)).det ≠ 0 :=
        (mem_invertibleSymMatrixSet_iff _).mp hw.self_of_nhds
      simp [Hfun, Matrix.nonsing_inv_mul _ (Ne.isUnit hdet')]
    have hmat : dGmat = -(toMatrix (Gfun w) * dHmat * toMatrix (Gfun w)) := by
      calc dGmat = (dGmat * toMatrix (Hfun w)) * toMatrix (Gfun w) := by
            rw [Matrix.mul_assoc, hmul2, Matrix.mul_one]
        _ = -(toMatrix (Gfun w) * dHmat * toMatrix (Gfun w)) := by
            rw [eq_neg_of_add_eq_zero_left hprod]; simp [Matrix.mul_assoc]
    exact fun i j ↦ congrFun (congrFun hmat i) j
  refine ⟨hinv_z, fun k i j ↦ ?_, fun m k i j ↦ ?_⟩
  · symm
    simpa only [invJetDMetric_def, zero_sub, hinv_z, Hfun] using hd_near.self_of_nhds k i j
  · let F (w a b) := toMatrix (Gfun w) a b
    let K (w a b) := fderiv ℝ (fun w' ↦ toMatrix (Hfun w') a b) w (e k)
    have hF_diff (a b) : DifferentiableAt ℝ (fun w ↦ F w a b) z := by
      simpa only [Function.comp_def, symMatrixEntryCLM_apply] using
        ((symMatrixEntryCLM a b).contDiff.contDiffAt.comp z hG_smooth).differentiableAt (by simp)
    have hK_diff (a b) : DifferentiableAt ℝ (fun w ↦ K w a b) z := by
      have hH_entry : ContDiffAt ℝ ∞ (fun w' ↦ toMatrix (Hfun w') a b) z := by
        simpa only [Function.comp_def, symMatrixEntryCLM_apply] using
          ((symMatrixEntryCLM a b).contDiff.contDiffAt.comp z hH_smooth)
      exact ((hH_entry.fderiv_right (m := (1 : ℕ∞)) (by simp)).differentiableAt
        one_ne_zero).clm_apply (differentiableAt_const _)
    have heq_entry : (fun w ↦ fderiv ℝ (fun w' ↦ F w' i j) w (e k)) =ᶠ[𝓝 z]
        fun w ↦ - ∑ a, ∑ b, F w i a * K w a b * F w b j := by
      filter_upwards [hd_near, (hH_smooth.of_le (m := (2 : ℕ∞)) (by simp)).eventually (by simp)]
        with w hw hHw
      rw [hw k i j, matrix_mul3_apply]; congr 1
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      have hcomp := (HasFDerivAt.comp w (symMatrixEntryCLM a b).hasFDerivAt
        (hHw.differentiableAt (by simp)).hasFDerivAt).fderiv
      have heval := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (e k)) hcomp
      have hdHw : toMatrix (fderiv ℝ Hfun w (e k)) a b = K w a b := by
        simpa only [Function.comp_def, symMatrixEntryCLM_apply,
          ContinuousLinearMap.comp_apply] using heval.symm
      rw [hdHw]
    have hterm (a b) : HasFDerivAt (fun w ↦ F w i a * K w a b * F w b j)
        ((K z a b * F z b j) • fderiv ℝ (fun w ↦ F w i a) z +
          (F z i a * F z b j) • fderiv ℝ (fun w ↦ K w a b) z +
          (F z i a * K z a b) • fderiv ℝ (fun w ↦ F w b j) z) z := by
      convert ((hF_diff i a).hasFDerivAt.mul (hK_diff a b).hasFDerivAt).mul
        (hF_diff b j).hasFDerivAt using 1
      ext v; simp [Pi.mul_apply]; ring
    have houter : HasFDerivAt (fun w ↦ - ∑ a, ∑ b, F w i a * K w a b * F w b j)
        (- ∑ a, ∑ b, ((K z a b * F z b j) • fderiv ℝ (fun w ↦ F w i a) z +
          (F z i a * F z b j) • fderiv ℝ (fun w ↦ K w a b) z +
          (F z i a * K z a b) • fderiv ℝ (fun w ↦ F w b j) z)) z := by
      have hs := HasFDerivAt.sum (u := Finset.univ) fun a _ ↦ by
        have hi := HasFDerivAt.sum (u := Finset.univ) fun b _ ↦ hterm a b
        rwa [show (∑ b ∈ Finset.univ, fun w ↦ F w i a * K w a b * F w b j) =
          fun w ↦ ∑ b, F w i a * K w a b * F w b j from by ext w; simp] at hi
      rw [show (∑ a ∈ Finset.univ, fun w ↦ ∑ b, F w i a * K w a b * F w b j) =
        fun w ↦ ∑ a, ∑ b, F w i a * K w a b * F w b j from by ext w; simp] at hs
      exact hs.neg
    have hval := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (e m))
      (heq_entry.fderiv_eq.trans houter.fderiv)
    simp only [neg_apply, sum_apply, add_apply, smul_apply, smul_eq_mul] at hval
    rw [hval]
    set Gz := toMatrix (Gfun z); set Hm := toMatrix (fderiv ℝ Hfun z (e m))
    set Hk := toMatrix (fderiv ℝ Hfun z (e k))
    set Hmk := toMatrix (fderiv ℝ (fderiv ℝ Hfun) z (e m) (e k))
    have hHk (a b) : K z a b = Hk a b := ((symMatrix_fderiv_eq hH_smooth).1 k a b).symm
    have hHmk (a b) : fderiv ℝ (fun w ↦ K w a b) z (e m) = Hmk a b :=
      ((symMatrix_fderiv_eq hH_smooth).2 m k a b).symm
    have hdGm (a b) : fderiv ℝ (fun w ↦ F w a b) z (e m) = -(Gz * Hm * Gz) a b :=
      hd_near.self_of_nhds m a b
    symm
    rw [show invJetDDMetric (Hfun z) (fderiv ℝ Hfun z) (fderiv ℝ (fderiv ℝ Hfun) z) m k i j
      = ((Gz * Hm * Gz) * Hk * Gz - Gz * Hmk * Gz + Gz * Hk * (Gz * Hm * Gz)) i j from by
        simp only [invJetDDMetric_def, hinv_z, ← Matrix.mul_assoc]; rfl]
    simp only [Matrix.add_apply, Matrix.sub_apply, matrix_mul3_apply]
    simp_rw [hHk, hHmk, hdGm, matrix_mul3_apply,
      show ∀ a b, F z a b = Gz a b from fun _ _ ↦ rfl]
    simp only [mul_neg, Finset.sum_add_distrib, neg_add_rev, Finset.sum_neg_distrib]
    have hswap1 (a b : Fin n) :
        (∑ c, ∑ d, Gz i c * Hm c d * Gz d a) * Hk a b * Gz b j =
          Hk a b * Gz b j * (∑ c, ∑ d, Gz i c * Hm c d * Gz d a) := by ring
    have hswap2 (a b : Fin n) :
        Gz i a * Hmk a b * Gz b j = Gz i a * Gz b j * Hmk a b := by ring
    simp_rw [hswap1, hswap2]
    ring

omit [T2Space M] in
private theorem chartGfun_smooth_and_eq
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x₀ y : M}
    (hy : y ∈ (extChartAt I x₀).source) (hint : extChartAt I x₀ y ∈ interior (range I)) :
    let e := EuclideanSpace.basisFun (Fin n) ℝ; let e₀ := e.toBasis
    let Gfun : EuclideanSpace ℝ (Fin n) → SymMatrix n := fun z ↦
      ofMatrix (symmetrizeMatrix (Matrix.of fun i j ↦ g.chartMetric x₀ z (e₀ i) (e₀ j)))
        (isSymm_symmetrizeMatrix _)
    let z := extChartAt I x₀ y
    ContDiffAt ℝ ∞ Gfun z ∧
      (∀ w ∈ (extChartAt I x₀).target, ∀ i j,
        toMatrix (Gfun w) i j = g.chartMetric x₀ w (e₀ i) (e₀ j)) ∧
      (Gfun z ∈ invertibleSymMatrixSet n) ∧
      ((∀ k i j, toMatrix (fderiv ℝ Gfun z (e k)) i j =
        fderiv ℝ (fun w ↦ g.chartMetric x₀ w (e₀ i) (e₀ j)) z (e₀ k)) ∧
      (∀ m k i j, toMatrix (fderiv ℝ (fderiv ℝ Gfun) z (e m) (e k)) i j =
        fderiv ℝ (fun w ↦ fderiv ℝ
          (fun w' ↦ g.chartMetric x₀ w' (e₀ i) (e₀ j)) w (e₀ k)) z (e₀ m))) := by
  intro e e₀ Gfun z
  have htarget : (extChartAt I x₀).target ∈ 𝓝 z := by
    rw [← nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hint)]
    exact extChartAt_target_mem_nhdsWithin' hy
  have hG_on : ∀ w ∈ (extChartAt I x₀).target, ∀ i j,
      toMatrix (Gfun w) i j = g.chartMetric x₀ w (e₀ i) (e₀ j) := fun w hw i j ↦ by
    have hsym : (Matrix.of fun a b ↦ g.chartMetric x₀ w (e₀ a) (e₀ b)).IsSymm := by
      ext a b; exact (g.isSymm_chartMetric hw).eq (e₀ b) (e₀ a)
    dsimp only [Gfun]; rw [toMatrix_ofMatrix, symmetrizeMatrix_eq_self hsym]; rfl
  have hcm (i j : Fin n) := ((g.contDiffOn_chartMetric x₀).clm_apply
    (contDiffOn_const (c := e₀ i))).clm_apply (contDiffOn_const (c := e₀ j))
  have hG_smooth : ContDiffAt ℝ ∞ Gfun z :=
    (contDiffOn_ofMatrix_entries (fun _ ↦ isSymm_symmetrizeMatrix _) fun i j ↦ by
      simp_rw [symmetrizeMatrix_apply, Matrix.of_apply]
      exact contDiffOn_const.mul ((hcm i j).add (hcm j i))).contDiffAt htarget
  have hG_inv : Gfun z ∈ invertibleSymMatrixSet n := by
    rw [mem_invertibleSymMatrixSet_iff, show toMatrix (Gfun z) =
        LinearMap.toMatrix₂ e₀ e₀ (g.chartMetric x₀ z).toBilinForm from by
      ext i j; rw [hG_on z ((extChartAt I x₀).map_source hy) i j,
        LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply]]
    exact (LinearMap.nondegenerate_iff_det_ne_zero e₀).1
      (g.nondegenerate_chartMetric ((extChartAt I x₀).map_source hy))
  have hderiv := symMatrix_fderiv_eq hG_smooth
  refine ⟨hG_smooth, hG_on, hG_inv, fun k i j ↦ ?_, fun m k i j ↦ ?_⟩
  · have hev1 : (fun w ↦ toMatrix (Gfun w) i j) =ᶠ[𝓝 z]
        fun w ↦ g.chartMetric x₀ w (e₀ i) (e₀ j) :=
      eventually_of_mem htarget fun w hw ↦ hG_on w hw i j
    rw [hderiv.1 k i j, hev1.fderiv_eq]; rfl
  · have hev : (fun w ↦ fderiv ℝ (fun w' ↦ toMatrix (Gfun w') i j) w (e k)) =ᶠ[𝓝 z]
        fun w ↦ fderiv ℝ (fun w' ↦ g.chartMetric x₀ w' (e₀ i) (e₀ j)) w (e₀ k) := by
      filter_upwards [eventually_eventually_nhds.mpr htarget] with w hw
      have hevw : (fun w' ↦ toMatrix (Gfun w') i j) =ᶠ[𝓝 w]
          fun w' ↦ g.chartMetric x₀ w' (e₀ i) (e₀ j) :=
        eventually_of_mem hw fun w' hw' ↦ hG_on w' hw' i j
      rw [hevw.fderiv_eq]; rfl
    rw [hderiv.2 m k i j, hev.fderiv_eq]; rfl

omit [T2Space M] in
private theorem chartGramMatrix_det_eq
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x₀ y : M}
    (hy : y ∈ (extChartAt I x₀).source) :
    let e₀ := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let e₀' := e₀.reindex (finCongr finrank_euclideanSpace_fin.symm)
    (g.chartGramMatrix x₀ y).det =
      (e₀'.toMatrix (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n)))).det ^ 2 *
        (LinearMap.toMatrix₂ e₀ e₀ (g.chartMetric x₀ (extChartAt I x₀ y)).toBilinForm).det := by
  intro e₀ e₀'; let e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) x₀
  have hbase : y ∈ e.baseSet := by simpa [e] using hy
  let b₁ := Module.finBasis ℝ (EuclideanSpace ℝ (Fin n))
  let B₁ := e.basisAt b₁ hbase; let B₂ := e.basisAt e₀' hbase
  have hmat : B₂.toMatrix B₁ = e₀'.toMatrix b₁ := by
    ext i j; rw [Module.Basis.toMatrix_apply, Module.Basis.toMatrix_apply]
    change (e₀'.map (e.continuousLinearEquivAt ℝ y hbase).symm.toLinearEquiv).repr
      ((e.continuousLinearEquivAt ℝ y hbase).symm.toLinearEquiv (b₁ j)) i = e₀'.repr (b₁ j) i
    rw [Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  let eqv := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm
  have hgram2 : LinearMap.BilinForm.toMatrix B₂ (g y).toBilinForm =
      (LinearMap.toMatrix₂ e₀ e₀ (g.chartMetric x₀ (extChartAt I x₀ y)).toBilinForm).reindex
        eqv eqv := by
    ext i j; simp only [LinearMap.BilinForm.toMatrix_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply,
      g.chartMetric_extChartAt_apply_basis e₀ hy]
    have hBi (a) : B₂ a = e.localFrame e₀ (eqv.symm a) y := by
      dsimp only [B₂, e₀']; rw [TauCeti.Manifold.basisAt_apply, Module.Basis.reindex_apply,
        e.localFrame_apply_of_mem_baseSet e₀ hbase, TauCeti.Manifold.basisAt_apply]
    rw [hBi i, hBi j]
  rw [g.chartGramMatrix_eq_toMatrix x₀ hbase,
    ← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix B₂ B₁ (g y).toBilinForm,
    hmat, hgram2, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_reindex_self]
  ring

/-- **Manifold-to-inverse-jet bridge**: in a chart around `x₀` at an interior point `y`, the
matrix of `densitisedTraceFreeEinsteinTensor g x₀ y` in the coordinate basis equals
`densitisedTraceFreeEinsteinInvJet` evaluated on the 2-jet of the inverse chart metric,
scaled by the positive frame-change Jacobian. -/
theorem densitisedTraceFreeEinstein_chart_eq_invJet
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x₀ y : M}
    (hy : y ∈ (extChartAt I x₀).source) (hint : extChartAt I x₀ y ∈ interior (range I)) :
    let e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) x₀
    let e₀ := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let e₀' := e₀.reindex (finCongr finrank_euclideanSpace_fin.symm)
    have hbase : y ∈ e.baseSet := by simpa [e] using hy
    let Gfun : EuclideanSpace ℝ (Fin n) → SymMatrix n := fun z ↦
      ofMatrix (symmetrizeMatrix (Matrix.of fun i j ↦ g.chartMetric x₀ z (e₀ i) (e₀ j)))
        (isSymm_symmetrizeMatrix _)
    let Hfun : EuclideanSpace ℝ (Fin n) → SymMatrix n := fun z ↦ invSymMatrix (Gfun z)
    let z := extChartAt I x₀ y
    ofMatrix (Matrix.of fun j k ↦
        densitisedTraceFreeEinsteinTensor g x₀ y (e.basisAt e₀ hbase j) (e.basisAt e₀ hbase k))
      (by ext j k; simp only [Matrix.transpose_apply, Matrix.of_apply,
            densitisedTraceFreeEinsteinTensor_apply, traceFreeEinsteinTensor_comm]) =
      |(e₀'.toMatrix (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n)))).det| •
        densitisedTraceFreeEinsteinInvJet (Hfun z) (fderiv ℝ Hfun z)
          (fderiv ℝ (fderiv ℝ Hfun) z) := by
  intro e e₀ e₀' hbase Gfun Hfun z
  obtain ⟨hG_smooth, hG_on, _, hfd1, hfd2⟩ := chartGfun_smooth_and_eq (n := n) g hy hint
  have hG_inv : Gfun z ∈ invertibleSymMatrixSet n := by
    rw [mem_invertibleSymMatrixSet_iff, show toMatrix (Gfun z) =
        LinearMap.toMatrix₂ e₀ e₀ (g.chartMetric x₀ z).toBilinForm from by
      ext i j; rw [hG_on z ((extChartAt I x₀).map_source hy) i j,
        LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply]]
    exact (LinearMap.nondegenerate_iff_det_ne_zero e₀).1
      (g.nondegenerate_chartMetric ((extChartAt I x₀).map_source hy))
  obtain ⟨h0, h1, h2⟩ := invSymMatrix_jet_eq hG_smooth hG_inv
  have hG_eq : toMatrix (invSymMatrix (Hfun z)) =
      LinearMap.toMatrix₂ e₀ e₀ (g.chartMetric x₀ z).toBilinForm := by
    rw [show invSymMatrix (Hfun z) = invSymMatrix (invSymMatrix (Gfun z)) from rfl, h0]
    ext i j; rw [hG_on z ((extChartAt I x₀).map_source hy) i j,
      LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply]
  have hdG_eq : invJetDMetric (Hfun z) (fderiv ℝ Hfun z) =
      fun k i j ↦ fderiv ℝ (fun w ↦ g.chartMetric x₀ w (e₀ i) (e₀ j)) z (e₀ k) := by
    ext k i j; exact ((h1 k i j).trans ((symMatrix_fderiv_eq hG_smooth).1 k i j).symm).trans
      (hfd1 k i j)
  have hddG_eq : invJetDDMetric (Hfun z) (fderiv ℝ Hfun z) (fderiv ℝ (fderiv ℝ Hfun) z) =
      fun m k i j ↦ fderiv ℝ (fun w ↦ fderiv ℝ
        (fun w' ↦ g.chartMetric x₀ w' (e₀ i) (e₀ j)) w (e₀ k)) z (e₀ m) := by
    ext m k i j; exact ((h2 m k i j).trans ((symMatrix_fderiv_eq hG_smooth).2 m k i j).symm).trans
      (hfd2 m k i j)
  rw [densitisedTraceFreeEinsteinInvJet_def, hG_eq, hdG_eq, hddG_eq]
  apply toMatrix_injective; rw [toMatrix_smul, toMatrix_ofMatrix, toMatrix_ofMatrix]
  have hsym_rhs : (Matrix.of fun j k ↦ densitisedTraceFreeEinsteinOfJet
      (LinearMap.toMatrix₂ e₀ e₀ (g.chartMetric x₀ z).toBilinForm)
      (fun k i j ↦ fderiv ℝ (fun w ↦ g.chartMetric x₀ w (e₀ i) (e₀ j)) z (e₀ k))
      (fun m k i j ↦ fderiv ℝ (fun w ↦ fderiv ℝ
        (fun w' ↦ g.chartMetric x₀ w' (e₀ i) (e₀ j)) w (e₀ k)) z (e₀ m)) j k).IsSymm := by
    ext j k; simp only [Matrix.transpose_apply, Matrix.of_apply,
      densitisedTraceFreeEinsteinOfJet_def, traceFreeEinsteinOfJet_def]
    have hsym_cm : (g.chartMetric x₀ z).toBilinForm (e₀ k) (e₀ j) =
        (g.chartMetric x₀ z).toBilinForm (e₀ j) (e₀ k) :=
      (g.isSymm_chartMetric ((extChartAt I x₀).map_source hy)).eq (e₀ k) (e₀ j)
    rw [← ricciTensor_eq_ricciOfJet g e₀ hy hint k j, ← ricciTensor_eq_ricciOfJet g e₀ hy hint j k,
      g.isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm y,
      LinearMap.toMatrix₂_apply, LinearMap.toMatrix₂_apply, hsym_cm]
  rw [symmetrizeMatrix_eq_self hsym_rhs]; ext j k
  have hB (a : Fin n) : e.basisAt e₀ hbase a = e.localFrame e₀ a y :=
    (e.localFrame_apply_of_mem_baseSet e₀ hbase).symm
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    densitisedTraceFreeEinsteinTensor_apply, traceFreeEinsteinTensor_apply,
    densitisedTraceFreeEinsteinOfJet_def, traceFreeEinsteinOfJet_def, LinearMap.toMatrix₂_apply,
    ContinuousLinearMap.toBilinForm_apply, show Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) =
      Fintype.card (Fin n) from by simp [finrank_euclideanSpace]]
  rw [show g.chartVolumeDensity x₀ y =
      |(e₀'.toMatrix (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n)))).det| *
        Real.sqrt |(LinearMap.toMatrix₂ e₀ e₀ (g.chartMetric x₀ z).toBilinForm).det| from by
      rw [g.chartVolumeDensity_def, chartGramMatrix_det_eq g hy, abs_mul, abs_pow, sq_abs,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs],
    ricciTensor_eq_ricciOfJet g e₀ hy hint j k,
    scalarCurvature_eq_scalarCurvatureOfJet_nondegenerate g e₀ hy hint,
    show g y (e.basisAt e₀ hbase j) (e.basisAt e₀ hbase k) = g.chartMetric x₀ z (e₀ j) (e₀ k)
      from by rw [hB j, hB k, ← g.chartMetric_extChartAt_apply_basis e₀ hy j k]]; ring

/-- **Manifold-to-contravariant-jet bridge**: in a chart around `x₀` at an interior point `y`, the
matrix of `contravariantDensitisedTraceFreeEinsteinTensor g x₀ y` in the dual coordinate basis
equals `contravariantDensitisedTraceFreeEinsteinJet` evaluated on the 2-jet of the chart metric,
scaled by the positive frame-change Jacobian. -/
theorem contravariantDensitisedTraceFreeEinstein_chart_eq_jet
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x₀ y : M}
    (hy : y ∈ (extChartAt I x₀).source) (hint : extChartAt I x₀ y ∈ interior (range I)) :
    let e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) x₀
    let e₀ := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let e₀' := e₀.reindex (finCongr finrank_euclideanSpace_fin.symm)
    have hbase : y ∈ e.baseSet := by simpa [e] using hy
    let B := e.basisAt e₀ hbase
    let Bstar : Fin n → StrongDual ℝ (TangentSpace I y) :=
      fun i ↦ (B.dualBasis i).toContinuousLinearMap
    let Gfun : EuclideanSpace ℝ (Fin n) → SymMatrix n := fun z ↦
      ofMatrix (symmetrizeMatrix (Matrix.of fun i j ↦ g.chartMetric x₀ z (e₀ i) (e₀ j)))
        (isSymm_symmetrizeMatrix _)
    let z := extChartAt I x₀ y
    ofMatrix (Matrix.of fun μ ν ↦
        contravariantDensitisedTraceFreeEinsteinTensor g x₀ y (Bstar μ) (Bstar ν))
      (by ext μ ν; simp only [Matrix.transpose_apply, Matrix.of_apply,
            contravariantDensitisedTraceFreeEinsteinTensor_apply,
            contravariantTraceFreeEinsteinTensor_apply, contravariantRicciTensor_apply]
          rw [g.isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm y,
            inverseMetric_comm]) =
      |(e₀'.toMatrix (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n)))).det| •
        contravariantDensitisedTraceFreeEinsteinJet (Gfun z) (fderiv ℝ Gfun z)
          (fderiv ℝ (fderiv ℝ Gfun) z) := by
  intro e e₀ e₀' hbase B Bstar Gfun z
  obtain ⟨_, hG_on, hG_inv, hfd1, hfd2⟩ := chartGfun_smooth_and_eq (n := n) g hy hint
  have hB (a : Fin n) : B a = e.localFrame e₀ a y :=
    (e.localFrame_apply_of_mem_baseSet e₀ hbase).symm
  have hG_eq : toMatrix (Gfun z) = LinearMap.toMatrix₂ e₀ e₀ (g.chartMetric x₀ z).toBilinForm := by
    ext i j; rw [hG_on z ((extChartAt I x₀).map_source hy) i j,
      LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply]
  have hG_inv' : (toMatrix (Gfun z)).det ≠ 0 := (mem_invertibleSymMatrixSet_iff _).mp hG_inv
  have hentry (a b : Fin n) : toMatrix (Gfun z) a b = g y (B a) (B b) := by
    rw [hG_eq, LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply,
      g.chartMetric_extChartAt_apply_basis e₀ hy, ← hB a, ← hB b]
  have hsharp (μ : Fin n) :
      g.sharp y (Bstar μ).toLinearMap = ∑ α, (toMatrix (Gfun z))⁻¹ μ α • B α := by
    rw [eq_comm, g.eq_sharp_iff]; intro w; rw [← B.sum_repr w]
    simp only [map_sum, map_smul, smul_eq_mul, Bstar, LinearMap.coe_toContinuousLinearMap,
      B.dualBasis_apply_self]
    refine Finset.sum_congr rfl fun β _ ↦ ?_; congr 1
    simp only [sum_apply, smul_apply, smul_eq_mul]
    rw [show ∑ α, (toMatrix (Gfun z))⁻¹ μ α * g y (B α) (B β) =
        ((toMatrix (Gfun z))⁻¹ * toMatrix (Gfun z)) μ β from by
      rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun α _ ↦ by rw [hentry α β],
      Matrix.nonsing_inv_mul _ (Ne.isUnit hG_inv'), Matrix.one_apply]
    by_cases h : β = μ <;> simp [h, Ne.symm]
  apply toMatrix_injective
  simp only [contravariantDensitisedTraceFreeEinsteinJet_def, toMatrix_smul, toMatrix_ofMatrix,
    toMatrix_invSymMatrix]
  have htf : traceFreeEinsteinOfJet (toMatrix (Gfun z))
      (fun k i j ↦ toMatrix (fderiv ℝ Gfun z (EuclideanSpace.basisFun (Fin n) ℝ k)) i j)
      (fun m k i j ↦ toMatrix (fderiv ℝ (fderiv ℝ Gfun) z
        (EuclideanSpace.basisFun (Fin n) ℝ m) (EuclideanSpace.basisFun (Fin n) ℝ k)) i j) =
      fun α β ↦ traceFreeEinsteinTensor g y (B α) (B β) := by
    ext α β
    rw [show (fun k i j ↦ toMatrix (fderiv ℝ Gfun z (EuclideanSpace.basisFun (Fin n) ℝ k)) i j) =
        fun k i j ↦ fderiv ℝ (fun w ↦ g.chartMetric x₀ w (e₀ i) (e₀ j)) z (e₀ k) from by
        ext k i j; exact hfd1 k i j,
      show (fun m k i j ↦ toMatrix (fderiv ℝ (fderiv ℝ Gfun) z
        (EuclideanSpace.basisFun (Fin n) ℝ m) (EuclideanSpace.basisFun (Fin n) ℝ k)) i j) =
        fun m k i j ↦ fderiv ℝ (fun w ↦ fderiv ℝ
          (fun w' ↦ g.chartMetric x₀ w' (e₀ i) (e₀ j)) w (e₀ k)) z (e₀ m) from by
        ext m k i j; exact hfd2 m k i j,
      hG_eq, traceFreeEinsteinOfJet_def,
      show Fintype.card (Fin n) = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) from by
        simp [finrank_euclideanSpace],
      ← ricciTensor_eq_ricciOfJet g e₀ hy hint α β,
      ← scalarCurvature_eq_scalarCurvatureOfJet_nondegenerate g e₀ hy hint,
      traceFreeEinsteinTensor_apply, LinearMap.toMatrix₂_apply,
      ContinuousLinearMap.toBilinForm_apply, g.chartMetric_extChartAt_apply_basis e₀ hy,
      ← hB α, ← hB β]
  rw [htf, symmetrizeMatrix_eq_self (by
    ext μ ν; simp only [Matrix.transpose_apply, Matrix.of_apply]; congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by
      rw [traceFreeEinsteinTensor_comm g y (B β) (B α)]; ring)]
  ext μ ν
  have hvol : g.chartVolumeDensity x₀ y =
      |(e₀'.toMatrix (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n)))).det| *
        Real.sqrt |(toMatrix (Gfun z)).det| := by
    rw [g.chartVolumeDensity_def, chartGramMatrix_det_eq g hy, abs_mul, abs_pow, sq_abs,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, ← hG_eq]
  have hinv_eval : Bstar μ (∑ α, (toMatrix (Gfun z))⁻¹ ν α • B α) =
      (toMatrix (Gfun z))⁻¹ ν μ := by
    change B.dualBasis μ (∑ α, (toMatrix (Gfun z))⁻¹ ν α • B α) = _
    simp only [map_sum, map_smul, B.dualBasis_apply_self, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hric_eval : g.leviCivitaConnection.ricciTensor y
      (∑ α, (toMatrix (Gfun z))⁻¹ μ α • B α) (∑ β, (toMatrix (Gfun z))⁻¹ ν β • B β) =
      ∑ α, ∑ β, (toMatrix (Gfun z))⁻¹ μ α * (toMatrix (Gfun z))⁻¹ ν β *
        g.leviCivitaConnection.ricciTensor y (B α) (B β) := by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ by ring
  have hGinv_sym : (toMatrix (Gfun z))⁻¹ ν μ = (toMatrix (Gfun z))⁻¹ μ ν :=
    ((toMatrix_symm (Gfun z)).inv).apply μ ν
  have hscal_sum : ∑ α, ∑ β, (toMatrix (Gfun z))⁻¹ μ α * (toMatrix (Gfun z))⁻¹ ν β *
      (g.scalarCurvature g.leviCivitaConnection y /
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) * g y (B α) (B β)) =
      g.scalarCurvature g.leviCivitaConnection y /
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) * (toMatrix (Gfun z))⁻¹ ν μ := by
    rw [Finset.sum_comm, show (∑ β, ∑ α, (toMatrix (Gfun z))⁻¹ μ α * (toMatrix (Gfun z))⁻¹ ν β *
        (g.scalarCurvature g.leviCivitaConnection y /
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) * g y (B α) (B β))) =
      ∑ β, (g.scalarCurvature g.leviCivitaConnection y /
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ)) * (toMatrix (Gfun z))⁻¹ ν β *
        ((toMatrix (Gfun z))⁻¹ * toMatrix (Gfun z)) μ β from
      Finset.sum_congr rfl fun β _ ↦ by
        rw [Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ ↦ by rw [← hentry α β]; ring,
      Matrix.nonsing_inv_mul _ (Ne.isUnit hG_inv')]
    simp [Matrix.one_apply, hGinv_sym]
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    contravariantDensitisedTraceFreeEinsteinTensor_apply,
    contravariantTraceFreeEinsteinTensor_apply, contravariantRicciTensor_apply,
    inverseMetric_apply, traceFreeEinsteinTensor_apply, mul_sub, Finset.sum_sub_distrib,
    ← hric_eval, hscal_sum]
  rw [hvol, hsharp μ, hsharp ν, hinv_eval]; ring

end EuclideanBridges

end

end Papers.arxiv_2509_02490
