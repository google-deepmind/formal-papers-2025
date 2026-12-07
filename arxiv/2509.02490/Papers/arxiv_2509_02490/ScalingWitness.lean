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

public import PaperLib.Geometry.Lorentzian.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2509_02490.CoordinateJets
public import Papers.arxiv_2509_02490.IntrinsicTensors
public import Papers.arxiv_2509_02490.ManifoldJetBridge
public import Papers.arxiv_2509_02490.SymmetricMatrix

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.LinearAlgebra.BilinearForm.Diagonalization

/-!
# Scaling Laws, Asymptotic Limits, and Lorentzian Witness Metric (`n ≥ 3`)

Proves the scaling laws for `ContMDiffNondegenerateMetric`, `densitisedTraceFreeEinsteinTensor`,
`contravariantDensitisedTraceFreeEinsteinTensor`, `densitisedTraceFreeEinsteinInvJet`, and
`contravariantDensitisedTraceFreeEinsteinJet`, establishes the ray-endpoint limits for `n ≥ 3`,
and constructs an explicit `n`-dimensional Lorentzian witness metric whose trace-free Einstein
tensor and its divergence do not vanish.

## Main declarations

* `smulMetric`, `leviCivitaConnection_smulMetric`, `ricciTensor_smulMetric`,
  `scalarCurvature_smulMetric`, `traceFreeEinsteinTensor_smulMetric`,
  `chartVolumeDensity_smulMetric`: constant nonzero metric rescaling and curvature scaling laws.
* `densitisedTraceFreeEinsteinTensor_invSmul`, `densitisedTraceFreeEinsteinInvJet_smul`:
  `|u| ^ (-n / 2)` scaling under inverse-metric rescaling `g^{μν} ↦ u g^{μν}`.
* `contravariantDensitisedTraceFreeEinsteinTensor_smul`,
  `contravariantDensitisedTraceFreeEinsteinJet_smul`: `|u| ^ (n / 2 - 2)` scaling under
  metric rescaling `g_{μν} ↦ u g_{μν}` (correcting the `|u| ^ (n / 2)` typo in the source).
* `tendsto_smul_densitisedTraceFreeEinsteinInvJet_atTop`,
  `tendsto_smul_contravariantDensitisedTraceFreeEinsteinJet_nhdsWithin_zero`: ray-limit
  vanishing (`a = +∞` and `a = 0`) for `n ≥ 3`.
* `lorentzianWitnessMetricAt`, `lorentzianWitnessMetric`,
  `isLorentzianMetric_lorentzianWitnessMetric`,
  `densitisedTraceFreeEinsteinTensor_lorentzianWitnessMetric_ne_zero`,
  `divBilin_traceFreeEinsteinTensor_lorentzianWitness_ne_zero`: Lorentzian metric witnesses.

## Source correspondence

* `arXiv:2509.02490v2`, `trace-free_Einstein_not_variational.tex`, lines 183--190, 329--352,
  and 378--389.

## Formalization Notes

At lines 381--386 of `trace-free_Einstein_not_variational.tex` (`arXiv:2509.02490v2`), the
scaling factor for `\tilde{G}^{tf μν}` under `g_{μν} ↦ u g_{μν}` is written as `|u|^{n/2}`,
omitting the `u^{-2}` factor from raising two indices; the exact factor is `|u|^{n/2 - 2}`,
proved in `contravariantDensitisedTraceFreeEinsteinTensor_smul` and
`contravariantDensitisedTraceFreeEinsteinJet_smul`.
-/

public section

namespace Papers.arxiv_2509_02490

open Bundle CovariantDerivative FiberBundle Filter Manifold Module Set TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

noncomputable section

section ScalingManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

local instance instContMDiffCovariantDerivativeLeviCivitaScale
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
  g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative (le_refl ∞)

/-- Constant nonzero rescaling `c • g` of a smooth nondegenerate metric `g`. -/
def smulMetric (c : ℝ) (hc : c ≠ 0) (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    ContMDiffNondegenerateMetric (I := I) (M := M) where
  toContMDiffSection := ⟨fun x ↦ c • g x, g.contMDiff.const_smul_section⟩
  symm x := ⟨fun u v ↦ by simp [g.apply_comm x u v]⟩
  nondegenerate x := by
    have hsep : (c • g x).toBilinForm.SeparatingLeft :=
      fun u hu ↦ (g.nondegenerate x).1 u fun v ↦ by
        simpa [ContinuousLinearMap.toBilinForm_apply, hc] using hu v
    exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by
      simp only [ContinuousLinearMap.toBilinForm_apply, smul_apply,
        smul_eq_mul] at hv ⊢
      rw [g.apply_comm x v u]; exact hv u⟩

omit [FiniteDimensional ℝ E] [T2Space M] in
@[simp] theorem smulMetric_apply (c : ℝ) (hc : c ≠ 0)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) (u v : TangentSpace I x) :
    smulMetric c hc g x u v = c * g x u v := by rfl

omit [T2Space M] in
/-- The Levi-Civita connection is invariant under constant nonzero scaling `g ↦ c • g`. -/
theorem leviCivitaConnection_smulMetric (c : ℝ) (hc : c ≠ 0)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    (smulMetric c hc g).leviCivitaConnection = g.leviCivitaConnection := by
  have hcompat : (smulMetric c hc g).IsLeviCivitaConnection g.leviCivitaConnection := by
    refine ⟨?_, g.isLeviCivitaConnection_leviCivitaConnection.torsion⟩
    rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]; intro x Y Z hY hZ v
    rw [show (fun y ↦ smulMetric c hc g y (Y y) (Z y)) = fun y ↦ c • g y (Y y) (Z y) from rfl,
      TauCeti.mvfderiv_const_smul (g.mdifferentiableAt_apply hY hZ) c]
    simp [g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq hY hZ v,
      mul_add]
  ext Y x v
  by_cases hY : MDiffAt (T% Y) x
  · exact (smulMetric c hc g).isLeviCivitaConnection_leviCivitaConnection.uniqueness hcompat hY v
  · rw [(smulMetric c hc g).leviCivitaConnection_eq_zero_of_not_mdifferentiableAt hY,
      g.leviCivitaConnection_eq_zero_of_not_mdifferentiableAt hY]

/-- The Ricci tensor is invariant under constant nonzero scaling `g ↦ c • g`. -/
theorem ricciTensor_smulMetric (c : ℝ) (hc : c ≠ 0)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    (smulMetric c hc g).leviCivitaConnection.ricciTensor x =
      g.leviCivitaConnection.ricciTensor x := by
  let b := Module.finBasis ℝ E; let e := trivializationAt E (TangentSpace I) x
  have hbase : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  let B := e.basisAt b hbase
  ext u v; rw [← B.sum_repr u, ← B.sum_repr v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
  rw [(smulMetric c hc g).leviCivitaConnection.ricciTensor_eq_sum x B,
    g.leviCivitaConnection.ricciTensor_eq_sum x B]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hB (a : Fin (Module.finrank ℝ E)) : B a = e.localFrame b a x :=
    (e.localFrame_apply_of_mem_baseSet b hbase).symm
  rw [hB i, hB j, hB k, CovariantDerivative.curvatureTensor_apply_of_contMDiffOn _ x
      e.open_baseSet hbase (e.contMDiffOn_localFrame_baseSet ∞ b i)
      (e.contMDiffOn_localFrame_baseSet ∞ b k) (e.contMDiffOn_localFrame_baseSet ∞ b j),
    CovariantDerivative.curvatureTensor_apply_of_contMDiffOn _ x e.open_baseSet hbase
      (e.contMDiffOn_localFrame_baseSet ∞ b i) (e.contMDiffOn_localFrame_baseSet ∞ b k)
      (e.contMDiffOn_localFrame_baseSet ∞ b j)]
  exact congrArg (fun D : CovariantDerivative I E (TangentSpace I) ↦
      B.repr (D.curvatureOperator (e.localFrame b i) (e.localFrame b k) (e.localFrame b j) x) i)
    (leviCivitaConnection_smulMetric c hc g)

omit [T2Space M] in
private theorem sharp_smulMetric (c : ℝ) (hc : c ≠ 0)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (α : Module.Dual ℝ (TangentSpace I x)) :
    (smulMetric c hc g).sharp x α = c⁻¹ • g.sharp x α := by
  rw [eq_comm, (smulMetric c hc g).eq_sharp_iff]; intro w
  simp only [smulMetric_apply, map_smul, smul_apply, smul_eq_mul,
    g.apply_sharp_apply]
  field_simp [hc]

/-- Scalar curvature scales by `c⁻¹` under `g ↦ c • g`. -/
theorem scalarCurvature_smulMetric (c : ℝ) (hc : c ≠ 0)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    (smulMetric c hc g).scalarCurvature (smulMetric c hc g).leviCivitaConnection x =
      c⁻¹ * g.scalarCurvature g.leviCivitaConnection x := by
  obtain ⟨b, ε, hε, hb⟩ :=
    exists_pseudoOrthonormalBasis (g x).toBilinForm (g.symm x) (g.nondegenerate x)
  let d (i) : TangentSpace I x := (c⁻¹ * ε i) • b i
  have hd (i j) : smulMetric c hc g x (b i) (d j) = if i = j then 1 else 0 := by
    simp only [d, map_smul, smul_eq_mul, smulMetric_apply]
    rw [show g x (b i) (b j) = (g x).toBilinForm (b i) (b j) from rfl, hb i j]
    by_cases h : i = j
    · subst h; have h1 : ε i * ε i = 1 := by simpa only [sq] using hε i
      simp only [↓reduceIte]; linear_combination (c⁻¹ * c) * h1 + inv_mul_cancel₀ hc
    · simp [h]
  rw [ContMDiffNondegenerateMetric.scalarCurvature_def,
    LinearMap.BilinForm.metricTrace_eq_sum_of_dual ((smulMetric c hc g).symm x)
      ((smulMetric c hc g).nondegenerate x) _ b d hd, ricciTensor_smulMetric,
    g.scalarCurvature_eq_sum_pseudoOrthonormal g.leviCivitaConnection x b ε hε hb, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [d, map_smul, smul_eq_mul]; ring

/-- The covariant trace-free Einstein tensor is invariant under `g ↦ c • g`. -/
theorem traceFreeEinsteinTensor_smulMetric (c : ℝ) (hc : c ≠ 0)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    traceFreeEinsteinTensor (smulMetric c hc g) x = traceFreeEinsteinTensor g x := by
  ext u v; rw [traceFreeEinsteinTensor_apply, traceFreeEinsteinTensor_apply,
    ricciTensor_smulMetric, scalarCurvature_smulMetric, smulMetric_apply]
  congr 1; field_simp [hc]

omit [T2Space M] in
/-- The chart volume density scales by `|c| ^ ((n : ℝ) / 2)` under `g ↦ c • g`. -/
theorem chartVolumeDensity_smulMetric (c : ℝ) (hc : c ≠ 0)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x₀ x : M) :
    (smulMetric c hc g).chartVolumeDensity x₀ x =
      |c| ^ ((Module.finrank ℝ E : ℝ) / 2) * g.chartVolumeDensity x₀ x := by
  rw [ContMDiffNondegenerateMetric.chartVolumeDensity_def,
    show (smulMetric c hc g).chartGramMatrix x₀ x = c • g.chartGramMatrix x₀ x from by
      ext i j; simp [ContMDiffNondegenerateMetric.chartGramMatrix_apply],
    Matrix.det_smul, Fintype.card_fin, abs_mul, abs_pow,
    Real.sqrt_mul (pow_nonneg (abs_nonneg c) _), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (abs_nonneg c), ← ContMDiffNondegenerateMetric.chartVolumeDensity_def]
  ring_nf

/-- Under inverse-metric scaling `g^{μν} ↦ u g^{μν}` (`g_{μν} ↦ u⁻¹ g_{μν}`), the densitised
trace-free Einstein tensor scales as `|u| ^ (-n / 2)`. -/
theorem densitisedTraceFreeEinsteinTensor_invSmul {u : ℝ} (hu : u ≠ 0)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x₀ x : M) :
    densitisedTraceFreeEinsteinTensor (smulMetric u⁻¹ (inv_ne_zero hu) g) x₀ x =
      |u| ^ (-(Module.finrank ℝ E : ℝ) / 2) • densitisedTraceFreeEinsteinTensor g x₀ x := by
  ext v w; simp only [smul_apply, smul_eq_mul,
    densitisedTraceFreeEinsteinTensor_apply, chartVolumeDensity_smulMetric,
    traceFreeEinsteinTensor_smulMetric, abs_inv, Real.inv_rpow (abs_nonneg u),
    ← Real.rpow_neg (abs_nonneg u), neg_div, mul_assoc]

/-- Under metric scaling `g_{μν} ↦ u g_{μν}`, the contravariant densitised trace-free Einstein
tensor scales as `|u| ^ (n / 2 - 2)`. -/
theorem contravariantDensitisedTraceFreeEinsteinTensor_smul {u : ℝ} (hu : u ≠ 0)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x₀ x : M) :
    contravariantDensitisedTraceFreeEinsteinTensor (smulMetric u hu g) x₀ x =
      |u| ^ ((Module.finrank ℝ E : ℝ) / 2 - 2) •
        contravariantDensitisedTraceFreeEinsteinTensor g x₀ x := by
  ext α β; simp only [smul_apply, smul_eq_mul,
    contravariantDensitisedTraceFreeEinsteinTensor_apply,
    contravariantTraceFreeEinsteinTensor_apply, contravariantRicciTensor_apply,
    inverseMetric_apply, chartVolumeDensity_smulMetric, ricciTensor_smulMetric,
    scalarCurvature_smulMetric, sharp_smulMetric, map_smul, LinearMap.smul_apply]
  have hpow : |u| ^ (-2 : ℝ) = u⁻¹ * u⁻¹ := by
    rw [Real.rpow_neg (abs_nonneg u), Real.rpow_two, sq_abs, ← inv_pow, sq]
  calc (|u| ^ ((Module.finrank ℝ E : ℝ) / 2) * g.chartVolumeDensity x₀ x) *
        (u⁻¹ * (u⁻¹ * g.leviCivitaConnection.ricciTensor x (g.sharp x α.toLinearMap)
          (g.sharp x β.toLinearMap)) - u⁻¹ * g.scalarCurvature g.leviCivitaConnection x /
            (Module.finrank ℝ E : ℝ) * (u⁻¹ * α (g.sharp x β.toLinearMap)))
      = (|u| ^ ((Module.finrank ℝ E : ℝ) / 2) * (u⁻¹ * u⁻¹)) * (g.chartVolumeDensity x₀ x *
          (g.leviCivitaConnection.ricciTensor x (g.sharp x α.toLinearMap)
            (g.sharp x β.toLinearMap) - g.scalarCurvature g.leviCivitaConnection x /
              (Module.finrank ℝ E : ℝ) * α (g.sharp x β.toLinearMap))) := by ring
    _ = |u| ^ ((Module.finrank ℝ E : ℝ) / 2 + (-2 : ℝ)) * (g.chartVolumeDensity x₀ x *
          (g.leviCivitaConnection.ricciTensor x (g.sharp x α.toLinearMap)
            (g.sharp x β.toLinearMap) - g.scalarCurvature g.leviCivitaConnection x /
              (Module.finrank ℝ E : ℝ) * α (g.sharp x β.toLinearMap))) := by
        rw [Real.rpow_add (abs_pos.mpr hu), hpow]
    _ = _ := by rw [← sub_eq_add_neg]

end ScalingManifold

section ScalingJets

private theorem traceFreeEinsteinOfJet_smul {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (G : Matrix (Fin n) (Fin n) ℝ) (dG : Fin n → Fin n → Fin n → ℝ)
    (ddG : Fin n → Fin n → Fin n → Fin n → ℝ) :
    traceFreeEinsteinOfJet (c • G) (c • dG) (c • ddG) = traceFreeEinsteinOfJet G dG ddG := by
  have hinv := matrix_smul_inv hc G
  have hΓ : christoffelOfJet (c • G) (c • dG) = christoffelOfJet G dG := by
    ext i j k
    simp only [christoffelOfJet_def, hinv, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
    congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_; field_simp [hc]
  have hDΓ : christoffelDerivOfJet (c • G) (c • dG) (c • ddG) =
      christoffelDerivOfJet G dG ddG := by
    ext m i j k
    simp only [christoffelDerivOfJet_def, hinv, hΓ, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [show ∑ q, (c * dG m q l) * christoffelOfJet G dG i j q =
        c * ∑ q, dG m q l * christoffelOfJet G dG i j q from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; field_simp [hc]
  have hR (i j k l) : riemannOfJet (c • G) (c • dG) (c • ddG) i j k l =
      riemannOfJet G dG ddG i j k l := by simp [riemannOfJet_def, hΓ, hDΓ]
  ext j k; simp only [traceFreeEinsteinOfJet_def, ricciOfJet_def, scalarCurvatureOfJet_def,
    hR, hinv, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_assoc]
  congr 1; field_simp [hc]

/-- Scaling law for `densitisedTraceFreeEinsteinInvJet` under `(u • H, u • dH, u • ddH)`. -/
theorem densitisedTraceFreeEinsteinInvJet_smul {n : ℕ} {u : ℝ} (hu : u ≠ 0)
    (H : SymMatrix n) (dH : EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n)
    (ddH : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n) :
    densitisedTraceFreeEinsteinInvJet (u • H) (u • dH) (u • ddH) =
      |u| ^ (-(n : ℝ) / 2) • densitisedTraceFreeEinsteinInvJet H dH ddH := by
  apply toMatrix_injective
  simp only [densitisedTraceFreeEinsteinInvJet_def, toMatrix_smul, toMatrix_ofMatrix]
  have hG : toMatrix (invSymMatrix (u • H)) = u⁻¹ • toMatrix (invSymMatrix H) := by
    simp [invSymMatrix_smul hu]
  have hdG : invJetDMetric (u • H) (u • dH) = u⁻¹ • invJetDMetric H dH := by
    ext k i j
    simp only [invJetDMetric_def, invSymMatrix_smul hu, toMatrix_smul,
      smul_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply,
      Matrix.smul_mul, Matrix.mul_smul, zero_sub]
    field_simp [hu]
  have hddG : invJetDDMetric (u • H) (u • dH) (u • ddH) = u⁻¹ • invJetDDMetric H dH ddH := by
    ext m k i j
    simp only [invJetDDMetric_def, invSymMatrix_smul hu, toMatrix_smul,
      smul_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_mul, Matrix.mul_smul]
    field_simp [hu]
  have hdet : Real.sqrt |(toMatrix (invSymMatrix (u • H))).det| =
      |u| ^ (-(n : ℝ) / 2) * Real.sqrt |(toMatrix (invSymMatrix H)).det| := by
    rw [hG, Matrix.det_smul, Fintype.card_fin, abs_mul, abs_pow,
      Real.sqrt_mul (pow_nonneg (abs_nonneg u⁻¹) _), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (abs_nonneg u⁻¹), abs_inv, Real.inv_rpow (abs_nonneg u),
      ← Real.rpow_neg (abs_nonneg u), show -(n : ℝ) / 2 = -((n : ℝ) * (1 / 2)) by ring]
  ext j k; simp only [Matrix.smul_apply, symmetrizeMatrix_apply, Matrix.of_apply,
    densitisedTraceFreeEinsteinOfJet_def, hG, hdG, hddG,
    traceFreeEinsteinOfJet_smul (inv_ne_zero hu)]
  rw [← hG, hdet]; ring

/-- Scaling law for `contravariantDensitisedTraceFreeEinsteinJet` under
`(u • G, u • dG, u • ddG)`. -/
theorem contravariantDensitisedTraceFreeEinsteinJet_smul {n : ℕ} {u : ℝ} (hu : u ≠ 0)
    (G : SymMatrix n) (dG : EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n)
    (ddG : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n) :
    contravariantDensitisedTraceFreeEinsteinJet (u • G) (u • dG) (u • ddG) =
      |u| ^ ((n : ℝ) / 2 - 2) • contravariantDensitisedTraceFreeEinsteinJet G dG ddG := by
  apply toMatrix_injective; simp only [contravariantDensitisedTraceFreeEinsteinJet_def,
    toMatrix_smul, toMatrix_ofMatrix, invSymMatrix_smul hu]
  set Gmat := toMatrix G; set Ginv := toMatrix (invSymMatrix G)
  let dG' (k i j) := toMatrix (dG (EuclideanSpace.basisFun (Fin n) ℝ k)) i j
  let ddG' (m k i j) :=
    toMatrix (ddG (EuclideanSpace.basisFun (Fin n) ℝ m) (EuclideanSpace.basisFun (Fin n) ℝ k)) i j
  have htf := traceFreeEinsteinOfJet_smul hu Gmat dG' ddG'
  have hdet : Real.sqrt |(u • Gmat).det| = |u| ^ ((n : ℝ) / 2) * Real.sqrt |Gmat.det| := by
    rw [Matrix.det_smul, Fintype.card_fin, abs_mul, abs_pow,
      Real.sqrt_mul (pow_nonneg (abs_nonneg u) _), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (abs_nonneg u), show (n : ℝ) * (1 / 2) = (n : ℝ) / 2 by ring]
  have hpow : |u| ^ (-2 : ℝ) = u⁻¹ * u⁻¹ := by
    rw [Real.rpow_neg (abs_nonneg u), Real.rpow_two, sq_abs, ← inv_pow, sq]
  have hsum (a b : Fin n) :
      (∑ α, ∑ β, (u⁻¹ * Ginv a α) * (u⁻¹ * Ginv b β) *
        traceFreeEinsteinOfJet (u • Gmat) (u • dG') (u • ddG') α β) =
      (u⁻¹ * u⁻¹) * ∑ α, ∑ β, Ginv a α * Ginv b β * traceFreeEinsteinOfJet Gmat dG' ddG' α β := by
    rw [htf, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ by ring
  ext μ ν; simp only [Matrix.smul_apply, symmetrizeMatrix_apply, Matrix.of_apply, smul_eq_mul,
    show (fun k i j ↦ toMatrix ((u • dG) (EuclideanSpace.basisFun (Fin n) ℝ k)) i j) = u • dG'
      from by ext k i j; simp [dG'],
    show (fun m k i j ↦ toMatrix (((u • ddG) (EuclideanSpace.basisFun (Fin n) ℝ m))
      (EuclideanSpace.basisFun (Fin n) ℝ k)) i j) = u • ddG' from by ext m k i j; simp [ddG'],
    hdet, hsum, sub_eq_add_neg, Real.rpow_add (abs_pos.mpr hu), hpow]; ring

/-- For `n ≥ 3`, `u • \tilde{G}^{tf}[u H] → 0` as `u → ∞`. -/
theorem tendsto_smul_densitisedTraceFreeEinsteinInvJet_atTop {n : ℕ} (hn : 3 ≤ n)
    (H : SymMatrix n) (dH : EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n)
    (ddH : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n) :
    Tendsto (fun u : ℝ ↦ u • densitisedTraceFreeEinsteinInvJet (u • H) (u • dH) (u • ddH))
      atTop (nhds 0) := by
  have hexp : 0 < ((n : ℝ) - 2) / 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith
  have hsmul := (tendsto_rpow_neg_atTop hexp).smul (tendsto_const_nhds
    (x := densitisedTraceFreeEinsteinInvJet H dH ddH))
  rw [zero_smul] at hsmul; refine hsmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  rw [densitisedTraceFreeEinsteinInvJet_smul hu.ne' H dH ddH, smul_smul, abs_of_pos hu]
  congr 1; conv_rhs => congr; rw [← Real.rpow_one u]
  rw [← Real.rpow_add hu]; congr 1; ring

/-- For `n ≥ 3`, `u • \tilde{G}^{tf,contra}[u G] → 0` as `u → 0⁺`. -/
theorem tendsto_smul_contravariantDensitisedTraceFreeEinsteinJet_nhdsWithin_zero {n : ℕ}
    (hn : 3 ≤ n) (G : SymMatrix n) (dG : EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n)
    (ddG : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n) :
    Tendsto
      (fun u : ℝ ↦ u • contravariantDensitisedTraceFreeEinsteinJet (u • G) (u • dG) (u • ddG))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hexp : 0 < ((n : ℝ) - 2) / 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith
  have hlim : Tendsto (fun u : ℝ ↦ u ^ (((n : ℝ) - 2) / 2)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa [ContinuousWithinAt, Real.zero_rpow hexp.ne'] using
      (continuousWithinAt_id.rpow_const (Or.inr hexp.le) :
        ContinuousWithinAt (fun u : ℝ ↦ u ^ (((n : ℝ) - 2) / 2)) (Ioi 0) 0)
  have hsmul := hlim.smul (tendsto_const_nhds
    (x := contravariantDensitisedTraceFreeEinsteinJet G dG ddG))
  rw [zero_smul] at hsmul; refine hsmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu; rw [mem_Ioi] at hu
  rw [contravariantDensitisedTraceFreeEinsteinJet_smul hu.ne' G dG ddG, smul_smul, abs_of_pos hu]
  congr 1; conv_rhs => congr; rw [← Real.rpow_one u]
  rw [← Real.rpow_add hu]; congr 1; ring

/-- For `n ≥ 3` and any nonzero jet value, `u • \tilde{G}^{tf}[u H]` does not tend to `0` at any
finite limit `c ∈ ℝ`, so `+∞` is the unique finite-or-`+∞` scaling endpoint. -/
theorem not_tendsto_smul_densitisedTraceFreeEinsteinInvJet_nhdsWithin {n : ℕ} (hn : 3 ≤ n)
    {H : SymMatrix n} {dH : EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n}
    {ddH : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n}
    (hne : densitisedTraceFreeEinsteinInvJet H dH ddH ≠ 0) (c : ℝ) :
    ¬ Tendsto (fun u : ℝ ↦ u • densitisedTraceFreeEinsteinInvJet (u • H) (u • dH) (u • ddH))
      (𝓝[≠] c) (nhds 0) := by
  intro hlim
  set J := densitisedTraceFreeEinsteinInvJet H dH ddH
  have hJ_pos : 0 < ‖J‖ := norm_pos_iff.mpr hne
  by_cases hc : c = 0
  · subst hc
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (hlim (Metric.ball_mem_nhds 0 hJ_pos)))
    let u : ℝ := min (δ / 2) 1
    have hu_pos : 0 < u := lt_min (half_pos hδ_pos) zero_lt_one
    have hu_le : u ≤ 1 := min_le_right _ _
    have hu_lt : dist u 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    have hball : ‖u • densitisedTraceFreeEinsteinInvJet (u • H) (u • dH) (u • ddH)‖ < ‖J‖ := by
      simpa [Metric.mem_ball, dist_zero_right] using hδ hu_lt hu_pos.ne'
    have hexp : -(n : ℝ) / 2 + 1 ≤ 0 := by
      have : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith
    have hpow_ge : 1 ≤ u ^ (-(n : ℝ) / 2 + 1) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu_pos hu_le hexp
    have hnorm : ‖u • densitisedTraceFreeEinsteinInvJet (u • H) (u • dH) (u • ddH)‖ =
        u ^ (-(n : ℝ) / 2 + 1) * ‖J‖ := by
      rw [densitisedTraceFreeEinsteinInvJet_smul hu_pos.ne', smul_smul, norm_smul,
        abs_of_pos hu_pos, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hu_pos.le (Real.rpow_nonneg hu_pos.le _))]
      congr 1; conv_lhs => lhs; rw [← Real.rpow_one u]
      rw [← Real.rpow_add hu_pos, add_comm]
    nlinarith
  · have hc_tend : Tendsto
        (fun u : ℝ ↦ (u * |u| ^ (-(n : ℝ) / 2)) • J) (𝓝[≠] c)
        (nhds ((c * |c| ^ (-(n : ℝ) / 2)) • J)) := by
      have h1 : ContinuousAt (fun u : ℝ ↦ (u * |u| ^ (-(n : ℝ) / 2)) • J) c :=
        ((continuousAt_id.mul ((continuousAt_id.abs.rpow_const
          (Or.inl (abs_ne_zero.mpr hc))))).smul continuousAt_const)
      exact h1.continuousWithinAt
    have heq : (fun u : ℝ ↦ u • densitisedTraceFreeEinsteinInvJet (u • H) (u • dH) (u • ddH)) =ᶠ[
        𝓝[≠] c] fun u : ℝ ↦ (u * |u| ^ (-(n : ℝ) / 2)) • J := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (isOpen_ne.mem_nhds hc)] with u hu
      rw [densitisedTraceFreeEinsteinInvJet_smul hu, smul_smul]
    have hzero : (c * |c| ^ (-(n : ℝ) / 2)) • J = 0 :=
      tendsto_nhds_unique (hc_tend.congr' heq.symm) hlim
    have hcoeff : c * |c| ^ (-(n : ℝ) / 2) ≠ 0 :=
      mul_ne_zero hc (Real.rpow_pos_of_pos (abs_pos.mpr hc) _).ne'
    exact hne ((smul_eq_zero.mp hzero).resolve_left hcoeff)

/-- For `n ≥ 3` and any nonzero jet value, `u • \tilde{G}^{tf,contra}[u G]` does not tend to `0`
at any nonzero `c ∈ ℝ` nor as `u → +∞`, showing `0` is the unique `[0, ∞]` scaling endpoint. -/
theorem not_tendsto_smul_contravariantDensitisedTraceFreeEinsteinJet_ne_zero {n : ℕ} (hn : 3 ≤ n)
    {G : SymMatrix n} {dG : EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n}
    {ddG : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n}
    (hne : contravariantDensitisedTraceFreeEinsteinJet G dG ddG ≠ 0) :
    (∀ c : ℝ, c ≠ 0 →
      ¬ Tendsto
        (fun u : ℝ ↦ u • contravariantDensitisedTraceFreeEinsteinJet (u • G) (u • dG) (u • ddG))
        (𝓝[≠] c) (nhds 0)) ∧
    ¬ Tendsto
        (fun u : ℝ ↦ u • contravariantDensitisedTraceFreeEinsteinJet (u • G) (u • dG) (u • ddG))
        atTop (nhds 0) := by
  set J := contravariantDensitisedTraceFreeEinsteinJet G dG ddG
  refine ⟨fun c hc hlim ↦ ?_, fun hlim ↦ ?_⟩
  · have hc_tend : Tendsto
        (fun u : ℝ ↦ (u * |u| ^ ((n : ℝ) / 2 - 2)) • J) (𝓝[≠] c)
        (nhds ((c * |c| ^ ((n : ℝ) / 2 - 2)) • J)) := by
      have h1 : ContinuousAt (fun u : ℝ ↦ (u * |u| ^ ((n : ℝ) / 2 - 2)) • J) c :=
        ((continuousAt_id.mul ((continuousAt_id.abs.rpow_const
          (Or.inl (abs_ne_zero.mpr hc))))).smul continuousAt_const)
      exact h1.continuousWithinAt
    have heq : (fun u : ℝ ↦
          u • contravariantDensitisedTraceFreeEinsteinJet (u • G) (u • dG) (u • ddG)) =ᶠ[𝓝[≠] c]
        fun u : ℝ ↦ (u * |u| ^ ((n : ℝ) / 2 - 2)) • J := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (isOpen_ne.mem_nhds hc)] with u hu
      rw [contravariantDensitisedTraceFreeEinsteinJet_smul hu, smul_smul]
    have hzero : (c * |c| ^ ((n : ℝ) / 2 - 2)) • J = 0 :=
      tendsto_nhds_unique (hc_tend.congr' heq.symm) hlim
    have hcoeff : c * |c| ^ ((n : ℝ) / 2 - 2) ≠ 0 :=
      mul_ne_zero hc (Real.rpow_pos_of_pos (abs_pos.mpr hc) _).ne'
    exact hne ((smul_eq_zero.mp hzero).resolve_left hcoeff)
  · have hJ_pos : 0 < ‖J‖ := norm_pos_iff.mpr hne
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim (Metric.ball_mem_nhds 0 hJ_pos))
    let u : ℝ := max M 1
    have hu_ge : 1 ≤ u := le_max_right _ _
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu_ge
    have hball : ‖u • contravariantDensitisedTraceFreeEinsteinJet (u • G) (u • dG) (u • ddG)‖ <
        ‖J‖ := by
      simpa [Metric.mem_ball, dist_zero_right] using hM u (le_max_left _ _)
    have hexp : 0 ≤ (n : ℝ) / 2 - 2 + 1 := by
      have : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith
    have hpow_ge : 1 ≤ u ^ ((n : ℝ) / 2 - 2 + 1) := Real.one_le_rpow hu_ge hexp
    have hnorm : ‖u • contravariantDensitisedTraceFreeEinsteinJet (u • G) (u • dG) (u • ddG)‖ =
        u ^ ((n : ℝ) / 2 - 2 + 1) * ‖J‖ := by
      rw [contravariantDensitisedTraceFreeEinsteinJet_smul hu_pos.ne', smul_smul, norm_smul,
        abs_of_pos hu_pos, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hu_pos.le (Real.rpow_nonneg hu_pos.le _))]
      congr 1; conv_lhs => lhs; rw [← Real.rpow_one u]
      rw [← Real.rpow_add hu_pos, add_comm]
    nlinarith

end ScalingJets

section Witness

local instance instContMDiffCovariantDerivativeLeviCivitaWit {n : ℕ}
    (g : ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := EuclideanSpace ℝ (Fin n))) :
    ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
  g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative (le_refl ∞)

/-- Local normed group instance for bilinear maps on `EuclideanSpace ℝ (Fin n)`. -/
local instance instNormedAddCommGroupWitBilin (n : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- Local normed space instance for bilinear maps on `EuclideanSpace ℝ (Fin n)`. -/
local instance instNormedSpaceWitBilin (n : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

private def projEn {n : ℕ} (k : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj k

private def witnessWeightAt {n : ℕ} (hn : 3 ≤ n) (x₀ : EuclideanSpace ℝ (Fin n)) (k : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if k = ⟨0, by omega⟩ then -1
  else if k = ⟨1, by omega⟩ then 1 + (x ⟨0, by omega⟩ - x₀ ⟨0, by omega⟩) ^ 2 else 1

private theorem witnessWeightAt_apply_0 {n : ℕ} (hn : 3 ≤ n) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    witnessWeightAt hn x₀ ⟨0, by omega⟩ x = -1 := by simp [witnessWeightAt]

private theorem witnessWeightAt_apply_1 {n : ℕ} (hn : 3 ≤ n) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    witnessWeightAt hn x₀ ⟨1, by omega⟩ x = 1 + (x ⟨0, by omega⟩ - x₀ ⟨0, by omega⟩) ^ 2 := by
  have h10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
  simp [witnessWeightAt, h10]

private theorem witnessWeightAt_apply_gt1 {n : ℕ} (hn : 3 ≤ n) (x₀ x : EuclideanSpace ℝ (Fin n))
    {k : Fin n} (hk0 : k ≠ ⟨0, by omega⟩) (hk1 : k ≠ ⟨1, by omega⟩) :
    witnessWeightAt hn x₀ k x = 1 := by
  simp [witnessWeightAt, hk0, hk1]

private theorem witnessWeightAt_ne_zero {n : ℕ} (hn : 3 ≤ n) (x₀ : EuclideanSpace ℝ (Fin n))
    (k : Fin n) (x : EuclideanSpace ℝ (Fin n)) : witnessWeightAt hn x₀ k x ≠ 0 := by
  dsimp [witnessWeightAt]; split_ifs
  · norm_num
  · have : 0 ≤ (x ⟨0, by omega⟩ - x₀ ⟨0, by omega⟩) ^ 2 := sq_nonneg _; linarith
  · norm_num

private def witnessMetricAtCLM (n : ℕ) (hn : 3 ≤ n) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  ∑ k : Fin n, witnessWeightAt hn x₀ k x • ((projEn k).smulRight (projEn k))

private theorem witnessMetricAtCLM_apply (n : ℕ) (hn : 3 ≤ n)
    (x₀ x u v : EuclideanSpace ℝ (Fin n)) :
    witnessMetricAtCLM n hn x₀ x u v = ∑ k : Fin n, witnessWeightAt hn x₀ k x * (u k * v k) := by
  simp only [witnessMetricAtCLM, sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, projEn, EuclideanSpace.coe_proj]

/-- Concrete `n`-dimensional Lorentzian metric centred at `x₀`:
`ds² = -dx₀² + (1 + (x₀ - (x₀)₀)²) dx₁² + ∑_{k ≥ 2} dxₖ²` on `EuclideanSpace ℝ (Fin n)`
for `n ≥ 3`, whose trace-free Einstein tensor is nonzero at `x₀`. -/
def lorentzianWitnessMetricAt (n : ℕ) (hn : 3 ≤ n) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := EuclideanSpace ℝ (Fin n)) where
  toContMDiffSection :=
    { toFun := fun x : EuclideanSpace ℝ (Fin n) ↦
        (witnessMetricAtCLM n hn x₀ x : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x →L[ℝ]
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x →L[ℝ] ℝ)
      contMDiff_toFun := fun a ↦ (contMDiffAt_section_iff a).2 <| by
        let E := EuclideanSpace ℝ (Fin n); let I := 𝓘(ℝ, E)
        have hwt (k : Fin n) : ContDiff ℝ ∞ (witnessWeightAt hn x₀ k) := by
          by_cases h0 : k = ⟨0, by omega⟩
          · subst h0
            rw [show witnessWeightAt hn x₀ ⟨0, by omega⟩ = fun _ ↦ (-1 : ℝ) from
              funext fun x ↦ witnessWeightAt_apply_0 hn x₀ x]
            exact contDiff_const
          · by_cases h1 : k = ⟨1, by omega⟩
            · subst h1
              rw [show witnessWeightAt hn x₀ ⟨1, by omega⟩ =
                  fun x ↦ 1 + (projEn ⟨0, by omega⟩ x - x₀ ⟨0, by omega⟩) ^ 2 from
                funext fun x ↦ witnessWeightAt_apply_1 hn x₀ x]
              exact contDiff_const.add
                (((projEn ⟨0, by omega⟩).contDiff.sub contDiff_const).pow 2)
            · rw [show witnessWeightAt hn x₀ k = fun _ ↦ (1 : ℝ) from
                funext fun x ↦ witnessWeightAt_apply_gt1 hn x₀ x h0 h1]
              exact contDiff_const
        have hs : ContDiff ℝ ∞ (witnessMetricAtCLM n hn x₀) := ContDiff.sum fun k _ ↦
          (ContinuousLinearMap.toSpanSingleton ℝ
            ((projEn k).smulRight (projEn k))).contDiff.comp (hwt k)
        refine (contMDiffAt_iff_contDiffAt.mpr hs.contDiffAt :
            ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ (witnessMetricAtCLM n hn x₀) a
          ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ContinuousLinearMap.ext
            fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_)
        let b : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ := witnessMetricAtCLM n hn x₀ y
        change ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
          (fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) a) ⟨y, b⟩).2 v w =
          witnessMetricAtCLM n hn x₀ y v w
        simp only [hom_trivializationAt_apply]
        rw [inCoordinates_apply_eq₂ (by simp) (by simp) (by simp)]
        simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
          LinearMap.id_apply]
        have hsymm (u : E) : (trivializationAt E (TangentSpace I) a).symm y u = u := by
          have h := (trivializationAt E (TangentSpace I) a).symm_apply_apply_mk
            (by simp : y ∈ (trivializationAt E (TangentSpace I) a).baseSet) (u : TangentSpace I y)
          rwa [trivializationAt_model_space_apply] at h
        rw [hsymm v, hsymm w]; rfl }
  symm x := ⟨fun u v ↦ by
    let u' : EuclideanSpace ℝ (Fin n) := u; let v' : EuclideanSpace ℝ (Fin n) := v
    change witnessMetricAtCLM n hn x₀ x u' v' = witnessMetricAtCLM n hn x₀ x v' u'
    simp only [witnessMetricAtCLM_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring⟩
  nondegenerate x := by
    have hsep : (witnessMetricAtCLM n hn x₀ x).toBilinForm.SeparatingLeft := fun u hu ↦ by
      ext k; have hk := hu (EuclideanSpace.basisFun (Fin n) ℝ k)
      simp only [ContinuousLinearMap.toBilinForm_apply, witnessMetricAtCLM_apply,
        EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_eq_zero,
        witnessWeightAt_ne_zero hn x₀ k x, false_or] at hk
      rw [PiLp.zero_apply]; exact hk
    exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by
      let u' : EuclideanSpace ℝ (Fin n) := u; let v' : EuclideanSpace ℝ (Fin n) := v
      change witnessMetricAtCLM n hn x₀ x v' u' = 0
      rw [show witnessMetricAtCLM n hn x₀ x v' u' = witnessMetricAtCLM n hn x₀ x u' v' from by
        simp only [witnessMetricAtCLM_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      exact hv u⟩

@[simp] theorem lorentzianWitnessMetricAt_apply (n : ℕ) (hn : 3 ≤ n)
    (x₀ x u v : EuclideanSpace ℝ (Fin n)) :
    lorentzianWitnessMetricAt n hn x₀ x u v =
      ∑ k : Fin n, (if k.1 = (0 : ℕ) then -1
        else if k.1 = (1 : ℕ) then 1 + (x ⟨0, by omega⟩ - x₀ ⟨0, by omega⟩) ^ 2 else 1) *
          (u k * v k) := by
  rw [show lorentzianWitnessMetricAt n hn x₀ x u v = witnessMetricAtCLM n hn x₀ x u v from rfl,
    witnessMetricAtCLM_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [witnessWeightAt, Fin.ext_iff]

/-- Concrete `n`-dimensional Lorentzian metric `ds² = -dx₀² + (1 + x₀²) dx₁² + ∑_{k ≥ 2} dxₖ²`
on `EuclideanSpace ℝ (Fin n)` for `n ≥ 3`, centred at `0`. -/
def lorentzianWitnessMetric (n : ℕ) (hn : 3 ≤ n) :
    ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := EuclideanSpace ℝ (Fin n)) :=
  lorentzianWitnessMetricAt n hn 0

theorem lorentzianWitnessMetric_def (n : ℕ) (hn : 3 ≤ n) :
    lorentzianWitnessMetric n hn = lorentzianWitnessMetricAt n hn 0 := by rfl

@[simp] theorem lorentzianWitnessMetric_apply (n : ℕ) (hn : 3 ≤ n)
    (x u v : EuclideanSpace ℝ (Fin n)) :
    lorentzianWitnessMetric n hn x u v =
      ∑ k : Fin n, (if k.1 = (0 : ℕ) then -1
        else if k.1 = (1 : ℕ) then 1 + (x ⟨0, by omega⟩) ^ 2 else 1) * (u k * v k) := by
  simp [lorentzianWitnessMetric_def, lorentzianWitnessMetricAt_apply]

/-- `lorentzianWitnessMetricAt n hn x₀` is a Lorentzian metric of signature `(n - 1, 1)` on
`EuclideanSpace ℝ (Fin n)` for every `n ≥ 3`. -/
theorem isLorentzianMetric_lorentzianWitnessMetricAt (n : ℕ) (hn : 3 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsLorentzianMetric (n - 1) (lorentzianWitnessMetricAt n hn x₀) := by
  refine isLorentzianMetric_of_signature_eq (x₀ := x₀) ?_
  let g0 := (lorentzianWitnessMetricAt n hn x₀ x₀).toBilinForm
  let e : Fin n → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x₀ :=
    EuclideanSpace.basisFun (Fin n) ℝ
  have hval (i j : Fin n) :
      g0 (e i) (e j) = if i = j then (if i.1 = (0 : ℕ) then -1 else 1) else 0 := by
    change lorentzianWitnessMetricAt n hn x₀ x₀
      (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j) = _
    simp only [lorentzianWitnessMetricAt_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.single, PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    rcases eq_or_ne i j with rfl | hij
    · split_ifs <;> norm_num
    · simp [hij, Ne.symm hij]
  have hortho : g0.iIsOrtho e := by
    rw [LinearMap.BilinForm.iIsOrtho_def]; intro i j hij
    rw [hval i j, ite_eq_right_iff.mpr fun h ↦ False.elim (hij h)]
  have hdiag (i : Fin n) : g0 (e i) (e i) = if i.1 = (0 : ℕ) then -1 else 1 := by
    rw [hval i i, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
  let i0 : Fin n := ⟨0, by omega⟩
  have hneg_le : 1 ≤ sigNeg g0.toQuadraticMap := by
    simpa using g0.card_le_sigNeg_toQuadraticMap_of_iIsOrtho (v := fun _ : Unit ↦ e i0)
      (fun _ _ h ↦ False.elim (h rfl)) fun _ ↦ by rw [hdiag i0]; simp [i0]
  have hpos_le : n - 1 ≤ sigPos g0.toQuadraticMap := by
    let posIdx := { i : Fin n // ¬ i.1 = (0 : ℕ) }
    have hcard : Fintype.card posIdx = n - 1 := by
      have hcompl := Fintype.card_subtype_compl (fun i : Fin n ↦ ¬ i.1 = (0 : ℕ))
      have h1 : Fintype.card { i : Fin n // ¬ ¬ i.1 = (0 : ℕ) } = 1 :=
        Fintype.card_eq_one_iff.2 ⟨⟨i0, not_not.mpr rfl⟩,
          fun ⟨_, hj⟩ ↦ Subtype.ext (Fin.ext (not_not.mp hj))⟩
      dsimp [posIdx]; rw [Fintype.card_fin, h1] at hcompl; omega
    have hle := g0.card_le_sigPos_toQuadraticMap_of_iIsOrtho (v := fun p : posIdx ↦ e p.1)
      (fun _ _ hpq ↦ hortho fun h ↦ hpq (Subtype.ext h))
      fun p ↦ by rw [hdiag p.1, ite_eq_right_iff.mpr fun h ↦ False.elim (p.2 h)]; norm_num
    rwa [hcard] at hle
  have hsum : sigPos g0.toQuadraticMap + sigNeg g0.toQuadraticMap = n := by
    have hs := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate g0.toQuadraticMap
      (((lorentzianWitnessMetricAt n hn x₀).nondegenerate x₀).toQuadraticMap
        (LinearMap.BilinForm.isSymm_iff_flip.mp ((lorentzianWitnessMetricAt n hn x₀).symm x₀)))
    rwa [show Module.finrank ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x₀) = n from by
        change Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n; simp [finrank_euclideanSpace]] at hs
  refine Prod.ext ?_ ?_
  · simp only [ContMDiffNondegenerateMetric.signature_fst]
    change sigPos g0.toQuadraticMap = n - 1; omega
  · simp only [ContMDiffNondegenerateMetric.signature_snd]
    change sigNeg g0.toQuadraticMap = 1; omega

/-- `lorentzianWitnessMetric n hn` is a Lorentzian metric of signature `(n - 1, 1)` on
`EuclideanSpace ℝ (Fin n)` for every `n ≥ 3`. -/
theorem isLorentzianMetric_lorentzianWitnessMetric (n : ℕ) (hn : 3 ≤ n) :
    IsLorentzianMetric (n - 1) (lorentzianWitnessMetric n hn) :=
  isLorentzianMetric_lorentzianWitnessMetricAt n hn 0

private lemma chartMetric_witnessAt_eq {n : ℕ} (hn : 3 ≤ n) (x₀ a z : EuclideanSpace ℝ (Fin n))
    (p q : Fin n) :
    let e₀ := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (lorentzianWitnessMetricAt n hn x₀).chartMetric a z (e₀ p) (e₀ q) =
      if p = q then witnessWeightAt hn x₀ p z else 0 := by
  intro e₀
  let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
  have hhz : extChartAt I a z = z := by simp [I]
  have hbase_z : z ∈ (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) a).baseSet :=
    by simp
  conv_lhs => rw [← hhz]
  rw [(lorentzianWitnessMetricAt n hn x₀).chartMetric_extChartAt_apply_basis e₀ (by simp),
    (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) a).localFrame_apply_of_mem_baseSet
      e₀ hbase_z,
    (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) a).localFrame_apply_of_mem_baseSet
      e₀ hbase_z]
  simp only [TauCeti.Manifold.basisAt_apply, TangentBundle.symmL_model_space]
  change lorentzianWitnessMetricAt n hn x₀ z (EuclideanSpace.basisFun (Fin n) ℝ p)
    (EuclideanSpace.basisFun (Fin n) ℝ q) = _
  simp only [lorentzianWitnessMetricAt_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.single, PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  by_cases hpq : p = q <;> simp [hpq, eq_comm, witnessWeightAt, Fin.ext_iff]

private lemma fderiv_chartMetric_witnessAt_eq {n : ℕ} (hn : 3 ≤ n)
    (x₀ a z : EuclideanSpace ℝ (Fin n)) (c p q : Fin n) :
    let e₀ := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    fderiv ℝ (fun z' ↦ (lorentzianWitnessMetricAt n hn x₀).chartMetric a z' (e₀ p) (e₀ q)) z
        (e₀ c) =
      if p = q ∧ p = ⟨1, by omega⟩ ∧ c = ⟨0, by omega⟩ then
        2 * (z ⟨0, by omega⟩ - x₀ ⟨0, by omega⟩)
      else 0 := by
  intro e₀
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [Fin.ext_iff, i0, i1]
  have hd_quad :
      fderiv ℝ (fun z' : EuclideanSpace ℝ (Fin n) ↦ 1 + (z' i0 - x₀ i0) ^ 2) z (e₀ c) =
        if c = i0 then 2 * (z i0 - x₀ i0) else 0 := by
    have hd : HasFDerivAt
        (fun z' : EuclideanSpace ℝ (Fin n) ↦ 1 + (projEn i0 z' - x₀ i0) ^ 2)
        ((2 * (projEn i0 z - x₀ i0)) • projEn i0) z := by
      have hsub : HasFDerivAt (fun z' ↦ projEn i0 z' - x₀ i0) (projEn i0) z := by
        simpa using (projEn i0).hasFDerivAt.fun_sub (hasFDerivAt_const (x₀ i0) z)
      convert (hasFDerivAt_const (1 : ℝ) z).fun_add (hsub.pow 2) using 1
      ext v; simp [nsmul_eq_mul]
    rw [show (fun z' : EuclideanSpace ℝ (Fin n) ↦ 1 + (z' i0 - x₀ i0) ^ 2) =
      fun z' ↦ 1 + (projEn i0 z' - x₀ i0) ^ 2 from rfl, hd.fderiv, smul_apply, smul_eq_mul]
    by_cases hc0 : c = i0 <;> simp [e₀, projEn, hc0, Ne.symm]
  rw [show (fun z' ↦ (lorentzianWitnessMetricAt n hn x₀).chartMetric a z' (e₀ p) (e₀ q)) =
    fun z' ↦ if p = q then witnessWeightAt hn x₀ p z' else 0 from
      funext fun z' ↦ chartMetric_witnessAt_eq hn x₀ a z' p q]
  by_cases hpq : p = q
  · subst hpq; simp only [true_and, ↓reduceIte]
    by_cases h0 : p = i0
    · subst h0
      rw [show (fun z' ↦ witnessWeightAt hn x₀ i0 z') = fun _ ↦ (-1 : ℝ) from
        funext fun z' ↦ witnessWeightAt_apply_0 hn x₀ z']
      simp [show i0 = ⟨0, by omega⟩ from rfl]
    · by_cases h1 : p = i1
      · subst h1
        rw [show (fun z' ↦ witnessWeightAt hn x₀ i1 z') =
            fun z' ↦ 1 + (z' i0 - x₀ i0) ^ 2 from
          funext fun z' ↦ witnessWeightAt_apply_1 hn x₀ z']
        simpa [i1, i0] using hd_quad
      · rw [show (fun z' ↦ witnessWeightAt hn x₀ p z') = fun _ ↦ (1 : ℝ) from
          funext fun z' ↦ witnessWeightAt_apply_gt1 hn x₀ z' h0 h1]
        simp [show p ≠ ⟨1, by omega⟩ from h1]
  · simp [hpq]

private lemma fderiv2_chartMetric_witnessAt_eq {n : ℕ} (hn : 3 ≤ n)
    (x₀ a z : EuclideanSpace ℝ (Fin n)) (m c p q : Fin n) :
    let e₀ := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    fderiv ℝ (fun w ↦ fderiv ℝ
        (fun z' ↦ (lorentzianWitnessMetricAt n hn x₀).chartMetric a z' (e₀ p) (e₀ q)) w (e₀ c))
        z (e₀ m) =
      if p = q ∧ p = ⟨1, by omega⟩ ∧ c = ⟨0, by omega⟩ ∧ m = ⟨0, by omega⟩ then 2 else 0 := by
  intro e₀
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  rw [show (fun w ↦ fderiv ℝ (fun z' ↦
        (lorentzianWitnessMetricAt n hn x₀).chartMetric a z' (e₀ p) (e₀ q)) w (e₀ c)) =
      fun w ↦ if p = q ∧ p = i1 ∧ c = i0 then 2 * (w i0 - x₀ i0) else 0 from
    funext fun w ↦ fderiv_chartMetric_witnessAt_eq hn x₀ a w c p q]
  by_cases hpq : p = q
  · subst hpq; simp only [true_and]
    by_cases h1 : p = i1
    · subst h1; simp only [true_and]
      by_cases hc : c = i0
      · subst hc; simp only [↓reduceIte, i1, i0, true_and]
        have hd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ 2 * (projEn i0 w - x₀ i0))
            ((2 : ℝ) • projEn i0) z := by
          simpa using ((projEn i0).hasFDerivAt.fun_sub (hasFDerivAt_const (x₀ i0) z)).const_mul 2
        rw [show (fun w : EuclideanSpace ℝ (Fin n) ↦ 2 * (w i0 - x₀ i0)) =
            fun w ↦ 2 * (projEn i0 w - x₀ i0) from rfl, hd.fderiv, smul_apply, smul_eq_mul]
        by_cases hm : m = i0 <;> simp [e₀, projEn, hm, Ne.symm, i0]
      · simp [hc, i0]
    · simp [h1, i1]
  · simp [hpq]

/-- At `x₀`, both the covariant and contravariant densitised trace-free Einstein tensors of
`lorentzianWitnessMetricAt n hn x₀` are nonzero. -/
theorem densitisedTraceFreeEinsteinTensor_lorentzianWitnessMetricAt_ne_zero (n : ℕ) (hn : 3 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    let g := lorentzianWitnessMetricAt n hn x₀
    let e2 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.basisFun (Fin n) ℝ ⟨2, by omega⟩
    let e2star : StrongDual ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x₀) :=
      ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.dualBasis ⟨2, by omega⟩).toContinuousLinearMap
    traceFreeEinsteinTensor g x₀ e2 e2 = -(2 : ℝ) / n ∧
      densitisedTraceFreeEinsteinTensor g x₀ x₀ ≠ 0 ∧
      contravariantTraceFreeEinsteinTensor g x₀ e2star e2star = -(2 : ℝ) / n ∧
      contravariantDensitisedTraceFreeEinsteinTensor g x₀ x₀ ≠ 0 := by
  intro g e2 e2star
  let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)); let e₀ := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [Fin.ext_iff, i0, i1]
  have hy : x₀ ∈ (extChartAt I x₀).source := mem_extChartAt_source x₀
  have hint : extChartAt I x₀ x₀ ∈ interior (range I) := by simp [I]
  have hz0 : extChartAt I x₀ x₀ = x₀ := by simp [I]
  let G := LinearMap.toMatrix₂ e₀ e₀ (g.chartMetric x₀ (extChartAt I x₀ x₀)).toBilinForm
  let dG (a p q : Fin n) :=
    fderiv ℝ (fun z ↦ g.chartMetric x₀ z (e₀ p) (e₀ q)) (extChartAt I x₀ x₀) (e₀ a)
  let ddG (m a p q : Fin n) := fderiv ℝ
    (fun z ↦ fderiv ℝ (fun z' ↦ g.chartMetric x₀ z' (e₀ p) (e₀ q)) z (e₀ a))
    (extChartAt I x₀ x₀) (e₀ m)
  have hG_val (p q : Fin n) : G p q = if p = q then (if p = i0 then -1 else 1) else 0 := by
    dsimp only [G]; rw [LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply,
      chartMetric_witnessAt_eq, hz0]; by_cases hpq : p = q <;> simp [hpq, witnessWeightAt, i0]
  have hG_inv (p q : Fin n) : G⁻¹ p q = if p = q then (if p = i0 then -1 else 1) else 0 := by
    have hinv : G⁻¹ = G := Matrix.inv_eq_right_inv <| by
      rw [show G = Matrix.diagonal (fun p : Fin n ↦ if p = i0 then (-1 : ℝ) else 1) from by
        ext a b; rw [hG_val, Matrix.diagonal_apply], Matrix.diagonal_mul_diagonal]
      ext a b; simp only [Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; by_cases ha0 : a = i0 <;> simp [ha0]
      · simp [hab]
    rw [hinv, hG_val]
  have hdG_zero (a p q : Fin n) : dG a p q = 0 := by
    dsimp only [dG]; rw [fderiv_chartMetric_witnessAt_eq, hz0]; simp
  have hddG_zero (m a p q : Fin n) :
      ddG m a p q = if p = i1 ∧ q = i1 ∧ a = i0 ∧ m = i0 then 2 else 0 := by
    dsimp only [ddG]; rw [fderiv2_chartMetric_witnessAt_eq]
    congr 1; exact propext ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h2, h1 ▸ h2, h3, h4⟩,
      fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1.trans h2.symm, h1, h3, h4⟩⟩
  have hGinv_mul (k : Fin n) (F : Fin n → ℝ) :
      (∑ l, G⁻¹ k l * F l) = (if k = i0 then -1 else 1) * F k := by
    rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [hG_inv, Ne.symm hlk]) (by simp), hG_inv]
    simp
  have hDΓ (m i j k : Fin n) : christoffelDerivOfJet G dG ddG m i j k =
      if m = i0 ∧ k = i1 ∧ ((i = i0 ∧ j = i1) ∨ (i = i1 ∧ j = i0)) then 1
      else if m = i0 ∧ k = i0 ∧ i = i1 ∧ j = i1 then 1 else 0 := by
    rw [christoffelDerivOfJet_def]
    simp_rw [hdG_zero, zero_mul, Finset.sum_const_zero, sub_zero]
    rw [hGinv_mul]
    simp only [hddG_zero]
    rcases eq_or_ne m i0 with rfl | hm0
    · rcases eq_or_ne k i0 with rfl | hk0
      · by_cases hij : i = i1 ∧ j = i1
        · simp [h01, hij]
        · simp [h01, hij]
      · rcases eq_or_ne k i1 with rfl | hk1
        · by_cases h1 : i = i0 ∧ j = i1 <;> by_cases h2 : i = i1 ∧ j = i0
          · exact absurd (h1.1.symm.trans h2.1) h01
          · obtain ⟨rfl, rfl⟩ := h1; simp [h01.symm]
          · obtain ⟨rfl, rfl⟩ := h2; simp [h01.symm]
          · have h1' : ¬ (j = i1 ∧ i = i0) := fun h ↦ h1 ⟨h.2, h.1⟩
            simp [h01.symm, h1, h2, h1']
        · simp [hk0, hk1]
    · simp [hm0]
  have hRic (j k : Fin n) : ricciOfJet G dG ddG j k =
      if j = i0 ∧ k = i0 then -1 else if j = i1 ∧ k = i1 then 1 else 0 := by
    simp only [ricciOfJet_def, riemannOfJet_def, christoffelOfJet_def, hdG_zero, add_zero,
      sub_self, mul_zero, Finset.sum_const_zero, hDΓ]
    have hsum_term (i : Fin n) :
        (if i = i0 ∧ i = i1 ∧ ((j = i0 ∧ k = i1) ∨ (j = i1 ∧ k = i0)) then (1 : ℝ)
          else if i = i0 ∧ i = i0 ∧ j = i1 ∧ k = i1 then 1 else 0) -
         (if j = i0 ∧ i = i1 ∧ ((i = i0 ∧ k = i1) ∨ (i = i1 ∧ k = i0)) then 1
          else if j = i0 ∧ i = i0 ∧ i = i1 ∧ k = i1 then 1 else 0) =
        if j = i1 ∧ k = i1 then (if i = i0 then (1 : ℝ) else 0)
        else if j = i0 ∧ k = i0 then (if i = i1 then (-1 : ℝ) else 0) else 0 := by
      rcases eq_or_ne i i0 with rfl | hi0
      · simp [h01]
      · rcases eq_or_ne i i1 with rfl | hi1
        · by_cases h1 : j = i1 ∧ k = i1
          · obtain ⟨rfl, rfl⟩ := h1; simp [h01.symm]
          · by_cases h0 : j = i0 ∧ k = i0 <;> simp [h01, h01.symm, h1, h0]
        · simp [hi0, hi1]
    simp_rw [hsum_term]
    by_cases h11 : j = i1 ∧ k = i1
    · simp [h11, h01.symm]
    · by_cases h00 : j = i0 ∧ k = i0 <;> simp [h11, h00, h01]
  have hScal : scalarCurvatureOfJet G dG ddG = 2 := by
    rw [scalarCurvatureOfJet_def, Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      show G⁻¹ j k * ∑ i, riemannOfJet G dG ddG i j k i =
        (if j = i0 ∧ k = i0 then (1 : ℝ) else 0) + (if j = i1 ∧ k = i1 then 1 else 0) from by
        rw [← ricciOfJet_def, hG_inv, hRic]
        rcases eq_or_ne j i0 with rfl | hj0
        · rcases eq_or_ne k i0 with rfl | hk0
          · simp [h01]
          · simp [hk0, h01]
        · rcases eq_or_ne j i1 with rfl | hj1
          · rcases eq_or_ne k i1 with rfl | hk1
            · simp [hj0]
            · simp [hj0, hk1]
          · simp [hj0, hj1]]
    simp [Finset.sum_add_distrib, ite_and]; norm_num
  have hvol_pos := (g.chartVolumeDensity_pos x₀ (mem_baseSet_trivializationAt _ _ _)).ne'
  let e2T : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x₀ := e2
  have hRic_e2 : g.leviCivitaConnection.ricciTensor x₀ e2T e2T = 0 := by
    have hbase0 : x₀ ∈ (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) x₀).baseSet :=
      by simp
    have he2 : (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) x₀).basisAt e₀ hbase0
        i2 = e2T := by rw [TauCeti.Manifold.basisAt_apply, TangentBundle.symmL_model_space]; rfl
    simpa [G, dG, ddG, he2] using
      (ricciTensor_eq_ricciOfJet g e₀ hy hint i2 i2).trans
        (by rw [hRic]; simp [Fin.ext_iff, i0, i1, i2])
  have hScal_g : g.scalarCurvature g.leviCivitaConnection x₀ = 2 :=
    (scalarCurvature_eq_scalarCurvatureOfJet_nondegenerate g e₀ hy hint).trans hScal
  have hge2 : g x₀ e2T e2T = 1 := by
    change lorentzianWitnessMetricAt n hn x₀ x₀ (EuclideanSpace.basisFun (Fin n) ℝ i2)
      (EuclideanSpace.basisFun (Fin n) ℝ i2) = 1
    simp [lorentzianWitnessMetricAt_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.single,
      PiLp.single_apply, i2]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp [finrank_euclideanSpace]
  have htf_cov : traceFreeEinsteinTensor g x₀ e2T e2T = -(2 : ℝ) / n := by
    simp only [traceFreeEinsteinTensor_apply, hRic_e2, hScal_g, hge2, hdim]; ring
  let e₀T : Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x₀) := e₀
  have hsharp_e2 : g.sharp x₀ e2star.toLinearMap = e2T := by
    rw [eq_comm, g.eq_sharp_iff]; intro w; rw [← e₀T.sum_repr w]
    simp only [map_sum, map_smul, smul_eq_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : g x₀ e2T (e₀T k) = if i2 = k then 1 else 0 := by
      change lorentzianWitnessMetricAt n hn x₀ x₀ (EuclideanSpace.basisFun (Fin n) ℝ i2)
        (EuclideanSpace.basisFun (Fin n) ℝ k) = _
      simp only [lorentzianWitnessMetricAt_apply, EuclideanSpace.basisFun_apply,
        EuclideanSpace.single, PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      by_cases h2k : i2 = k
      · subst h2k; simp [i2]
      · simp [h2k, Ne.symm h2k]
    have hdual : e2star.toLinearMap (e₀T k) = if i2 = k then 1 else 0 := by
      change e₀.dualBasis i2 (e₀ k) = _; by_cases h2k : i2 = k
      · subst h2k; simp
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h2k h), e₀.dualBasis_apply, e₀.repr_self,
          Finsupp.single_eq_of_ne h2k]
    rw [hk, hdual]
  have htf_contra : contravariantTraceFreeEinsteinTensor g x₀ e2star e2star = -(2 : ℝ) / n := by
    rw [contravariantTraceFreeEinsteinTensor_apply, contravariantRicciTensor_apply,
      inverseMetric_apply, hsharp_e2, hRic_e2, hScal_g, hdim,
      show e2star e2T = 1 from by change e₀.dualBasis i2 (e₀ i2) = 1; simp]; ring
  have hne : (-(2 : ℝ) / n) ≠ 0 := div_ne_zero (by norm_num) (by positivity)
  exact ⟨htf_cov,
    fun h ↦ mul_ne_zero hvol_pos hne (by simpa [htf_cov] using congrArg (fun L ↦ L e2T e2T) h),
    htf_contra,
    fun h ↦ mul_ne_zero hvol_pos hne
      (by simpa [htf_contra] using congrArg (fun L ↦ L e2star e2star) h)⟩

/-- At `0`, both the covariant and contravariant densitised trace-free Einstein tensors of
`lorentzianWitnessMetric n hn` are nonzero. -/
theorem densitisedTraceFreeEinsteinTensor_lorentzianWitnessMetric_ne_zero (n : ℕ) (hn : 3 ≤ n) :
    let g := lorentzianWitnessMetric n hn
    let x0 : EuclideanSpace ℝ (Fin n) := 0
    let e2 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.basisFun (Fin n) ℝ ⟨2, by omega⟩
    let e2star : StrongDual ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x0) :=
      ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.dualBasis ⟨2, by omega⟩).toContinuousLinearMap
    traceFreeEinsteinTensor g x0 e2 e2 = -(2 : ℝ) / n ∧
      densitisedTraceFreeEinsteinTensor g x0 x0 ≠ 0 ∧
      contravariantTraceFreeEinsteinTensor g x0 e2star e2star = -(2 : ℝ) / n ∧
      contravariantDensitisedTraceFreeEinsteinTensor g x0 x0 ≠ 0 :=
  densitisedTraceFreeEinsteinTensor_lorentzianWitnessMetricAt_ne_zero n hn 0

/-- Exact scalar curvature of `lorentzianWitnessMetricAt n hn x₀` at every point `z`:
`R(z) = 2 / (1 + (z₀ - (x₀)₀)²)²`. -/
theorem scalarCurvature_lorentzianWitnessMetricAt_eq (n : ℕ) (hn : 3 ≤ n)
    (x₀ z : EuclideanSpace ℝ (Fin n)) :
    (lorentzianWitnessMetricAt n hn x₀).scalarCurvature
        (lorentzianWitnessMetricAt n hn x₀).leviCivitaConnection z =
      2 / (1 + (z ⟨0, by omega⟩ - x₀ ⟨0, by omega⟩) ^ 2) ^ 2 := by
  let g := lorentzianWitnessMetricAt n hn x₀
  let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)); let e₀ := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [Fin.ext_iff, i0, i1]
  have hy : z ∈ (extChartAt I z).source := mem_extChartAt_source z
  have hint : extChartAt I z z ∈ interior (range I) := by simp [I]
  have hzz : extChartAt I z z = z := by simp [I]
  let t : ℝ := z i0 - x₀ i0
  let w : ℝ := 1 + t ^ 2
  have hw_pos : 0 < w := by dsimp [w]; positivity
  have hw_ne : w ≠ 0 := hw_pos.ne'
  let G := LinearMap.toMatrix₂ e₀ e₀ (g.chartMetric z (extChartAt I z z)).toBilinForm
  let dG (a p q : Fin n) :=
    fderiv ℝ (fun z' ↦ g.chartMetric z z' (e₀ p) (e₀ q)) (extChartAt I z z) (e₀ a)
  let ddG (m a p q : Fin n) := fderiv ℝ
    (fun w' ↦ fderiv ℝ (fun z' ↦ g.chartMetric z z' (e₀ p) (e₀ q)) w' (e₀ a))
    (extChartAt I z z) (e₀ m)
  have hG_val (p q : Fin n) :
      G p q = if p = q then (if p = i0 then -1 else if p = i1 then w else 1) else 0 := by
    dsimp only [G]; rw [LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply,
      chartMetric_witnessAt_eq, hzz]
    by_cases hpq : p = q <;> simp [hpq, witnessWeightAt, i0, i1, w, t]
  have hG_inv (p q : Fin n) :
      G⁻¹ p q = if p = q then (if p = i0 then -1 else if p = i1 then w⁻¹ else 1) else 0 := by
    let Ginv : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.diagonal fun p : Fin n ↦ if p = i0 then -1 else if p = i1 then w⁻¹ else 1
    have hinv : G⁻¹ = Ginv := Matrix.inv_eq_right_inv <| by
      rw [show G = Matrix.diagonal (fun p : Fin n ↦
          if p = i0 then (-1 : ℝ) else if p = i1 then w else 1) from by
        ext a b; rw [hG_val, Matrix.diagonal_apply], Matrix.diagonal_mul_diagonal]
      ext a b; simp only [Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; by_cases ha0 : a = i0
        · simp [ha0]
        · by_cases ha1 : a = i1 <;> simp [ha0, ha1, h01.symm, mul_inv_cancel₀ hw_ne]
      · simp [hab]
    rw [hinv]; simp [Ginv, Matrix.diagonal_apply]
  have hdG_val (a p q : Fin n) :
      dG a p q = if p = i1 ∧ q = i1 ∧ a = i0 then 2 * t else 0 := by
    dsimp only [dG]; rw [fderiv_chartMetric_witnessAt_eq, hzz]
    congr 1; exact propext ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1 ▸ h2, h3⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1.trans h2.symm, h1, h3⟩⟩
  have hddG_val (m a p q : Fin n) :
      ddG m a p q = if p = i1 ∧ q = i1 ∧ a = i0 ∧ m = i0 then 2 else 0 := by
    dsimp only [ddG]; rw [fderiv2_chartMetric_witnessAt_eq]
    congr 1; exact propext ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h2, h1 ▸ h2, h3, h4⟩,
      fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1.trans h2.symm, h1, h3, h4⟩⟩
  have hGinv_mul (k : Fin n) (F : Fin n → ℝ) :
      (∑ l, G⁻¹ k l * F l) =
        (if k = i0 then -1 else if k = i1 then w⁻¹ else 1) * F k := by
    rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [hG_inv, Ne.symm hlk]) (by simp), hG_inv]
    simp
  have hΓ (i j k : Fin n) : christoffelOfJet G dG i j k =
      if k = i1 ∧ ((i = i0 ∧ j = i1) ∨ (i = i1 ∧ j = i0)) then t / w
      else if k = i0 ∧ i = i1 ∧ j = i1 then t else 0 := by
    rw [christoffelOfJet_def, hGinv_mul]
    simp only [hdG_val]
    rcases eq_or_ne k i0 with rfl | hk0
    · by_cases hij : i = i1 ∧ j = i1
      · simp [h01, hij]
      · simp [h01, hij]
    · rcases eq_or_ne k i1 with rfl | hk1
      · by_cases h1 : i = i0 ∧ j = i1 <;> by_cases h2 : i = i1 ∧ j = i0
        · exact absurd (h1.1.symm.trans h2.1) h01
        · obtain ⟨rfl, rfl⟩ := h1; simp [h01.symm]; ring
        · obtain ⟨rfl, rfl⟩ := h2; simp [h01.symm]; ring
        · have h1' : ¬ (j = i1 ∧ i = i0) := fun h ↦ h1 ⟨h.2, h.1⟩
          simp [h01.symm, h1, h2, h1']
      · simp [hk0, hk1]
  have hDΓ (m i j k : Fin n) : christoffelDerivOfJet G dG ddG m i j k =
      if m = i0 ∧ k = i1 ∧ ((i = i0 ∧ j = i1) ∨ (i = i1 ∧ j = i0)) then (1 - t ^ 2) / w ^ 2
      else if m = i0 ∧ k = i0 ∧ i = i1 ∧ j = i1 then 1 else 0 := by
    have hq (l : Fin n) : (∑ q, dG m q l * christoffelOfJet G dG i j q) =
        if l = i1 ∧ m = i0 ∧ ((i = i0 ∧ j = i1) ∨ (i = i1 ∧ j = i0)) then
          2 * t * (t / w) else 0 := by
      have hterm (q : Fin n) : dG m q l * christoffelOfJet G dG i j q =
          if q = i1 then
            (if l = i1 ∧ m = i0 ∧ ((i = i0 ∧ j = i1) ∨ (i = i1 ∧ j = i0)) then
              2 * t * (t / w) else 0) else 0 := by
        rw [hdG_val, hΓ]
        rcases eq_or_ne q i1 with rfl | hq1
        · rcases eq_or_ne m i0 with rfl | hm0
          · rcases eq_or_ne l i1 with rfl | hl1
            · by_cases hij : (i = i0 ∧ j = i1) ∨ (i = i1 ∧ j = i0) <;> simp [h01.symm, hij]
            · simp [hl1]
          · simp [hm0]
        · simp [hq1]
      simp_rw [hterm]
      simp
    rw [christoffelDerivOfJet_def]
    simp_rw [hq]
    rw [hGinv_mul]
    simp only [hddG_val]
    rcases eq_or_ne m i0 with rfl | hm0
    · rcases eq_or_ne k i0 with rfl | hk0
      · by_cases hij : i = i1 ∧ j = i1
        · simp [h01, hij]
        · simp [h01, hij]
      · rcases eq_or_ne k i1 with rfl | hk1
        · by_cases h1 : i = i0 ∧ j = i1 <;> by_cases h2 : i = i1 ∧ j = i0
          · exact absurd (h1.1.symm.trans h2.1) h01
          · obtain ⟨rfl, rfl⟩ := h1; simp [h01.symm]; dsimp [w]; field_simp [hw_ne]; ring
          · obtain ⟨rfl, rfl⟩ := h2; simp [h01.symm]; dsimp [w]; field_simp [hw_ne]; ring
          · have h1' : ¬ (j = i1 ∧ i = i0) := fun h ↦ h1 ⟨h.2, h.1⟩
            simp [h01.symm, h1, h2, h1']
        · simp [hk0, hk1]
    · simp [hm0]
  have hRic00 : ricciOfJet G dG ddG i0 i0 = -(1 / w ^ 2) := by
    have hsum (i : Fin n) :
        riemannOfJet G dG ddG i i0 i0 i = if i = i1 then -(1 / w ^ 2) else 0 := by
      rw [riemannOfJet_def]
      rcases eq_or_ne i i0 with rfl | hi0
      · simp [h01]
      · rcases eq_or_ne i i1 with rfl | hi1
        · have hm (m : Fin n) :
              christoffelOfJet G dG i0 i0 m * christoffelOfJet G dG i1 m i1 -
                christoffelOfJet G dG i1 i0 m * christoffelOfJet G dG i0 m i1 =
                if m = i1 then -((t / w) ^ 2) else 0 := by
            rw [hΓ, hΓ, hΓ, hΓ]
            rcases eq_or_ne m i1 with rfl | hm1
            · simp [h01, h01.symm]; ring
            · simp [hm1, h01, h01.symm]
          rw [hDΓ, hDΓ]; simp_rw [hm]
          simp [h01, h01.symm]
          dsimp [w]; field_simp [hw_ne]; ring
        · have hm (m : Fin n) :
              christoffelOfJet G dG i0 i0 m * christoffelOfJet G dG i m i -
                christoffelOfJet G dG i i0 m * christoffelOfJet G dG i0 m i = 0 := by
            rw [hΓ, hΓ, hΓ, hΓ]
            simp [hi0, hi1, h01]
          simp [hDΓ, hi0, hi1, h01, hm]
    rw [ricciOfJet_def]; simp_rw [hsum]; simp
  have hRic11 : ricciOfJet G dG ddG i1 i1 = 1 / w := by
    have hsum (i : Fin n) :
        riemannOfJet G dG ddG i i1 i1 i = if i = i0 then 1 - (t / w) * t else 0 := by
      rw [riemannOfJet_def]
      rcases eq_or_ne i i0 with rfl | hi0
      · have hm (m : Fin n) :
            christoffelOfJet G dG i1 i1 m * christoffelOfJet G dG i0 m i0 -
              christoffelOfJet G dG i0 i1 m * christoffelOfJet G dG i1 m i0 =
              if m = i1 then -(t / w * t) else 0 := by
          rw [hΓ, hΓ, hΓ, hΓ]
          rcases eq_or_ne m i1 with rfl | hm1
          · simp [h01, h01.symm]
          · simp [hm1, h01, h01.symm]
        rw [hDΓ, hDΓ]; simp_rw [hm]
        simp [h01, h01.symm]; ring
      · rcases eq_or_ne i i1 with rfl | hi1
        · simp [h01.symm]
        · have hm (m : Fin n) :
              christoffelOfJet G dG i1 i1 m * christoffelOfJet G dG i m i -
                christoffelOfJet G dG i i1 m * christoffelOfJet G dG i1 m i = 0 := by
            rw [hΓ, hΓ, hΓ, hΓ]
            simp [hi0, hi1, h01.symm]
          simp [hDΓ, hi0, hi1, h01.symm, hm]
    rw [ricciOfJet_def]; simp_rw [hsum]; simp
    dsimp [w]; field_simp [hw_ne]; ring
  have hRic_other {j : Fin n} (hj0 : j ≠ i0) (hj1 : j ≠ i1) :
      ricciOfJet G dG ddG j j = 0 := by
    rw [ricciOfJet_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [riemannOfJet_def, hDΓ, hΓ, hj0, hj1]
  have hScal : scalarCurvatureOfJet G dG ddG = 2 / w ^ 2 := by
    rw [scalarCurvatureOfJet_def]
    have hdiag (j : Fin n) :
        (∑ k, G⁻¹ j k * ∑ i, riemannOfJet G dG ddG i j k i) =
          (if j = i0 then 1 / w ^ 2 else 0) + (if j = i1 then 1 / w ^ 2 else 0) := by
      rw [hGinv_mul, ← ricciOfJet_def]
      by_cases hj0 : j = i0
      · subst hj0; simp [hRic00, h01]
      · by_cases hj1 : j = i1
        · subst hj1; simp [hRic11, h01.symm]; ring
        · simp [hj0, hj1, hRic_other hj0 hj1]
    simp_rw [hdiag, Finset.sum_add_distrib]
    simp; ring
  exact (scalarCurvature_eq_scalarCurvatureOfJet_nondegenerate g e₀ hy hint).trans hScal

/-- At `z = x₀ + e₀`, the covariant divergence of `traceFreeEinsteinTensor` for
`lorentzianWitnessMetricAt n hn x₀` is nonzero for every `n ≥ 3`:
`div_g G^{tf}(x₀ + e₀)(e₀) = -((n : ℝ) - 2) / (2 * n) ≠ 0`. -/
theorem divBilin_traceFreeEinsteinTensor_lorentzianWitnessAt_ne_zero (n : ℕ) (hn : 3 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    let g := lorentzianWitnessMetricAt n hn x₀
    let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.basisFun (Fin n) ℝ ⟨0, by omega⟩
    let z : EuclideanSpace ℝ (Fin n) := x₀ + e0
    g.divBilin g.leviCivitaConnection (traceFreeEinsteinTensor g) z
        (e0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) z) =
      -((n : ℝ) - 2) / (2 * (n : ℝ)) ∧
      g.divBilin g.leviCivitaConnection (traceFreeEinsteinTensor g) z ≠ 0 := by
  intro g e0 z
  let i0 : Fin n := ⟨0, by omega⟩
  have hfun : g.scalarCurvature g.leviCivitaConnection =
      fun w : EuclideanSpace ℝ (Fin n) ↦ 2 / (1 + (projEn i0 w - x₀ i0) ^ 2) ^ 2 :=
    funext fun w ↦ scalarCurvature_lorentzianWitnessMetricAt_eq n hn x₀ w
  have hz0 : projEn i0 z - x₀ i0 = 1 := by
    simp [projEn, z, e0, EuclideanSpace.basisFun_apply, EuclideanSpace.single, i0]
  let φ : ℝ → ℝ := fun t ↦ 2 / (1 + (t - x₀ i0) ^ 2) ^ 2
  have hφ : HasDerivAt φ (-1) (projEn i0 z) := by
    have hinner : HasDerivAt (fun t : ℝ ↦ 1 + (t - x₀ i0) ^ 2) (2 * (projEn i0 z - x₀ i0))
        (projEn i0 z) := by
      have hsub : HasDerivAt (fun t : ℝ ↦ t - x₀ i0) 1 (projEn i0 z) :=
        (hasDerivAt_id (projEn i0 z)).sub_const (x₀ i0)
      convert (hasDerivAt_const (projEn i0 z) (1 : ℝ)).add (hsub.pow 2) using 1; ring
    have hden : HasDerivAt (fun t : ℝ ↦ (1 + (t - x₀ i0) ^ 2) ^ 2) 8 (projEn i0 z) := by
      convert hinner.pow 2 using 1; simp [hz0]; norm_num
    convert (hasDerivAt_const (projEn i0 z) (2 : ℝ)).div hden (by simp [hz0]) using 1
    simp [hz0]; norm_num
  have hfderiv_scal :
      fderiv ℝ (g.scalarCurvature g.leviCivitaConnection) z = (-1 : ℝ) • projEn i0 := by
    rw [hfun]; exact (hφ.comp_hasFDerivAt z (projEn i0).hasFDerivAt).fderiv
  let e0T : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) z := e0
  have hdiv_eq :
      g.divBilin g.leviCivitaConnection (traceFreeEinsteinTensor g) z e0T =
        -((n : ℝ) - 2) / (2 * (n : ℝ)) := by
    rw [divBilin_traceFreeEinsteinTensor_eq,
      TauCeti.mvfderiv_eq_fderiv_apply (g.scalarCurvature g.leviCivitaConnection) z e0T,
      hfderiv_scal]
    have hsmul : ((-1 : ℝ) • projEn i0) e0T = -1 := by
      change ((-1 : ℝ) • projEn i0) e0 = -1
      rw [smul_apply, smul_eq_mul]
      simp [projEn, e0, EuclideanSpace.basisFun_apply, EuclideanSpace.single, i0]
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp [finrank_euclideanSpace]
    rw [hsmul, hdim]
    ring
  have hne : -((n : ℝ) - 2) / (2 * (n : ℝ)) ≠ 0 := by
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    exact div_ne_zero (by linarith) (by linarith)
  refine ⟨hdiv_eq, fun h ↦ hne ?_⟩
  rw [h, LinearMap.zero_apply] at hdiv_eq
  exact hdiv_eq.symm

/-- At `e₀`, the covariant divergence of `traceFreeEinsteinTensor` for
`lorentzianWitnessMetric n hn` is nonzero for every `n ≥ 3`. -/
theorem divBilin_traceFreeEinsteinTensor_lorentzianWitness_ne_zero (n : ℕ) (hn : 3 ≤ n) :
    let g := lorentzianWitnessMetric n hn
    let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.basisFun (Fin n) ℝ ⟨0, by omega⟩
    g.divBilin g.leviCivitaConnection (traceFreeEinsteinTensor g) e0
        (e0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) e0) =
      -((n : ℝ) - 2) / (2 * (n : ℝ)) ∧
      g.divBilin g.leviCivitaConnection (traceFreeEinsteinTensor g) e0 ≠ 0 := by
  intro g e0
  have h := divBilin_traceFreeEinsteinTensor_lorentzianWitnessAt_ne_zero n hn 0
  dsimp only at h
  have htr : ∀ z : EuclideanSpace ℝ (Fin n), z = 0 + e0 →
      (let g0 := lorentzianWitnessMetricAt n hn 0;
       g0.divBilin g0.leviCivitaConnection (traceFreeEinsteinTensor g0) z
         (e0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) z) =
         -((n : ℝ) - 2) / (2 * (n : ℝ)) ∧
       g0.divBilin g0.leviCivitaConnection (traceFreeEinsteinTensor g0) z ≠ 0) := by
    intro z hz; subst hz; exact h
  dsimp only [g]
  rw [lorentzianWitnessMetric_def]
  exact htr e0 (zero_add e0).symm

end Witness

end

end Papers.arxiv_2509_02490
