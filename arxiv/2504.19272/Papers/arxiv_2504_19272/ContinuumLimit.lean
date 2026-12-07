module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Fischer, Claudio F. Paganini,
   "Causal Fermion Systems: Spacetime as the web of correlations of a many-body quantum system",
   arXiv:2504.19272 (v1), https://arxiv.org/abs/2504.19272, DOI:
   https://doi.org/10.1088/1361-6382/ae2379. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19272.CausalCorrelations
public import PaperLib.LinearAlgebra.CliffordAlgebra.DiracGamma
public import PaperLib.Analysis.SpecialFunctions.ComplexBesselK

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuum Limit in Minkowski Space, Proposition 4.1, and $i\varepsilon$-Regularization

Formalization of Section 4 ("Continuum Limit", `main.tex:1007-1283`) of Fischer and Paganini
(arXiv:2504.19272v1) under standard Lean axioms:

* **Minkowski Dirac sea & local correlation map (`main.tex:1020-1086`)**: Dirac equation
  `(i γ^k ∂_k - m) u = 0`, negative-energy plane waves, constant-time scalar product, pointwise
  indefinite spin inner product `minkowskiSpinInner`, Riesz local correlation maps
  `localCorrelationMapOfEval` / `localCorrelationMap` in `cfsOperatorSet H 2`, pushforwards
  `localCorrelationCFSOfEval` / `localCorrelationCFS`, and a `4`-state negative-energy Dirac-sea
  witness in `cfsRegularSet _ 2`.
* **Minkowski fermionic projector & Bessel kernel (`eq:p-sea`, `eq:alpha-beta`,
  `main.tex:1093-1121`)**: `seaAlpha`, `seaBeta`, `minkowskiSeaKernel`, Bessel differentiation on
  `{z : ℂ | 0 < z.re}`, real-displacement closed chain (`closedChainScalar_ofReal`,
  `closedChainVector_ofReal`, `closedChainMatrix_ofReal`), causal correspondence, and Errata Item 4
  (`main.tex:1201`, `\delta(k^2 + m^2)` vs `\delta(k^2 - m^2)`).
* **Proposition 4.1 (`main.tex:1149-1181`)**: `spinExpectation4`, `matrixVariance4`,
  `operatorVariance4`, Hilbert-space realization `closedChainLeftOp`, and unconditional
  `L(x, y) = 4 Var_Ω[Ã_{xy}]` (`prop_causalLagrangian_eq_four_operatorVariance`).
* **$i\varepsilon$-regularization, Errata Item 5, and translation invariance
  (`main.tex:1203-1252`)**: `regVec`, `regArg` (`0 < (regArg m ε x y).re`), `b`, `a_μ`, `c_{0i}`,
  timelike criterion `X_μ X^μ > ε^2 r^2`, corrected `16 |α|^4 (X_μ X^μ - ε^2 r^2)` + concrete and
  Dirac-sea disproofs of `16 |α|^2` (`main.tex:1220, 1231, 1245`), and translation invariance of
  `l_ε(x)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_19272

open Complex Filter MeasureTheory Set
open scoped InnerProductSpace Matrix Polynomial Topology

section MinkowskiDiracSea

/-- The massive Minkowski Dirac differential operator `(i γ^k ∂_k - m) u` evaluated at `x`
(`main.tex:1024`). -/
def diracOperatorApply (m : ℝ) (u : (Fin 4 → ℝ) → (Fin 4 → ℂ)) (x : Fin 4 → ℝ) : Fin 4 → ℂ :=
  Complex.I • (∑ k : Fin 4, Dirac.gamma k *ᵥ fderiv ℝ u x (Pi.single k 1)) - (m : ℂ) • u x

theorem diracOperatorApply_def (m : ℝ) (u : (Fin 4 → ℝ) → (Fin 4 → ℂ)) (x : Fin 4 → ℝ) :
    diracOperatorApply m u x =
      Complex.I • (∑ k : Fin 4, Dirac.gamma k *ᵥ fderiv ℝ u x (Pi.single k 1)) - (m : ℂ) • u x := by
  rw [diracOperatorApply]

/-- Smooth solution of the massive Minkowski Dirac equation `(i γ^k ∂_k - m) u = 0`
(`main.tex:1022-1026`). -/
def IsDiracSolution (m : ℝ) (u : (Fin 4 → ℝ) → (Fin 4 → ℂ)) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) u ∧ ∀ x : Fin 4 → ℝ, diracOperatorApply m u x = 0

theorem isDiracSolution_def (m : ℝ) (u : (Fin 4 → ℝ) → (Fin 4 → ℂ)) :
    IsDiracSolution m u ↔
      ContDiff ℝ (⊤ : ℕ∞) u ∧ ∀ x : Fin 4 → ℝ, diracOperatorApply m u x = 0 := by
  rw [IsDiracSolution]

/-- Negative-energy Minkowski plane wave `e^{-i k · x} w` with `k⁰ = -√(m² + |k⃗|²)`
(`main.tex:1036, 1095`). -/
def negEnergyPlaneWave (m : ℝ) (k : Fin 3 → ℝ) (w : Fin 4 → ℂ) (x : Fin 4 → ℝ) : Fin 4 → ℂ :=
  let k4 : Fin 4 → ℝ := Fin.cons (-Real.sqrt (m ^ 2 + ∑ j : Fin 3, k j ^ 2)) k
  Complex.exp (-Complex.I * ((Dirac.minkowskiInnerReal k4 x : ℝ) : ℂ)) • w

theorem negEnergyPlaneWave_def (m : ℝ) (k : Fin 3 → ℝ) (w : Fin 4 → ℂ) (x : Fin 4 → ℝ) :
    negEnergyPlaneWave m k w x =
      Complex.exp (-Complex.I * ((Dirac.minkowskiInnerReal
        (Fin.cons (-Real.sqrt (m ^ 2 + ∑ j : Fin 3, k j ^ 2)) k) x : ℝ) : ℂ)) • w := by
  rw [negEnergyPlaneWave]

private lemma gamma_zero_mul_diracHamiltonian_add (m E : ℝ) (k : Fin 3 → ℝ) :
    Dirac.gamma 0 * (Dirac.diracHamiltonian m k + (E : ℂ) • 1) =
      -(Dirac.feynmanSlash (fun μ ↦ ((Fin.cons (-E) k : Fin 4 → ℝ) μ : ℂ)) - (m : ℂ) • 1) := by
  rw [Dirac.diracHamiltonian_def, mul_add, ← mul_assoc,
    show Dirac.gamma 0 * Dirac.gamma 0 = 1 by simpa [sq] using Dirac.gamma_zero_sq,
    one_mul, mul_smul_comm, mul_one, Dirac.feynmanSlash_def, Dirac.feynmanSlashCov_def,
    Fin.sum_univ_three, Fin.sum_univ_four]
  ext i j
  simp only [Dirac.lowerIndex_apply, Fin.cons_zero, Fin.isValue,
    Dirac.minkowskiSign_zero, Dirac.minkowskiSign_one, Dirac.minkowskiSign_two,
    Dirac.minkowskiSign_three, Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hc : (Fin.cons (-E) k : Fin 4 → ℝ) 1 = k 0 ∧
      (Fin.cons (-E) k : Fin 4 → ℝ) 2 = k 1 ∧
      (Fin.cons (-E) k : Fin 4 → ℝ) 3 = k 2 := ⟨rfl, rfl, rfl⟩
  rw [hc.1, hc.2.1, hc.2.2]; push_cast; ring

/-- A negative-energy plane wave whose spinor `w` satisfies `H_D(m, k) w = -E w` is a smooth
solution of `(i γ^k ∂_k - m) u = 0` (`main.tex:1024, 1036`). -/
theorem isDiracSolution_negEnergyPlaneWave (m : ℝ) (k : Fin 3 → ℝ) {w : Fin 4 → ℂ}
    (hw : Dirac.diracHamiltonian m k *ᵥ w =
      ((-Real.sqrt (m ^ 2 + ∑ j : Fin 3, k j ^ 2) : ℝ) : ℂ) • w) :
    IsDiracSolution m (negEnergyPlaneWave m k w) := by
  let E : ℝ := Real.sqrt (m ^ 2 + ∑ j : Fin 3, k j ^ 2)
  let k4 : Fin 4 → ℝ := Fin.cons (-E) k
  let φ : (Fin 4 → ℝ) →L[ℝ] ℂ :=
    (-Complex.I) • (Complex.ofRealCLM.comp (∑ μ : Fin 4,
      (Dirac.minkowskiSign μ * k4 μ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) μ))
  have hφ_apply : ∀ x : Fin 4 → ℝ,
      φ x = -Complex.I * ((Dirac.minkowskiInnerReal k4 x : ℝ) : ℂ) := fun x ↦ by
    simp only [φ, FunLike.coe_smul, ContinuousLinearMap.coe_comp, FunLike.coe_sum,
      Pi.smul_apply, Function.comp_apply, Finset.sum_apply, ContinuousLinearMap.proj_apply,
      Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul,
      Dirac.minkowskiInnerReal_eq_sum]
  have hfun : negEnergyPlaneWave m k w = fun x ↦ Complex.exp (φ x) • w := by
    ext x i; rw [negEnergyPlaneWave_def, hφ_apply]
  rw [isDiracSolution_def, hfun]
  refine ⟨(φ.contDiff.cexp).smul contDiff_const, fun x ↦ ?_⟩
  have hfd : fderiv ℝ (fun y ↦ Complex.exp (φ y) • w) x =
      (Complex.exp (φ x) • φ).smulRight w :=
    ((φ.hasFDerivAt (x := x)).cexp).smul_const w |>.fderiv
  rw [diracOperatorApply_def, hfd]
  have hsum : ∑ μ : Fin 4, Dirac.gamma μ *ᵥ
      ((Complex.exp (φ x) • φ).smulRight w (Pi.single μ 1)) =
      (-Complex.I * Complex.exp (φ x)) •
        ∑ μ : Fin 4, (Dirac.minkowskiSign μ * k4 μ : ℂ) • (Dirac.gamma μ *ᵥ w) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      hφ_apply (Pi.single μ 1), Dirac.minkowskiInnerReal_eq_sum]
    have hsing : ∑ ν : Fin 4, Dirac.minkowskiSign ν * k4 ν * (Pi.single μ 1 : Fin 4 → ℝ) ν =
        Dirac.minkowskiSign μ * k4 μ := by simp [Pi.single_apply]
    rw [hsing, Matrix.mulVec_smul, smul_smul, Complex.ofReal_mul]
    congr 1; ring
  rw [hsum, smul_smul, show Complex.I * (-Complex.I * Complex.exp (φ x)) = Complex.exp (φ x) by
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]]
  have hslash : ∑ μ : Fin 4, (Dirac.minkowskiSign μ * k4 μ : ℂ) • (Dirac.gamma μ *ᵥ w) =
      Dirac.feynmanSlash (fun μ ↦ (k4 μ : ℂ)) *ᵥ w := by
    rw [Dirac.feynmanSlash_def, Dirac.feynmanSlashCov_def, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun μ _ ↦ by rw [Dirac.lowerIndex_apply, Matrix.smul_mulVec]
  have hker : (Dirac.feynmanSlash (fun μ ↦ (k4 μ : ℂ)) - (m : ℂ) • 1) *ᵥ w = 0 := by
    have h0 := congrArg (fun v ↦ (-Dirac.gamma 0) *ᵥ v)
      (show (Dirac.diracHamiltonian m k + (E : ℂ) • 1) *ᵥ w = 0 by
        rw [Matrix.add_mulVec, hw, Matrix.smul_mulVec, Matrix.one_mulVec, Complex.ofReal_neg,
          neg_smul]; dsimp only [E]; rw [neg_add_cancel])
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.neg_mul,
      gamma_zero_mul_diracHamiltonian_add, neg_neg] at h0
    exact h0
  rw [hslash, show Complex.exp (φ x) • (Dirac.feynmanSlash (fun μ ↦ (k4 μ : ℂ)) *ᵥ w) -
      (m : ℂ) • (Complex.exp (φ x) • w) =
      Complex.exp (φ x) • ((Dirac.feynmanSlash (fun μ ↦ (k4 μ : ℂ)) - (m : ℂ) • 1) *ᵥ w) by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, smul_sub, smul_comm],
    hker, smul_zero]

/-- Constant-time spatial inner product on Dirac spinor fields (`main.tex:1029`):
`∫ x3, diracad(u(t, x3)) γ⁰ v(t, x3) dx3`. -/
def diracL2Inner (u v : (Fin 4 → ℝ) → (Fin 4 → ℂ)) (t : ℝ) : ℂ :=
  ∫ x3 : Fin 3 → ℝ, Dirac.spinorInner (u (Fin.cons t x3)) (Dirac.gamma 0 *ᵥ v (Fin.cons t x3))

theorem diracL2Inner_def (u v : (Fin 4 → ℝ) → (Fin 4 → ℂ)) (t : ℝ) :
    diracL2Inner u v t = ∫ x3 : Fin 3 → ℝ,
      Dirac.spinorInner (u (Fin.cons t x3)) (Dirac.gamma 0 *ᵥ v (Fin.cons t x3)) := by
  rw [diracL2Inner]

/-- Since `(γ⁰)² = I₄`, `ū γ⁰ v = u† v` reduces `diracL2Inner` to the standard positive-definite
spatial $L^2(\mathbb{R}^3, \mathbb{C}^4)$ inner product (`main.tex:1029-1033`). -/
@[simp]
theorem spinorInner_gamma_zero_right (a b : Fin 4 → ℂ) :
    Dirac.spinorInner a (Dirac.gamma 0 *ᵥ b) = star a ⬝ᵥ b := by
  rw [Dirac.spinorInner_def, Matrix.mulVec_mulVec,
    show Dirac.gamma 0 * Dirac.gamma 0 = 1 by simpa [sq] using Dirac.gamma_zero_sq,
    Matrix.one_mulVec]

/-- Indefinite pointwise spin inner product `<u | v>_x := -ū(x) v(x)` (`main.tex:1076`). -/
def minkowskiSpinInner (u v : (Fin 4 → ℝ) → (Fin 4 → ℂ)) (x : Fin 4 → ℝ) : ℂ :=
  -Dirac.spinorInner (u x) (v x)
theorem minkowskiSpinInner_def (u v : (Fin 4 → ℝ) → (Fin 4 → ℂ)) (x : Fin 4 → ℝ) :
    minkowskiSpinInner u v x = -Dirac.spinorInner (u x) (v x) := by rw [minkowskiSpinInner]

/-- The temporal Dirac matrix `γ⁰` as a continuous linear operator on `EuclideanSpace ℂ (Fin 4)`. -/
def gamma0CLM : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4) :=
  (Dirac.gamma 0).toEuclideanLin.toContinuousLinearMap
theorem gamma0CLM_def :
    gamma0CLM = (Dirac.gamma 0).toEuclideanLin.toContinuousLinearMap := by rw [gamma0CLM]
@[simp]
theorem gamma0CLM_apply (v : EuclideanSpace ℂ (Fin 4)) :
    (gamma0CLM v).ofLp = Dirac.gamma 0 *ᵥ v.ofLp := by rw [gamma0CLM_def]; rfl

/-- `gamma0CLM` is self-adjoint on `EuclideanSpace ℂ (Fin 4)`. -/
theorem isSelfAdjoint_gamma0CLM : IsSelfAdjoint gamma0CLM := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']; ext u i
  have h := congrArg (fun L : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4) ↦
    (L u).ofLp i) (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (Dirac.gamma 0))
  rw [Dirac.isHermitian_gamma_zero.eq] at h; exact h.symm

/-- The quadratic form of `gamma0CLM` on `EuclideanSpace ℂ (Fin 4)` agrees with
`Dirac.spinorInner`. -/
theorem inner_gamma0CLM_eq_spinorInner (u v : EuclideanSpace ℂ (Fin 4)) :
    ⟪u, gamma0CLM v⟫_ℂ = Dirac.spinorInner u.ofLp v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, gamma0CLM_apply, Dirac.spinorInner_def,
    dotProduct_comm]

private def spinorToEuclidean : (Fin 4 → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 4) :=
  (WithLp.linearEquiv 2 ℂ (Fin 4 → ℂ)).symm

private lemma gamma0CLM_inertia_aux :
    gamma0CLM.posEigenvalueCount = 2 ∧ gamma0CLM.negEigenvalueCount = 2 := by
  have hFR : gamma0CLM.toLinearMap.HasFiniteRange := LinearMap.HasFiniteRange.of_finite_dom
  have hsum := ContinuousLinearMap.finrank_range_eq_posEigenvalueCount_add_negEigenvalueCount
    isSelfAdjoint_gamma0CLM hFR
  have hle : Module.finrank ℂ (LinearMap.range gamma0CLM.toLinearMap) ≤ 4 := by
    simpa [finrank_euclideanSpace_fin] using
      Submodule.finrank_le (LinearMap.range gamma0CLM.toLinearMap)
  have hpos_ge : 2 ≤ gamma0CLM.posEigenvalueCount := by
    rw [← Dirac.finrank_upperSpinorSubspace,
      (Dirac.upperSpinorSubspace.equivMapOfInjective spinorToEuclidean.toLinearMap
        spinorToEuclidean.injective).finrank_eq]
    refine ContinuousLinearMap.finrank_le_posEigenvalueCount_of_re_inner_pos
      isSelfAdjoint_gamma0CLM hFR ?_
    rintro v ⟨w, hw, rfl⟩ hv0; rw [inner_gamma0CLM_eq_spinorInner]
    exact Dirac.spinorInner_pos_of_mem_upperSpinorSubspace hw
      (fun hw0 ↦ hv0 (by ext i; exact congrFun hw0 i))
  have hneg_ge : 2 ≤ gamma0CLM.negEigenvalueCount := by
    rw [← Dirac.finrank_lowerSpinorSubspace,
      (Dirac.lowerSpinorSubspace.equivMapOfInjective spinorToEuclidean.toLinearMap
        spinorToEuclidean.injective).finrank_eq]
    refine ContinuousLinearMap.finrank_le_negEigenvalueCount_of_re_inner_neg
      isSelfAdjoint_gamma0CLM hFR ?_
    rintro v ⟨w, hw, rfl⟩ hv0; rw [inner_gamma0CLM_eq_spinorInner]
    exact Dirac.spinorInner_neg_of_mem_lowerSpinorSubspace hw
      (fun hw0 ↦ hv0 (by ext i; exact congrFun hw0 i))
  exact ⟨by omega, by omega⟩

/-- `gamma0CLM` has `2` positive eigenvalues (`main.tex:1084`). -/
theorem posEigenvalueCount_gamma0CLM : gamma0CLM.posEigenvalueCount = 2 := gamma0CLM_inertia_aux.1
/-- `gamma0CLM` has `2` negative eigenvalues (`main.tex:1084`). -/
theorem negEigenvalueCount_gamma0CLM : gamma0CLM.negEigenvalueCount = 2 := gamma0CLM_inertia_aux.2

/-- `gamma0CLM` is a regular point in $\mathcal{F}_2^{\mathrm{reg}}$. -/
theorem gamma0CLM_mem_cfsRegularSet : gamma0CLM ∈ cfsRegularSet (EuclideanSpace ℂ (Fin 4)) 2 :=
  (mem_cfsRegularSet_iff (EuclideanSpace ℂ (Fin 4)) 2 gamma0CLM).mpr ⟨isSelfAdjoint_gamma0CLM,
    LinearMap.HasFiniteRange.of_finite_dom,
    posEigenvalueCount_gamma0CLM, negEigenvalueCount_gamma0CLM⟩

section GeneralLocalCorrelationConstruction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Explicit **local correlation map** `F : ℝ^{1,3} → L(H)` induced by a continuous family of
bounded spinor evaluation maps `E : C(Fin 4 → ℝ, H →L[ℂ] EuclideanSpace ℂ (Fin 4))` on an
arbitrary complex Hilbert space `H` (`main.tex:1078-1082`). -/
def localCorrelationMapOfEval (E : C(Fin 4 → ℝ, H →L[ℂ] EuclideanSpace ℂ (Fin 4)))
    (x : Fin 4 → ℝ) : H →L[ℂ] H :=
  -((E x).adjoint ∘L gamma0CLM ∘L E x)

theorem localCorrelationMapOfEval_def (E : C(Fin 4 → ℝ, H →L[ℂ] EuclideanSpace ℂ (Fin 4)))
    (x : Fin 4 → ℝ) : localCorrelationMapOfEval E x = -((E x).adjoint ∘L gamma0CLM ∘L E x) := by
  rw [localCorrelationMapOfEval]

/-- Defining Riesz identity `⟨u, F(x) v⟩_H = ≺E x u | E x v≻_x` (`main.tex:1080-1082`). -/
theorem inner_localCorrelationMapOfEval_eq
    (E : C(Fin 4 → ℝ, H →L[ℂ] EuclideanSpace ℂ (Fin 4))) (x : Fin 4 → ℝ) (u v : H) :
    ⟪u, localCorrelationMapOfEval E x v⟫_ℂ = -Dirac.spinorInner (E x u).ofLp (E x v).ofLp := by
  rw [localCorrelationMapOfEval_def, neg_apply, inner_neg_right, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    inner_gamma0CLM_eq_spinorInner]

/-- For every `x ∈ ℝ^{1,3}`, `localCorrelationMapOfEval E x` is self-adjoint, has rank `≤ 4`, has
at most `2` positive and at most `2` negative eigenvalues, and thus belongs to `cfsOperatorSet H 2`
(`main.tex:1083-1085`). -/
theorem localCorrelationMapOfEval_mem_cfsOperatorSet
    (E : C(Fin 4 → ℝ, H →L[ℂ] EuclideanSpace ℂ (Fin 4))) (x : Fin 4 → ℝ) :
    localCorrelationMapOfEval E x ∈ cfsOperatorSet H 2 := by
  rw [mem_cfsOperatorSet_iff, localCorrelationMapOfEval_def]
  have hFR0 : gamma0CLM.toLinearMap.HasFiniteRange := LinearMap.HasFiniteRange.of_finite_dom
  have hSA : IsSelfAdjoint ((E x).adjoint ∘L gamma0CLM ∘L E x) :=
    isSelfAdjoint_gamma0CLM.adjoint_conj (E x)
  have hFR : ((E x).adjoint ∘L gamma0CLM ∘L E x).toLinearMap.HasFiniteRange :=
    ContinuousLinearMap.hasFiniteRange_adjoint_comp hFR0 (E x)
  refine ⟨hSA.neg, hFR.neg, ?_, ?_⟩
  · rw [ContinuousLinearMap.posEigenvalueCount_neg]
    exact (ContinuousLinearMap.negEigenvalueCount_adjoint_comp_le isSelfAdjoint_gamma0CLM hFR0
      (E x)).trans_eq negEigenvalueCount_gamma0CLM
  · rw [ContinuousLinearMap.negEigenvalueCount_neg]
    exact (ContinuousLinearMap.posEigenvalueCount_adjoint_comp_le isSelfAdjoint_gamma0CLM hFR0
      (E x)).trans_eq posEigenvalueCount_gamma0CLM

/-- Continuity (and hence Borel measurability) of `localCorrelationMapOfEval E` on an arbitrary
complex Hilbert space `H` (`main.tex:1071-1085`). -/
theorem continuous_localCorrelationMapOfEval
    (E : C(Fin 4 → ℝ, H →L[ℂ] EuclideanSpace ℂ (Fin 4))) :
    Continuous (localCorrelationMapOfEval E) := by
  rw [show localCorrelationMapOfEval E = fun x ↦ -((E x).adjoint ∘L gamma0CLM ∘L E x) by
    ext x u; rw [localCorrelationMapOfEval_def]]
  have hev : Continuous (fun x ↦ E x) := E.continuous
  have hcomp1 := ((ContinuousLinearMap.compL ℂ H (EuclideanSpace ℂ (Fin 4))
    (EuclideanSpace ℂ (Fin 4))) gamma0CLM).continuous.comp hev
  exact (((ContinuousLinearMap.compL ℂ H (EuclideanSpace ℂ (Fin 4)) H).continuous₂).comp
    ((ContinuousLinearMap.adjoint.continuous.comp hev).prodMk hcomp1)).neg

/-- Borel measurability of `localCorrelationMapOfEval E`. -/
theorem measurable_localCorrelationMapOfEval
    (E : C(Fin 4 → ℝ, H →L[ℂ] EuclideanSpace ℂ (Fin 4))) :
    Measurable (localCorrelationMapOfEval E) :=
  (continuous_localCorrelationMapOfEval E).measurable

end GeneralLocalCorrelationConstruction

/-- Pushforward causal fermion system of spin dimension `2` induced by a continuous spinor
evaluation map `E : C(Fin 4 → ℝ, H →L[ℂ] EuclideanSpace ℂ (Fin 4))` and any Borel measure `μ`
on `ℝ^{1,3}` on an arbitrary separable complex Hilbert space `H` (`main.tex:1085, 300-305`). -/
def localCorrelationCFSOfEval {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (E : C(Fin 4 → ℝ, H →L[ℂ] EuclideanSpace ℂ (Fin 4))) (μ : Measure (Fin 4 → ℝ)) :
    CausalFermionSystem H 2 :=
  CausalFermionSystem.ofLocalCorrelationMap μ (localCorrelationMapOfEval E)
    (measurable_localCorrelationMapOfEval E) (localCorrelationMapOfEval_mem_cfsOperatorSet E)
    (isClosed_cfsOperatorSet H 2).measurableSet

theorem localCorrelationCFSOfEval_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (E : C(Fin 4 → ℝ, H →L[ℂ] EuclideanSpace ℂ (Fin 4))) (μ : Measure (Fin 4 → ℝ)) :
    localCorrelationCFSOfEval E μ = CausalFermionSystem.ofLocalCorrelationMap μ
      (localCorrelationMapOfEval E) (measurable_localCorrelationMapOfEval E)
      (localCorrelationMapOfEval_mem_cfsOperatorSet E)
      (isClosed_cfsOperatorSet H 2).measurableSet := by rw [localCorrelationCFSOfEval]

@[simp]
theorem localCorrelationCFSOfEval_measure {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (E : C(Fin 4 → ℝ, H →L[ℂ] EuclideanSpace ℂ (Fin 4))) (μ : Measure (Fin 4 → ℝ)) :
    (localCorrelationCFSOfEval E μ).measure = Measure.map (localCorrelationMapOfEval E) μ := by
  rw [localCorrelationCFSOfEval_def, CausalFermionSystem.ofLocalCorrelationMap_measure,
    localCorrelationPushforward_def]

section LocalCorrelationConstruction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Continuous spinor evaluation map `u ↦ ψ u x` from `H` into `EuclideanSpace ℂ (Fin 4)`
(`main.tex:1071-1076`). -/
def spinorEvalCLM (ψ : H →ₗ[ℂ] C(Fin 4 → ℝ, Fin 4 → ℂ)) (x : Fin 4 → ℝ) :
    H →L[ℂ] EuclideanSpace ℂ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 (ψ u x)
      map_add' := fun u v ↦ by ext i; simp
      map_smul' := fun c u ↦ by ext i; simp }

theorem spinorEvalCLM_def (ψ : H →ₗ[ℂ] C(Fin 4 → ℝ, Fin 4 → ℂ)) (x : Fin 4 → ℝ) :
    spinorEvalCLM ψ x = LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ WithLp.toLp 2 (ψ u x)
        map_add' := fun u v ↦ by ext i; simp
        map_smul' := fun c u ↦ by ext i; simp } := by rw [spinorEvalCLM]

@[simp]
theorem spinorEvalCLM_apply (ψ : H →ₗ[ℂ] C(Fin 4 → ℝ, Fin 4 → ℂ)) (x : Fin 4 → ℝ) (u : H) :
    (spinorEvalCLM ψ x u).ofLp = ψ u x := by rw [spinorEvalCLM_def]; rfl

/-- Continuity of `x ↦ spinorEvalCLM ψ x` in operator norm. -/
theorem continuous_spinorEvalCLM (ψ : H →ₗ[ℂ] C(Fin 4 → ℝ, Fin 4 → ℂ)) :
    Continuous (spinorEvalCLM ψ) := by
  let b := stdOrthonormalBasis ℂ H
  have hdecomp : spinorEvalCLM ψ = fun x ↦
      ∑ i, ((b.toBasis.coord i).toContinuousLinearMap).smulRight (spinorEvalCLM ψ x (b i)) := by
    ext x u i; conv_lhs => rw [(b.toBasis.sum_repr u).symm]
    simp [OrthonormalBasis.repr_apply_apply]
  rw [hdecomp]
  have hsum : ∀ s : Finset (Fin (Module.finrank ℂ H)), Continuous fun x : Fin 4 → ℝ ↦
      ∑ i ∈ s, ((b.toBasis.coord i).toContinuousLinearMap).smulRight (spinorEvalCLM ψ x (b i)) := by
    classical intro s
    refine Finset.induction_on s (by simpa using continuous_const) fun i s hi ih ↦ ?_
    simp_rw [Finset.sum_insert hi]
    have hpt : Continuous fun x : Fin 4 → ℝ ↦ spinorEvalCLM ψ x (b i) := by
      rw [show (fun x : Fin 4 → ℝ ↦ spinorEvalCLM ψ x (b i)) =
          fun x ↦ (EuclideanSpace.equiv (Fin 4) ℂ).symm (ψ (b i) x) by ext x; simp]
      exact (EuclideanSpace.equiv (Fin 4) ℂ).symm.continuous.comp (ψ (b i)).continuous
    exact ((ContinuousLinearMap.smulRightL ℂ H (EuclideanSpace ℂ (Fin 4))
      (b.toBasis.coord i).toContinuousLinearMap).continuous.comp hpt).add ih
  exact hsum Finset.univ

/-- Continuous-map bundle of `spinorEvalCLM ψ`. -/
def spinorEvalCMap (ψ : H →ₗ[ℂ] C(Fin 4 → ℝ, Fin 4 → ℂ)) :
    C(Fin 4 → ℝ, H →L[ℂ] EuclideanSpace ℂ (Fin 4)) :=
  ⟨spinorEvalCLM ψ, continuous_spinorEvalCLM ψ⟩

@[simp]
theorem spinorEvalCMap_apply (ψ : H →ₗ[ℂ] C(Fin 4 → ℝ, Fin 4 → ℂ)) (x : Fin 4 → ℝ) :
    spinorEvalCMap ψ x = spinorEvalCLM ψ x := by rw [spinorEvalCMap]; rfl

variable [CompleteSpace H]

/-- Explicit **local correlation map** `F : ℝ^{1,3} → L(H)` representing the pointwise spin
inner product `⟨u | v⟩_x = -ū(x) v(x)` via Riesz representation (`main.tex:1078-1082`). -/
def localCorrelationMap (ψ : H →ₗ[ℂ] C(Fin 4 → ℝ, Fin 4 → ℂ)) (x : Fin 4 → ℝ) : H →L[ℂ] H :=
  -((spinorEvalCLM ψ x).adjoint ∘L gamma0CLM ∘L spinorEvalCLM ψ x)

theorem localCorrelationMap_def (ψ : H →ₗ[ℂ] C(Fin 4 → ℝ, Fin 4 → ℂ)) (x : Fin 4 → ℝ) :
    localCorrelationMap ψ x = -((spinorEvalCLM ψ x).adjoint ∘L gamma0CLM ∘L spinorEvalCLM ψ x) := by
  rw [localCorrelationMap]

theorem localCorrelationMap_eq_ofEval (ψ : H →ₗ[ℂ] C(Fin 4 → ℝ, Fin 4 → ℂ)) :
    localCorrelationMap ψ = localCorrelationMapOfEval (spinorEvalCMap ψ) := by
  ext x; rw [localCorrelationMap_def, localCorrelationMapOfEval_def, spinorEvalCMap_apply]

/-- Defining Riesz identity `⟨u, F(x) v⟩_H = ≺ψ^u(x) | ψ^v(x)≻_x` (`main.tex:1080-1082`). -/
theorem inner_localCorrelationMap_eq (ψ : H →ₗ[ℂ] C(Fin 4 → ℝ, Fin 4 → ℂ)) (x : Fin 4 → ℝ)
    (u v : H) :
    ⟪u, localCorrelationMap ψ x v⟫_ℂ = minkowskiSpinInner (fun y ↦ ψ u y) (fun y ↦ ψ v y) x := by
  rw [localCorrelationMap_def, neg_apply, inner_neg_right, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    inner_gamma0CLM_eq_spinorInner, spinorEvalCLM_apply, spinorEvalCLM_apply,
    minkowskiSpinInner_def]

/-- Riesz uniqueness of the local correlation operator `F(x)` (`main.tex:1078-1082`). -/
theorem eq_localCorrelationMap_of_inner_eq (ψ : H →ₗ[ℂ] C(Fin 4 → ℝ, Fin 4 → ℂ))
    (x : Fin 4 → ℝ) {G : H →L[ℂ] H}
    (hG : ∀ u v : H, ⟪u, G v⟫_ℂ = minkowskiSpinInner (fun y ↦ ψ u y) (fun y ↦ ψ v y) x) :
    G = localCorrelationMap ψ x := by
  ext v; apply sub_eq_zero.mp
  rw [← inner_self_eq_zero (𝕜 := ℂ), inner_sub_right, hG, inner_localCorrelationMap_eq, sub_self]

/-- For every `x ∈ ℝ^{1,3}`, `F(x)` is self-adjoint, has rank `≤ 4`, has at most `2` positive
and at most `2` negative eigenvalues, and thus belongs to `cfsOperatorSet H 2`
(`main.tex:1083-1085`). -/
theorem localCorrelationMap_mem_cfsOperatorSet (ψ : H →ₗ[ℂ] C(Fin 4 → ℝ, Fin 4 → ℂ))
    (x : Fin 4 → ℝ) : localCorrelationMap ψ x ∈ cfsOperatorSet H 2 :=
  localCorrelationMapOfEval_mem_cfsOperatorSet (spinorEvalCMap ψ) x

/-- Continuity (and hence Borel measurability) of the local correlation map `F : ℝ^{1,3} → L(H)`
(`main.tex:1071-1085`). -/
theorem continuous_localCorrelationMap (ψ : H →ₗ[ℂ] C(Fin 4 → ℝ, Fin 4 → ℂ)) :
    Continuous (localCorrelationMap ψ) :=
  continuous_localCorrelationMapOfEval (spinorEvalCMap ψ)

/-- Borel measurability of `localCorrelationMap ψ`. -/
theorem measurable_localCorrelationMap (ψ : H →ₗ[ℂ] C(Fin 4 → ℝ, Fin 4 → ℂ)) :
    Measurable (localCorrelationMap ψ) :=
  (continuous_localCorrelationMap ψ).measurable

end LocalCorrelationConstruction

/-- In a finite-dimensional Hilbert space `H`, `cfsOperatorSet H n` is closed in operator norm. -/
theorem isClosed_cfsOperatorSet_of_finiteDimensional (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H] (n : ℕ) :
    IsClosed (cfsOperatorSet H n) := by
  have _ := ‹FiniteDimensional ℂ H›
  exact isClosed_cfsOperatorSet H n

/-- Pushforward causal fermion system of spin dimension `2` induced by the Minkowski local
correlation map `localCorrelationMap ψ` and any Borel measure `μ` on `ℝ^{1,3}`
(`main.tex:1085, 300-305`). -/
def localCorrelationCFS {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H] (ψ : H →ₗ[ℂ] C(Fin 4 → ℝ, Fin 4 → ℂ))
    (μ : Measure (Fin 4 → ℝ)) : CausalFermionSystem H 2 :=
  localCorrelationCFSOfEval (spinorEvalCMap ψ) μ

@[simp]
theorem localCorrelationCFS_measure {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    (ψ : H →ₗ[ℂ] C(Fin 4 → ℝ, Fin 4 → ℂ)) (μ : Measure (Fin 4 → ℝ)) :
    (localCorrelationCFS ψ μ).measure = Measure.map (localCorrelationMap ψ) μ :=
  localCorrelationCFSOfEval_measure (spinorEvalCMap ψ) μ

/-- Wave-function representation of `N` continuous states on `H = EuclideanSpace ℂ (Fin N)`
(`main.tex:1071-1072`). -/
def waveFunctionMap {N : ℕ} (φ : Fin N → C(Fin 4 → ℝ, Fin 4 → ℂ)) :
    EuclideanSpace ℂ (Fin N) →ₗ[ℂ] C(Fin 4 → ℝ, Fin 4 → ℂ) where
  toFun u := ∑ i : Fin N, u i • φ i
  map_add' u v := by ext x j; simp [add_smul, Finset.sum_add_distrib]
  map_smul' c u := by ext x j; simp [smul_smul, Finset.smul_sum]

@[simp]
theorem waveFunctionMap_apply {N : ℕ} (φ : Fin N → C(Fin 4 → ℝ, Fin 4 → ℂ))
    (u : EuclideanSpace ℂ (Fin N)) (x : Fin 4 → ℝ) :
    waveFunctionMap φ u x = ∑ i : Fin N, u i • φ i x := by
  simp [waveFunctionMap, ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
    Pi.smul_apply]

/-- Concrete `4`-state negative-energy Dirac-sea witness (`main.tex:1071-1086`): for `m > 0`,
there exist `4` smooth negative-energy solutions of `(i γ^k ∂_k - m) u = 0` whose local
correlation operator at `0` lies in the regular set $\mathcal{F}_2^{\mathrm{reg}}$. -/
theorem exists_negEnergy_localCorrelationMap_mem_cfsRegularSet {m : ℝ} (hm : 0 < m) :
    ∃ φ : Fin 4 → C(Fin 4 → ℝ, Fin 4 → ℂ),
      (∀ i : Fin 4, IsDiracSolution m (fun x ↦ φ i x)) ∧
      localCorrelationMap (waveFunctionMap φ) 0 ∈ cfsRegularSet (EuclideanSpace ℂ (Fin 4)) 2 := by
  let k0 : Fin 3 → ℝ := 0
  let k1 : Fin 3 → ℝ := ![0, 0, m]
  let E0 : ℝ := Real.sqrt (m ^ 2 + ∑ j : Fin 3, k0 j ^ 2)
  let E1 : ℝ := Real.sqrt (m ^ 2 + ∑ j : Fin 3, k1 j ^ 2)
  have hE0 : E0 = m := by
    simp [E0, k0, Real.sqrt_sq hm.le]
  have hE1_gt : m < E1 := by
    have hsum : ∑ j : Fin 3, k1 j ^ 2 = m ^ 2 := by rw [Fin.sum_univ_three]; simp [k1]
    have hsq : m ^ 2 < m ^ 2 + ∑ j : Fin 3, k1 j ^ 2 := by
      rw [hsum]; exact lt_add_of_pos_right _ (sq_pos_of_pos hm)
    calc m = Real.sqrt (m ^ 2) := (Real.sqrt_sq hm.le).symm
      _ < Real.sqrt (m ^ 2 + ∑ j : Fin 3, k1 j ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg m) hsq
  let k4_1 : Fin 4 → ℝ := Fin.cons (-E1) k1
  let P1 : Matrix (Fin 4) (Fin 4) ℂ :=
    Dirac.feynmanSlash (fun μ ↦ (k4_1 μ : ℂ)) + (m : ℂ) • 1
  let w : Fin 4 → (Fin 4 → ℂ) :=
    ![![0, 0, 1, 0], ![0, 0, 0, 1], P1 *ᵥ ![1, 0, 0, 0], P1 *ᵥ ![0, 1, 0, 0]]
  have hw_eig : ∀ i : Fin 4,
      Dirac.diracHamiltonian m (if i = 0 ∨ i = 1 then k0 else k1) *ᵥ w i =
        ((-Real.sqrt (m ^ 2 + ∑ j : Fin 3,
          (if i = 0 ∨ i = 1 then k0 else k1) j ^ 2) : ℝ) : ℂ) • w i := by
    have hP1_sq : (Dirac.feynmanSlash (fun μ ↦ (k4_1 μ : ℂ)) - (m : ℂ) • 1) * P1 = 0 := by
      rw [show (Dirac.feynmanSlash (fun μ ↦ (k4_1 μ : ℂ)) - (m : ℂ) • 1) * P1 =
          Dirac.feynmanSlash (fun μ ↦ (k4_1 μ : ℂ)) ^ 2 - ((m ^ 2 : ℝ) : ℂ) • 1 by
        dsimp [P1]; ext a b; simp [Matrix.sub_mul, Matrix.mul_add, sq]; ring, Dirac.feynmanSlash_sq]
      have hsq : Dirac.minkowskiCovSq (fun μ ↦ (k4_1 μ : ℂ)) = ((m ^ 2 : ℝ) : ℂ) := by
        rw [Dirac.minkowskiCovSq_def, Dirac.minkowskiCovInner_def]
        have hk : k4_1 0 = -E1 ∧ k4_1 1 = 0 ∧ k4_1 2 = 0 ∧ k4_1 3 = m := ⟨rfl, rfl, rfl, rfl⟩
        rw [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2]
        have hE1_sq : E1 ^ 2 = m ^ 2 + m ^ 2 := by
          dsimp [E1]; rw [Real.sq_sqrt (by positivity)]; simp [k1, Fin.sum_univ_three]
        have hE1_sqC : (E1 : ℂ) ^ 2 = ((m ^ 2 + m ^ 2 : ℝ) : ℂ) := by exact_mod_cast hE1_sq
        push_cast at hE1_sqC ⊢; linear_combination hE1_sqC
      rw [hsq, Complex.ofReal_pow, sub_self]
    have hham_of_P1 (u₀ : Fin 4 → ℂ) :
        Dirac.diracHamiltonian m k1 *ᵥ (P1 *ᵥ u₀) = ((-E1 : ℝ) : ℂ) • (P1 *ᵥ u₀) := by
      have h0 : -(Dirac.feynmanSlash (fun μ ↦ (k4_1 μ : ℂ)) - (m : ℂ) • 1) *ᵥ (P1 *ᵥ u₀) = 0 := by
        rw [Matrix.neg_mulVec, Matrix.mulVec_mulVec, hP1_sq, Matrix.zero_mulVec, neg_zero]
      rw [← gamma_zero_mul_diracHamiltonian_add m E1 k1, ← Matrix.mulVec_mulVec] at h0
      have h1 := congrArg (fun v ↦ Dirac.gamma 0 *ᵥ v) h0
      rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec,
        show Dirac.gamma 0 * Dirac.gamma 0 = 1 by simpa [sq] using Dirac.gamma_zero_sq,
        Matrix.one_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
      exact eq_neg_of_add_eq_zero_left h1 |>.trans (by simp [neg_smul])
    have hham0 : Dirac.diracHamiltonian m k0 = (m : ℂ) • Dirac.gamma 0 := by
      rw [Dirac.diracHamiltonian_def]; simp [k0]
    have hdiag (v : Fin 4 → ℂ) (hv0 : v 0 = 0) (hv1 : v 1 = 0) :
        Dirac.diracHamiltonian m k0 *ᵥ v = ((-E0 : ℝ) : ℂ) • v := by
      rw [hham0, hE0, Matrix.smul_mulVec, Dirac.gamma_zero_eq_diagonal]
      ext a; fin_cases a <;> simp [Matrix.mulVec_diagonal, hv0, hv1]
    intro i; fin_cases i
    · exact hdiag _ rfl rfl
    · exact hdiag _ rfl rfl
    · exact hham_of_P1 ![1, 0, 0, 0]
    · exact hham_of_P1 ![0, 1, 0, 0]
  let φ_fn : Fin 4 → (Fin 4 → ℝ) → (Fin 4 → ℂ) := fun i ↦
    negEnergyPlaneWave m (if i = 0 ∨ i = 1 then k0 else k1) (w i)
  have hsol : ∀ i : Fin 4, IsDiracSolution m (φ_fn i) := fun i ↦
    isDiracSolution_negEnergyPlaneWave m _ (hw_eig i)
  let φ : Fin 4 → C(Fin 4 → ℝ, Fin 4 → ℂ) := fun i ↦ ⟨φ_fn i, (hsol i).1.continuous⟩
  refine ⟨φ, hsol, ?_⟩
  have hφ0 : ∀ i : Fin 4, φ i 0 = w i := fun i ↦ by
    simp [φ, φ_fn, negEnergyPlaneWave_def, Dirac.minkowskiInnerReal_def]
  let T := spinorEvalCLM (waveFunctionMap φ) 0
  have hTeq : ∀ u : EuclideanSpace ℂ (Fin 4), (T u).ofLp = ∑ i : Fin 4, u i • w i := fun u ↦ by
    rw [spinorEvalCLM_apply, waveFunctionMap_apply]; simp_rw [hφ0]
  have hinj : Function.Injective T.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro u hu
    have hTu0 : ∑ i : Fin 4, u i • w i = 0 := by
      rw [← hTeq u]; have h0 : T u = 0 := LinearMap.mem_ker.mp hu; simp [h0]
    have hg0_neg (v : Fin 4 → ℂ) (hv0 : v 0 = 0) (hv1 : v 1 = 0) :
        (1 + Dirac.gamma 0) *ᵥ v = 0 := by
      have hv : Dirac.gamma 0 *ᵥ v = -v := by
        rw [Dirac.gamma_zero_eq_diagonal]; ext a; fin_cases a <;> simp [Matrix.mulVec_diagonal, *]
      rw [Matrix.add_mulVec, Matrix.one_mulVec, hv, add_neg_cancel]
    have h1g_slash : (1 + Dirac.gamma 0) * P1 =
        ((m - E1 : ℝ) : ℂ) • (1 + Dirac.gamma 0) +
          (m : ℂ) • (Dirac.gamma 3 * (Dirac.gamma 0 - 1)) := by
      have hslash_eq : Dirac.feynmanSlash (fun μ ↦ (k4_1 μ : ℂ)) =
          ((-E1 : ℝ) : ℂ) • Dirac.gamma 0 - (m : ℂ) • Dirac.gamma 3 := by
        rw [Dirac.feynmanSlash_def, Dirac.feynmanSlashCov_def, Fin.sum_univ_four]
        dsimp only [k4_1, k1]
        simp only [Dirac.lowerIndex_apply, Fin.cons_zero, Dirac.minkowskiSign_zero,
          Dirac.minkowskiSign_one, Dirac.minkowskiSign_two, Dirac.minkowskiSign_three]
        simp [sub_eq_add_neg, neg_smul]
      have h03 : Dirac.gamma 0 * Dirac.gamma 3 = -(Dirac.gamma 3 * Dirac.gamma 0) := by
        have h := Dirac.gamma_mul_add_mul 0 3
        have heta : Dirac.minkowskiEta 0 3 = 0 := by rw [Dirac.minkowskiEta_def]; simp
        rw [heta, Complex.ofReal_zero, mul_zero, zero_smul] at h; exact eq_neg_of_add_eq_zero_left h
      have hg0_sq : Dirac.gamma 0 * Dirac.gamma 0 = 1 := by simpa [sq] using Dirac.gamma_zero_sq
      dsimp [P1]; rw [hslash_eq]
      simp only [mul_add, mul_sub, add_mul, one_mul, mul_one, mul_smul_comm, hg0_sq, h03]
      ext a b
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
        Matrix.one_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_sub]
      ring
    have hg0_proj (e : Fin 4 → ℂ) (he2 : e 2 = 0) (he3 : e 3 = 0) :
        (1 + Dirac.gamma 0) *ᵥ (P1 *ᵥ e) = ((2 * (m - E1) : ℝ) : ℂ) • e := by
      have he_eig : Dirac.gamma 0 *ᵥ e = e := by
        rw [Dirac.gamma_zero_eq_diagonal]; ext a; fin_cases a <;> simp [Matrix.mulVec_diagonal, *]
      have he_sub : (Dirac.gamma 0 - 1) *ᵥ e = 0 := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, he_eig, sub_self]
      have he_add : (1 + Dirac.gamma 0) *ᵥ e = (2 : ℂ) • e := by
        rw [Matrix.add_mulVec, Matrix.one_mulVec, he_eig, two_smul]
      rw [Matrix.mulVec_mulVec, h1g_slash, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, he_sub, Matrix.mulVec_zero, smul_zero,
        add_zero, he_add, smul_smul]; congr 1; push_cast; ring
    have hg0_w2 : (1 + Dirac.gamma 0) *ᵥ w 2 = ((2 * (m - E1) : ℝ) : ℂ) • ![1, 0, 0, 0] :=
      hg0_proj _ rfl rfl
    have hg0_w3 : (1 + Dirac.gamma 0) *ᵥ w 3 = ((2 * (m - E1) : ℝ) : ℂ) • ![0, 1, 0, 0] :=
      hg0_proj _ rfl rfl
    have hproj := congrArg (fun v ↦ (1 + Dirac.gamma 0) *ᵥ v) hTu0
    rw [Matrix.mulVec_zero, Fin.sum_univ_four, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, hg0_neg (w 0) rfl rfl, hg0_neg (w 1) rfl rfl, hg0_w2, hg0_w3,
      smul_zero, smul_zero, zero_add, zero_add] at hproj
    have hmE : ((2 * (m - E1) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hE1_gt.ne))
    have hu2 : u 2 = 0 := (mul_eq_zero.mp (by simpa using congrFun hproj 0)).resolve_right hmE
    have hu3 : u 3 = 0 := (mul_eq_zero.mp (by simpa using congrFun hproj 1)).resolve_right hmE
    rw [Fin.sum_univ_four, hu2, hu3, zero_smul, zero_smul, add_zero, add_zero] at hTu0
    have hu0 : u 0 = 0 := by simpa [w] using congrFun hTu0 2
    have hu1 : u 1 = 0 := by simpa [w] using congrFun hTu0 3
    ext i; fin_cases i <;> simp [hu0, hu1, hu2, hu3]
  have hbij : Function.Bijective T.toLinearMap :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let eT : EuclideanSpace ℂ (Fin 4) ≃L[ℂ] EuclideanSpace ℂ (Fin 4) :=
    (LinearEquiv.ofBijective T.toLinearMap hbij).toContinuousLinearEquiv
  have hFR0 : gamma0CLM.toLinearMap.HasFiniteRange := LinearMap.HasFiniteRange.of_finite_dom
  have hmem := (mem_cfsOperatorSet_iff _ 2 _).mp
    (localCorrelationMap_mem_cfsOperatorSet (waveFunctionMap φ) 0)
  rw [mem_cfsRegularSet_iff]
  refine ⟨hmem.1, hmem.2.1, ?_, ?_⟩
  · rw [localCorrelationMap_def, ContinuousLinearMap.posEigenvalueCount_neg]
    exact (ContinuousLinearMap.negEigenvalueCount_adjoint_comp_eq isSelfAdjoint_gamma0CLM hFR0
      eT).trans negEigenvalueCount_gamma0CLM
  · rw [localCorrelationMap_def, ContinuousLinearMap.negEigenvalueCount_neg]
    exact (ContinuousLinearMap.posEigenvalueCount_adjoint_comp_eq isSelfAdjoint_gamma0CLM hFR0
      eT).trans posEigenvalueCount_gamma0CLM

end MinkowskiDiracSea

section MinkowskiFermionicProjector

/-- Minkowski Dirac sea coefficient $\alpha(m, z) = \frac{m^4}{8\pi^3} \frac{K_2(z)}{z^2}$
on `{z : ℂ | 0 < z.re}` (`eq:alpha-beta`, `main.tex:1100`). -/
def seaAlpha (m : ℝ) (z : ℂ) : ℂ :=
  ((m : ℂ) ^ 4 / (8 * (Real.pi : ℂ) ^ 3)) * Complex.besselK 2 z / z ^ 2
theorem seaAlpha_def (m : ℝ) (z : ℂ) :
    seaAlpha m z = ((m : ℂ) ^ 4 / (8 * (Real.pi : ℂ) ^ 3)) * Complex.besselK 2 z / z ^ 2 := by
  rw [seaAlpha]

/-- Minkowski Dirac sea coefficient $\beta(m, z) = \frac{m^3}{8\pi^3} \frac{K_1(z)}{z}$
on `{z : ℂ | 0 < z.re}` (`eq:alpha-beta`, `main.tex:1100`). -/
def seaBeta (m : ℝ) (z : ℂ) : ℂ :=
  ((m : ℂ) ^ 3 / (8 * (Real.pi : ℂ) ^ 3)) * Complex.besselK 1 z / z
theorem seaBeta_def (m : ℝ) (z : ℂ) :
    seaBeta m z = ((m : ℂ) ^ 3 / (8 * (Real.pi : ℂ) ^ 3)) * Complex.besselK 1 z / z := by
  rw [seaBeta]

/-- Vector-scalar kernel $P(x, y) = i \alpha \slashed{\xi} + \beta$ of the Minkowski fermionic
projector (`eq:p-sea`, `eq:general-vector-scalar-structure`, `main.tex:1096, 1138`). -/
def minkowskiSeaKernel (α β : ℂ) (ξ : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Dirac.vectorScalarKernel α β ξ
theorem minkowskiSeaKernel_def (α β : ℂ) (ξ : Fin 4 → ℂ) :
    minkowskiSeaKernel α β ξ = Dirac.vectorScalarKernel α β ξ := by rw [minkowskiSeaKernel]

/-- Holomorphy of `seaAlpha m` on `{z : ℂ | 0 < z.re}`. -/
theorem analyticOnNhd_seaAlpha (m : ℝ) : AnalyticOnNhd ℂ (seaAlpha m) {z : ℂ | 0 < z.re} := by
  rw [funext (seaAlpha_def m)]
  exact (analyticOnNhd_const.mul (Complex.analyticOnNhd_besselK 2)).div
    (analyticOnNhd_id.pow 2) fun z hz ↦ pow_ne_zero 2 (fun h0 ↦ by simp [h0] at hz)

/-- Holomorphy of `seaBeta m` on `{z : ℂ | 0 < z.re}`. -/
theorem analyticOnNhd_seaBeta (m : ℝ) : AnalyticOnNhd ℂ (seaBeta m) {z : ℂ | 0 < z.re} := by
  rw [funext (seaBeta_def m)]
  exact (analyticOnNhd_const.mul (Complex.analyticOnNhd_besselK 1)).div
    analyticOnNhd_id fun z hz h0 ↦ by simp [h0] at hz

/-- Bessel quotient derivative `(K₁(z) / z)' = -K₂(z) / z` on `{z : ℂ | 0 < z.re}`. -/
theorem deriv_besselK_one_div {z : ℂ} (hz : 0 < z.re) :
    deriv (fun w : ℂ ↦ Complex.besselK 1 w / w) z = -Complex.besselK 2 z / z := by
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have hd : HasDerivAt (fun w : ℂ ↦ Complex.besselK 1 w / w)
      ((deriv (Complex.besselK 1) z * z - Complex.besselK 1 z * 1) / z ^ 2) z :=
    (Complex.differentiableAt_besselK 1 hz).hasDerivAt.div (hasDerivAt_id z) hz0
  rw [hd.deriv, Complex.deriv_besselK 1 hz]; norm_num; field_simp [hz0]; ring

/-- Complex derivative of `seaBeta m` on `{z : ℂ | 0 < z.re}`. -/
theorem deriv_seaBeta (m : ℝ) {z : ℂ} (hz : 0 < z.re) :
    deriv (seaBeta m) z =
      -(((m : ℂ) ^ 3 / (8 * (Real.pi : ℂ) ^ 3)) * Complex.besselK 2 z / z) := by
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have hfn : seaBeta m = fun w : ℂ ↦
      ((m : ℂ) ^ 3 / (8 * (Real.pi : ℂ) ^ 3)) * (Complex.besselK 1 w / w) := by
    ext w; rw [seaBeta_def, mul_div_assoc]
  have hd_quot : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.besselK 1 w / w) z :=
    (Complex.differentiableAt_besselK 1 hz).div differentiableAt_id hz0
  rw [hfn, deriv_const_mul _ hd_quot, deriv_besselK_one_div hz]
  ring

/-- Differential identity linking the Dirac sea coefficients:
`seaAlpha m z = -(m / z) * deriv (seaBeta m) z` on `{z : ℂ | 0 < z.re}`. -/
theorem seaAlpha_eq_neg_mul_deriv_seaBeta (m : ℝ) {z : ℂ} (hz : 0 < z.re) :
    seaAlpha m z = -((m : ℂ) / z) * deriv (seaBeta m) z := by
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  rw [deriv_seaBeta m hz, seaAlpha_def]; field_simp [hz0]

/-- On the real positive axis `r > 0` (spacelike regime `z = m √(-(y - x)²)`), `seaAlpha m r` is
strictly positive real for `m > 0`. -/
theorem seaAlpha_ofReal_pos {m r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    (seaAlpha m (r : ℂ)).im = 0 ∧ 0 < (seaAlpha m (r : ℂ)).re := by
  have hre : seaAlpha m (r : ℂ) =
      (((m ^ 4 / (8 * Real.pi ^ 3)) * Real.besselK 2 r / r ^ 2 : ℝ) : ℂ) := by
    rw [seaAlpha_def, Complex.besselK_ofReal]; push_cast; rfl
  rw [hre, Complex.ofReal_im, Complex.ofReal_re]
  have hK : 0 < Real.besselK 2 r := Real.besselK_pos 2 hr
  have hpi : 0 < Real.pi := Real.pi_pos
  exact ⟨rfl, by positivity⟩

/-- On the real positive axis `r > 0`, `seaBeta m r` is strictly positive real for `m > 0`. -/
theorem seaBeta_ofReal_pos {m r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    (seaBeta m (r : ℂ)).im = 0 ∧ 0 < (seaBeta m (r : ℂ)).re := by
  have hre : seaBeta m (r : ℂ) =
      (((m ^ 3 / (8 * Real.pi ^ 3)) * Real.besselK 1 r / r : ℝ) : ℂ) := by
    rw [seaBeta_def, Complex.besselK_ofReal]; push_cast; rfl
  rw [hre, Complex.ofReal_im, Complex.ofReal_re]
  have hK : 0 < Real.besselK 1 r := Real.besselK_pos 1 hr
  have hpi : 0 < Real.pi := Real.pi_pos
  exact ⟨rfl, by positivity⟩

/-- For any real spacetime displacement `ξ : Fin 4 → ℝ`, the closed-chain bivector vanishes
(`c_{μν} = 0`, `main.tex:1108`). -/
@[simp]
theorem closedChainBivector_ofReal (α : ℂ) (ξ : Fin 4 → ℝ) (μ ν : Fin 4) :
    Dirac.closedChainBivector α (fun ρ ↦ (ξ ρ : ℂ)) μ ν = 0 := by
  rw [Dirac.closedChainBivector_apply]
  have him : ((ξ μ : ℂ) * star (ξ ν : ℂ)).im = 0 := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_im]
  rw [him, mul_zero]

/-- For a real displacement `ξ`, `b = |α|² ξ² + |β|²` (`main.tex:1113`). -/
theorem closedChainScalar_ofReal (α β : ℂ) (ξ : Fin 4 → ℝ) :
    Dirac.closedChainScalar α β (fun ρ ↦ (ξ ρ : ℂ)) =
      ‖α‖ ^ 2 * Dirac.minkowskiSqReal ξ + ‖β‖ ^ 2 := by
  rw [Dirac.closedChainScalar_def, Dirac.minkowskiCovInner_def, Dirac.minkowskiSqReal_def,
    Dirac.minkowskiInnerReal_def]
  simp

/-- For a real displacement `ξ`, `a_μ = 2 Im(ᾱ β) ξ_μ` (`main.tex:1112`). -/
theorem closedChainVector_ofReal (α β : ℂ) (ξ : Fin 4 → ℝ) (μ : Fin 4) :
    Dirac.closedChainVector α β (fun ρ ↦ (ξ ρ : ℂ)) μ = 2 * (star α * β).im * ξ μ := by
  rw [Dirac.closedChainVector_apply]; simp [mul_assoc]; ring

/-- Exact vector-scalar closed chain for real displacement `ξ` (`main.tex:1108`):
`A_{xy} = a(x, y) (y_μ - x_μ) γ^μ + b(x, y)`. -/
theorem closedChainMatrix_ofReal (α β : ℂ) (ξ : Fin 4 → ℝ) :
    Dirac.closedChainMatrix α β (fun ρ ↦ (ξ ρ : ℂ)) =
      (Dirac.closedChainScalar α β (fun ρ ↦ (ξ ρ : ℂ)) : ℂ) • 1 +
        ∑ μ : Fin 4, ((2 * (star α * β).im * ξ μ : ℝ) : ℂ) • Dirac.gamma μ := by
  rw [Dirac.closedChainMatrix_eq_decomposition]
  have hvec : (∑ μ : Fin 4,
      (Dirac.closedChainVector α β (fun ρ ↦ (ξ ρ : ℂ)) μ : ℂ) • Dirac.gamma μ) =
      ∑ μ : Fin 4, ((2 * (star α * β).im * ξ μ : ℝ) : ℂ) • Dirac.gamma μ :=
    Finset.sum_congr rfl fun μ _ ↦ by rw [closedChainVector_ofReal]
  have hbiv : (∑ μ : Fin 4, ∑ ν : Fin 4,
      (Dirac.closedChainBivector α (fun ρ ↦ (ξ ρ : ℂ)) μ ν : ℂ) • Dirac.sigmaTensor μ ν) = 0 := by
    simp [closedChainBivector_ofReal]
  rw [hvec, hbiv, add_zero]

/-- For a real displacement `ξ`, `Δ = (2 Im(ᾱ β))² ξ²` (`main.tex:1118`). -/
theorem closedChainDiscriminant_ofReal (α β : ℂ) (ξ : Fin 4 → ℝ) :
    Dirac.closedChainDiscriminant α β (fun ρ ↦ (ξ ρ : ℂ)) =
      (2 * (star α * β).im) ^ 2 * Dirac.minkowskiSqReal ξ := by
  rw [Dirac.closedChainDiscriminant_def]
  have hbiv : (∑ μ : Fin 4, ∑ ν : Fin 4, Dirac.minkowskiSign μ * Dirac.minkowskiSign ν *
      Dirac.closedChainBivector α (fun ρ ↦ (ξ ρ : ℂ)) μ ν ^ 2) = 0 := by
    simp [closedChainBivector_ofReal]
  rw [hbiv, mul_zero, add_zero, Dirac.minkowskiSqReal_def, Dirac.minkowskiInnerReal_def,
    Dirac.minkowskiSqReal_def, Dirac.minkowskiInnerReal_def]
  simp_rw [closedChainVector_ofReal]; ring

/-- **Errata Item 4 (`main.tex:1201`)**: in the regularized momentum-space integral `eq:p-sea`
at `main.tex:1201`, the paper prints `\delta(k^2 + m^2)` instead of `\delta(k^2 - m^2)`
(`main.tex:1095`). For `m ≠ 0`, `k^2 + m^2 > 0` holds strictly for every causal momentum
`k^2 ≥ 0` (including the negative-energy mass shell `k^2 = m^2`), whereas `k^2 + m^2 = 0` holds
only on the tachyonic spacelike locus such as `k = ![0, m, 0, 0]` (where `k^2 - m^2 ≠ 0`). -/
theorem errata_regularized_integral_delta_sign {m : ℝ} (hm : m ≠ 0) :
    (∀ k : Fin 4 → ℝ, 0 ≤ Dirac.minkowskiSqReal k → 0 < Dirac.minkowskiSqReal k + m ^ 2) ∧
      (Dirac.minkowskiSqReal ![0, m, 0, 0] + m ^ 2 = 0 ∧
        Dirac.minkowskiSqReal ![0, m, 0, 0] - m ^ 2 ≠ 0) := by
  have hm2 : 0 < m ^ 2 := sq_pos_of_ne_zero hm
  have hsq : Dirac.minkowskiSqReal ![0, m, 0, 0] = -m ^ 2 := by
    rw [Dirac.minkowskiSqReal_def, Dirac.minkowskiInnerReal_def]; simp; ring
  exact ⟨fun k hk ↦ by linarith, hsq ▸ ⟨by ring, by linarith⟩⟩

end MinkowskiFermionicProjector

section CausalActionAsVariance

/-- Normalized spin-trace expectation $\langle M \rangle_\Omega := \frac{1}{4}\mathrm{tr}(M)$
on `4 × 4` spinor matrices (`main.tex:1170`). -/
def spinExpectation4 (M : Matrix (Fin 4) (Fin 4) ℂ) : ℂ := (1 / 4 : ℂ) * M.trace
theorem spinExpectation4_def (M : Matrix (Fin 4) (Fin 4) ℂ) :
    spinExpectation4 M = (1 / 4 : ℂ) * M.trace := by rw [spinExpectation4]

/-- Spin-trace variance
$\mathrm{Var}_\Omega[M] := \frac{1}{4}\mathrm{tr}((M - \langle M \rangle_\Omega I_4)^2)$
on `4 × 4` spinor matrices (`main.tex:1153, 1171`). -/
def matrixVariance4 (M : Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
  (1 / 4 : ℂ) * ((M - spinExpectation4 M • 1) ^ 2).trace
theorem matrixVariance4_def (M : Matrix (Fin 4) (Fin 4) ℂ) :
    matrixVariance4 M = (1 / 4 : ℂ) * ((M - spinExpectation4 M • 1) ^ 2).trace := by
  rw [matrixVariance4]

/-- Normalized expectation value of `Dirac.closedChainMatrix α β ξ` equals the scalar channel
`b = Dirac.closedChainScalar α β ξ` (`main.tex:1170`). -/
theorem spinExpectation4_closedChainMatrix (α β : ℂ) (ξ : Fin 4 → ℂ) :
    spinExpectation4 (Dirac.closedChainMatrix α β ξ) = (Dirac.closedChainScalar α β ξ : ℂ) := by
  rw [spinExpectation4_def, Dirac.trace_closedChainMatrix]; ring

/-- Spin-trace variance of `Dirac.closedChainMatrix α β ξ` equals the spectral discriminant
`Δ = Dirac.closedChainDiscriminant α β ξ` (`main.tex:1171`). -/
theorem matrixVariance4_closedChainMatrix (α β : ℂ) (ξ : Fin 4 → ℂ) :
    matrixVariance4 (Dirac.closedChainMatrix α β ξ) =
      (Dirac.closedChainDiscriminant α β ξ : ℂ) := by
  rw [matrixVariance4_def, spinExpectation4_closedChainMatrix,
    Dirac.trace_closedChainMatrix_sub_scalar_sq]; ring

/-- Hilbert-space total-system variance $\mathrm{Var}_\Omega[T] :=
\langle (T - \langle T \rangle_\Omega I)^2 \rangle_\Omega$ on `EuclideanSpace ℂ (Fin 4)`
(`main.tex:1153`), defined directly via Section 3 `expectationValue 2 ⊤`. -/
def operatorVariance4 (T : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4)) : ℂ :=
  let μ := expectationValue 2 (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 4))) T
  let D := T - μ • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 4))
  expectationValue 2 (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 4))) (D ∘L D)

theorem operatorVariance4_def (T : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4)) :
    operatorVariance4 T =
      let μ := expectationValue 2 (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 4))) T
      let D := T - μ • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 4))
      expectationValue 2 (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 4))) (D ∘L D) := by
  rw [operatorVariance4]

private lemma matrixCLM_adjoint (M : Matrix (Fin 4) (Fin 4) ℂ) :
    (M.toEuclideanLin.toContinuousLinearMap).adjoint =
      M.conjTranspose.toEuclideanLin.toContinuousLinearMap := by
  ext v i
  exact (congrArg (fun L : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4) ↦
    (L v).ofLp i) (Matrix.toEuclideanLin_conjTranspose_eq_adjoint M)).symm

private lemma matrixCLM_comp (M N : Matrix (Fin 4) (Fin 4) ℂ) :
    M.toEuclideanLin.toContinuousLinearMap ∘L N.toEuclideanLin.toContinuousLinearMap =
      (M * N).toEuclideanLin.toContinuousLinearMap := by
  ext v i
  change (M *ᵥ (N *ᵥ v.ofLp)) i = ((M * N) *ᵥ v.ofLp) i
  rw [Matrix.mulVec_mulVec]

/-- Left-hand operator `H(α, β, ξ) γ⁰` on `EuclideanSpace ℂ (Fin 4)` pairing with `gamma0CLM` so
that `closedChainLeftOp α β ξ ∘L gamma0CLM` realizes `Dirac.closedChainMatrix α β ξ`. -/
def closedChainLeftOp (α β : ℂ) (ξ : Fin 4 → ℂ) :
    EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4) :=
  (Dirac.closedChainMatrix α β ξ * Dirac.gamma 0).toEuclideanLin.toContinuousLinearMap

theorem closedChainLeftOp_def (α β : ℂ) (ξ : Fin 4 → ℂ) :
    closedChainLeftOp α β ξ =
      (Dirac.closedChainMatrix α β ξ * Dirac.gamma 0).toEuclideanLin.toContinuousLinearMap := by
  rw [closedChainLeftOp]

/-- Since `H(α, β, ξ) γ⁰ = K γ⁰ Kᴴ` is a congruence of `γ⁰`, `closedChainLeftOp α β ξ` always
belongs to `cfsOperatorSet (EuclideanSpace ℂ (Fin 4)) 2`. -/
theorem closedChainLeftOp_mem_cfsOperatorSet (α β : ℂ) (ξ : Fin 4 → ℂ) :
    closedChainLeftOp α β ξ ∈ cfsOperatorSet (EuclideanSpace ℂ (Fin 4)) 2 := by
  let K := Dirac.vectorScalarKernel α β ξ
  let Kclm := K.toEuclideanLin.toContinuousLinearMap
  have hmat : Dirac.closedChainMatrix α β ξ * Dirac.gamma 0 =
      K * Dirac.gamma 0 * K.conjTranspose := by
    rw [Dirac.closedChainMatrix_def, Dirac.diracAdjoint_def]
    dsimp only [K]
    simp only [mul_assoc, show Dirac.gamma 0 * Dirac.gamma 0 = 1 by
      simpa [sq] using Dirac.gamma_zero_sq, mul_one]
  have hop : closedChainLeftOp α β ξ = (Kclm.adjoint).adjoint ∘L gamma0CLM ∘L Kclm.adjoint := by
    rw [closedChainLeftOp_def, hmat, ← matrixCLM_comp, ← matrixCLM_comp, gamma0CLM_def,
      ← matrixCLM_adjoint, ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]
  rw [mem_cfsOperatorSet_iff, hop]
  have hFR0 : gamma0CLM.toLinearMap.HasFiniteRange := LinearMap.HasFiniteRange.of_finite_dom
  refine ⟨isSelfAdjoint_gamma0CLM.adjoint_conj Kclm.adjoint,
    LinearMap.HasFiniteRange.of_finite_dom, ?_, ?_⟩
  · exact (ContinuousLinearMap.posEigenvalueCount_adjoint_comp_le isSelfAdjoint_gamma0CLM hFR0
      Kclm.adjoint).trans_eq posEigenvalueCount_gamma0CLM
  · exact (ContinuousLinearMap.negEigenvalueCount_adjoint_comp_le isSelfAdjoint_gamma0CLM hFR0
      Kclm.adjoint).trans_eq negEigenvalueCount_gamma0CLM

/-- Operator product realization `closedChainLeftOp α β ξ ∘L gamma0CLM = closedChainMatrix`. -/
theorem closedChainLeftOp_comp_gamma0CLM (α β : ℂ) (ξ : Fin 4 → ℂ) :
    closedChainLeftOp α β ξ ∘L gamma0CLM =
      (Dirac.closedChainMatrix α β ξ).toEuclideanLin.toContinuousLinearMap := by
  rw [closedChainLeftOp_def, gamma0CLM_def, matrixCLM_comp, mul_assoc,
    show Dirac.gamma 0 * Dirac.gamma 0 = 1 by simpa [sq] using Dirac.gamma_zero_sq, mul_one]

/-- Exact eigenvalue multiset identification:
`eigenvalueMultiset 2 (closedChainLeftOp α β ξ) gamma0CLM` equals
`(Dirac.closedChainMatrix α β ξ).charpoly.roots`. -/
theorem eigenvalueMultiset_closedChainLeftOp (α β : ℂ) (ξ : Fin 4 → ℂ) :
    eigenvalueMultiset 2 (closedChainLeftOp α β ξ) gamma0CLM =
      (Dirac.closedChainMatrix α β ξ).charpoly.roots := by
  rw [eigenvalueMultiset_def, show (2 : ℕ) * 2 = 4 from rfl, closedChainLeftOp_comp_gamma0CLM]
  let T := (Dirac.closedChainMatrix α β ξ).toEuclideanLin.toContinuousLinearMap
  let b := EuclideanSpace.basisFun (Fin 4) ℂ
  have htop : Module.finrank ℂ (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 4))) = 4 := by
    rw [finrank_top, finrank_euclideanSpace_fin]
  have hsub := ContinuousLinearMap.paddedCharpoly_eq_of_range_le (m := 4) (T := T)
    (V := (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 4)))) le_top (by rw [htop])
  rw [htop, Nat.sub_self, pow_zero, one_mul] at hsub
  let fTop := T.toLinearMap.restrict fun x (_ : x ∈ (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 4)))) ↦
    (le_top : LinearMap.range T.toLinearMap ≤ ⊤) (LinearMap.mem_range_self T.toLinearMap x)
  have hconj : fTop.charpoly = T.toLinearMap.charpoly := by
    have h := (Submodule.topEquiv : (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 4))) ≃ₗ[ℂ]
      EuclideanSpace ℂ (Fin 4)).charpoly_conj fTop
    rw [show (Submodule.topEquiv : (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 4))) ≃ₗ[ℂ]
        EuclideanSpace ℂ (Fin 4)).conj fTop = T.toLinearMap by ext x; simp [fTop]] at h
    exact h.symm
  have hmat : LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap =
      Dirac.closedChainMatrix α β ξ := by
    change LinearMap.toMatrix b.toBasis b.toBasis (Dirac.closedChainMatrix α β ξ).toEuclideanLin = _
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact LinearMap.toMatrix_toLin b.toBasis b.toBasis (Dirac.closedChainMatrix α β ξ)
  rw [← hsub, hconj, ← LinearMap.charpoly_toMatrix T.toLinearMap b.toBasis, hmat]

private lemma eigenvalueMultiset_closedChainLeftOp_of_sq (α β : ℂ) (ξ : Fin 4 → ℂ) (d : ℂ)
    (hd : d ^ 2 = (Dirac.closedChainDiscriminant α β ξ : ℂ)) :
    eigenvalueMultiset 2 (closedChainLeftOp α β ξ) gamma0CLM =
      ↑[(Dirac.closedChainScalar α β ξ : ℂ) + d,
        (Dirac.closedChainScalar α β ξ : ℂ) + d,
        (Dirac.closedChainScalar α β ξ : ℂ) - d,
        (Dirac.closedChainScalar α β ξ : ℂ) - d] := by
  let b : ℂ := (Dirac.closedChainScalar α β ξ : ℂ)
  have hfac : (Dirac.closedChainMatrix α β ξ).charpoly =
      ((Polynomial.X - Polynomial.C (b + d)) * (Polynomial.X - Polynomial.C (b - d))) ^ 2 := by
    rw [Dirac.charpoly_closedChainMatrix]
    have hpoly : (Polynomial.X - Polynomial.C b) ^ 2 -
        Polynomial.C (Dirac.closedChainDiscriminant α β ξ : ℂ) =
        (Polynomial.X - Polynomial.C (b + d)) * (Polynomial.X - Polynomial.C (b - d)) := by
      rw [← hd]; simp only [map_add, map_sub, map_pow]; ring
    rw [hpoly]
  rw [eigenvalueMultiset_closedChainLeftOp, hfac, Polynomial.roots_pow,
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, two_nsmul, add_add_add_comm]
  rfl

/-- Eigenvalue multiset in the non-spacelike regime (`Δ ≥ 0`):
`{(b + √Δ), (b + √Δ), (b - √Δ), (b - √Δ)}` (`main.tex:1165-1167`). -/
theorem eigenvalueMultiset_closedChainLeftOp_of_nonneg {α β : ℂ} {ξ : Fin 4 → ℂ}
    (hΔ : 0 ≤ Dirac.closedChainDiscriminant α β ξ) :
    let b := Dirac.closedChainScalar α β ξ
    let s := Real.sqrt (Dirac.closedChainDiscriminant α β ξ)
    eigenvalueMultiset 2 (closedChainLeftOp α β ξ) gamma0CLM =
      ↑[((b + s : ℝ) : ℂ), ((b + s : ℝ) : ℂ), ((b - s : ℝ) : ℂ), ((b - s : ℝ) : ℂ)] := by
  simpa only [Complex.ofReal_add, Complex.ofReal_sub] using
    eigenvalueMultiset_closedChainLeftOp_of_sq α β ξ
      (Real.sqrt (Dirac.closedChainDiscriminant α β ξ) : ℂ)
      (by rw [← Complex.ofReal_pow, Real.sq_sqrt hΔ])

/-- Eigenvalue multiset in the spacelike regime (`Δ < 0`):
`{b + i√(-Δ), b + i√(-Δ), b - i√(-Δ), b - i√(-Δ)}`. -/
theorem eigenvalueMultiset_closedChainLeftOp_of_neg {α β : ℂ} {ξ : Fin 4 → ℂ}
    (hΔ : Dirac.closedChainDiscriminant α β ξ < 0) :
    let b := (Dirac.closedChainScalar α β ξ : ℂ)
    let s := (Real.sqrt (-Dirac.closedChainDiscriminant α β ξ) : ℂ) * Complex.I
    eigenvalueMultiset 2 (closedChainLeftOp α β ξ) gamma0CLM =
      ↑[b + s, b + s, b - s, b - s] :=
  eigenvalueMultiset_closedChainLeftOp_of_sq α β ξ
    ((Real.sqrt (-Dirac.closedChainDiscriminant α β ξ) : ℂ) * Complex.I)
    (by rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
        push_cast; ring)

private lemma pair_multiset_lagrangian_sum (r₁ r₂ : ℂ) :
    ((↑[r₁, r₁, r₂, r₂] : Multiset ℂ) ×ˢ (↑[r₁, r₁, r₂, r₂] : Multiset ℂ) |>.map
      (fun p : ℂ × ℂ ↦ (‖p.1‖ - ‖p.2‖) ^ 2)).sum = 8 * (‖r₁‖ - ‖r₂‖) ^ 2 := by
  rw [Multiset.coe_product, Multiset.map_coe, Multiset.sum_coe]
  simp; ring

/-- **Proposition 4.1 (non-spacelike case, `main.tex:1150-1180`)**: whenever `0 ≤ Δ`,
`causalLagrangian 2 (closedChainLeftOp α β ξ) gamma0CLM = 4 * Δ = 4 * (matrixVariance4 A).re`. -/
theorem causalLagrangian_closedChainLeftOp_of_nonneg {α β : ℂ} {ξ : Fin 4 → ℂ}
    (hΔ : 0 ≤ Dirac.closedChainDiscriminant α β ξ) :
    causalLagrangian 2 (closedChainLeftOp α β ξ) gamma0CLM =
      4 * Dirac.closedChainDiscriminant α β ξ ∧
    causalLagrangian 2 (closedChainLeftOp α β ξ) gamma0CLM =
      4 * (matrixVariance4 (Dirac.closedChainMatrix α β ξ)).re := by
  let b : ℝ := Dirac.closedChainScalar α β ξ
  let Δ : ℝ := Dirac.closedChainDiscriminant α β ξ
  let s : ℝ := Real.sqrt Δ
  have hlag : causalLagrangian 2 (closedChainLeftOp α β ξ) gamma0CLM = 4 * Δ := by
    rw [causalLagrangian_def, eigenvalueMultiset_closedChainLeftOp_of_nonneg hΔ,
      pair_multiset_lagrangian_sum, Nat.cast_ofNat]
    have hprod : |b + s| * |b - s| = b ^ 2 - Δ := by
      rw [← abs_mul, show (b + s) * (b - s) = b ^ 2 - s ^ 2 by ring, Real.sq_sqrt hΔ]
      exact abs_of_nonneg (sub_nonneg.mpr (Dirac.closedChainDiscriminant_le_scalar_sq α β ξ))
    have hnorm : (‖((b + s : ℝ) : ℂ)‖ - ‖((b - s : ℝ) : ℂ)‖) ^ 2 = 4 * Δ := by
      simp only [Complex.norm_real, Real.norm_eq_abs]
      calc (|b + s| - |b - s|) ^ 2 = |b + s| ^ 2 + |b - s| ^ 2 - 2 * (|b + s| * |b - s|) := by
            ring
        _ = (b + s) ^ 2 + (b - s) ^ 2 - 2 * (b ^ 2 - Δ) := by rw [sq_abs, sq_abs, hprod]
        _ = 4 * Δ := by have hs2 : s ^ 2 = Δ := Real.sq_sqrt hΔ; linear_combination 2 * hs2
    rw [show (1 / (4 * (2 : ℝ))) * (8 * (‖((b + s : ℝ) : ℂ)‖ - ‖((b - s : ℝ) : ℂ)‖) ^ 2) =
        (‖((b + s : ℝ) : ℂ)‖ - ‖((b - s : ℝ) : ℂ)‖) ^ 2 by ring, hnorm]
  exact ⟨hlag, by rw [hlag, matrixVariance4_closedChainMatrix, Complex.ofReal_re]⟩

/-- Exact spacelike characterization for a vector-scalar kernel (`main.tex:1118-1121, 1180`):
`IsSpacelike 2 (closedChainLeftOp α β ξ) gamma0CLM ↔ Δ ≤ 0`. -/
theorem isSpacelike_closedChainLeftOp_iff (α β : ℂ) (ξ : Fin 4 → ℂ) :
    IsSpacelike 2 (closedChainLeftOp α β ξ) gamma0CLM ↔
      Dirac.closedChainDiscriminant α β ξ ≤ 0 := by
  constructor
  · intro hsp
    by_contra! hpos
    have hlag0 : causalLagrangian 2 (closedChainLeftOp α β ξ) gamma0CLM = 0 :=
      (causalLagrangian_eq_zero_iff_isSpacelike (n := 2) (by norm_num) _ _).mpr hsp
    linarith [(causalLagrangian_closedChainLeftOp_of_nonneg hpos.le).1]
  · intro hle
    rcases eq_or_lt_of_le hle with heq | hneg
    · rw [← causalLagrangian_eq_zero_iff_isSpacelike (n := 2) (by norm_num),
        (causalLagrangian_closedChainLeftOp_of_nonneg (le_of_eq heq.symm)).1, heq, mul_zero]
    · rw [isSpacelike_def, eigenvalueMultiset_closedChainLeftOp_of_neg hneg]
      let b : ℝ := Dirac.closedChainScalar α β ξ
      let s : ℝ := Real.sqrt (-Dirac.closedChainDiscriminant α β ξ)
      have hnorm : ‖(b : ℂ) + (s : ℂ) * Complex.I‖ = ‖(b : ℂ) - (s : ℂ) * Complex.I‖ := by
        apply sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        simp [Complex.normSq_apply]
      intro z hz w hw
      simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hz hw
      rcases hz with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
        first | rfl | exact hnorm | exact hnorm.symm

/-- **Proposition 4.1 (spacelike vanishing, `main.tex:1180`)**: whenever `Δ ≤ 0`, the causal
Lagrangian vanishes. -/
theorem causalLagrangian_closedChainLeftOp_of_le_zero {α β : ℂ} {ξ : Fin 4 → ℂ}
    (hΔ : Dirac.closedChainDiscriminant α β ξ ≤ 0) :
    causalLagrangian 2 (closedChainLeftOp α β ξ) gamma0CLM = 0 :=
  (causalLagrangian_eq_zero_iff_isSpacelike (n := 2) (by norm_num) _ _).mpr
    ((isSpacelike_closedChainLeftOp_iff α β ξ).mpr hΔ)

/-- Exact timelike characterization for a vector-scalar kernel (`main.tex:1118-1121`):
`IsTimelike 2 (closedChainLeftOp α β ξ) gamma0CLM ↔ 0 < Δ`. -/
theorem isTimelike_closedChainLeftOp_iff (α β : ℂ) (ξ : Fin 4 → ℂ) :
    IsTimelike 2 (closedChainLeftOp α β ξ) gamma0CLM ↔
      0 < Dirac.closedChainDiscriminant α β ξ := by
  rw [isTimelike_def]
  constructor
  · intro ht
    by_contra! hle
    exact ht.2 ((isSpacelike_closedChainLeftOp_iff α β ξ).mpr hle)
  · intro hpos
    refine ⟨?_, fun hsp ↦ ?_⟩
    · intro z hz
      rw [eigenvalueMultiset_closedChainLeftOp_of_nonneg hpos.le] at hz
      simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> exact Complex.ofReal_im _
    · exact not_le_of_gt hpos ((isSpacelike_closedChainLeftOp_iff α β ξ).mp hsp)

/-- Lightlike separation never occurs for a pure vector-scalar kernel
(`P = i α \slashed{ξ} + β`). -/
theorem not_isLightlike_closedChainLeftOp (α β : ℂ) (ξ : Fin 4 → ℂ) :
    ¬ IsLightlike 2 (closedChainLeftOp α β ξ) gamma0CLM := by
  intro hl
  rw [isLightlike_def, isSpacelike_closedChainLeftOp_iff, isTimelike_closedChainLeftOp_iff] at hl
  exact hl.2 (lt_of_not_ge hl.1)

/-- Minkowski causal correspondence for real displacements (`main.tex:1118-1121`): when
`Im(ᾱ β) ≠ 0`, `IsTimelike 2` (resp. `IsSpacelike 2`) of the closed chain coincides with
Minkowski timelike `0 < ξ²` (resp. `ξ² ≤ 0`). -/
theorem isTimelike_closedChainLeftOp_ofReal_iff {α β : ℂ} (hab : (star α * β).im ≠ 0)
    (ξ : Fin 4 → ℝ) :
    IsTimelike 2 (closedChainLeftOp α β (fun μ ↦ (ξ μ : ℂ))) gamma0CLM ↔
      0 < Dirac.minkowskiSqReal ξ := by
  rw [isTimelike_closedChainLeftOp_iff, closedChainDiscriminant_ofReal]
  exact mul_pos_iff_of_pos_left (sq_pos_of_ne_zero (mul_ne_zero two_ne_zero hab))

private lemma expectationValue_matrixCLM (M : Matrix (Fin 4) (Fin 4) ℂ) :
    expectationValue 2 (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 4)))
      M.toEuclideanLin.toContinuousLinearMap = spinExpectation4 M := by
  let E4 := EuclideanSpace ℂ (Fin 4); let b := EuclideanSpace.basisFun (Fin 4) ℂ
  let T := M.toEuclideanLin.toContinuousLinearMap
  have htc : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge E4 E4).finiteSubmodule :=
    ContinuousLinearMap.IsHilbertSchmidt.comp_mem_traceClass
      (ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional T)
      (ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional (ContinuousLinearMap.id ℂ E4))
  have htr : T.operatorTrace = M.trace := by
    rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass htc
      b.toHilbertBasis, tsum_fintype, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    suffices ⟪EuclideanSpace.single i (1 : ℂ),
        (Matrix.toEuclideanLin M) (EuclideanSpace.single i (1 : ℂ))⟫_ℂ = M i i by
      simpa [OrthonormalBasis.coe_toHilbertBasis, b, T]
    rw [EuclideanSpace.inner_single_left, map_one, one_mul]
    change (M *ᵥ (EuclideanSpace.single i (1 : ℂ)).ofLp) i = M i i; simp
  rw [expectationValue_def, Submodule.starProjection_top, ContinuousLinearMap.id_comp, htr,
    spinExpectation4_def]; norm_num

private lemma operatorVariance4_matrixCLM (M : Matrix (Fin 4) (Fin 4) ℂ) :
    operatorVariance4 M.toEuclideanLin.toContinuousLinearMap = matrixVariance4 M := by
  rw [operatorVariance4_def, expectationValue_matrixCLM]
  have hsub : M.toEuclideanLin.toContinuousLinearMap -
      spinExpectation4 M • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 4)) =
      (M - spinExpectation4 M • 1).toEuclideanLin.toContinuousLinearMap := by ext v j; simp
  dsimp only
  rw [hsub, matrixCLM_comp, ← sq, expectationValue_matrixCLM, spinExpectation4_def,
    matrixVariance4_def]

/-- **Proposition 4.1 (full unconditional operator-variance identity, `main.tex:1149-1181`)**:
for **all** `α, β : ℂ` and `ξ : Fin 4 → ℂ` (both non-spacelike and spacelike), the causal
Lagrangian equals four times the Section 3 total-system variance `operatorVariance4` of
`causalCorrelationOperator`: $\mathcal{L}(x, y) = 4\,\mathrm{Var}_\Omega[\tilde{A}_{xy}]$. -/
theorem prop_causalLagrangian_eq_four_operatorVariance (α β : ℂ) (ξ : Fin 4 → ℂ) :
    causalLagrangian 2 gamma0CLM (closedChainLeftOp α β ξ) =
      4 * (operatorVariance4
        (causalCorrelationOperator 2 gamma0CLM (closedChainLeftOp α β ξ))).re := by
  have hx := cfsRegularSet_subset_cfsOperatorSet _ 2 gamma0CLM_mem_cfsRegularSet
  have hy := closedChainLeftOp_mem_cfsOperatorSet α β ξ
  rw [causalLagrangian_comm hx hy]
  by_cases hs : IsSpacelike 2 gamma0CLM (closedChainLeftOp α β ξ)
  · have hΔ : Dirac.closedChainDiscriminant α β ξ ≤ 0 :=
      (isSpacelike_closedChainLeftOp_iff α β ξ).mp ((isSpacelike_comm hx hy).mp hs)
    rw [causalLagrangian_closedChainLeftOp_of_le_zero hΔ,
      causalCorrelationOperator_of_isSpacelike hs,
      show (0 : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4)) =
        (0 : Matrix (Fin 4) (Fin 4) ℂ).toEuclideanLin.toContinuousLinearMap by ext v j; simp,
      operatorVariance4_matrixCLM, matrixVariance4_def, spinExpectation4_def]; simp
  · have hns' : ¬ IsSpacelike 2 (closedChainLeftOp α β ξ) gamma0CLM :=
      (not_isSpacelike_comm hx hy).mp hs
    have hΔ : 0 ≤ Dirac.closedChainDiscriminant α β ξ :=
      le_of_lt (lt_of_not_ge ((isSpacelike_closedChainLeftOp_iff α β ξ).not.mp hns'))
    have hpi : spinProjection gamma0CLM = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 4)) := by
      have hFR : gamma0CLM.toLinearMap.HasFiniteRange := LinearMap.HasFiniteRange.of_finite_dom
      have _ := ContinuousLinearMap.hasOrthogonalProjection_range_of_hasFiniteRange hFR
      ext1 v; rw [spinProjection_def, ContinuousLinearMap.rangeStarProjection_eq_starProjection hFR,
        ContinuousLinearMap.id_apply]
      refine Submodule.starProjection_eq_self_iff.mpr ⟨gamma0CLM v, ?_⟩
      ext j; rw [ContinuousLinearMap.coe_coe, gamma0CLM_apply, gamma0CLM_apply,
        Matrix.mulVec_mulVec, show Dirac.gamma 0 * Dirac.gamma 0 = 1 by
          simpa [sq] using Dirac.gamma_zero_sq, Matrix.one_mulVec]
    rw [causalCorrelationOperator_of_not_isSpacelike hs, closedChain_def, hpi,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id, closedChainLeftOp_comp_gamma0CLM,
      operatorVariance4_matrixCLM, (causalLagrangian_closedChainLeftOp_of_nonneg hΔ).2]

end CausalActionAsVariance

section IERegularizedMinkowski

/-- Regularized complex displacement
$\xi^\mu = (y^0 - x^0 - i\varepsilon, \vec{y} - \vec{x})$ (`main.tex:1208`). -/
def regVec (ε : ℝ) (x y : Fin 4 → ℝ) : Fin 4 → ℂ :=
  fun μ ↦ if μ = 0 then ((y 0 - x 0 : ℝ) : ℂ) - (ε : ℂ) * Complex.I else ((y μ - x μ : ℝ) : ℂ)

@[simp]
theorem regVec_apply (ε : ℝ) (x y : Fin 4 → ℝ) (μ : Fin 4) :
    regVec ε x y μ =
      if μ = 0 then ((y 0 - x 0 : ℝ) : ℂ) - (ε : ℂ) * Complex.I
      else ((y μ - x μ : ℝ) : ℂ) := by rw [regVec]

theorem regVec_def (ε : ℝ) (x y : Fin 4 → ℝ) :
    regVec ε x y = fun μ ↦
      if μ = 0 then ((y 0 - x 0 : ℝ) : ℂ) - (ε : ℂ) * Complex.I else ((y μ - x μ : ℝ) : ℂ) := by
  ext μ; rw [regVec_apply]

theorem regVec_eq_sub (ε : ℝ) (x y : Fin 4 → ℝ) : regVec ε x y = regVec ε 0 (y - x) := by
  ext μ; simp [regVec_apply]

/-- Squared spatial Euclidean norm $r^2 = (v^1)^2 + (v^2)^2 + (v^3)^2$. -/
def spatialNormSq (v : Fin 4 → ℝ) : ℝ := v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2
theorem spatialNormSq_def (v : Fin 4 → ℝ) : spatialNormSq v = v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
  rw [spatialNormSq]

/-- Regularized Bessel argument $z = m \sqrt{-\xi_\mu \xi^\mu}$ (`main.tex:1209`). -/
def regArg (m ε : ℝ) (x y : Fin 4 → ℝ) : ℂ :=
  (m : ℂ) * (-Dirac.minkowskiCovSq (regVec ε x y)) ^ ((1 / 2 : ℝ) : ℂ)

theorem regArg_def (m ε : ℝ) (x y : Fin 4 → ℝ) :
    regArg m ε x y = (m : ℂ) * (-Dirac.minkowskiCovSq (regVec ε x y)) ^ ((1 / 2 : ℝ) : ℂ) := by
  rw [regArg]

theorem regArg_eq_sub (m ε : ℝ) (x y : Fin 4 → ℝ) : regArg m ε x y = regArg m ε 0 (y - x) := by
  rw [regArg_def, regArg_def, regVec_eq_sub]

/-- For `m > 0` and `ε > 0`, `0 < (regArg m ε x y).re` holds for **all** `x, y`, so
`seaAlpha m (regArg m ε x y)` and `seaBeta m (regArg m ε x y)` are globally holomorphic
(`main.tex:1210`). -/
theorem regArg_re_pos {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε) (x y : Fin 4 → ℝ) :
    0 < (regArg m ε x y).re := by
  let w : ℂ := -Dirac.minkowskiCovSq (regVec ε x y)
  have hw_re : w.re = spatialNormSq (y - x) - (y 0 - x 0) ^ 2 + ε ^ 2 := by
    dsimp only [w]
    rw [Dirac.minkowskiCovSq_def, Dirac.minkowskiCovInner_def, spatialNormSq_def]
    simp only [regVec_apply, Fin.isValue, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide,
      show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide, Pi.sub_apply,
      Complex.neg_re, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hw_im : w.im = 2 * (y 0 - x 0) * ε := by
    dsimp only [w]
    rw [Dirac.minkowskiCovSq_def, Dirac.minkowskiCovInner_def]
    simp only [regVec_apply, Fin.isValue, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide,
      show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide, Complex.neg_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hw_slit : w ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_cases ht : y 0 - x 0 = 0
    · left; rw [hw_re, ht]
      have hs : 0 ≤ spatialNormSq (y - x) := by rw [spatialNormSq_def]; positivity
      nlinarith [sq_pos_of_pos hε]
    · right; rw [hw_im]; exact mul_ne_zero (mul_ne_zero two_ne_zero ht) hε.ne'
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0, Complex.mem_slitPlane_iff] at hw_slit
  have harg_lt : w.arg < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi w) (Complex.slitPlane_arg_ne_pi hw_slit)
  have hcos : 0 < Real.cos (w.arg * (1 / 2 : ℝ)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Complex.neg_pi_lt_arg w], by linarith⟩
  rw [regArg_def]
  change 0 < ((m : ℂ) * w ^ ((1 / 2 : ℝ) : ℂ)).re
  rw [Complex.re_ofReal_mul, Complex.cpow_ofReal_re]
  exact mul_pos hm (mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hw_ne) _) hcos)

/-- At coincident points `x = y = 0` (`ε ≥ 0`), `regArg m ε 0 0 = m * ε`. -/
theorem regArg_zero_zero (m : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    regArg m ε 0 0 = ((m * ε : ℝ) : ℂ) := by
  have hsq : -Dirac.minkowskiCovSq (regVec ε 0 0) = ((ε ^ 2 : ℝ) : ℂ) := by
    rw [Dirac.minkowskiCovSq_def, Dirac.minkowskiCovInner_def]
    apply Complex.ext <;> simp [regVec_apply, Complex.mul_re, Complex.mul_im, sq]
  rw [regArg_def, hsq, ← Complex.ofReal_cpow (sq_nonneg ε), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq hε, ← Complex.ofReal_mul]

/-- Normalized causal displacement vector
$X_\mu := \mathrm{Im}((\beta / \alpha) \overline{\xi_\mu})$ (`main.tex:1214`). -/
def regCausalVec (α β : ℂ) (ξ : Fin 4 → ℂ) (μ : Fin 4) : ℝ :=
  ((β / α) * star (ξ μ)).im

theorem regCausalVec_def (α β : ℂ) (ξ : Fin 4 → ℂ) (μ : Fin 4) :
    regCausalVec α β ξ μ = ((β / α) * star (ξ μ)).im := by
  rw [regCausalVec]

/-- Scalar coefficient $b = |\alpha|^2 (t^2 - r^2 + \varepsilon^2) + |\beta|^2$
of the $i\varepsilon$-regularized closed chain (`main.tex:1213`). -/
theorem closedChainScalar_regVec (α β : ℂ) (ε : ℝ) (x y : Fin 4 → ℝ) :
    Dirac.closedChainScalar α β (regVec ε x y) =
      ‖α‖ ^ 2 * ((y 0 - x 0) ^ 2 - spatialNormSq (y - x) + ε ^ 2) + ‖β‖ ^ 2 := by
  rw [Dirac.closedChainScalar_def, Dirac.minkowskiCovInner_def, spatialNormSq_def]
  simp only [regVec_apply, Fin.isValue, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide,
    show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide, Pi.sub_apply,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring

/-- Quotient form of $b$ for `α ≠ 0` (`main.tex:1213`):
$b = |\alpha|^2 (t^2 - r^2 + \varepsilon^2 + |\beta/\alpha|^2)$. -/
theorem closedChainScalar_regVec_of_ne_zero {α : ℂ} (hα : α ≠ 0) (β : ℂ) (ε : ℝ)
    (x y : Fin 4 → ℝ) :
    Dirac.closedChainScalar α β (regVec ε x y) =
      ‖α‖ ^ 2 * ((y 0 - x 0) ^ 2 - spatialNormSq (y - x) + ε ^ 2 + ‖β / α‖ ^ 2) := by
  rw [closedChainScalar_regVec, norm_div, div_pow]
  field_simp [norm_ne_zero_iff.mpr hα]

/-- Vector coefficient $a_\mu = 2 |\alpha|^2 X_\mu$ (`main.tex:1214`). -/
theorem closedChainVector_regVec {α : ℂ} (hα : α ≠ 0) (β : ℂ) (ξ : Fin 4 → ℂ) (μ : Fin 4) :
    Dirac.closedChainVector α β ξ μ = 2 * ‖α‖ ^ 2 * regCausalVec α β ξ μ := by
  have hab : star α * β = ((‖α‖ ^ 2 : ℝ) : ℂ) * (β / α) := by
    have hconj : star α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [← hconj]; field_simp [hα]
  rw [Dirac.closedChainVector_apply, hab, mul_assoc ((‖α‖ ^ 2 : ℝ) : ℂ) (β / α) _,
    Complex.im_ofReal_mul, regCausalVec_def]
  ring

/-- Bivector coefficients of the $i\varepsilon$-regularized closed chain (`main.tex:1215`):
`2 * B_{0, j+1} = -2 |α|² ε (y_{j+1} - x_{j+1})` and spatial components vanish. -/
theorem closedChainBivector_regVec (α : ℂ) (ε : ℝ) (x y : Fin 4 → ℝ) :
    (∀ j : Fin 3, Dirac.closedChainBivector α (regVec ε x y) 0 j.succ =
        -(‖α‖ ^ 2 * ε * (y j.succ - x j.succ)) ∧
      Dirac.closedChainBivector α (regVec ε x y) j.succ 0 =
        ‖α‖ ^ 2 * ε * (y j.succ - x j.succ)) ∧
    (∀ i j : Fin 3, Dirac.closedChainBivector α (regVec ε x y) i.succ j.succ = 0) := by
  refine ⟨fun j ↦ ?_, fun i j ↦ ?_⟩
  · have h0j : Dirac.closedChainBivector α (regVec ε x y) 0 j.succ =
        -(‖α‖ ^ 2 * ε * (y j.succ - x j.succ)) := by
      rw [Dirac.closedChainBivector_apply]; simp [regVec_apply, Fin.succ_ne_zero]; ring
    exact ⟨h0j, by rw [Dirac.closedChainBivector_swap, h0j, neg_neg]⟩
  · rw [Dirac.closedChainBivector_apply]; simp [regVec_apply, Fin.succ_ne_zero]

/-- Exact $i\varepsilon$-regularized spectral discriminant (`main.tex:1217, 1220`):
`Δ = 4 |α|^4 (X_μ X^μ - ε² r²)`. -/
theorem closedChainDiscriminant_regVec {α : ℂ} (hα : α ≠ 0) (β : ℂ) (ε : ℝ) (x y : Fin 4 → ℝ) :
    Dirac.closedChainDiscriminant α β (regVec ε x y) =
      4 * ‖α‖ ^ 4 * (Dirac.minkowskiSqReal (regCausalVec α β (regVec ε x y)) -
        ε ^ 2 * spatialNormSq (y - x)) := by
  have hvec : Dirac.minkowskiSqReal (Dirac.closedChainVector α β (regVec ε x y)) =
      4 * ‖α‖ ^ 4 * Dirac.minkowskiSqReal (regCausalVec α β (regVec ε x y)) := by
    rw [Dirac.minkowskiSqReal_def, Dirac.minkowskiInnerReal_def,
      Dirac.minkowskiSqReal_def, Dirac.minkowskiInnerReal_def]
    simp_rw [closedChainVector_regVec hα]; ring
  have hbiv_sum : 2 * ∑ μ : Fin 4, ∑ ν : Fin 4,
      Dirac.minkowskiSign μ * Dirac.minkowskiSign ν *
        Dirac.closedChainBivector α (regVec ε x y) μ ν ^ 2 =
      -4 * ‖α‖ ^ 4 * ε ^ 2 * spatialNormSq (y - x) := by
    simp only [Fin.sum_univ_four, Dirac.closedChainBivector_apply, regVec_apply, Fin.isValue,
      ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
      show (3 : Fin 4) ≠ 0 by decide, Dirac.minkowskiSign_zero, Dirac.minkowskiSign_one,
      Dirac.minkowskiSign_two, Dirac.minkowskiSign_three, spatialNormSq_def, Pi.sub_apply,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring
  rw [Dirac.closedChainDiscriminant_def, hvec, hbiv_sum]; ring

/-- Regularized timelike criterion (`main.tex:1217`): for `α ≠ 0`, `x` and `y` are timelike
separated iff `ε² r² < X_μ X^μ`. -/
theorem isTimelike_regVec_iff {α : ℂ} (hα : α ≠ 0) (β : ℂ) (ε : ℝ) (x y : Fin 4 → ℝ) :
    IsTimelike 2 (closedChainLeftOp α β (regVec ε x y)) gamma0CLM ↔
      ε ^ 2 * spatialNormSq (y - x) <
        Dirac.minkowskiSqReal (regCausalVec α β (regVec ε x y)) := by
  rw [isTimelike_closedChainLeftOp_iff, closedChainDiscriminant_regVec hα]
  have h4 : 0 < 4 * ‖α‖ ^ 4 := by positivity
  rw [mul_pos_iff_of_pos_left h4, sub_pos]

/-- Corrected $i\varepsilon$-regularized Lagrangian (`main.tex:1220, 1231, 1245`, Errata Item 5):
in `ε² r² ≤ X_μ X^μ`,
`L(x, y) = 4 Var[Ã_{xy}] = 16 |α|^4 (X_μ X^μ - ε² r²)`. -/
theorem regularized_lagrangian_eq_sixteen_norm_pow_four {α : ℂ} (hα : α ≠ 0) (β : ℂ) (ε : ℝ)
    (x y : Fin 4 → ℝ)
    (hnonsp : ε ^ 2 * spatialNormSq (y - x) ≤
      Dirac.minkowskiSqReal (regCausalVec α β (regVec ε x y))) :
    causalLagrangian 2 (closedChainLeftOp α β (regVec ε x y)) gamma0CLM =
      16 * ‖α‖ ^ 4 * (Dirac.minkowskiSqReal (regCausalVec α β (regVec ε x y)) -
        ε ^ 2 * spatialNormSq (y - x)) := by
  have hΔ : 0 ≤ Dirac.closedChainDiscriminant α β (regVec ε x y) := by
    rw [closedChainDiscriminant_regVec hα]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hnonsp)
  rw [(causalLagrangian_closedChainLeftOp_of_nonneg hΔ).1, closedChainDiscriminant_regVec hα]; ring

/-- **Errata Item 5 (concrete counterexample, `main.tex:1220, 1231, 1245`)**: the printed factor
`16 |α|^2` omits a factor of `|α|^2` from the true `16 |α|^4`. At `α = 2, β = 1, ε = 1, x = 0`,
`y = ![1, 0, 0, 0]`, `L(x, y) = 64 ≠ 16 = 16 |α|^2 (X_μ X^μ - ε² r²)`. -/
theorem errata_regularized_lagrangian_alpha_power_disproof :
    let α : ℂ := 2; let β : ℂ := 1; let ε : ℝ := 1
    let x : Fin 4 → ℝ := 0; let y : Fin 4 → ℝ := ![1, 0, 0, 0]
    ε ^ 2 * spatialNormSq (y - x) <
        Dirac.minkowskiSqReal (regCausalVec α β (regVec ε x y)) ∧
      causalLagrangian 2 (closedChainLeftOp α β (regVec ε x y)) gamma0CLM ≠
        16 * ‖α‖ ^ 2 * (Dirac.minkowskiSqReal (regCausalVec α β (regVec ε x y)) -
          ε ^ 2 * spatialNormSq (y - x)) := by
  intro α β ε x y
  have hr2 : spatialNormSq (y - x) = 0 := by rw [spatialNormSq_def]; simp [y, x]
  have hX : Dirac.minkowskiSqReal (regCausalVec α β (regVec ε x y)) = 1 / 4 := by
    rw [Dirac.minkowskiSqReal_def, Dirac.minkowskiInnerReal_def]
    simp_rw [regCausalVec_def, regVec_apply]; simp [α, β, ε, x, y]; norm_num
  have hα : α ≠ 0 := by norm_num [α]
  have hnonsp : ε ^ 2 * spatialNormSq (y - x) <
      Dirac.minkowskiSqReal (regCausalVec α β (regVec ε x y)) := by rw [hr2, hX]; norm_num
  refine ⟨hnonsp, ?_⟩
  rw [regularized_lagrangian_eq_sixteen_norm_pow_four hα β ε x y hnonsp.le, hr2, hX]
  norm_num [α, ε]

/-- **Errata Item 5 (Dirac-sea counterexample, `main.tex:1220, 1231, 1245`)**: for any `m > 0`,
choosing small `ε > 0` makes `‖seaAlpha m (regArg m ε 0 0)‖ > 1` so
`16 |α|^4 (...) ≠ 16 |α|^2 (...)` on the regularized Bessel sea at `(0, 0)`. -/
theorem errata_regularized_sea_lagrangian_alpha_power_disproof {m : ℝ} (hm : 0 < m) :
    ∃ ε : ℝ, 0 < ε ∧
      let z := regArg m ε 0 0; let α := seaAlpha m z; let β := seaBeta m z
      α ≠ 0 ∧ ε ^ 2 * spatialNormSq (0 - 0) <
          Dirac.minkowskiSqReal (regCausalVec α β (regVec ε 0 0)) ∧
        causalLagrangian 2 (closedChainLeftOp α β (regVec ε 0 0)) gamma0CLM ≠
          16 * ‖α‖ ^ 2 * (Dirac.minkowskiSqReal (regCausalVec α β (regVec ε 0 0)) -
            ε ^ 2 * spatialNormSq (0 - 0)) := by
  have htend : Tendsto (fun r : ℝ ↦ (r : ℂ) ^ 2 * Complex.besselK 2 (1 * (r : ℂ)))
      (𝓝[>] 0) (𝓝 (2 : ℂ)) := by
    simpa using Complex.tendsto_pow_mul_besselK_nat_nhdsGT_zero (n := 2) (β := 1)
      (by norm_num) (by simp)
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (htend.norm.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) < ‖(2 : ℂ)‖))))
  let C : ℝ := m ^ 4 / (8 * Real.pi ^ 3)
  have hC : 0 < C := by have := Real.pi_pos; positivity
  let r : ℝ := min (δ / 2) ((C / 2) ^ (1 / 4 : ℝ))
  have hr : 0 < r := lt_min (half_pos hδ) (Real.rpow_pos_of_pos (half_pos hC) _)
  have hrδ : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hr4 : r ^ 4 ≤ C / 2 := by
    calc r ^ 4 ≤ ((C / 2) ^ (1 / 4 : ℝ)) ^ 4 := pow_le_pow_left₀ hr.le (min_le_right _ _) 4
      _ = ((C / 2) ^ (1 / 4 : ℝ)) ^ ((4 : ℕ) : ℝ) := (Real.rpow_natCast _ 4).symm
      _ = C / 2 := by rw [← Real.rpow_mul (half_pos hC).le]; norm_num
  have hK2 : 1 < ‖(r : ℂ) ^ 2 * Complex.besselK 2 (r : ℂ)‖ := by
    simpa [Real.dist_eq, abs_of_pos hr] using
      hδ_ball (by rw [Real.dist_eq, sub_zero, abs_of_pos hr]; exact hrδ) hr
  let ε : ℝ := r / m
  have hε : 0 < ε := div_pos hr hm
  refine ⟨ε, hε, ?_⟩
  dsimp only
  rw [regArg_zero_zero m hε.le, mul_div_cancel₀ r hm.ne']
  have hα_pos := seaAlpha_ofReal_pos hm hr
  have hβ_pos := seaBeta_ofReal_pos hm hr
  have hα_ne : seaAlpha m (r : ℂ) ≠ 0 := fun h0 ↦ by simp [h0] at hα_pos
  have hα_gt1 : 1 < ‖seaAlpha m (r : ℂ)‖ := by
    have hfac : seaAlpha m (r : ℂ) =
        ((C : ℂ) / (r : ℂ) ^ 4) * ((r : ℂ) ^ 2 * Complex.besselK 2 (r : ℂ)) := by
      rw [seaAlpha_def]; dsimp only [C]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
    have hr4C : 1 < ‖(C : ℂ) / (r : ℂ) ^ 4‖ := by
      rw [norm_div, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos hC, abs_of_pos hr, one_lt_div (pow_pos hr 4)]
      linarith
    rw [hfac, norm_mul]; nlinarith [norm_nonneg ((C : ℂ) / (r : ℂ) ^ 4)]
  have hsp0 : spatialNormSq (0 - 0 : Fin 4 → ℝ) = 0 := by rw [spatialNormSq_def]; simp
  have hX_pos : 0 < Dirac.minkowskiSqReal
      (regCausalVec (seaAlpha m (r : ℂ)) (seaBeta m (r : ℂ)) (regVec ε 0 0)) := by
    let ar : ℝ := (seaAlpha m (r : ℂ)).re
    let br : ℝ := (seaBeta m (r : ℂ)).re
    have hα_eq : seaAlpha m (r : ℂ) = (ar : ℂ) := Complex.ext rfl hα_pos.1
    have hβ_eq : seaBeta m (r : ℂ) = (br : ℂ) := Complex.ext rfl hβ_pos.1
    have h0 : regCausalVec (seaAlpha m (r : ℂ)) (seaBeta m (r : ℂ)) (regVec ε 0 0) 0 =
        (br / ar) * ε := by
      rw [regCausalVec_def, regVec_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hα_eq,
        hβ_eq]
      simp only [Pi.zero_apply, sub_self, Complex.ofReal_zero, zero_sub, Complex.star_def,
        map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg,
        ← Complex.ofReal_div, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im]
      ring
    have h123 : ∀ μ : Fin 4, μ ≠ 0 →
        regCausalVec (seaAlpha m (r : ℂ)) (seaBeta m (r : ℂ)) (regVec ε 0 0) μ = 0 := fun μ hμ ↦ by
      rw [regCausalVec_def, regVec_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hμ),
        hα_eq, hβ_eq]; simp
    rw [Dirac.minkowskiSqReal_def, Dirac.minkowskiInnerReal_def, h0,
      h123 1 (by decide), h123 2 (by decide), h123 3 (by decide)]
    have hq : 0 < br / ar := div_pos hβ_pos.2 hα_pos.2
    nlinarith [mul_pos hq hε, sq_pos_of_pos (mul_pos hq hε)]
  have hnonsp : ε ^ 2 * spatialNormSq (0 - 0) <
      Dirac.minkowskiSqReal
        (regCausalVec (seaAlpha m (r : ℂ)) (seaBeta m (r : ℂ)) (regVec ε 0 0)) := by
    rw [hsp0, mul_zero]; exact hX_pos
  refine ⟨hα_ne, hnonsp, ?_⟩
  rw [regularized_lagrangian_eq_sixteen_norm_pow_four hα_ne _ ε 0 0 hnonsp.le, hsp0, mul_zero,
    sub_zero]
  intro heq
  have hpos_m : 0 < 16 * Dirac.minkowskiSqReal
      (regCausalVec (seaAlpha m (r : ℂ)) (seaBeta m (r : ℂ)) (regVec ε 0 0)) := by linarith
  have hnorm_eq : ‖seaAlpha m (r : ℂ)‖ ^ 4 = ‖seaAlpha m (r : ℂ)‖ ^ 2 :=
    mul_right_cancel₀ hpos_m.ne' (by linear_combination heq)
  have hsq_gt : 1 < ‖seaAlpha m (r : ℂ)‖ ^ 2 := by nlinarith
  nlinarith

/-- Regularized Minkowski Dirac-sea Lagrangian $\mathcal{L}_\varepsilon(x, y)$
(`main.tex:1220, 1245`). -/
def regSeaLagrangian (m ε : ℝ) (x y : Fin 4 → ℝ) : ℝ := causalLagrangian 2
  (closedChainLeftOp (seaAlpha m (regArg m ε x y)) (seaBeta m (regArg m ε x y)) (regVec ε x y))
  gamma0CLM

theorem regSeaLagrangian_def (m ε : ℝ) (x y : Fin 4 → ℝ) : regSeaLagrangian m ε x y =
    causalLagrangian 2 (closedChainLeftOp (seaAlpha m (regArg m ε x y))
      (seaBeta m (regArg m ε x y)) (regVec ε x y)) gamma0CLM := by rw [regSeaLagrangian]

theorem regSeaLagrangian_eq_sub (m ε : ℝ) (x y : Fin 4 → ℝ) :
    regSeaLagrangian m ε x y = regSeaLagrangian m ε 0 (y - x) := by
  rw [regSeaLagrangian_def, regSeaLagrangian_def, regArg_eq_sub, regVec_eq_sub]

/-- Box-cut regularized total variance functional $l_\varepsilon(x)$ (`eq:total-variance`,
`main.tex:1245`). -/
def regularizedTotalVariance (m ε L lam : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  lam ^ 4 * ∫ y : Fin 4 → ℝ,
    if |y 0 - x 0| < L ∧ Real.sqrt (spatialNormSq (y - x)) < L then regSeaLagrangian m ε x y else 0

theorem regularizedTotalVariance_def (m ε L lam : ℝ) (x : Fin 4 → ℝ) :
    regularizedTotalVariance m ε L lam x = lam ^ 4 * ∫ y : Fin 4 → ℝ,
      if |y 0 - x 0| < L ∧ Real.sqrt (spatialNormSq (y - x)) < L then
        regSeaLagrangian m ε x y else 0 := by rw [regularizedTotalVariance]

/-- Translation invariance of $l_\varepsilon(x)$ (`main.tex:1247-1248`): since the integrand and
cutoff box depend only on `y - x`, `l_\varepsilon(x) = l_\varepsilon(0)` for all `x`. -/
theorem regularizedTotalVariance_eq_at_zero (m ε L lam : ℝ) (x : Fin 4 → ℝ) :
    regularizedTotalVariance m ε L lam x = regularizedTotalVariance m ε L lam 0 := by
  rw [regularizedTotalVariance_def, regularizedTotalVariance_def]
  congr 1
  let f : (Fin 4 → ℝ) → ℝ := fun d ↦
    if |d 0| < L ∧ Real.sqrt (spatialNormSq d) < L then regSeaLagrangian m ε 0 d else 0
  rw [show (fun y : Fin 4 → ℝ ↦ if |y 0 - (0 : Fin 4 → ℝ) 0| < L ∧
      Real.sqrt (spatialNormSq (y - 0)) < L then regSeaLagrangian m ε 0 y else 0) = f by
    ext y; simp only [f, Pi.zero_apply, sub_zero], ← MeasureTheory.integral_sub_right_eq_self f x]
  congr 1; ext y; simp only [f, Pi.sub_apply]; rw [regSeaLagrangian_eq_sub]

/-- $l_\varepsilon(x)$ is independent of the basepoint `x ∈ ℝ^{1,3}` (`main.tex:1248`). -/
theorem regularizedTotalVariance_independent (m ε L lam : ℝ) (x x' : Fin 4 → ℝ) :
    regularizedTotalVariance m ε L lam x = regularizedTotalVariance m ε L lam x' := by
  rw [regularizedTotalVariance_eq_at_zero m ε L lam x,
    regularizedTotalVariance_eq_at_zero m ε L lam x']

end IERegularizedMinkowski

end Papers.arxiv_2504_19272
