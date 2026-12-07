module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Iannotti, Gianluca Esposito,
   Lorenzo Campos Venuti, Alioscia Hamma, "Entanglement and Stabilizer entropies of random
   bipartite pure quantum states", arXiv:2501.19261 (v4), https://arxiv.org/abs/2501.19261v4, DOI:
   https://doi.org/10.22331/q-2025-07-21-1797. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachLocalTheory.Dvoretzky
public import Papers.arxiv_2501_19261.HaarMoments
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Geometry.Sphere.LinearIsometry
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.UnitaryGroup

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.RepresentationTheory.Compact.Averaging
import TauCeti.Topology.Instances.Matrix

/-!
# Complex Sphere Isometry, Haar-to-Sphere Pushforward, Lipschitz Bounds, and Lévy Typicality

This module formalizes the complex-to-real sphere identification, Haar pushforward to the uniform
sphere measure, sharp pure-state Lipschitz bounds for Frobenius distance, linear entanglement
entropy ($L = 2$), and linear stabilizer entropy ($L = 4\sqrt{2}$), Gaussian-to-sphere Lévy's
lemma, exponential concentration for $E_{\mathrm{lin}}$ and $M_{\mathrm{lin}}$ (Eq. 11), and
the spherical Lévy thickening bound.

## Main declarations

- `Papers.arxiv_2501_19261.complexToRealSumEquiv`,
  `Papers.arxiv_2501_19261.map_haarProb_unitaryGroup_eq_uniformSphereMeasure`:
  canonical $\mathbb{R}$-linear isometry equivalence $\mathbb{C}^m \simeq \mathbb{R}^{m \oplus m}$
  and equality between the unitary Haar orbit pushforward and `uniformSphereMeasure`.
- `Papers.arxiv_2501_19261.frobenius_pureStateDensity_sub_le`,
  `Papers.arxiv_2501_19261.abs_linearEntanglementEntropy_pureStateDensity_sub_le`,
  `Papers.arxiv_2501_19261.abs_linearStabilizerEntropy_pureStateDensity_sub_le`:
  Frobenius bound $\sqrt{2}\,\|u - v\|$, exact Hayden–Leung–Winter Lipschitz constant $2$ for
  $E_{\mathrm{lin}}$, and Lipschitz constant $4\sqrt{2}$ for $M_{\mathrm{lin}}$.
- `Papers.arxiv_2501_19261.uniformSphereMeasure_real_abs_sub_integral_le`,
  `Papers.arxiv_2501_19261.unitaryConj_pureStateDensity`,
  `Papers.arxiv_2501_19261.haarMeasureReal_abs_linearStabilizerEntropy_sub_ge_le_exp`,
  `Papers.arxiv_2501_19261.haarMeasureReal_abs_linearEntanglementEntropy_sub_ge_le_exp`,
  `Papers.arxiv_2501_19261.uniformSphereMeasure_thickening_compl_le`:
  Gaussian-to-sphere Lévy concentration, Section 2.3 Eq. (11) exponential typicality
  $\Pr(|M_{\mathrm{lin}}(U \rho U^\dagger) - \mathbb{E}[M_{\mathrm{lin}}]| \ge \varepsilon) \le
  3 \exp(-\varepsilon^2 2^n / (729 \pi))$, exponential $E_{\mathrm{lin}}$ typicality, and
  spherical thickening concentration.

## Source correspondence

- `IEVH_quantum_ACCEPTED.tex` (`arXiv:2501.19261v4`):
  - Section 2 (lines 227–231): identification of pure states with $S^{2d-1} \subset \mathbb{R}^{2d}$
    and Haar-induced uniform spherical measure.
  - Section 2.3 (lines 303–305): Hayden–Leung–Winter Lipschitz constant $\eta \le 2$ for
    $E_{\mathrm{lin}}$ and exponential Lévy typicality.
  - Section 2.3, Eq. (11) (lines 320–324):
    $\Pr(|M_{\mathrm{lin}}(\psi) - \mathbb{E}[M_{\mathrm{lin}}]| \ge \varepsilon) \le
    3 \exp(-\varepsilon^2 d / (729\pi))$.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Metric Set
open scoped ComplexOrder Matrix Kronecker InnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2501_19261

/-! ### Part 1: Complex-to-Real Sphere Isometry and Haar-to-Sphere Pushforward -/

/-- Canonical $\mathbb{R}$-linear isometric equivalence identifying $\mathbb{C}^m$ with
$\mathbb{R}^{m \oplus m}$ via real and imaginary parts. -/
@[expose, nolint defsWithUnderscore]
noncomputable def complexToRealSumEquiv (m : Type*) [Fintype m] :
    EuclideanSpace ℂ m ≃ₗᵢ[ℝ] EuclideanSpace ℝ (m ⊕ m) where
  toFun x := WithLp.toLp 2 (Sum.elim (fun i ↦ (x.ofLp i).re) (fun i ↦ (x.ofLp i).im))
  invFun y := WithLp.toLp 2 fun i ↦ ⟨y.ofLp (.inl i), y.ofLp (.inr i)⟩
  left_inv x := by ext i; rfl
  right_inv y := by ext s; cases s <;> rfl
  map_add' x₁ x₂ := by ext s; cases s <;> simp
  map_smul' r x := by ext s; cases s <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖(x.ofLp i).re‖ ^ 2 + ‖(x.ofLp i).im‖ ^ 2 = ‖x.ofLp i‖ ^ 2
    rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs, sq, sq, ← Complex.normSq_apply,
      Complex.normSq_eq_norm_sq]

/-- Definitional unfolding of `complexToRealSumEquiv`. -/
lemma complexToRealSumEquiv_def (m : Type*) [Fintype m] (x : EuclideanSpace ℂ m) :
    complexToRealSumEquiv m x =
      WithLp.toLp 2 (Sum.elim (fun i ↦ (x.ofLp i).re) (fun i ↦ (x.ofLp i).im)) := rfl

/-- Left summand evaluation of `complexToRealSumEquiv`. -/
@[simp, grind =]
lemma complexToRealSumEquiv_apply_inl {m : Type*} [Fintype m] (x : EuclideanSpace ℂ m) (i : m) :
    (complexToRealSumEquiv m x).ofLp (.inl i) = (x.ofLp i).re := rfl

/-- Right summand evaluation of `complexToRealSumEquiv`. -/
@[simp, grind =]
lemma complexToRealSumEquiv_apply_inr {m : Type*} [Fintype m] (x : EuclideanSpace ℂ m) (i : m) :
    (complexToRealSumEquiv m x).ofLp (.inr i) = (x.ofLp i).im := rfl

/-- Inverse evaluation of `complexToRealSumEquiv`. -/
@[simp, grind =]
lemma complexToRealSumEquiv_symm_apply {m : Type*} [Fintype m]
    (y : EuclideanSpace ℝ (m ⊕ m)) (i : m) :
    ((complexToRealSumEquiv m).symm y).ofLp i = ⟨y.ofLp (.inl i), y.ofLp (.inr i)⟩ := rfl

/-- The real inner product under `complexToRealSumEquiv` equals the real part of the complex
inner product. -/
theorem complexToRealSumEquiv_real_inner {m : Type*} [Fintype m]
    (x y : EuclideanSpace ℂ m) :
    ⟪complexToRealSumEquiv m x, complexToRealSumEquiv m y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  simp only [PiLp.inner_apply, Fintype.sum_sum_type, complexToRealSumEquiv_apply_inl,
    complexToRealSumEquiv_apply_inr, Complex.re_sum, RCLike.inner_apply, starRingEnd_apply,
    star_trivial]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (y.ofLp i).re * (x.ofLp i).re + (y.ofLp i).im * (x.ofLp i).im =
    (y.ofLp i * star (x.ofLp i)).re
  simp [Complex.mul_re]

private noncomputable def linearIsometryEquivRestrictReal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (f : E ≃ₗᵢ[ℂ] E) : E ≃ₗᵢ[ℝ] E where
  toLinearEquiv := f.toLinearEquiv.restrictScalars ℝ
  norm_map' := f.norm_map

private lemma nontrivial_real_sum {m : Type*} [Nonempty m] :
    Nontrivial (EuclideanSpace ℝ (m ⊕ m)) := by
  let i₀ : m := Classical.arbitrary m
  refine ⟨⟨WithLp.toLp 2 (fun _ : m ⊕ m ↦ (1 : ℝ)), 0, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (m ⊕ m) ↦ v.ofLp (Sum.inl i₀)) h
  simp at h0

private lemma smul_unitSphere_assoc {m : Type*} [Fintype m] [DecidableEq m]
    (U V : Matrix.unitaryGroup m ℂ) (u : Metric.sphere (0 : EuclideanSpace ℂ m) 1) :
    Matrix.UnitaryGroup.toLinearIsometryEquiv (U * V) • u =
      Matrix.UnitaryGroup.toLinearIsometryEquiv U •
        (Matrix.UnitaryGroup.toLinearIsometryEquiv V • u) := by
  apply Subtype.ext
  simp [LinearIsometryEquiv.coe_smul_unitSphere]

/-- **Haar-to-sphere pushforward theorem** (Section 2, lines 227–231): for any nonempty finite
index type $m$ and any unit vector $u_0 \in S(\mathbb{C}^m)$, pushing forward normalized Haar
measure on $\mathrm{U}(m)$ along $U \mapsto U u_0$ (identified with $S^{2d-1} \subset
\mathbb{R}^{m \oplus m}$ via `complexToRealSumEquiv`) gives `uniformSphereMeasure`. -/
theorem map_haarProb_unitaryGroup_eq_uniformSphereMeasure {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] (u₀ : Metric.sphere (0 : EuclideanSpace ℂ m) 1) :
    (TauCeti.haarProb (Matrix.unitaryGroup m ℂ)).map
        (fun U : Matrix.unitaryGroup m ℂ ↦
          (complexToRealSumEquiv m).unitSphereIsometryEquiv
            (Matrix.UnitaryGroup.toLinearIsometryEquiv U • u₀)) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (m ⊕ m)) := by
  let _ : Nontrivial (EuclideanSpace ℝ (m ⊕ m)) := nontrivial_real_sum
  let Sℂ := Metric.sphere (0 : EuclideanSpace ℂ m) 1
  let Sℝ := Metric.sphere (0 : EuclideanSpace ℝ (m ⊕ m)) 1
  let Φ : Sℂ ≃ᵢ Sℝ := (complexToRealSumEquiv m).unitSphereIsometryEquiv
  let μU : Measure (Matrix.unitaryGroup m ℂ) := TauCeti.haarProb (Matrix.unitaryGroup m ℂ)
  let σℝ : Measure Sℝ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (m ⊕ m))
  let σℂ : Measure Sℂ := σℝ.map Φ.symm
  let μℂ : Measure Sℂ :=
    μU.map (fun U : Matrix.unitaryGroup m ℂ ↦ Matrix.UnitaryGroup.toLinearIsometryEquiv U • u₀)
  have hΦ_meas : Measurable Φ := Φ.continuous.measurable
  have hΦs_meas : Measurable Φ.symm := Φ.symm.continuous.measurable
  have hact_meas : Measurable (fun U : Matrix.unitaryGroup m ℂ ↦
      Matrix.UnitaryGroup.toLinearIsometryEquiv U • u₀) :=
    (Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv_smul_unitSphere.comp
      (continuous_id.prodMk continuous_const)).measurable
  have : IsProbabilityMeasure μℂ :=
    (Measure.isProbabilityMeasure_map_iff hact_meas.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure σℂ :=
    (Measure.isProbabilityMeasure_map_iff hΦs_meas.aemeasurable).mpr inferInstance
  have hσ_inv (V : Matrix.unitaryGroup m ℂ) :
      σℂ.map (fun v : Sℂ ↦ Matrix.UnitaryGroup.toLinearIsometryEquiv V • v) = σℂ := by
    let e := complexToRealSumEquiv m
    let R : EuclideanSpace ℝ (m ⊕ m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (m ⊕ m) :=
      e.symm.trans ((linearIsometryEquivRestrictReal
        (Matrix.UnitaryGroup.toLinearIsometryEquiv V)).trans e)
    have hV_cont :
        Continuous (fun v : Sℂ ↦ Matrix.UnitaryGroup.toLinearIsometryEquiv V • v) :=
      Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv_smul_unitSphere.comp
        (continuous_const.prodMk continuous_id)
    have hcomp :
        Φ ∘ (fun v : Sℂ ↦ Matrix.UnitaryGroup.toLinearIsometryEquiv V • v) ∘ Φ.symm =
          Subtype.map R (fun x hx ↦ by
            dsimp only [Sℝ] at hx ⊢
            simpa using hx) := by
      ext1 y
      apply Subtype.ext
      simp only [Function.comp_apply, Φ, R]
      dsimp only [Subtype.map]
      rw [LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply,
        LinearIsometryEquiv.coe_smul_unitSphere,
        LinearIsometryEquiv.unitSphereIsometryEquiv_symm,
        LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply]
      rfl
    have hmap :
        (σℂ.map (fun v : Sℂ ↦ Matrix.UnitaryGroup.toLinearIsometryEquiv V • v)).map Φ = σℝ := by
      rw [Measure.map_map hΦ_meas hV_cont.measurable]
      dsimp only [σℂ]
      rw [Measure.map_map (hΦ_meas.comp hV_cont.measurable) hΦs_meas]
      change σℝ.map (Φ ∘ (fun v : Sℂ ↦
        Matrix.UnitaryGroup.toLinearIsometryEquiv V • v) ∘ Φ.symm) = σℝ
      rw [hcomp]
      exact R.map_uniformSphereMeasure
    calc σℂ.map (fun v : Sℂ ↦ Matrix.UnitaryGroup.toLinearIsometryEquiv V • v)
        = ((σℂ.map (fun v : Sℂ ↦
            Matrix.UnitaryGroup.toLinearIsometryEquiv V • v)).map Φ).map Φ.symm := by
          rw [Measure.map_map hΦs_meas hΦ_meas]
          simp [Function.comp_def]
      _ = σℝ.map Φ.symm := by rw [hmap]
  have heq : μℂ = σℂ := by
    refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
    have hf_cont : Continuous (fun p : Matrix.unitaryGroup m ℂ × Sℂ ↦
        f (Matrix.UnitaryGroup.toLinearIsometryEquiv p.1 • p.2)) :=
      f.continuous.comp Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv_smul_unitSphere
    have hf_int : Integrable (Function.uncurry fun (U : Matrix.unitaryGroup m ℂ) (v : Sℂ) ↦
        f (Matrix.UnitaryGroup.toLinearIsometryEquiv U • v)) (μU.prod σℂ) :=
      hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hLHS : (∫ U : Matrix.unitaryGroup m ℂ,
        ∫ v : Sℂ, f (Matrix.UnitaryGroup.toLinearIsometryEquiv U • v) ∂σℂ ∂μU) =
        ∫ v : Sℂ, f v ∂σℂ := by
      have hinner (U : Matrix.unitaryGroup m ℂ) :
          (∫ v : Sℂ, f (Matrix.UnitaryGroup.toLinearIsometryEquiv U • v) ∂σℂ) =
            ∫ v : Sℂ, f v ∂σℂ := by
        have hcontU :
            Continuous (fun v : Sℂ ↦ Matrix.UnitaryGroup.toLinearIsometryEquiv U • v) :=
          Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv_smul_unitSphere.comp
            (continuous_const.prodMk continuous_id)
        have hfa : AEStronglyMeasurable (fun x : Sℂ ↦ f x)
            (σℂ.map (fun v : Sℂ ↦ Matrix.UnitaryGroup.toLinearIsometryEquiv U • v)) :=
          f.continuous.aestronglyMeasurable
        rw [← integral_map hcontU.measurable.aemeasurable hfa, hσ_inv U]
      simp_rw [hinner, integral_const, smul_eq_mul, probReal_univ, one_mul]
    have hRHS : (∫ v : Sℂ, ∫ U : Matrix.unitaryGroup m ℂ,
        f (Matrix.UnitaryGroup.toLinearIsometryEquiv U • v) ∂μU ∂σℂ) =
        ∫ x : Sℂ, f x ∂μℂ := by
      have hinner (v : Sℂ) :
          (∫ U : Matrix.unitaryGroup m ℂ,
              f (Matrix.UnitaryGroup.toLinearIsometryEquiv U • v) ∂μU) =
            ∫ U : Matrix.unitaryGroup m ℂ,
              f (Matrix.UnitaryGroup.toLinearIsometryEquiv U • u₀) ∂μU := by
        obtain ⟨T, hT⟩ := MulAction.exists_smul_eq (EuclideanSpace ℂ m ≃ₗᵢ[ℂ] EuclideanSpace ℂ m)
          u₀ v
        obtain ⟨W, rfl⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective T
        have hassoc (U : Matrix.unitaryGroup m ℂ) :
            Matrix.UnitaryGroup.toLinearIsometryEquiv U • v =
              Matrix.UnitaryGroup.toLinearIsometryEquiv (U * W) • u₀ := by
          rw [← hT, ← smul_unitSphere_assoc]
        simp_rw [hassoc]
        exact Matrix.integral_unitaryGroup_mul_right
          (fun U ↦ f (Matrix.UnitaryGroup.toLinearIsometryEquiv U • u₀)) W
      simp_rw [hinner, integral_const, smul_eq_mul, probReal_univ, one_mul]
      have hfa : AEStronglyMeasurable (fun x : Sℂ ↦ f x) μℂ := f.continuous.aestronglyMeasurable
      exact (integral_map hact_meas.aemeasurable hfa).symm
    exact (hRHS.symm.trans (MeasureTheory.integral_integral_swap hf_int).symm).trans hLHS
  have hcomp_eq : (fun U : Matrix.unitaryGroup m ℂ ↦
      Φ (Matrix.UnitaryGroup.toLinearIsometryEquiv U • u₀)) =
      Φ ∘ (fun U : Matrix.unitaryGroup m ℂ ↦
        Matrix.UnitaryGroup.toLinearIsometryEquiv U • u₀) := rfl
  rw [hcomp_eq, ← Measure.map_map hΦ_meas hact_meas]
  change μℂ.map Φ = σℝ
  rw [heq]
  dsimp only [σℂ]
  rw [Measure.map_map hΦ_meas hΦs_meas]
  simp [Function.comp_def]

/-! ### Part 2: Sharp Sphere Lipschitz Bounds (Frobenius, $E_{\mathrm{lin}}$, $M_{\mathrm{lin}}$) -/

private lemma trace_pureStateDensity_mul_pureStateDensity {m : Type*} [Fintype m]
    (u v : EuclideanSpace ℂ m) :
    (Matrix.pureStateDensity u * Matrix.pureStateDensity v).trace =
      star ⟪u, v⟫_ℂ * ⟪u, v⟫_ℂ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.pureStateDensity_apply]
  have hlhs :
      (∑ x : m, ∑ k : m, u.ofLp x * star (u.ofLp k) * (v.ofLp k * star (v.ofLp x))) =
        (∑ x : m, star (v.ofLp x) * u.ofLp x) * (∑ k : m, star (u.ofLp k) * v.ofLp k) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hlhs]
  have h1 : (∑ x : m, star (v.ofLp x) * u.ofLp x) = star ⟪u, v⟫_ℂ := by
    simp [PiLp.inner_apply, RCLike.inner_apply, star_sum, star_mul', mul_comm]
  have h2 : (∑ k : m, star (u.ofLp k) * v.ofLp k) = ⟪u, v⟫_ℂ := by
    simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  rw [h1, h2]

/-- Frobenius (Hilbert–Schmidt) Lipschitz bound on pure state density matrices:
$\||u\rangle\langle u| - |v\rangle\langle v|\|_2 \le \sqrt{2}\,\|u - v\|$ whenever
$\|u\| = \|v\| = 1$. -/
theorem frobenius_pureStateDensity_sub_le {m : Type*} [Fintype m] [DecidableEq m]
    {u v : EuclideanSpace ℂ m} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ
        (EuclideanSpace ℂ m) (EuclideanSpace ℂ m)
        (Matrix.toEuclideanLin (Matrix.pureStateDensity u - Matrix.pureStateDensity v)) ≤
      Real.sqrt 2 * ‖u - v‖ := by
  let ρ := Matrix.pureStateDensity u
  let σ := Matrix.pureStateDensity v
  have hρ := isPureStateMatrix_pureStateDensity hu
  have hσ := isPureStateMatrix_pureStateDensity hv
  have hF_sq : TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ
      (EuclideanSpace ℂ m) (EuclideanSpace ℂ m) (Matrix.toEuclideanLin (ρ - σ)) ^ 2 =
      2 * (1 - ‖⟪u, v⟫_ℂ‖ ^ 2) := by
    rw [frobenius_toEuclideanLin_sq, Matrix.conjTranspose_sub, hρ.1.eq, hσ.1.eq,
      show (ρ - σ) * (ρ - σ) = ρ * ρ - ρ * σ - σ * ρ + σ * σ by noncomm_ring,
      Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, hρ.2.1, hσ.2.1, hρ.2.2, hσ.2.2,
      Matrix.trace_mul_comm σ ρ, trace_pureStateDensity_mul_pureStateDensity]
    have hstar : star ⟪u, v⟫_ℂ * ⟪u, v⟫_ℂ = ((‖⟪u, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']
      norm_cast
    rw [hstar]
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re]
    ring
  have hre_le : |(⟪u, v⟫_ℂ).re| ≤ 1 :=
    (Complex.abs_re_le_norm ⟪u, v⟫_ℂ).trans
      (by simpa [hu, hv] using norm_inner_le_norm u v)
  have hre_sq : (⟪u, v⟫_ℂ).re ^ 2 ≤ ‖⟪u, v⟫_ℂ‖ ^ 2 := by
    calc (⟪u, v⟫_ℂ).re ^ 2 = |(⟪u, v⟫_ℂ).re| ^ 2 := (sq_abs _).symm
      _ ≤ ‖⟪u, v⟫_ℂ‖ ^ 2 := by
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  have hnorm_sub : ‖u - v‖ ^ 2 = 2 * (1 - (⟪u, v⟫_ℂ).re) := by
    have h1 : ‖u - v‖ = ‖complexToRealSumEquiv m u - complexToRealSumEquiv m v‖ := by
      rw [← map_sub, (complexToRealSumEquiv m).norm_map]
    rw [h1, norm_sub_sq_real, (complexToRealSumEquiv m).norm_map,
      (complexToRealSumEquiv m).norm_map, hu, hv, complexToRealSumEquiv_real_inner]
    ring
  have hbound : TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ
      (EuclideanSpace ℂ m) (EuclideanSpace ℂ m) (Matrix.toEuclideanLin (ρ - σ)) ^ 2 ≤
      (Real.sqrt 2 * ‖u - v‖) ^ 2 := by
    rw [hF_sq, mul_pow, Real.sq_sqrt (by norm_num), hnorm_sub]
    have hre1 : 1 + (⟪u, v⟫_ℂ).re ≤ 2 := by linarith [(abs_le.mp hre_le).2]
    have hre2 : 0 ≤ 1 - (⟪u, v⟫_ℂ).re := by linarith [(abs_le.mp hre_le).2]
    calc 2 * (1 - ‖⟪u, v⟫_ℂ‖ ^ 2)
        ≤ 2 * (1 - (⟪u, v⟫_ℂ).re ^ 2) := by linarith
      _ = 2 * ((1 - (⟪u, v⟫_ℂ).re) * (1 + (⟪u, v⟫_ℂ).re)) := by ring
      _ ≤ 2 * ((1 - (⟪u, v⟫_ℂ).re) * 2) := by gcongr
      _ = 2 * (2 * (1 - (⟪u, v⟫_ℂ).re)) := by ring
  have hF_nn : 0 ≤ TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ
      (EuclideanSpace ℂ m) (EuclideanSpace ℂ m) (Matrix.toEuclideanLin (ρ - σ)) :=
    apply_nonneg _ _
  have hR_nn : 0 ≤ Real.sqrt 2 * ‖u - v‖ := by positivity
  nlinarith

private lemma re_inner_toEuclideanLin_le_norm_sq_of_isDensityMatrix {m : Type*} [Fintype m]
    [DecidableEq m] {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) (x : EuclideanSpace ℂ m) :
    0 ≤ (⟪x, Matrix.toEuclideanLin ρ x⟫_ℂ).re ∧
      (⟪x, Matrix.toEuclideanLin ρ x⟫_ℂ).re ≤ ‖x‖ ^ 2 := by
  let hH := hρ.isHermitian
  let b := hH.eigenvectorBasis
  have htr : ∑ i : m, hH.eigenvalues i = 1 := by
    have hre := congrArg RCLike.re hH.trace_eq_sum_eigenvalues
    rw [hρ.re_trace, map_sum] at hre
    simpa using hre.symm
  have heig_nonneg : ∀ i : m, 0 ≤ hH.eigenvalues i := hρ.posSemidef.eigenvalues_nonneg
  have heig_le_one : ∀ i : m, hH.eigenvalues i ≤ 1 := fun i ↦ by
    calc hH.eigenvalues i ≤ ∑ j, hH.eigenvalues j :=
          Finset.single_le_sum (fun j _ ↦ heig_nonneg j) (Finset.mem_univ i)
      _ = 1 := htr
  have hx_repr : x = ∑ i : m, (b.repr x).ofLp i • b i := (b.sum_repr x).symm
  have hmv (i : m) : Matrix.toEuclideanLin ρ (b i) = (hH.eigenvalues i : ℂ) • b i := by
    have h1 := hH.mulVec_eigenvectorBasis i
    change ρ *ᵥ (b i).ofLp = (hH.eigenvalues i : ℝ) • (b i).ofLp at h1
    ext k
    change (ρ *ᵥ (b i).ofLp) k = ((hH.eigenvalues i : ℂ) • (b i)).ofLp k
    rw [h1, Pi.smul_apply, PiLp.smul_apply, Complex.real_smul, smul_eq_mul]
  have hHx :
      Matrix.toEuclideanLin ρ x = ∑ i : m, (hH.eigenvalues i • (b.repr x).ofLp i) • b i := by
    calc Matrix.toEuclideanLin ρ x
        = Matrix.toEuclideanLin ρ (∑ i : m, (b.repr x).ofLp i • b i) :=
          congrArg (Matrix.toEuclideanLin ρ) hx_repr
      _ = ∑ i : m, (b.repr x).ofLp i • Matrix.toEuclideanLin ρ (b i) := by
          simp only [map_sum, map_smul]
      _ = ∑ i : m, (hH.eigenvalues i • (b.repr x).ofLp i) • b i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hmv, smul_smul, Complex.real_smul, mul_comm]
  have hinnerC : ⟪x, Matrix.toEuclideanLin ρ x⟫_ℂ =
      ∑ i : m, (hH.eigenvalues i : ℂ) * ((b.repr x).ofLp i * star ((b.repr x).ofLp i)) := by
    calc ⟪x, Matrix.toEuclideanLin ρ x⟫_ℂ
        = ⟪∑ i : m, (b.repr x).ofLp i • b i,
            ∑ j : m, (hH.eigenvalues j • (b.repr x).ofLp j) • b j⟫_ℂ := by
          rw [← hx_repr, ← hHx]
      _ = ∑ i : m, (hH.eigenvalues i : ℂ) * ((b.repr x).ofLp i * star ((b.repr x).ofLp i)) := by
          rw [sum_inner]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inner_sum]
          simp only [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal,
            mul_ite, mul_one, mul_zero, Complex.real_smul, starRingEnd_apply]
          rw [Finset.sum_ite_eq]
          simp [Finset.mem_univ]
          ring
  have hinner :
      (⟪x, Matrix.toEuclideanLin ρ x⟫_ℂ).re =
        ∑ i : m, hH.eigenvalues i * ‖(b.repr x).ofLp i‖ ^ 2 := by
    rw [hinnerC, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm ((b.repr x).ofLp i) (star _), Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hnorm : ‖x‖ ^ 2 = ∑ i : m, ‖(b.repr x).ofLp i‖ ^ 2 := by
    rw [← b.repr.norm_map x, PiLp.norm_sq_eq_of_L2]
  rw [hinner, hnorm]
  refine ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (heig_nonneg i) (sq_nonneg _),
    Finset.sum_le_sum fun i _ ↦ ?_⟩
  exact mul_le_of_le_one_left (sq_nonneg _) (heig_le_one i)

private lemma norm_toEuclideanLin_le_of_isHermitian_eig_le_one {m : Type*} [Fintype m]
    [DecidableEq m] {H : Matrix m m ℂ} (hH : H.IsHermitian)
    (hquad : ∀ x : EuclideanSpace ℂ m, |(⟪x, Matrix.toEuclideanLin H x⟫_ℂ).re| ≤ ‖x‖ ^ 2)
    (x : EuclideanSpace ℂ m) :
    ‖Matrix.toEuclideanLin H x‖ ≤ ‖x‖ := by
  let b := hH.eigenvectorBasis
  have hx_repr : x = ∑ i : m, (b.repr x).ofLp i • b i := (b.sum_repr x).symm
  have hmv (i : m) : Matrix.toEuclideanLin H (b i) = (hH.eigenvalues i : ℂ) • b i := by
    have h1 := hH.mulVec_eigenvectorBasis i
    change H *ᵥ (b i).ofLp = (hH.eigenvalues i : ℝ) • (b i).ofLp at h1
    ext k
    change (H *ᵥ (b i).ofLp) k = ((hH.eigenvalues i : ℂ) • (b i)).ofLp k
    rw [h1, Pi.smul_apply, PiLp.smul_apply, Complex.real_smul, smul_eq_mul]
  have hHx :
      Matrix.toEuclideanLin H x = ∑ i : m, (hH.eigenvalues i • (b.repr x).ofLp i) • b i := by
    calc Matrix.toEuclideanLin H x
        = Matrix.toEuclideanLin H (∑ i : m, (b.repr x).ofLp i • b i) :=
          congrArg (Matrix.toEuclideanLin H) hx_repr
      _ = ∑ i : m, (b.repr x).ofLp i • Matrix.toEuclideanLin H (b i) := by
          simp only [map_sum, map_smul]
      _ = ∑ i : m, (hH.eigenvalues i • (b.repr x).ofLp i) • b i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hmv, smul_smul, Complex.real_smul, mul_comm]
  have heig_abs (i : m) : |hH.eigenvalues i| ≤ 1 := by
    have hb_norm : ‖b i‖ = 1 := b.orthonormal.1 i
    have hbi := hquad (b i)
    rw [hmv, inner_smul_right, inner_self_eq_norm_sq_to_K, hb_norm] at hbi
    simpa [hb_norm] using hbi
  have hsq : ‖Matrix.toEuclideanLin H x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [hHx, ← b.repr.norm_map, PiLp.norm_sq_eq_of_L2]
    have hrepr : ∀ j : m, (b.repr (∑ i : m, (hH.eigenvalues i • (b.repr x).ofLp i) • b i)).ofLp j =
        (hH.eigenvalues j : ℂ) * (b.repr x).ofLp j := fun j ↦ by
      rw [map_sum]
      simp_rw [map_smul, b.repr_self, Complex.real_smul]
      rw [WithLp.ofLp_sum]
      simp [Pi.single_apply]
    simp_rw [hrepr]
    rw [← b.repr.norm_map x, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have hsq1 : |hH.eigenvalues j| ^ 2 ≤ 1 := by
      have := heig_abs j
      nlinarith [abs_nonneg (hH.eigenvalues j)]
    exact mul_le_of_le_one_left (sq_nonneg _) hsq1
  nlinarith [norm_nonneg (Matrix.toEuclideanLin H x), norm_nonneg x]

private lemma norm_kronecker_one_toEuclideanLin_le {mA mB : Type*} [Fintype mA] [Fintype mB]
    [DecidableEq mA] [DecidableEq mB] {H : Matrix mA mA ℂ}
    (hH : ∀ x : EuclideanSpace ℂ mA, ‖Matrix.toEuclideanLin H x‖ ≤ ‖x‖)
    (z : EuclideanSpace ℂ (mA × mB)) :
    ‖Matrix.toEuclideanLin (H ⊗ₖ (1 : Matrix mB mB ℂ)) z‖ ≤ ‖z‖ := by
  let fib : mB → EuclideanSpace ℂ mA := fun j ↦ WithLp.toLp 2 fun i ↦ z.ofLp (i, j)
  have hfib (i : mA) (j : mB) :
      (Matrix.toEuclideanLin (H ⊗ₖ (1 : Matrix mB mB ℂ)) z).ofLp (i, j) =
        (Matrix.toEuclideanLin H (fib j)).ofLp i := by
    change ((H ⊗ₖ (1 : Matrix mB mB ℂ)) *ᵥ z.ofLp) (i, j) = (H *ᵥ (fib j).ofLp) i
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    rfl
  have hsq : ‖Matrix.toEuclideanLin (H ⊗ₖ (1 : Matrix mB mB ℂ)) z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hL : (∑ i : mA, ‖(Matrix.toEuclideanLin (H ⊗ₖ (1 : Matrix mB mB ℂ)) z).ofLp (i, j)‖ ^ 2) =
        ‖Matrix.toEuclideanLin H (fib j)‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hfib i j]
    have hR : (∑ i : mA, ‖z.ofLp (i, j)‖ ^ 2) = ‖fib j‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
    rw [hL, hR]
    exact pow_le_pow_left₀ (norm_nonneg _) (hH (fib j)) 2
  nlinarith [norm_nonneg (Matrix.toEuclideanLin (H ⊗ₖ (1 : Matrix mB mB ℂ)) z), norm_nonneg z]

private lemma trace_mul_partialTraceRight_pureStateDensity {mA mB : Type*} [Fintype mA] [Fintype mB]
    [DecidableEq mA] [DecidableEq mB] (H : Matrix mA mA ℂ) (w : EuclideanSpace ℂ (mA × mB)) :
    (H * (Matrix.pureStateDensity w).partialTraceRight).trace =
      ⟪w, Matrix.toEuclideanLin (H ⊗ₖ (1 : Matrix mB mB ℂ)) w⟫_ℂ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.partialTraceRight_apply,
    Matrix.pureStateDensity_apply, PiLp.inner_apply, RCLike.inner_apply, Fintype.sum_prod_type]
  have hvec (i : mA) (j : mB) :
      (Matrix.toEuclideanLin (H ⊗ₖ (1 : Matrix mB mB ℂ)) w).ofLp (i, j) =
        ∑ i' : mA, H i i' * w.ofLp (i', j) := by
    change ((H ⊗ₖ (1 : Matrix mB mB ℂ)) *ᵥ w.ofLp) (i, j) = _
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  simp_rw [hvec, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i' _ ↦ by
    change H i i' * (w.ofLp (i', j) * star (w.ofLp (i, j))) =
      (H i i' * w.ofLp (i', j)) * star (w.ofLp (i, j))
    ring

/-- **Hayden–Leung–Winter Lipschitz bound for linear entanglement entropy** (Section 2.3,
lines 303–305): for any two unit vectors $u, v \in S(\mathbb{C}^{m_A \times m_B})$,
$|E_{\mathrm{lin}}(|u\rangle\langle u|) - E_{\mathrm{lin}}(|v\rangle\langle v|)| \le
2 \|u - v\|$. -/
theorem abs_linearEntanglementEntropy_pureStateDensity_sub_le {mA mB : Type*}
    [Fintype mA] [Fintype mB]
    {u v : EuclideanSpace ℂ (mA × mB)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    |linearEntanglementEntropy (Matrix.pureStateDensity u) -
        linearEntanglementEntropy (Matrix.pureStateDensity v)| ≤ 2 * ‖u - v‖ := by
  classical
  let ρ := Matrix.pureStateDensity u
  let σ := Matrix.pureStateDensity v
  let ρA := ρ.partialTraceRight
  let σA := σ.partialTraceRight
  have hρ : IsPureStateMatrix ρ := isPureStateMatrix_pureStateDensity hu
  have hσ : IsPureStateMatrix σ := isPureStateMatrix_pureStateDensity hv
  have hρA : ρA.IsDensityMatrix := hρ.isDensityMatrix.partialTraceRight
  have hσA : σA.IsDensityMatrix := hσ.isDensityMatrix.partialTraceRight
  let H : Matrix mA mA ℂ := ρA + σA - 1
  have hH_herm : H.IsHermitian := (hρA.isHermitian.add hσA.isHermitian).sub Matrix.isHermitian_one
  have hquad (x : EuclideanSpace ℂ mA) :
      |(⟪x, Matrix.toEuclideanLin H x⟫_ℂ).re| ≤ ‖x‖ ^ 2 := by
    have hlin : Matrix.toEuclideanLin H x =
        Matrix.toEuclideanLin ρA x + Matrix.toEuclideanLin σA x - x := by
      rw [show H = ρA + σA - 1 from rfl, map_sub, map_add, LinearMap.sub_apply,
        LinearMap.add_apply]
      congr 1
      ext k
      change ((1 : Matrix mA mA ℂ) *ᵥ x.ofLp) k = x.ofLp k
      rw [Matrix.one_mulVec]
    have hre : (⟪x, Matrix.toEuclideanLin H x⟫_ℂ).re =
        (⟪x, Matrix.toEuclideanLin ρA x⟫_ℂ).re +
          (⟪x, Matrix.toEuclideanLin σA x⟫_ℂ).re - ‖x‖ ^ 2 := by
      rw [hlin, inner_sub_right, inner_add_right, inner_self_eq_norm_sq_to_K]
      simp only [Complex.add_re, Complex.sub_re, Complex.coe_algebraMap, ← Complex.ofReal_pow,
        Complex.ofReal_re]
    have h1 := re_inner_toEuclideanLin_le_norm_sq_of_isDensityMatrix hρA x
    have h2 := re_inner_toEuclideanLin_le_norm_sq_of_isDensityMatrix hσA x
    rw [hre]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hH_norm (x : EuclideanSpace ℂ mA) : ‖Matrix.toEuclideanLin H x‖ ≤ ‖x‖ :=
    norm_toEuclideanLin_le_of_isHermitian_eig_le_one hH_herm hquad x
  have hT_norm (z : EuclideanSpace ℂ (mA × mB)) :
      ‖Matrix.toEuclideanLin (H ⊗ₖ (1 : Matrix mB mB ℂ)) z‖ ≤ ‖z‖ :=
    norm_kronecker_one_toEuclideanLin_le hH_norm z
  have hdiff : linearEntanglementEntropy σ - linearEntanglementEntropy ρ =
      (H * ρA).trace.re - (H * σA).trace.re := by
    have htr1 : ((ρA - σA) * 1).trace = 0 := by
      rw [mul_one, Matrix.trace_sub, Matrix.trace_partialTraceRight,
        Matrix.trace_partialTraceRight, hρ.2.2, hσ.2.2, sub_self]
    have hprod : ((ρA - σA) * (ρA + σA)).trace = (ρA * ρA).trace - (σA * σA).trace := by
      have hexp : (ρA - σA) * (ρA + σA) = ρA * ρA - σA * σA + (ρA * σA - σA * ρA) := by
        noncomm_ring
      rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
        Matrix.trace_mul_comm σA ρA, sub_self, add_zero]
    have hsubH : H * (ρA - σA) = H * ρA - H * σA := Matrix.mul_sub H ρA σA
    have hcomm : (H * (ρA - σA)).trace = ((ρA - σA) * H).trace := Matrix.trace_mul_comm H _
    have hre_eq : (H * (ρA - σA)).trace.re = ρA.purity - σA.purity := by
      rw [hcomm]
      have hexp : (ρA - σA) * H = (ρA - σA) * (ρA + σA) - (ρA - σA) * 1 := by
        dsimp [H]; noncomm_ring
      rw [hexp, Matrix.trace_sub, htr1, sub_zero, hprod, Complex.sub_re,
        Matrix.purity_def, Matrix.purity_def]
      rfl
    rw [linearEntanglementEntropy_def, linearEntanglementEntropy_def]
    change (1 - σA.purity) - (1 - ρA.purity) = (H * ρA).trace.re - (H * σA).trace.re
    rw [← Complex.sub_re, ← Matrix.trace_sub, ← hsubH, hre_eq]
    ring
  have hpol : (⟪u, Matrix.toEuclideanLin (H ⊗ₖ (1 : Matrix mB mB ℂ)) u⟫_ℂ -
      ⟪v, Matrix.toEuclideanLin (H ⊗ₖ (1 : Matrix mB mB ℂ)) v⟫_ℂ) =
      ⟪u - v, Matrix.toEuclideanLin (H ⊗ₖ (1 : Matrix mB mB ℂ)) u⟫_ℂ +
        ⟪v, Matrix.toEuclideanLin (H ⊗ₖ (1 : Matrix mB mB ℂ)) (u - v)⟫_ℂ := by
    rw [map_sub, inner_sub_left, inner_sub_right]
    ring
  have habs_eq : |linearEntanglementEntropy (Matrix.pureStateDensity u) -
      linearEntanglementEntropy (Matrix.pureStateDensity v)| =
      |(⟪u, Matrix.toEuclideanLin (H ⊗ₖ (1 : Matrix mB mB ℂ)) u⟫_ℂ -
        ⟪v, Matrix.toEuclideanLin (H ⊗ₖ (1 : Matrix mB mB ℂ)) v⟫_ℂ).re| := by
    rw [abs_sub_comm]
    change |linearEntanglementEntropy σ - linearEntanglementEntropy ρ| = _
    rw [hdiff, show ρA = (Matrix.pureStateDensity u).partialTraceRight from rfl,
      show σA = (Matrix.pureStateDensity v).partialTraceRight from rfl,
      trace_mul_partialTraceRight_pureStateDensity,
      trace_mul_partialTraceRight_pureStateDensity, Complex.sub_re]
  rw [habs_eq, hpol]
  calc |(⟪u - v, Matrix.toEuclideanLin (H ⊗ₖ (1 : Matrix mB mB ℂ)) u⟫_ℂ +
        ⟪v, Matrix.toEuclideanLin (H ⊗ₖ (1 : Matrix mB mB ℂ)) (u - v)⟫_ℂ).re|
      ≤ ‖⟪u - v, Matrix.toEuclideanLin (H ⊗ₖ (1 : Matrix mB mB ℂ)) u⟫_ℂ +
          ⟪v, Matrix.toEuclideanLin (H ⊗ₖ (1 : Matrix mB mB ℂ)) (u - v)⟫_ℂ‖ :=
        Complex.abs_re_le_norm _
    _ ≤ ‖⟪u - v, Matrix.toEuclideanLin (H ⊗ₖ (1 : Matrix mB mB ℂ)) u⟫_ℂ‖ +
          ‖⟪v, Matrix.toEuclideanLin (H ⊗ₖ (1 : Matrix mB mB ℂ)) (u - v)⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖u - v‖ * ‖Matrix.toEuclideanLin (H ⊗ₖ (1 : Matrix mB mB ℂ)) u‖ +
          ‖v‖ * ‖Matrix.toEuclideanLin (H ⊗ₖ (1 : Matrix mB mB ℂ)) (u - v)‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ ‖u - v‖ * ‖u‖ + ‖v‖ * ‖u - v‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (hT_norm u) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (hT_norm (u - v)) (norm_nonneg _))
    _ = 2 * ‖u - v‖ := by rw [hu, hv]; ring

/-- Sphere Lipschitz bound for linear stabilizer entropy:
$|M_{\mathrm{lin}}(|u\rangle\langle u|) - M_{\mathrm{lin}}(|v\rangle\langle v|)| \le
4\sqrt{2}\,\|u - v\|$ whenever $\|u\| = \|v\| = 1$. -/
theorem abs_linearStabilizerEntropy_pureStateDensity_sub_le {n : ℕ}
    {u v : EuclideanSpace ℂ (QubitIdx n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    |linearStabilizerEntropy (Matrix.pureStateDensity u) -
        linearStabilizerEntropy (Matrix.pureStateDensity v)| ≤
      4 * Real.sqrt 2 * ‖u - v‖ := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hsub : |linearStabilizerEntropy (Matrix.pureStateDensity u) -
      linearStabilizerEntropy (Matrix.pureStateDensity v)| =
      (2 : ℝ) ^ n * |((pauliQ n * ((Matrix.pureStateDensity u).kroneckerPower (Fin 4) -
        (Matrix.pureStateDensity v).kroneckerPower (Fin 4))).trace.re)| := by
    rw [← abs_of_pos h2pos, ← abs_mul, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re,
      mul_sub, ← stabilizerPurity_def, ← stabilizerPurity_def, linearStabilizerEntropy_def,
      linearStabilizerEntropy_def]
    rw [show (1 - stabilizerPurity (Matrix.pureStateDensity u)) -
        (1 - stabilizerPurity (Matrix.pureStateDensity v)) =
      -(stabilizerPurity (Matrix.pureStateDensity u) -
        stabilizerPurity (Matrix.pureStateDensity v)) by ring, abs_neg]
  rw [hsub]
  have h4 := abs_two_pow_mul_trace_pauliQ_sub_le_four
    (isPureStateMatrix_pureStateDensity hu) (isPureStateMatrix_pureStateDensity hv)
  have hf := frobenius_pureStateDensity_sub_le hu hv
  linarith

/-! ### Part 3: Gaussian-to-Sphere Lévy Concentration and Eq. (11) -/

private lemma norm_mul_norm_inv_smul_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖x‖ * ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 2 * ‖x - y‖ := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hx_eq : ‖x‖ • (‖x‖⁻¹ • x) = x := by simp [smul_smul, mul_inv_cancel₀ hxn.ne']
  have hy_eq : ‖y‖ • (‖y‖⁻¹ • y) = y := by simp [smul_smul, mul_inv_cancel₀ hyn.ne']
  have hv_norm : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hyn), inv_mul_cancel₀ hyn.ne']
  have hdecomp : ‖x‖ • (‖x‖⁻¹ • x - ‖y‖⁻¹ • y) =
      (x - y) + (‖y‖ - ‖x‖) • (‖y‖⁻¹ • y) := by
    rw [smul_sub, hx_eq, sub_smul, hy_eq]
    abel
  calc ‖x‖ * ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖
      = ‖‖x‖ • (‖x‖⁻¹ • x - ‖y‖⁻¹ • y)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hxn]
    _ = ‖(x - y) + (‖y‖ - ‖x‖) • (‖y‖⁻¹ • y)‖ := by rw [hdecomp]
    _ ≤ ‖x - y‖ + ‖(‖y‖ - ‖x‖) • (‖y‖⁻¹ • y)‖ := norm_add_le _ _
    _ = ‖x - y‖ + |‖x‖ - ‖y‖| := by
        rw [norm_smul, Real.norm_eq_abs, hv_norm, mul_one, abs_sub_comm]
    _ ≤ ‖x - y‖ + ‖x - y‖ := add_le_add_right (abs_norm_sub_norm_le x y) _
    _ = 2 * ‖x - y‖ := by ring

private lemma chiSquared_lower_tail_quarter_exp {N : ℕ} (hN : 2 ≤ N) :
    (TauCeti.Probability.chiSquaredMeasure N).real {y : ℝ | y ≤ (1 / 4) * (N : ℝ)} ≤
      (Real.exp (1 / 2) / 2) ^ N := by
  have hN_pos : (0 : ℝ) < N := by positivity
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure N) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hN_pos.le
  have hint : Integrable (fun y : ℝ ↦ Real.exp ((-2 : ℝ) * y))
      (TauCeti.Probability.chiSquaredMeasure N) := by
    have hmem : (-2 : ℝ) ∈ integrableExpSet id (TauCeti.Probability.chiSquaredMeasure N) := by
      rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure hN_pos, Set.mem_Iio]
      norm_num
    simpa [integrableExpSet] using hmem
  have hchernoff := measure_le_le_exp_mul_mgf
    (μ := TauCeti.Probability.chiSquaredMeasure N) (X := id)
    (t := (-2 : ℝ)) ((1 / 4) * (N : ℝ)) (by norm_num) hint
  have hmgf_le : mgf id (TauCeti.Probability.chiSquaredMeasure N) (-2 : ℝ) ≤
      (1 / 2 : ℝ) ^ N := by
    rw [TauCeti.Probability.mgf_id_chiSquaredMeasure hN_pos.le (by norm_num),
      show (1 : ℝ) - 2 * (-2 : ℝ) = 5 by norm_num]
    refine (Real.rpow_le_rpow_of_nonpos (by norm_num) (by norm_num : (4 : ℝ) ≤ 5)
      (by linarith)).trans_eq ?_
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show ((2 : ℕ) : ℝ) * -((N : ℝ) / 2) = -(N : ℝ) by norm_num; ring,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div, inv_pow]
  have hexp_eq : Real.exp (-(-2 : ℝ) * ((1 / 4) * (N : ℝ))) = Real.exp (1 / 2) ^ N := by
    rw [show -(-2 : ℝ) * ((1 / 4) * (N : ℝ)) = (N : ℝ) * (1 / 2 : ℝ) by ring, Real.exp_nat_mul]
  calc (TauCeti.Probability.chiSquaredMeasure N).real {y : ℝ | y ≤ (1 / 4) * (N : ℝ)}
      ≤ Real.exp (-(-2 : ℝ) * ((1 / 4) * (N : ℝ))) *
          mgf id (TauCeti.Probability.chiSquaredMeasure N) (-2 : ℝ) := hchernoff
    _ ≤ Real.exp (1 / 2) ^ N * (1 / 2 : ℝ) ^ N := by
        rw [hexp_eq]
        exact mul_le_mul_of_nonneg_left hmgf_le (pow_nonneg (Real.exp_pos _).le _)
    _ = (Real.exp (1 / 2) / 2) ^ N := by rw [← mul_pow]; ring_nf

/-- **Gaussian-to-sphere Lévy concentration**: if $f : S^{N-1} \to \mathbb{R}$ ($N \ge 2$) is
$L$-Lipschitz and satisfies $|f(u) - \mathbb{E}[f]| \le B$ everywhere on the unit sphere, then for
every $0 \le \varepsilon \le B$,
$$\mathbb{P}(|f(u) - \mathbb{E}[f]| \ge \varepsilon) \le
2 \exp\!\left(-\frac{N \varepsilon^2}{2 \pi^2 (2 L + B)^2}\right) +
\left(\frac{e^{1/2}}{2}\right)^N.$$ -/
theorem uniformSphereMeasure_real_abs_sub_integral_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hdim : 2 ≤ Module.finrank ℝ E)
    {f : Metric.sphere (0 : E) 1 → ℝ} {L B : ℝ≥0}
    (hf : LipschitzWith L f)
    (hbdd : ∀ u : Metric.sphere (0 : E) 1,
      |f u - ∫ v, f v ∂TauCeti.Probability.uniformSphereMeasure E| ≤ B)
    {ε : ℝ} (hε0 : 0 ≤ ε) :
    (TauCeti.Probability.uniformSphereMeasure E).real
        {u : Metric.sphere (0 : E) 1 |
          ε ≤ |f u - ∫ v, f v ∂TauCeti.Probability.uniformSphereMeasure E|} ≤
      2 * Real.exp (-((Module.finrank ℝ E : ℝ) * ε ^ 2) /
        (2 * Real.pi ^ 2 * ((2 : ℝ) * L + B) ^ 2)) +
        (Real.exp (1 / 2) / 2) ^ Module.finrank ℝ E := by
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos (lt_of_lt_of_le (by norm_num) hdim)
  obtain ⟨e₀, he₀⟩ := (NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1)).mpr (by norm_num)
  let e : Metric.sphere (0 : E) 1 := ⟨e₀, he₀⟩
  let σ := TauCeti.Probability.uniformSphereMeasure E
  let μ : ℝ := ∫ v, f v ∂σ
  let f₁ : Metric.sphere (0 : E) 1 → ℝ := fun u ↦ f u - μ
  by_cases hεB : (B : ℝ) < ε
  · have hemp : {u : Metric.sphere (0 : E) 1 | ε ≤ |f₁ u|} = ∅ := by
      ext u; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_le_of_lt (hbdd u) hεB
    rw [show {u : Metric.sphere (0 : E) 1 | ε ≤ |f u - μ|} = ∅ from hemp, measureReal_empty]
    positivity
  have hεB' : ε ≤ B := not_lt.mp hεB
  by_cases hK0 : 2 * L + B = 0
  · have hB0 : B = 0 := (add_eq_zero.mp hK0).2
    have hε0' : ε = 0 := by rw [hB0, NNReal.coe_zero] at hεB'; linarith
    rw [hε0']
    simp only [sq, mul_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
    have hpow : 0 ≤ (Real.exp (1 / 2) / 2) ^ Module.finrank ℝ E :=
      pow_nonneg (div_nonneg (Real.exp_pos _).le (by norm_num)) _
    have hle1 : σ.real {u | 0 ≤ |f u - μ|} ≤ 1 := measureReal_le_one
    linarith
  have hKpos : 0 < 2 * L + B := pos_iff_ne_zero.mpr hK0
  let g : E → ℝ := fun x ↦ ‖x‖ * f₁ (TauCeti.sphereDirection e x)
  have hg_lip : LipschitzWith (2 * L + B) g := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]
    rcases eq_or_ne x 0 with rfl | hx
    · calc |g 0 - g y| = |g y| := by simp [g]
        _ = ‖y‖ * |f₁ (TauCeti.sphereDirection e y)| := by
            rw [abs_mul, abs_of_nonneg (norm_nonneg y)]
        _ ≤ ‖y‖ * (B : ℝ) := mul_le_mul_of_nonneg_left (hbdd _) (norm_nonneg y)
        _ ≤ ((2 : ℝ) * L + B) * ‖(0 : E) - y‖ := by
            rw [zero_sub, norm_neg]
            nlinarith [L.coe_nonneg, norm_nonneg y]
    rcases eq_or_ne y 0 with rfl | hy
    · calc |g x - g 0| = |g x| := by simp [g]
        _ = ‖x‖ * |f₁ (TauCeti.sphereDirection e x)| := by
            rw [abs_mul, abs_of_nonneg (norm_nonneg x)]
        _ ≤ ‖x‖ * (B : ℝ) := mul_le_mul_of_nonneg_left (hbdd _) (norm_nonneg x)
        _ ≤ ((2 : ℝ) * L + B) * ‖x - 0‖ := by
            rw [sub_zero]
            nlinarith [L.coe_nonneg, norm_nonneg x]
    set u := TauCeti.sphereDirection e x
    set v := TauCeti.sphereDirection e y
    have hu_coe : (u : E) = ‖x‖⁻¹ • x := by
      simp [u, TauCeti.coe_sphereDirection_of_ne_zero e hx, NormedSpace.normalize]
    have hv_coe : (v : E) = ‖y‖⁻¹ • y := by
      simp [v, TauCeti.coe_sphereDirection_of_ne_zero e hy, NormedSpace.normalize]
    have hsplit : g x - g y = ‖x‖ * (f₁ u - f₁ v) + (‖x‖ - ‖y‖) * f₁ v := by
      simp only [g, u, v]; ring
    have h1 : |‖x‖ * (f₁ u - f₁ v)| ≤ 2 * (L : ℝ) * ‖x - y‖ := by
      have hf1 : |f₁ u - f₁ v| ≤ (L : ℝ) * dist u v := by
        simpa [f₁, Real.dist_eq] using hf.dist_le_mul u v
      have hdist : dist u v = ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ := by
        rw [Subtype.dist_eq, dist_eq_norm, hu_coe, hv_coe]
      calc |‖x‖ * (f₁ u - f₁ v)| = ‖x‖ * |f₁ u - f₁ v| := by
            rw [abs_mul, abs_of_nonneg (norm_nonneg x)]
        _ ≤ ‖x‖ * ((L : ℝ) * ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖) :=
            mul_le_mul_of_nonneg_left (hf1.trans_eq (by rw [hdist])) (norm_nonneg x)
        _ = (L : ℝ) * (‖x‖ * ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖) := by ring
        _ ≤ (L : ℝ) * (2 * ‖x - y‖) :=
            mul_le_mul_of_nonneg_left (norm_mul_norm_inv_smul_sub_le hx hy) L.coe_nonneg
        _ = 2 * (L : ℝ) * ‖x - y‖ := by ring
    have h2 : |(‖x‖ - ‖y‖) * f₁ v| ≤ (B : ℝ) * ‖x - y‖ := by
      calc |(‖x‖ - ‖y‖) * f₁ v| = |‖x‖ - ‖y‖| * |f₁ v| := abs_mul _ _
        _ ≤ ‖x - y‖ * (B : ℝ) :=
            mul_le_mul (abs_norm_sub_norm_le x y) (hbdd v) (abs_nonneg _) (norm_nonneg _)
        _ = (B : ℝ) * ‖x - y‖ := by ring
    calc |g x - g y| ≤ |‖x‖ * (f₁ u - f₁ v)| + |(‖x‖ - ‖y‖) * f₁ v| := hsplit ▸ abs_add_le _ _
      _ ≤ 2 * (L : ℝ) * ‖x - y‖ + (B : ℝ) * ‖x - y‖ := add_le_add h1 h2
      _ = ((2 : ℝ) * L + B) * ‖x - y‖ := by ring
  have : IsProbabilityMeasure (TauCeti.Probability.chiMeasure (Module.finrank ℝ E) 1) := by
    rw [← TauCeti.Probability.stdGaussian_map_norm]
    exact (Measure.isProbabilityMeasure_map_iff continuous_norm.measurable.aemeasurable).mpr
      inferInstance
  have hg_int_zero : ∫ x : E, g x ∂stdGaussian E = 0 := by
    have hf₁_cont : Continuous f₁ := hf.continuous.sub continuous_const
    have hf₁_int : Integrable f₁ σ :=
      hf₁_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hnorm_int : Integrable (fun x : E ↦ ‖x‖) (stdGaussian E) :=
      (LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
        exact abs_norm_sub_norm_le x y).integrable_stdGaussian
    have hr_int : Integrable (fun r : ℝ ↦ r)
        (TauCeti.Probability.chiMeasure (Module.finrank ℝ E) 1) := by
      rw [← TauCeti.Probability.stdGaussian_map_norm]
      exact (integrable_map_measure aestronglyMeasurable_id
        continuous_norm.measurable.aemeasurable).mpr hnorm_int
    have hmap := TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm (E := E) e
    have hmeas_map : AEMeasurable (fun x : E ↦ (TauCeti.sphereDirection e x, ‖x‖))
        (stdGaussian E) :=
      ((TauCeti.measurable_sphereDirection e).prodMk continuous_norm.measurable).aemeasurable
    have hF_meas : AEStronglyMeasurable (fun p : Metric.sphere (0 : E) 1 × ℝ ↦ p.2 * f₁ p.1)
        (σ.prod (TauCeti.Probability.chiMeasure (Module.finrank ℝ E) 1)) :=
      (continuous_snd.mul (hf₁_cont.comp continuous_fst)).aestronglyMeasurable
    have hg_eq : (∫ x : E, g x ∂stdGaussian E) =
        ∫ p : Metric.sphere (0 : E) 1 × ℝ, f₁ p.1 * p.2
          ∂(σ.prod (TauCeti.Probability.chiMeasure (Module.finrank ℝ E) 1)) := by
      rw [← hmap, integral_map hmeas_map (by fun_prop)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      simp [g, mul_comm]
    have hf₁_zero : ∫ v : Metric.sphere (0 : E) 1, f₁ v ∂σ = 0 := by
      dsimp only [f₁]
      rw [integral_sub
        (hf.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (integrable_const μ), integral_const, smul_eq_mul, probReal_univ, one_mul, sub_self]
    rw [hg_eq, integral_prod_mul (f := f₁) (g := fun r : ℝ ↦ r), hf₁_zero, zero_mul]
  let A : Set (Metric.sphere (0 : E) 1) := {u | ε ≤ |f u - μ|}
  have hA_meas : MeasurableSet A :=
    (isClosed_le continuous_const (hf.continuous.sub continuous_const).abs).measurableSet
  let Bbad : Set E := {x | (1 / 2 : ℝ) * Real.sqrt (Module.finrank ℝ E) * ε ≤ |g x|}
  let Cbad : Set E := {x | ‖x‖ ^ 2 ≤ (1 / 4 : ℝ) * (Module.finrank ℝ E : ℝ)}
  have hsub_sets : (TauCeti.sphereDirection e) ⁻¹' A ⊆ Bbad ∪ Cbad := by
    intro x hx
    rw [mem_preimage] at hx
    by_cases hnorm : (1 / 2 : ℝ) * Real.sqrt (Module.finrank ℝ E) ≤ ‖x‖
    · left
      change (1 / 2 : ℝ) * Real.sqrt (Module.finrank ℝ E) * ε ≤
        |‖x‖ * f₁ (TauCeti.sphereDirection e x)|
      rw [abs_mul, abs_of_nonneg (norm_nonneg x)]
      exact mul_le_mul hnorm hx hε0 (norm_nonneg x)
    · right
      change ‖x‖ ^ 2 ≤ (1 / 4 : ℝ) * (Module.finrank ℝ E : ℝ)
      have hlt : ‖x‖ < (1 / 2 : ℝ) * Real.sqrt (Module.finrank ℝ E) := not_le.mp hnorm
      calc ‖x‖ ^ 2 ≤ ((1 / 2 : ℝ) * Real.sqrt (Module.finrank ℝ E)) ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg x, Real.sqrt_nonneg (Module.finrank ℝ E)]) hlt.le
        _ = (1 / 4 : ℝ) * (Module.finrank ℝ E : ℝ) := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  have hσ_eq : σ.real A = (stdGaussian E).real ((TauCeti.sphereDirection e) ⁻¹' A) := by
    dsimp only [σ]
    rw [← TauCeti.Probability.stdGaussian_map_sphereDirection (E := E) e, Measure.real,
      Measure.real, Measure.map_apply (TauCeti.measurable_sphereDirection e) hA_meas]
  have hBbad_le : (stdGaussian E).real Bbad ≤
      2 * Real.exp (-((Module.finrank ℝ E : ℝ) * ε ^ 2) /
        (2 * Real.pi ^ 2 * ((2 : ℝ) * L + B) ^ 2)) := by
    let t : ℝ := (1 / 2 : ℝ) * Real.sqrt (Module.finrank ℝ E) * ε
    have ht0 : 0 ≤ t := by positivity
    have hconc :=
      TauCeti.Probability.measureReal_stdGaussian_setOf_le_abs_sub_integral_le_of_lipschitz
        (E := E) hg_lip hKpos ht0
    simp_rw [hg_int_zero, sub_zero] at hconc
    refine hconc.trans_eq ?_
    congr 2
    have ht_sq : t ^ 2 = (1 / 4 : ℝ) * (Module.finrank ℝ E : ℝ) * ε ^ 2 := by
      dsimp only [t]
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
    have hK_posR : (0 : ℝ) < (2 : ℝ) * L + B := by
      simpa [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat] using NNReal.coe_pos.mpr hKpos
    have hden : Real.pi ^ 2 * ((2 : ℝ) * L + B) ^ 2 ≠ 0 :=
      (mul_pos (pow_pos Real.pi_pos 2) (pow_pos hK_posR 2)).ne'
    rw [ht_sq, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]
    field_simp [hden]
    ring
  have hCbad_le : (stdGaussian E).real Cbad ≤ (Real.exp (1 / 2) / 2) ^ Module.finrank ℝ E := by
    have hmap := TauCeti.Probability.stdGaussian_map_norm_sq E
    have hmeas_rhs : MeasurableSet {y : ℝ | y ≤ (1 / 4 : ℝ) * (Module.finrank ℝ E : ℝ)} :=
      isClosed_Iic.measurableSet
    have hCeq : (stdGaussian E).real Cbad =
        (TauCeti.Probability.chiSquaredMeasure (Module.finrank ℝ E)).real
          {y : ℝ | y ≤ (1 / 4 : ℝ) * (Module.finrank ℝ E : ℝ)} := by
      rw [← hmap, Measure.real, Measure.real,
        Measure.map_apply (by fun_prop : Measurable (fun x : E ↦ ‖x‖ ^ 2)) hmeas_rhs]
      rfl
    rw [hCeq]
    exact chiSquared_lower_tail_quarter_exp hdim
  calc σ.real A = (stdGaussian E).real ((TauCeti.sphereDirection e) ⁻¹' A) := hσ_eq
    _ ≤ (stdGaussian E).real (Bbad ∪ Cbad) := measureReal_mono hsub_sets
    _ ≤ (stdGaussian E).real Bbad + (stdGaussian E).real Cbad := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-((Module.finrank ℝ E : ℝ) * ε ^ 2) /
          (2 * Real.pi ^ 2 * ((2 : ℝ) * L + B) ^ 2)) +
          (Real.exp (1 / 2) / 2) ^ Module.finrank ℝ E := add_le_add hBbad_le hCbad_le

private lemma exp_one_div_four_pow_le_exp_of_le {d : ℕ} {c ε : ℝ}
    (hc0 : 0 ≤ c) (hc : c < 3 / 10) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (Real.exp (1 / 2) / 2) ^ (2 * d) ≤ Real.exp (-(ε ^ 2 * (d : ℝ)) * c) := by
  have hsq : (Real.exp (1 / 2) / 2) ^ 2 = Real.exp 1 / 4 := by
    rw [div_pow, ← Real.exp_nat_mul]; norm_num
  have hbase1 : Real.exp 1 / 4 < 7 / 10 := by linarith [Real.exp_one_lt_d9]
  have hbase2 : 7 / 10 ≤ Real.exp (-c) := by
    have h1 := Real.add_one_le_exp (-c)
    linarith
  have hexp_mono : Real.exp (-c) ≤ Real.exp (-(ε ^ 2 * c)) := by
    rw [Real.exp_le_exp]
    have hε2 : ε ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hbase : Real.exp 1 / 4 ≤ Real.exp (-(ε ^ 2 * c)) :=
    (hbase1.le.trans hbase2).trans hexp_mono
  rw [pow_mul, hsq]
  calc (Real.exp 1 / 4) ^ d
      ≤ (Real.exp (-(ε ^ 2 * c))) ^ d := pow_le_pow_left₀ (by positivity) hbase d
    _ = Real.exp ((d : ℝ) * -(ε ^ 2 * c)) := (Real.exp_nat_mul _ d).symm
    _ = Real.exp (-(ε ^ 2 * (d : ℝ)) * c) := by ring_nf

/-- Unitary conjugation of a pure state density matrix equals the pure state density matrix of
the unitary-transformed state vector: $U |v\rangle\langle v| U^\dagger = |U v\rangle\langle U v|$.
-/
theorem unitaryConj_pureStateDensity {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) (v : EuclideanSpace ℂ m) :
    unitaryConj U (Matrix.pureStateDensity v) =
      Matrix.pureStateDensity (Matrix.UnitaryGroup.toLinearIsometryEquiv U v) := by
  ext i j
  simp only [unitaryConj_def, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.pureStateDensity_apply, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
    Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private lemma unitaryConj_mul_local {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix.unitaryGroup ι ℂ) (ρ : Matrix ι ι ℂ) :
    unitaryConj (A * B) ρ = unitaryConj A (unitaryConj B ρ) := by
  simp [unitaryConj_def, Matrix.conjTranspose_mul, mul_assoc]

private lemma haarProb_measureReal_preimage_mul_right
    {m : Type*} [Fintype m] [DecidableEq m]
    (V : Matrix.unitaryGroup m ℂ) {S : Set (Matrix.unitaryGroup m ℂ)} (hS : MeasurableSet S) :
    (TauCeti.haarProb (Matrix.unitaryGroup m ℂ)).real ((· * V) ⁻¹' S) =
      (TauCeti.haarProb (Matrix.unitaryGroup m ℂ)).real S := by
  have hpre : ((· * V) ⁻¹' S).indicator (1 : Matrix.unitaryGroup m ℂ → ℝ) =
      fun U ↦ S.indicator (1 : Matrix.unitaryGroup m ℂ → ℝ) (U * V) := by
    funext U
    by_cases hU : U * V ∈ S <;> simp [hU]
  rw [← integral_indicator_one (hS.preimage (measurable_mul_const V)), hpre,
    integral_mul_right_eq_self (μ := TauCeti.haarProb (Matrix.unitaryGroup m ℂ))
      (fun U ↦ S.indicator (1 : Matrix.unitaryGroup m ℂ → ℝ) U) V,
    integral_indicator_one hS]

/-- **Exponential Lévy typicality of linear stabilizer entropy** (Section 2.3, Eq. 11, line 323):
for every $n \ge 0$, every $n$-qubit pure state $\rho$, and every $\varepsilon \ge 0$,
$$\mathbb{P}_{U \sim \mathrm{Haar}(\mathrm{U}(2^n))}\!\left(|M_{\mathrm{lin}}(U \rho U^\dagger) -
\left(1 - \frac{4}{2^n + 3}\right)| \ge \varepsilon\right) \le
3 \exp\!\left(-\frac{\varepsilon^2 2^n}{729 \pi}\right).$$ -/
theorem haarMeasureReal_abs_linearStabilizerEntropy_sub_ge_le_exp (n : ℕ)
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hρ : IsPureStateMatrix ρ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx n) ℂ)).real
        {U : Matrix.unitaryGroup (QubitIdx n) ℂ |
          ε ≤ |linearStabilizerEntropy (unitaryConj U ρ) -
            (1 - 4 / ((2 : ℝ) ^ n + 3))|} ≤
      3 * Real.exp (-(ε ^ 2 * (2 : ℝ) ^ n) / (729 * Real.pi)) := by
  let G := Matrix.unitaryGroup (QubitIdx n) ℂ
  let μU := TauCeti.haarProb G
  let Eℝ := EuclideanSpace ℝ (QubitIdx n ⊕ QubitIdx n)
  let u₀_vec : EuclideanSpace ℂ (QubitIdx n) := EuclideanSpace.single 0 1
  have hu₀_norm : ‖u₀_vec‖ = 1 := by simp [u₀_vec]
  let u₀ : Metric.sphere (0 : EuclideanSpace ℂ (QubitIdx n)) 1 :=
    ⟨u₀_vec, mem_sphere_zero_iff_norm.mpr hu₀_norm⟩
  let ρ₀ := Matrix.pureStateDensity u₀_vec
  have hρ₀ : IsPureStateMatrix ρ₀ := isPureStateMatrix_pureStateDensity hu₀_norm
  obtain ⟨V, hV⟩ := exists_unitary_unitaryConj_eq hρ₀ hρ
  let c : ℝ := 1 - 4 / ((2 : ℝ) ^ n + 3)
  have hc0 : 0 ≤ c := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hdiv : 4 / ((2 : ℝ) ^ n + 3) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    dsimp only [c]; linarith
  have hc1 : c ≤ 1 := by
    have hdiv : 0 ≤ 4 / ((2 : ℝ) ^ n + 3) := by positivity
    dsimp only [c]; linarith
  have hε_gt (h : 1 < ε) :
      μU.real {U : G | ε ≤ |linearStabilizerEntropy (unitaryConj U ρ) - c|} ≤
        3 * Real.exp (-(ε ^ 2 * (2 : ℝ) ^ n) / (729 * Real.pi)) := by
    have hemp : {U : G | ε ≤ |linearStabilizerEntropy (unitaryConj U ρ) - c|} = ∅ := by
      ext U
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      have hU := hρ.unitaryConj U
      have h0 : 0 ≤ linearStabilizerEntropy (unitaryConj U ρ) := hU.linearStabilizerEntropy_nonneg
      have h1 : linearStabilizerEntropy (unitaryConj U ρ) ≤ 1 :=
        hU.linearStabilizerEntropy_lt_one.le
      have habs : |linearStabilizerEntropy (unitaryConj U ρ) - c| ≤ 1 :=
        abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      linarith
    rw [hemp, measureReal_empty]
    positivity
  by_cases hε1 : 1 < ε
  · exact hε_gt hε1
  have hε1' : ε ≤ 1 := not_lt.mp hε1
  let Φ : Metric.sphere (0 : EuclideanSpace ℂ (QubitIdx n)) 1 ≃ᵢ Metric.sphere (0 : Eℝ) 1 :=
    (complexToRealSumEquiv (QubitIdx n)).unitSphereIsometryEquiv
  let gU : G → Metric.sphere (0 : Eℝ) 1 :=
    fun U ↦ Φ (Matrix.UnitaryGroup.toLinearIsometryEquiv U • u₀)
  let f : Metric.sphere (0 : Eℝ) 1 → ℝ := fun v ↦
    linearStabilizerEntropy (Matrix.pureStateDensity
      ((complexToRealSumEquiv (QubitIdx n)).symm (v : Eℝ)))
  have hf_eq (U : G) : f (gU U) = linearStabilizerEntropy (unitaryConj U ρ₀) := by
    have hvec : ((complexToRealSumEquiv (QubitIdx n)).symm (gU U : Eℝ)) =
        Matrix.UnitaryGroup.toLinearIsometryEquiv U u₀_vec := by
      dsimp only [gU, Φ]
      rw [LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply,
        LinearIsometryEquiv.coe_smul_unitSphere,
        LinearIsometryEquiv.symm_apply_apply]
    dsimp only [f]
    rw [hvec, ← unitaryConj_pureStateDensity]
  let L : ℝ≥0 := ⟨4 * Real.sqrt 2, by positivity⟩
  have hf_lip : LipschitzWith L f := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [Real.dist_eq]
    let uℂ := (complexToRealSumEquiv (QubitIdx n)).symm (u : Eℝ)
    let vℂ := (complexToRealSumEquiv (QubitIdx n)).symm (v : Eℝ)
    have hu_norm : ‖uℂ‖ = 1 := by
      rw [(complexToRealSumEquiv (QubitIdx n)).symm.norm_map, mem_sphere_zero_iff_norm.mp u.2]
    have hv_norm : ‖vℂ‖ = 1 := by
      rw [(complexToRealSumEquiv (QubitIdx n)).symm.norm_map, mem_sphere_zero_iff_norm.mp v.2]
    have hdiff : ‖uℂ - vℂ‖ = dist u v := by
      rw [← map_sub, (complexToRealSumEquiv (QubitIdx n)).symm.norm_map,
        ← dist_eq_norm, Subtype.dist_eq]
    calc |f u - f v|
        ≤ 4 * Real.sqrt 2 * ‖uℂ - vℂ‖ :=
          abs_linearStabilizerEntropy_pureStateDensity_sub_le hu_norm hv_norm
      _ = (L : ℝ) * dist u v := by rw [hdiff]; rfl
  have hgU_meas : Measurable gU :=
    (Φ.continuous.comp
      (Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv_smul_unitSphere.comp
        (continuous_id.prodMk continuous_const))).measurable
  have hmap : μU.map gU = TauCeti.Probability.uniformSphereMeasure Eℝ :=
    map_haarProb_unitaryGroup_eq_uniformSphereMeasure u₀
  have hmean : (∫ v, f v ∂TauCeti.Probability.uniformSphereMeasure Eℝ) = c := by
    rw [← hmap, integral_map hgU_meas.aemeasurable hf_lip.continuous.aestronglyMeasurable]
    simp_rw [hf_eq]
    exact haarIntegral_linearStabilizerEntropy_pureState n hρ₀
  have hbdd : ∀ v : Metric.sphere (0 : Eℝ) 1,
      |f v - ∫ w, f w ∂TauCeti.Probability.uniformSphereMeasure Eℝ| ≤ (1 : ℝ≥0) := by
    intro v
    rw [hmean, NNReal.coe_one]
    have hv_norm : ‖(complexToRealSumEquiv (QubitIdx n)).symm (v : Eℝ)‖ = 1 := by
      rw [(complexToRealSumEquiv (QubitIdx n)).symm.norm_map, mem_sphere_zero_iff_norm.mp v.2]
    have hfv := isPureStateMatrix_pureStateDensity hv_norm
    have h0 : 0 ≤ f v := hfv.linearStabilizerEntropy_nonneg
    have h1 : f v ≤ 1 := hfv.linearStabilizerEntropy_lt_one.le
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hdim_eq : Module.finrank ℝ Eℝ = 2 * 2 ^ n := by
    rw [finrank_euclideanSpace, Fintype.card_sum, card_qubitIdx]
    ring
  have hdim : 2 ≤ Module.finrank ℝ Eℝ := by
    rw [hdim_eq]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    omega
  have hconc := uniformSphereMeasure_real_abs_sub_integral_le hdim hf_lip hbdd hε
  rw [hmean] at hconc
  let A : Set (Metric.sphere (0 : Eℝ) 1) := {v | ε ≤ |f v - c|}
  have hA_meas : MeasurableSet A :=
    (isClosed_le continuous_const (hf_lip.continuous.sub continuous_const).abs).measurableSet
  have hS0_meas : MeasurableSet {U : G | ε ≤ |linearStabilizerEntropy (unitaryConj U ρ₀) - c|} := by
    have heq : {U : G | ε ≤ |linearStabilizerEntropy (unitaryConj U ρ₀) - c|} = gU ⁻¹' A := by
      ext U; simp only [mem_ofPred_eq, mem_preimage, A, hf_eq]
    rw [heq]
    exact hA_meas.preimage hgU_meas
  have hprob_eq :
      μU.real {U : G | ε ≤ |linearStabilizerEntropy (unitaryConj U ρ) - c|} =
        (TauCeti.Probability.uniformSphereMeasure Eℝ).real A := by
    have hshift : {U : G | ε ≤ |linearStabilizerEntropy (unitaryConj U ρ) - c|} =
        (· * V) ⁻¹' {U : G | ε ≤ |linearStabilizerEntropy (unitaryConj U ρ₀) - c|} := by
      ext U
      rw [mem_ofPred_eq, mem_preimage, mem_ofPred_eq, ← hV, ← unitaryConj_mul_local]
    rw [hshift, haarProb_measureReal_preimage_mul_right V hS0_meas]
    have hpre : {U : G | ε ≤ |linearStabilizerEntropy (unitaryConj U ρ₀) - c|} = gU ⁻¹' A := by
      ext U; simp only [mem_ofPred_eq, mem_preimage, A, hf_eq]
    rw [hpre, ← hmap, Measure.real, Measure.real, Measure.map_apply hgU_meas hA_meas]
  have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  have hLval : (2 : ℝ) * L + (1 : ℝ≥0) = 8 * Real.sqrt 2 + 1 := by
    change (2 : ℝ) * (4 * Real.sqrt 2) + 1 = 8 * Real.sqrt 2 + 1
    ring
  have hdenom : 2 * Real.pi ^ 2 * ((2 : ℝ) * L + (1 : ℝ≥0)) ^ 2 ≤ 2 * (729 * Real.pi) := by
    rw [hLval]
    have hsqL : (8 * Real.sqrt 2 + 1) ^ 2 ≤ 169 := by
      have hb : 0 ≤ 8 * Real.sqrt 2 + 1 := by positivity
      have hb' : 8 * Real.sqrt 2 + 1 ≤ 13 := by linarith
      nlinarith
    have hpi_le : Real.pi * (8 * Real.sqrt 2 + 1) ^ 2 ≤ 729 := by
      nlinarith [Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hexp1 :
      Real.exp (-((Module.finrank ℝ Eℝ : ℝ) * ε ^ 2) /
          (2 * Real.pi ^ 2 * ((2 : ℝ) * L + (1 : ℝ≥0)) ^ 2)) ≤
        Real.exp (-(ε ^ 2 * (2 : ℝ) ^ n) / (729 * Real.pi)) := by
    rw [Real.exp_le_exp, hdim_eq, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
    have hden1_pos : 0 < Real.pi ^ 2 * ((2 : ℝ) * L + (1 : ℝ≥0)) ^ 2 := by
      rw [hLval]; positivity
    have hnum_eq : -((2 : ℝ) * (2 : ℝ) ^ n * ε ^ 2) /
        (2 * Real.pi ^ 2 * ((2 : ℝ) * L + (1 : ℝ≥0)) ^ 2) =
        -(ε ^ 2 * (2 : ℝ) ^ n) / (Real.pi ^ 2 * ((2 : ℝ) * L + (1 : ℝ≥0)) ^ 2) := by
      field_simp [hden1_pos.ne']
    rw [hnum_eq, neg_div, neg_div, neg_le_neg_iff]
    have hnum_nn : 0 ≤ ε ^ 2 * (2 : ℝ) ^ n := by positivity
    exact div_le_div_of_nonneg_left hnum_nn hden1_pos (by linarith)
  have hexp2 :
      (Real.exp (1 / 2) / 2) ^ Module.finrank ℝ Eℝ ≤
        Real.exp (-(ε ^ 2 * (2 : ℝ) ^ n) / (729 * Real.pi)) := by
    rw [hdim_eq]
    have hc_nonneg : 0 ≤ 1 / (729 * Real.pi) := by positivity
    have hc_lt : 1 / (729 * Real.pi) < 3 / 10 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have he := exp_one_div_four_pow_le_exp_of_le (d := 2 ^ n) hc_nonneg hc_lt hε hε1'
    refine he.trans_eq ?_
    push_cast
    ring_nf
  rw [hprob_eq]
  change (TauCeti.Probability.uniformSphereMeasure Eℝ).real A ≤ _
  linarith

/-- **Exponential Lévy typicality of linear entanglement entropy** (Section 2.3, lines 303–305):
for any nonempty finite bipartite index types $m_A, m_B$, any pure state $\rho$, and any
$\varepsilon \ge 0$,
$$\mathbb{P}_{U \sim \mathrm{Haar}(\mathrm{U}(m_A \times m_B))}\!\left(|E_{\mathrm{lin}}(U \rho
U^\dagger) - \left(1 - \frac{|m_A| + |m_B|}{|m_A||m_B| + 1}\right)| \ge \varepsilon\right) \le
3 \exp\!\left(-\frac{\varepsilon^2 |m_A||m_B|}{25 \pi^2}\right).$$ -/
theorem haarMeasureReal_abs_linearEntanglementEntropy_sub_ge_le_exp
    {mA mB : Type*} [Fintype mA] [Fintype mB] [DecidableEq mA] [DecidableEq mB]
    [Nonempty mA] [Nonempty mB]
    {ρ : Matrix (mA × mB) (mA × mB) ℂ} (hρ : IsPureStateMatrix ρ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (TauCeti.haarProb (Matrix.unitaryGroup (mA × mB) ℂ)).real
        {U : Matrix.unitaryGroup (mA × mB) ℂ |
          ε ≤ |linearEntanglementEntropy (unitaryConj U ρ) -
            (1 - (Fintype.card mA + Fintype.card mB : ℝ) /
              (Fintype.card mA * Fintype.card mB + 1))|} ≤
      3 * Real.exp (-(ε ^ 2 * ((Fintype.card mA : ℝ) * Fintype.card mB)) /
        (25 * Real.pi ^ 2)) := by
  let G := Matrix.unitaryGroup (mA × mB) ℂ
  let μU := TauCeti.haarProb G
  let Eℝ := EuclideanSpace ℝ ((mA × mB) ⊕ (mA × mB))
  let i₀ : mA × mB := (Classical.arbitrary mA, Classical.arbitrary mB)
  let u₀_vec : EuclideanSpace ℂ (mA × mB) := EuclideanSpace.single i₀ 1
  have hu₀_norm : ‖u₀_vec‖ = 1 := by simp [u₀_vec]
  let u₀ : Metric.sphere (0 : EuclideanSpace ℂ (mA × mB)) 1 :=
    ⟨u₀_vec, mem_sphere_zero_iff_norm.mpr hu₀_norm⟩
  let ρ₀ := Matrix.pureStateDensity u₀_vec
  have hρ₀ : IsPureStateMatrix ρ₀ := isPureStateMatrix_pureStateDensity hu₀_norm
  obtain ⟨V, hV⟩ := exists_unitary_unitaryConj_eq hρ₀ hρ
  let dA : ℝ := Fintype.card mA
  let dB : ℝ := Fintype.card mB
  let c : ℝ := 1 - (dA + dB) / (dA * dB + 1)
  have hdA1 : 1 ≤ dA := Nat.one_le_cast.mpr Fintype.card_pos
  have hdB1 : 1 ≤ dB := Nat.one_le_cast.mpr Fintype.card_pos
  have hc0 : 0 ≤ c := by
    have hprod : dA + dB ≤ dA * dB + 1 := by nlinarith
    have hdiv : (dA + dB) / (dA * dB + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact hprod
    dsimp only [c]; linarith
  have hc1 : c ≤ 1 := by
    have hdiv : 0 ≤ (dA + dB) / (dA * dB + 1) := by positivity
    dsimp only [c]; linarith
  have hE_bounds {σ : Matrix (mA × mB) (mA × mB) ℂ} (hσ : IsPureStateMatrix σ) :
      0 ≤ linearEntanglementEntropy σ ∧ linearEntanglementEntropy σ ≤ 1 := by
    have hdm := hσ.isDensityMatrix.partialTraceRight
    exact ⟨hdm.linearEntropy_nonneg,
      (hdm.linearEntropy_le).trans
        (sub_le_self 1 (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card mA) : (0 : ℝ) ≤ _)))⟩
  by_cases hε1 : 1 < ε
  · have hemp : {U : G | ε ≤ |linearEntanglementEntropy (unitaryConj U ρ) - c|} = ∅ := by
      ext U
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      obtain ⟨h0, h1⟩ := hE_bounds (hρ.unitaryConj U)
      have habs : |linearEntanglementEntropy (unitaryConj U ρ) - c| ≤ 1 :=
        abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      linarith
    rw [hemp, measureReal_empty]
    positivity
  have hε1' : ε ≤ 1 := not_lt.mp hε1
  let Φ : Metric.sphere (0 : EuclideanSpace ℂ (mA × mB)) 1 ≃ᵢ Metric.sphere (0 : Eℝ) 1 :=
    (complexToRealSumEquiv (mA × mB)).unitSphereIsometryEquiv
  let gU : G → Metric.sphere (0 : Eℝ) 1 :=
    fun U ↦ Φ (Matrix.UnitaryGroup.toLinearIsometryEquiv U • u₀)
  let f : Metric.sphere (0 : Eℝ) 1 → ℝ := fun v ↦
    linearEntanglementEntropy (Matrix.pureStateDensity
      ((complexToRealSumEquiv (mA × mB)).symm (v : Eℝ)))
  have hf_eq (U : G) : f (gU U) = linearEntanglementEntropy (unitaryConj U ρ₀) := by
    have hvec : ((complexToRealSumEquiv (mA × mB)).symm (gU U : Eℝ)) =
        Matrix.UnitaryGroup.toLinearIsometryEquiv U u₀_vec := by
      dsimp only [gU, Φ]
      rw [LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply,
        LinearIsometryEquiv.coe_smul_unitSphere,
        LinearIsometryEquiv.symm_apply_apply]
    dsimp only [f]
    rw [hvec, ← unitaryConj_pureStateDensity]
  have hf_lip : LipschitzWith (2 : ℝ≥0) f := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [Real.dist_eq, NNReal.coe_ofNat]
    let uℂ := (complexToRealSumEquiv (mA × mB)).symm (u : Eℝ)
    let vℂ := (complexToRealSumEquiv (mA × mB)).symm (v : Eℝ)
    have hu_norm : ‖uℂ‖ = 1 := by
      rw [(complexToRealSumEquiv (mA × mB)).symm.norm_map, mem_sphere_zero_iff_norm.mp u.2]
    have hv_norm : ‖vℂ‖ = 1 := by
      rw [(complexToRealSumEquiv (mA × mB)).symm.norm_map, mem_sphere_zero_iff_norm.mp v.2]
    have hdiff : ‖uℂ - vℂ‖ = dist u v := by
      rw [← map_sub, (complexToRealSumEquiv (mA × mB)).symm.norm_map,
        ← dist_eq_norm, Subtype.dist_eq]
    calc |f u - f v|
        ≤ 2 * ‖uℂ - vℂ‖ := abs_linearEntanglementEntropy_pureStateDensity_sub_le hu_norm hv_norm
      _ = 2 * dist u v := by rw [hdiff]
  have hgU_meas : Measurable gU :=
    (Φ.continuous.comp
      (Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv_smul_unitSphere.comp
        (continuous_id.prodMk continuous_const))).measurable
  have hmap : μU.map gU = TauCeti.Probability.uniformSphereMeasure Eℝ :=
    map_haarProb_unitaryGroup_eq_uniformSphereMeasure u₀
  have hmean : (∫ v, f v ∂TauCeti.Probability.uniformSphereMeasure Eℝ) = c := by
    rw [← hmap, integral_map hgU_meas.aemeasurable hf_lip.continuous.aestronglyMeasurable]
    simp_rw [hf_eq]
    exact haarIntegral_linearEntanglementEntropy_pureState hρ₀
  have hbdd : ∀ v : Metric.sphere (0 : Eℝ) 1,
      |f v - ∫ w, f w ∂TauCeti.Probability.uniformSphereMeasure Eℝ| ≤ (1 : ℝ≥0) := by
    intro v
    rw [hmean, NNReal.coe_one]
    have hv_norm : ‖(complexToRealSumEquiv (mA × mB)).symm (v : Eℝ)‖ = 1 := by
      rw [(complexToRealSumEquiv (mA × mB)).symm.norm_map, mem_sphere_zero_iff_norm.mp v.2]
    obtain ⟨h0, h1⟩ := hE_bounds (isPureStateMatrix_pureStateDensity hv_norm)
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hdim_eq : Module.finrank ℝ Eℝ = 2 * (Fintype.card mA * Fintype.card mB) := by
    rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_prod]
    ring
  have hdim : 2 ≤ Module.finrank ℝ Eℝ := by
    rw [hdim_eq]
    have h1 : 1 ≤ Fintype.card mA * Fintype.card mB :=
      Nat.mul_pos Fintype.card_pos Fintype.card_pos
    omega
  have hconc := uniformSphereMeasure_real_abs_sub_integral_le hdim hf_lip hbdd hε
  rw [hmean] at hconc
  let A : Set (Metric.sphere (0 : Eℝ) 1) := {v | ε ≤ |f v - c|}
  have hA_meas : MeasurableSet A :=
    (isClosed_le continuous_const (hf_lip.continuous.sub continuous_const).abs).measurableSet
  have hS0_meas :
      MeasurableSet {U : G | ε ≤ |linearEntanglementEntropy (unitaryConj U ρ₀) - c|} := by
    have heq : {U : G | ε ≤ |linearEntanglementEntropy (unitaryConj U ρ₀) - c|} = gU ⁻¹' A := by
      ext U; simp only [mem_ofPred_eq, mem_preimage, A, hf_eq]
    rw [heq]
    exact hA_meas.preimage hgU_meas
  have hprob_eq :
      μU.real {U : G | ε ≤ |linearEntanglementEntropy (unitaryConj U ρ) - c|} =
        (TauCeti.Probability.uniformSphereMeasure Eℝ).real A := by
    have hshift : {U : G | ε ≤ |linearEntanglementEntropy (unitaryConj U ρ) - c|} =
        (· * V) ⁻¹' {U : G | ε ≤ |linearEntanglementEntropy (unitaryConj U ρ₀) - c|} := by
      ext U
      rw [mem_ofPred_eq, mem_preimage, mem_ofPred_eq, ← hV, ← unitaryConj_mul_local]
    rw [hshift, haarProb_measureReal_preimage_mul_right V hS0_meas]
    have hpre : {U : G | ε ≤ |linearEntanglementEntropy (unitaryConj U ρ₀) - c|} = gU ⁻¹' A := by
      ext U; simp only [mem_ofPred_eq, mem_preimage, A, hf_eq]
    rw [hpre, ← hmap, Measure.real, Measure.real, Measure.map_apply hgU_meas hA_meas]
  have hexp1 :
      Real.exp (-((Module.finrank ℝ Eℝ : ℝ) * ε ^ 2) /
          (2 * Real.pi ^ 2 * ((2 : ℝ) * (2 : ℝ≥0) + (1 : ℝ≥0)) ^ 2)) =
        Real.exp (-(ε ^ 2 * (dA * dB)) / (25 * Real.pi ^ 2)) := by
    congr 1
    rw [hdim_eq]
    push_cast [dA, dB]
    ring
  have hexp2 :
      (Real.exp (1 / 2) / 2) ^ Module.finrank ℝ Eℝ ≤
        Real.exp (-(ε ^ 2 * (dA * dB)) / (25 * Real.pi ^ 2)) := by
    rw [hdim_eq]
    have hpi_gt : 3 < Real.pi := Real.pi_gt_three
    have hc_nonneg : 0 ≤ 1 / (25 * Real.pi ^ 2) := by positivity
    have hc_lt : 1 / (25 * Real.pi ^ 2) < 3 / 10 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have he := exp_one_div_four_pow_le_exp_of_le (d := Fintype.card mA * Fintype.card mB)
      hc_nonneg hc_lt hε hε1'
    refine he.trans_eq ?_
    push_cast [dA, dB]
    ring_nf
  rw [hprob_eq]
  change (TauCeti.Probability.uniformSphereMeasure Eℝ).real A ≤ _
  rw [hexp1] at hconc
  linarith

/-- **Spherical Lévy thickening bound** for the uniform measure on the unit sphere $S(E)$ of a
finite-dimensional real inner product space of dimension $N \ge 2$: for any subset
$A \subseteq S(E)$ with $\sigma(A) \ge 1/2$ and any $r \ge 0$,
$$\sigma((A_r)^c) \le 6 \exp\!\left(-\frac{N r^2}{128 \pi^2}\right).$$ -/
theorem uniformSphereMeasure_thickening_compl_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hdim : 2 ≤ Module.finrank ℝ E)
    {A : Set (Metric.sphere (0 : E) 1)}
    (hA : (1 / 2 : ℝ) ≤ (TauCeti.Probability.uniformSphereMeasure E).real A)
    {r : ℝ} (hr : 0 ≤ r) :
    (TauCeti.Probability.uniformSphereMeasure E).real (Metric.thickening r A)ᶜ ≤
      6 * Real.exp (-((Module.finrank ℝ E : ℝ) * r ^ 2) / (128 * Real.pi ^ 2)) := by
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos (lt_of_lt_of_le (by norm_num) hdim)
  let σ := TauCeti.Probability.uniformSphereMeasure E
  have hAne : A.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hA
    norm_num at hA
  have hdist_le_two (u v : Metric.sphere (0 : E) 1) : dist u v ≤ 2 := by
    rw [Subtype.dist_eq, dist_eq_norm]
    calc ‖(u : E) - (v : E)‖ ≤ ‖(u : E)‖ + ‖(v : E)‖ := norm_sub_le _ _
      _ = 2 := by rw [mem_sphere_zero_iff_norm.mp u.2, mem_sphere_zero_iff_norm.mp v.2]; norm_num
  by_cases hr2 : 2 < r
  · obtain ⟨a, ha⟩ := hAne
    have hcompl : (Metric.thickening r A)ᶜ = ∅ := by
      ext u
      simp only [mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
      exact Metric.mem_thickening_iff.mpr ⟨a, ha, (hdist_le_two u a).trans_lt hr2⟩
    rw [hcompl, measureReal_empty]
    positivity
  have hr2' : r ≤ 2 := not_lt.mp hr2
  let f : Metric.sphere (0 : E) 1 → ℝ := fun u ↦ Metric.infDist u A
  have hf_lip : LipschitzWith 1 f :=
    LipschitzWith.of_le_add fun u v ↦ Metric.infDist_le_infDist_add_dist
  have hf_bounds (u : Metric.sphere (0 : E) 1) : 0 ≤ f u ∧ f u ≤ 2 := by
    obtain ⟨a, ha⟩ := hAne
    exact ⟨Metric.infDist_nonneg, (Metric.infDist_le_dist_of_mem ha).trans (hdist_le_two u a)⟩
  let μ : ℝ := ∫ v, f v ∂σ
  have hf_int : Integrable f σ :=
    hf_lip.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hμ_bounds : 0 ≤ μ ∧ μ ≤ 2 := by
    have hlo : (∫ _ : Metric.sphere (0 : E) 1, (0 : ℝ) ∂σ) ≤ μ :=
      integral_mono (integrable_const 0) hf_int fun u ↦ (hf_bounds u).1
    have hhi : μ ≤ ∫ _ : Metric.sphere (0 : E) 1, (2 : ℝ) ∂σ :=
      integral_mono hf_int (integrable_const 2) fun u ↦ (hf_bounds u).2
    simp only [integral_const, smul_eq_mul, probReal_univ, one_mul, mul_zero] at hlo hhi
    exact ⟨hlo, hhi⟩
  have hbdd : ∀ u : Metric.sphere (0 : E) 1, |f u - μ| ≤ (2 : ℝ≥0) := fun u ↦ by
    rw [NNReal.coe_ofNat]
    exact abs_sub_le_iff.mpr ⟨by linarith [(hf_bounds u).2, hμ_bounds.1],
      by linarith [(hf_bounds u).1, hμ_bounds.2]⟩
  have hconc :=
    uniformSphereMeasure_real_abs_sub_integral_le hdim hf_lip hbdd (by positivity : 0 ≤ r / 2)
  have hexp_eq :
      Real.exp (-((Module.finrank ℝ E : ℝ) * (r / 2) ^ 2) /
          (2 * Real.pi ^ 2 * ((2 : ℝ) * (1 : ℝ≥0) + (2 : ℝ≥0)) ^ 2)) =
        Real.exp (-((Module.finrank ℝ E : ℝ) * r ^ 2) / (128 * Real.pi ^ 2)) := by
    congr 1; norm_num; ring
  rw [hexp_eq] at hconc
  have hchi_le :
      (Real.exp (1 / 2) / 2) ^ Module.finrank ℝ E ≤
        Real.exp (-((Module.finrank ℝ E : ℝ) * r ^ 2) / (128 * Real.pi ^ 2)) := by
    have hpi_gt : 3 < Real.pi := Real.pi_gt_three
    have hr_sq : r ^ 2 / (128 * Real.pi ^ 2) ≤ 1 / 288 := by
      have hden : (128 * 9 : ℝ) ≤ 128 * Real.pi ^ 2 := by nlinarith
      have hnum : r ^ 2 ≤ 4 := by nlinarith
      calc r ^ 2 / (128 * Real.pi ^ 2) ≤ 4 / (128 * 9) :=
            div_le_div₀ (by norm_num) hnum (by positivity) hden
        _ = 1 / 288 := by norm_num
    have hsq_le : (Real.exp (1 / 2) / 2) ^ 2 ≤
        (Real.exp (-(r ^ 2 / (128 * Real.pi ^ 2)))) ^ 2 := by
      rw [div_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      norm_num
      have h1 : Real.exp 1 / 4 < 7 / 10 := by linarith [Real.exp_one_lt_d9]
      have h2 : (7 / 10 : ℝ) ≤ 1 - 2 * (1 / 288) := by norm_num
      have h3 : 1 - 2 * (r ^ 2 / (128 * Real.pi ^ 2)) ≤
          Real.exp (-(2 * (r ^ 2 / (128 * Real.pi ^ 2)))) := by
        linarith [Real.add_one_le_exp (-(2 * (r ^ 2 / (128 * Real.pi ^ 2))))]
      linarith
    have hbase : Real.exp (1 / 2) / 2 ≤ Real.exp (-(r ^ 2 / (128 * Real.pi ^ 2))) := by
      nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.exp_pos (-(r ^ 2 / (128 * Real.pi ^ 2)))]
    calc (Real.exp (1 / 2) / 2) ^ Module.finrank ℝ E
        ≤ (Real.exp (-(r ^ 2 / (128 * Real.pi ^ 2)))) ^ Module.finrank ℝ E :=
          pow_le_pow_left₀ (by positivity) hbase _
      _ = Real.exp ((Module.finrank ℝ E : ℝ) * -(r ^ 2 / (128 * Real.pi ^ 2))) :=
          (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-((Module.finrank ℝ E : ℝ) * r ^ 2) / (128 * Real.pi ^ 2)) := by ring_nf
  have hmain : σ.real {u | r / 2 ≤ |f u - μ|} ≤
      3 * Real.exp (-((Module.finrank ℝ E : ℝ) * r ^ 2) / (128 * Real.pi ^ 2)) := by
    linarith
  have hsub_compl : (Metric.thickening r A)ᶜ ⊆ {u | r ≤ f u} := by
    intro u hu
    rw [mem_compl_iff, Metric.mem_thickening_iff_infDist_lt hAne, not_lt] at hu
    exact hu
  by_cases hμ : μ ≤ r / 2
  · have hsub : {u : Metric.sphere (0 : E) 1 | r ≤ f u} ⊆ {u | r / 2 ≤ |f u - μ|} := by
      intro u hu
      have hfu : r / 2 ≤ f u - μ := by linarith [mem_ofPred_eq.mp hu]
      exact hfu.trans (le_abs_self _)
    calc σ.real (Metric.thickening r A)ᶜ
        ≤ σ.real {u | r ≤ f u} := measureReal_mono hsub_compl
      _ ≤ σ.real {u | r / 2 ≤ |f u - μ|} := measureReal_mono hsub
      _ ≤ 3 * Real.exp (-((Module.finrank ℝ E : ℝ) * r ^ 2) / (128 * Real.pi ^ 2)) := hmain
      _ ≤ 6 * Real.exp (-((Module.finrank ℝ E : ℝ) * r ^ 2) / (128 * Real.pi ^ 2)) := by
          linarith [Real.exp_pos (-((Module.finrank ℝ E : ℝ) * r ^ 2) / (128 * Real.pi ^ 2))]
  · have hμ_gt : r / 2 < μ := not_le.mp hμ
    have hsubA : A ⊆ {u : Metric.sphere (0 : E) 1 | r / 2 ≤ |f u - μ|} := by
      intro u hu
      have hf0 : f u = 0 := Metric.infDist_zero_of_mem hu
      rw [mem_ofPred_eq, hf0, zero_sub, abs_neg, abs_of_pos (by linarith)]
      exact hμ_gt.le
    have hhalf_le :
        1 / 2 ≤ 3 * Real.exp (-((Module.finrank ℝ E : ℝ) * r ^ 2) / (128 * Real.pi ^ 2)) :=
      hA.trans ((measureReal_mono hsubA).trans hmain)
    calc σ.real (Metric.thickening r A)ᶜ ≤ 1 := measureReal_le_one
      _ ≤ 6 * Real.exp (-((Module.finrank ℝ E : ℝ) * r ^ 2) / (128 * Real.pi ^ 2)) := by linarith

end Papers.arxiv_2501_19261
