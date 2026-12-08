module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. E. Egwe, "Invariant Differential
   Operators on the Heisenberg Group", arXiv:2512.11806, https://arxiv.org/abs/2512.11806.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11806.Distributions
public import Papers.arxiv_2512_11806.RepresentationsBargmann
public import PaperLib.Analysis.Distribution.SchwartzSpace.Nuclear
public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import PaperLib.Analysis.SeipSamplingInterpolation.BargmannFock
public import Mathlib.Basic.Real.Sign
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Pi.Basis

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Pi.Oscillator
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Function.Lp.Multiplication
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Unitary Representations, Schrödinger Infinitesimal Action, and Trace-Class Inverse

This module completes the representation-theoretic foundation of `Invariant_DOP_Hn.tex`:
1. Bridges `FockSpace 1 lam` to `Complex.BargmannFockSpace (2 * |lam|)` via `fockSpaceOneEquiv`,
   constructs 1D characters `heisenbergChar` (`L111`), proves the `L115` erratum (`negDilation`
   is not a group homomorphism), and constructs unitary-rotation automorphisms `unitaryRotationAut`.
2. Constructs the Schrödinger representation `schrodingerRep n lam` on `SchrodingerHilbert n`
   (`L166–187` corrected for `CRHeisenberg n`), proving
   `isStronglyContinuousUnitary_schrodingerRep`.
3. Defines `schrodingerExprOp`, lifts to `schrodingerSchwartzOp : LeftInvariantPDO n →ₐ[ℂ] ...`,
   proves homogeneity scaling `schrodingerSchwartzOp_of_isHomogeneous` (`L205–210`), and proves
   formal-adjoint duality `inner_schrodingerSchwartzOp_toLp`.
4. Transports `hermitePiBasis n`, proves the harmonic-oscillator eigenvalue identity for
   `schrodingerSchwartzOp n (±1) (-heisenbergLaplacian n)`, and constructs the trace-class inverse
   `invLaplacianPowOp` of `π_{±1}((-Δ_H)^{N'})` for `N' > n` (`L211–213`).

## Source correspondence

- `Invariant_DOP_Hn.tex` §§1, 3 (`arXiv:2512.11806`, L98–L117, L166–L187, L205–L213).
-/

noncomputable section

open Complex Filter Function MeasureTheory Set TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal Real Topology ComplexConjugate LineDeriv SchwartzMap

public section

namespace Papers.arxiv_2512_11806

/-! ### 1. One-Dimensional Bargmann–Fock Bridge, Characters, Automorphisms, and L115 Erratum -/

section OneDimBridgeAndAuts

private def finOneMeasEquiv : EuclideanSpace ℂ (Fin 1) ≃ᵐ ℂ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℂ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℂ)

private lemma measurePreserving_finOneMeasEquiv :
    MeasurePreserving finOneMeasEquiv (volume : Measure (EuclideanSpace ℂ (Fin 1))) volume :=
  (MeasureTheory.volume_preserving_funUnique (Fin 1) ℂ).comp
    (PiLp.volume_preserving_symm_measurableEquiv_toLp (fun _ : Fin 1 ↦ ℂ))

private lemma norm_finOneMeasEquiv (z : EuclideanSpace ℂ (Fin 1)) : ‖finOneMeasEquiv z‖ = ‖z‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hsq : ‖z‖ ^ 2 = ∑ j : Fin 1, ‖(z j : ℂ)‖ ^ 2 := by
    simpa [Real.norm_eq_abs] using EuclideanSpace.norm_sq_eq z
  rw [hsq, Fin.sum_univ_one]; rfl

private def finOneToEuclidCLM : ℂ →L[ℂ] EuclideanSpace ℂ (Fin 1) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ u)
      map_add' := fun _ _ ↦ by ext _; simp
      map_smul' := fun _ _ ↦ by ext _; simp } 1 fun u ↦ by
    rw [one_mul]; change ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ u)‖ ≤ ‖u‖
    refine le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_)
    have hsq : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ u)‖ ^ 2 = ∑ _ : Fin 1, ‖u‖ ^ 2 := by
      simpa [Real.norm_eq_abs] using
        EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (fun _ : Fin 1 ↦ u))
    rw [hsq, Fin.sum_univ_one]

private lemma finOne_integrand_eq (lam : ℝ) (F : EuclideanSpace ℂ (Fin 1) → ℂ) (u : ℂ) :
    ((2 * |lam| / π) * Real.exp (-(2 * |lam|) * ‖u‖ ^ 2)) •
        ‖((Real.sqrt (π / 2) : ℝ) : ℂ) * F (finOneToEuclidCLM u)‖ ^ 2 =
      (|lam| ^ 1 * Real.exp (-2 * |lam| * ‖finOneMeasEquiv.symm u‖ ^ 2)) •
        ‖F (finOneMeasEquiv.symm u)‖ ^ 2 := by
  have hnm : ‖finOneMeasEquiv.symm u‖ = ‖u‖ := by
    simpa using (norm_finOneMeasEquiv (finOneMeasEquiv.symm u)).symm
  have hpi : (2 * |lam| / π) * (π / 2) = |lam| := by field_simp [Real.pi_pos.ne']
  rw [show finOneToEuclidCLM u = finOneMeasEquiv.symm u from rfl, hnm]
  simp only [smul_eq_mul, pow_one, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by positivity : 0 ≤ π / 2)]
  rw [show -(2 * |lam|) * ‖u‖ ^ 2 = -2 * |lam| * ‖u‖ ^ 2 by ring]
  calc (2 * |lam| / π * Real.exp (-2 * |lam| * ‖u‖ ^ 2)) *
        (π / 2 * ‖F (finOneMeasEquiv.symm u)‖ ^ 2)
      = ((2 * |lam| / π) * (π / 2)) * Real.exp (-2 * |lam| * ‖u‖ ^ 2) *
          ‖F (finOneMeasEquiv.symm u)‖ ^ 2 := by ring
    _ = (|lam| * Real.exp (-2 * |lam| * ‖u‖ ^ 2)) * ‖F (finOneMeasEquiv.symm u)‖ ^ 2 := by
        rw [hpi]

private lemma memLp_toBargmannFock (lam : ℝ) [hlam : Fact (lam ≠ 0)] (F : FockSpace 1 lam) :
    MemLp (fun u : ℂ ↦ ((Real.sqrt (π / 2) : ℝ) : ℂ) * F (finOneToEuclidCLM u)) 2
      (Complex.gaussianPlanarMeasure (2 * |lam|)) := by
  have hpos : 0 < |lam| := abs_pos.mpr hlam.out
  have hc : Differentiable ℂ
      (fun u : ℂ ↦ ((Real.sqrt (π / 2) : ℝ) : ℂ) * F (finOneToEuclidCLM u)) :=
    (F.differentiable.comp finOneToEuclidCLM.differentiable).const_mul _
  rw [memLp_two_iff_integrable_sq_norm hc.continuous.aestronglyMeasurable,
    Complex.integrable_gaussianPlanarMeasure_iff (by positivity)]
  have hF_int : Integrable (fun z : EuclideanSpace ℂ (Fin 1) ↦
      (|lam| ^ 1 * Real.exp (-2 * |lam| * ‖z‖ ^ 2)) • ‖F z‖ ^ 2) volume :=
    (integrable_fockMeasure_iff 1 lam).mp F.integrable_norm_sq
  exact ((measurePreserving_finOneMeasEquiv.symm.integrable_comp_emb
    finOneMeasEquiv.symm.measurableEmbedding).mpr hF_int).congr
    (ae_of_all _ fun u ↦ (finOne_integrand_eq lam F u).symm)

private lemma norm_sq_toBargmannFock (lam : ℝ) [hlam : Fact (lam ≠ 0)] (F : FockSpace 1 lam) :
    (∫ u : ℂ, ‖((Real.sqrt (π / 2) : ℝ) : ℂ) * F (finOneToEuclidCLM u)‖ ^ 2
        ∂Complex.gaussianPlanarMeasure (2 * |lam|)) = ‖F‖ ^ 2 := by
  have hpos : 0 < |lam| := abs_pos.mpr hlam.out
  rw [Complex.integral_gaussianPlanarMeasure (by positivity), F.norm_sq_eq_integral,
    integral_fockMeasure]
  simp_rw [finOne_integrand_eq lam F]
  exact measurePreserving_finOneMeasEquiv.symm.integral_comp'
    (g := fun z : EuclideanSpace ℂ (Fin 1) ↦
      (|lam| ^ 1 * Real.exp (-2 * |lam| * ‖z‖ ^ 2)) • ‖F z‖ ^ 2)

/-- Isometric linear map from `FockSpace 1 lam` into `Complex.BargmannFockSpace (2 * |lam|)`. -/
def fockSpaceOneToBargmannFock (lam : ℝ) [hlam : Fact (lam ≠ 0)] :
    FockSpace 1 lam →L[ℂ] Complex.BargmannFockSpace (2 * |lam|) :=
  let : Fact (0 < 2 * |lam|) := ⟨by have := abs_pos.mpr hlam.out; positivity⟩
  LinearMap.mkContinuous
    { toFun := fun F ↦ Complex.BargmannFockSpace.ofEntire
        ((F.differentiable.comp finOneToEuclidCLM.differentiable).const_mul _)
        (memLp_toBargmannFock lam F)
      map_add' := fun F G ↦ by ext u; simp [mul_add]
      map_smul' := fun c F ↦ by ext u; simp [mul_left_comm] } 1 fun F ↦ by
    rw [one_mul]; refine le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_)
    rw [Complex.BargmannFockSpace.norm_sq_eq_integral, ← norm_sq_toBargmannFock lam F]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    change ‖Complex.BargmannFockSpace.ofEntire
      ((F.differentiable.comp finOneToEuclidCLM.differentiable).const_mul _)
      (memLp_toBargmannFock lam F) u‖ ^ 2 = _
    rw [Complex.BargmannFockSpace.ofEntire_apply]; rfl

@[simp] theorem fockSpaceOneToBargmannFock_apply (lam : ℝ) [hlam : Fact (lam ≠ 0)]
    (F : FockSpace 1 lam) (u : ℂ) :
    have : Fact (0 < 2 * |lam|) := ⟨by have := abs_pos.mpr hlam.out; positivity⟩
    fockSpaceOneToBargmannFock lam F u =
      ((Real.sqrt (π / 2) : ℝ) : ℂ) * F (WithLp.toLp 2 fun _ : Fin 1 ↦ u) := by
  have : Fact (0 < 2 * |lam|) := ⟨by have := abs_pos.mpr hlam.out; positivity⟩
  dsimp only [fockSpaceOneToBargmannFock, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [Complex.BargmannFockSpace.ofEntire_apply]; rfl

private lemma memLp_ofBargmannFock (lam : ℝ) [hlam : Fact (lam ≠ 0)] [Fact (0 < 2 * |lam|)]
    (G : Complex.BargmannFockSpace (2 * |lam|)) :
    MemLp (fun z : EuclideanSpace ℂ (Fin 1) ↦ ((Real.sqrt (2 / π) : ℝ) : ℂ) * G (z 0)) 2
      (fockMeasure 1 lam) := by
  have hpos : 0 < |lam| := abs_pos.mpr hlam.out
  have hc : Differentiable ℂ
      (fun z : EuclideanSpace ℂ (Fin 1) ↦ ((Real.sqrt (2 / π) : ℝ) : ℂ) * G (z 0)) :=
    (G.differentiable.comp (EuclideanSpace.proj (𝕜 := ℂ) 0).differentiable).const_mul _
  rw [memLp_two_iff_integrable_sq_norm hc.continuous.aestronglyMeasurable,
    integrable_fockMeasure_iff]
  have hG_int : Integrable (fun u : ℂ ↦
      ((2 * |lam| / π) * Real.exp (-(2 * |lam|) * ‖u‖ ^ 2)) • ‖G u‖ ^ 2) volume :=
    (Complex.integrable_gaussianPlanarMeasure_iff (by positivity : 0 ≤ 2 * |lam|)).mp
      G.integrable_norm_sq
  refine ((measurePreserving_finOneMeasEquiv.integrable_comp_emb
    finOneMeasEquiv.measurableEmbedding).mpr hG_int).congr (ae_of_all _ fun z ↦ ?_)
  dsimp only [Function.comp_apply]
  have hfe : G (finOneMeasEquiv z) = G (z 0) := rfl
  rw [norm_finOneMeasEquiv, hfe]
  simp only [smul_eq_mul, pow_one, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 / π)]
  ring

private def fockSpaceOneInv (lam : ℝ) [Fact (lam ≠ 0)] [Fact (0 < 2 * |lam|)]
    (G : Complex.BargmannFockSpace (2 * |lam|)) : FockSpace 1 lam :=
  FockSpace.ofEntire
    (f := fun z : EuclideanSpace ℂ (Fin 1) ↦ ((Real.sqrt (2 / π) : ℝ) : ℂ) * G (z 0))
    ((G.differentiable.comp (EuclideanSpace.proj (𝕜 := ℂ) 0).differentiable).const_mul _)
    (memLp_ofBargmannFock lam G)

/-- Isometric linear equivalence `FockSpace 1 lam ≃ₗᵢ[ℂ] Complex.BargmannFockSpace (2 * |lam|)`
(`L98–100` for `r = 1`). -/
def fockSpaceOneEquiv (lam : ℝ) [hlam : Fact (lam ≠ 0)] :
    FockSpace 1 lam ≃ₗᵢ[ℂ] Complex.BargmannFockSpace (2 * |lam|) :=
  let : Fact (0 < 2 * |lam|) := ⟨by have := abs_pos.mpr hlam.out; positivity⟩
  { toFun := fockSpaceOneToBargmannFock lam
    invFun := fockSpaceOneInv lam
    left_inv := fun F ↦ by
      ext z; rw [fockSpaceOneInv, FockSpace.ofEntire_apply, fockSpaceOneToBargmannFock_apply]
      have hz : (WithLp.toLp 2 fun _ : Fin 1 ↦ z 0) = z := by ext j; rw [Fin.eq_zero j]
      rw [hz, ← mul_assoc, ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity : 0 ≤ 2 / π),
        show (2 / π) * (π / 2) = 1 by field_simp [Real.pi_pos.ne'], Real.sqrt_one,
        Complex.ofReal_one, one_mul]
    right_inv := fun G ↦ by
      ext u; rw [fockSpaceOneToBargmannFock_apply, fockSpaceOneInv, FockSpace.ofEntire_apply]
      change ((Real.sqrt (π / 2) : ℝ) : ℂ) * (((Real.sqrt (2 / π) : ℝ) : ℂ) * G u) = G u
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity : 0 ≤ π / 2),
        show (π / 2) * (2 / π) = 1 by field_simp [Real.pi_pos.ne'], Real.sqrt_one,
        Complex.ofReal_one, one_mul]
    map_add' := (fockSpaceOneToBargmannFock lam).map_add
    map_smul' := (fockSpaceOneToBargmannFock lam).map_smul
    norm_map' := fun F ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [Complex.BargmannFockSpace.norm_sq_eq_integral, ← norm_sq_toBargmannFock lam F]
      exact integral_congr_ae (ae_of_all _ fun u ↦ by
        change ‖fockSpaceOneToBargmannFock lam F u‖ ^ 2 = _
        rw [fockSpaceOneToBargmannFock_apply]; rfl) }

private lemma fockSpaceOneEquiv_apply_aux (lam : ℝ) [Fact (lam ≠ 0)] (F : FockSpace 1 lam) :
    fockSpaceOneEquiv lam F = fockSpaceOneToBargmannFock lam F := rfl

theorem fockSpaceOneEquiv_apply (lam : ℝ) [Fact (lam ≠ 0)] (F : FockSpace 1 lam) :
    fockSpaceOneEquiv lam F = fockSpaceOneToBargmannFock lam F :=
  fockSpaceOneEquiv_apply_aux lam F

private lemma isStronglyContinuousUnitary_of_isometry {G H : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : G →* (H →L[ℂ] H)) (hnorm : ∀ p v, ‖ρ p v‖ = ‖v‖)
    (hcont : ∀ v, Continuous fun p ↦ ρ p v) :
    HomogeneousGroup.IsStronglyContinuousUnitary ρ := by
  refine ⟨fun p ↦ ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_, hcont⟩
  rw [ContinuousLinearMap.adjoint_inner_right]
  let U : H →ₗᵢ[ℂ] H := LinearIsometry.mk (ρ p).toLinearMap (hnorm p)
  have hinv : ρ p (ρ p⁻¹ v) = v := by
    change (ρ p * ρ p⁻¹) v = v; rw [← map_mul, mul_inv_cancel, map_one]; rfl
  calc ⟪ρ p u, v⟫_ℂ = ⟪U u, U (ρ p⁻¹ v)⟫_ℂ := by simp [U, hinv]
    _ = ⟪u, ρ p⁻¹ v⟫_ℂ := U.inner_map_map u (ρ p⁻¹ v)

/-- One-dimensional unitary characters $\chi_w(z, t) = e^{-i \mathrm{Re}\langle w, z\rangle}$
corresponding to $\lambda = 0$ (`L111`). -/
def heisenbergChar {n : ℕ} (w : EuclideanSpace ℂ (Fin n)) : CRHeisenberg n →* (ℂ →L[ℂ] ℂ) where
  toFun p := Complex.exp (-(Complex.I * (((inner ℂ w p.horiz).re : ℝ) : ℂ))) •
    ContinuousLinearMap.id ℂ ℂ
  map_one' := by ext; simp
  map_mul' p q := ContinuousLinearMap.ext fun v ↦ by
    simp only [CRHeisenberg.mul_horiz, inner_add_right, Complex.add_re, Complex.ofReal_add,
      mul_add, neg_add, Complex.exp_add, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      mul_apply_eq_comp]
    ring

@[simp] theorem heisenbergChar_apply {n : ℕ} (w : EuclideanSpace ℂ (Fin n))
    (p : CRHeisenberg n) (v : ℂ) :
    heisenbergChar w p v =
      Complex.exp (-(Complex.I * (((inner ℂ w p.horiz).re : ℝ) : ℂ))) * v := by
  simp [heisenbergChar]

theorem isStronglyContinuousUnitary_heisenbergChar {n : ℕ}
    (w : EuclideanSpace ℂ (Fin n)) :
    HomogeneousGroup.IsStronglyContinuousUnitary (heisenbergChar w) := by
  refine isStronglyContinuousUnitary_of_isometry (heisenbergChar w) (fun p v ↦ ?_) (fun v ↦ ?_)
  · rw [heisenbergChar_apply, norm_mul,
      show -(Complex.I * (((inner ℂ w p.horiz).re : ℝ) : ℂ)) =
        ((-(inner ℂ w p.horiz).re : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  · simp_rw [heisenbergChar_apply]
    have hre : Continuous fun p : CRHeisenberg n ↦ (inner ℂ w p.horiz).re :=
      Complex.continuous_re.comp (continuous_const.inner CRHeisenberg.continuous_horiz)
    exact (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp hre).const_mul Complex.I).neg).mul continuous_const

/-- Egwe's negated dilation map $\delta_{-\lambda}(z, t) = (-\lambda z, -\lambda^2 t)$ (`L115`). -/
def negDilation {n : ℕ} (lam : ℝ) (p : CRHeisenberg n) : CRHeisenberg n :=
  ⟨(-lam) • p.horiz, -(lam ^ 2 * p.vert)⟩

private lemma negDilation_def_aux {n : ℕ} (lam : ℝ) (p : CRHeisenberg n) :
    negDilation lam p = ⟨(-lam) • p.horiz, -(lam ^ 2 * p.vert)⟩ := rfl

theorem negDilation_def {n : ℕ} (lam : ℝ) (p : CRHeisenberg n) :
    negDilation lam p = ⟨(-lam) • p.horiz, -(lam ^ 2 * p.vert)⟩ :=
  negDilation_def_aux lam p

/-- Erratum for `Invariant_DOP_Hn.tex` L115: for $n \ge 1$ and $\lambda > 0$,
$(z, t) \mapsto (-\lambda z, -\lambda^2 t)$ is not a group homomorphism on `CRHeisenberg n`. -/
theorem erratum_L115_negDilation_not_hom (n : ℕ) [NeZero n] {lam : ℝ} (hlam : 0 < lam) :
    ¬ ∃ f : CRHeisenberg n →* CRHeisenberg n, ∀ p, f p = negDilation lam p := by
  rintro ⟨f, hf⟩
  let p : CRHeisenberg n := ⟨EuclideanSpace.single 0 1, 0⟩
  let q : CRHeisenberg n := ⟨EuclideanSpace.single 0 Complex.I, 0⟩
  have hmul := congrArg CRHeisenberg.vert (f.map_mul p q)
  rw [hf (p * q), hf p, hf q] at hmul
  have hpq : (p * q).vert = -2 := by
    simp only [p, q, CRHeisenberg.mul_vert, add_zero, PiLp.inner_apply, RCLike.inner_apply]
    rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [hj]) (by simp)]; simp
  have hpqm : (negDilation lam p * negDilation lam q).vert = -2 * lam ^ 2 := by
    simp only [negDilation, CRHeisenberg.mul_vert, p, q, PiLp.inner_apply, RCLike.inner_apply]
    rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp [Complex.real_smul]; ring
  rw [negDilation_def, hpq, hpqm] at hmul; nlinarith [sq_pos_of_pos hlam]

/-- Unitary rotations `U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)` induce
group automorphisms of `CRHeisenberg n` (`L116–117`). -/
def unitaryRotationAut {n : ℕ} (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
    MulAut (CRHeisenberg n) where
  toFun p := ⟨U p.horiz, p.vert⟩
  invFun p := ⟨U.symm p.horiz, p.vert⟩
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_mul' p q := by ext <;> simp [map_add, CRHeisenberg.mul_vert, U.inner_map_map]

private lemma unitaryRotationAut_horiz_aux {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) (p : CRHeisenberg n) :
    (unitaryRotationAut U p).horiz = U p.horiz := rfl
private lemma unitaryRotationAut_vert_aux {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) (p : CRHeisenberg n) :
    (unitaryRotationAut U p).vert = p.vert := rfl
private lemma unitaryRotationAut_symm_horiz_aux {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) (p : CRHeisenberg n) :
    ((unitaryRotationAut U).symm p).horiz = U.symm p.horiz := rfl
private lemma unitaryRotationAut_symm_vert_aux {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) (p : CRHeisenberg n) :
    ((unitaryRotationAut U).symm p).vert = p.vert := rfl

@[simp] theorem unitaryRotationAut_horiz {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) (p : CRHeisenberg n) :
    (unitaryRotationAut U p).horiz = U p.horiz := unitaryRotationAut_horiz_aux U p
@[simp] theorem unitaryRotationAut_vert {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) (p : CRHeisenberg n) :
    (unitaryRotationAut U p).vert = p.vert := unitaryRotationAut_vert_aux U p
@[simp] theorem unitaryRotationAut_symm_horiz {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) (p : CRHeisenberg n) :
    ((unitaryRotationAut U).symm p).horiz = U.symm p.horiz := unitaryRotationAut_symm_horiz_aux U p
@[simp] theorem unitaryRotationAut_symm_vert {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) (p : CRHeisenberg n) :
    ((unitaryRotationAut U).symm p).vert = p.vert := unitaryRotationAut_symm_vert_aux U p

end OneDimBridgeAndAuts

/-! ### 2. Schrödinger Representation on `L²(ℝ^n)` -/

section SchrodingerRep

/-- Standard $n$-dimensional Euclidean space `EuclideanSpace ℝ (Fin n)`. -/
abbrev EuclidRn (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- Schrödinger representation Hilbert space `L²(ℝ^n, ℂ)`. -/
abbrev SchrodingerHilbert (n : ℕ) : Type := Lp ℂ 2 (volume : Measure (EuclidRn n))

/-- Real horizontal projection `x(p) ∈ ℝ^n` of `p : CRHeisenberg n`. -/
def horizRe {n : ℕ} (p : CRHeisenberg n) : EuclidRn n :=
  WithLp.toLp 2 fun j ↦ (p.horiz j).re

/-- Imaginary horizontal projection `y(p) ∈ ℝ^n` of `p : CRHeisenberg n`. -/
def horizIm {n : ℕ} (p : CRHeisenberg n) : EuclidRn n :=
  WithLp.toLp 2 fun j ↦ (p.horiz j).im

private lemma horizRe_apply_aux {n : ℕ} (p : CRHeisenberg n) (j : Fin n) :
    horizRe p j = (p.horiz j).re := rfl
private lemma horizIm_apply_aux {n : ℕ} (p : CRHeisenberg n) (j : Fin n) :
    horizIm p j = (p.horiz j).im := rfl

@[simp] theorem horizRe_apply {n : ℕ} (p : CRHeisenberg n) (j : Fin n) :
    horizRe p j = (p.horiz j).re := horizRe_apply_aux p j
@[simp] theorem horizIm_apply {n : ℕ} (p : CRHeisenberg n) (j : Fin n) :
    horizIm p j = (p.horiz j).im := horizIm_apply_aux p j
@[simp] theorem horizRe_one (n : ℕ) : horizRe (1 : CRHeisenberg n) = 0 := by ext j; simp
@[simp] theorem horizIm_one (n : ℕ) : horizIm (1 : CRHeisenberg n) = 0 := by ext j; simp
@[simp] theorem horizRe_mul {n : ℕ} (p q : CRHeisenberg n) :
    horizRe (p * q) = horizRe p + horizRe q := by ext j; simp
@[simp] theorem horizIm_mul {n : ℕ} (p q : CRHeisenberg n) :
    horizIm (p * q) = horizIm p + horizIm q := by ext j; simp
@[simp] theorem horizRe_inv {n : ℕ} (p : CRHeisenberg n) :
    horizRe p⁻¹ = -horizRe p := by ext j; simp
@[simp] theorem horizIm_inv {n : ℕ} (p : CRHeisenberg n) :
    horizIm p⁻¹ = -horizIm p := by ext j; simp

private lemma continuous_horizRe (n : ℕ) : Continuous (horizRe (n := n)) :=
  (ContinuousLinearEquiv.continuous (EuclideanSpace.equiv (Fin n) ℝ).symm).comp
    (continuous_pi fun j ↦ Complex.continuous_re.comp
      ((EuclideanSpace.proj (𝕜 := ℂ) j).continuous.comp CRHeisenberg.continuous_horiz))

private lemma continuous_horizIm (n : ℕ) : Continuous (horizIm (n := n)) :=
  (ContinuousLinearEquiv.continuous (EuclideanSpace.equiv (Fin n) ℝ).symm).comp
    (continuous_pi fun j ↦ Complex.continuous_im.comp
      ((EuclideanSpace.proj (𝕜 := ℂ) j).continuous.comp CRHeisenberg.continuous_horiz))

private lemma mul_vert_eq_inner {n : ℕ} (p q : CRHeisenberg n) :
    (p * q).vert = p.vert + q.vert +
      2 * (inner ℝ (horizIm p) (horizRe q) - inner ℝ (horizRe p) (horizIm q)) := by
  rw [CRHeisenberg.mul_vert_eq_sum, PiLp.inner_apply, PiLp.inner_apply, Finset.sum_sub_distrib]
  congr 2
  refine congrArg₂ _ (Finset.sum_congr rfl fun j _ ↦ ?_) (Finset.sum_congr rfl fun j _ ↦ ?_) <;>
    simp [RCLike.inner_apply, mul_comm]

private lemma real_sign_mul_abs (r : ℝ) : Real.sign r * |r| = r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [Real.sign_of_neg hr, abs_of_neg hr]; ring
  · simp
  · rw [Real.sign_of_pos hr, abs_of_pos hr, one_mul]

private def schrodingerPhaseAngle (n : ℕ) (lam : ℝ) (g : CRHeisenberg n) (u : EuclidRn n) : ℝ :=
  lam * g.vert - 2 * Real.sign lam * Real.sqrt |lam| * inner ℝ u (horizIm g) -
    2 * lam * inner ℝ (horizRe g) (horizIm g)

private def schrodingerPhase (n : ℕ) (lam : ℝ) (g : CRHeisenberg n) (u : EuclidRn n) : ℂ :=
  Complex.exp (Complex.I * (schrodingerPhaseAngle n lam g u : ℂ))

/-- Pointwise Schrödinger representation formula (`L166–187` adapted to `CRHeisenberg n`). -/
def schrodingerRepFun (n : ℕ) (lam : ℝ) (g : CRHeisenberg n) (φ : EuclidRn n → ℂ)
    (u : EuclidRn n) : ℂ :=
  Complex.exp (Complex.I * ((lam * g.vert -
    2 * Real.sign lam * Real.sqrt |lam| * inner ℝ u (horizIm g) -
    2 * lam * inner ℝ (horizRe g) (horizIm g) : ℝ) : ℂ)) *
    φ (u + (2 * Real.sqrt |lam|) • horizRe g)

private lemma schrodingerRepFun_def_aux (n : ℕ) (lam : ℝ) (g : CRHeisenberg n)
    (φ : EuclidRn n → ℂ) (u : EuclidRn n) :
    schrodingerRepFun n lam g φ u =
      Complex.exp (Complex.I * ((lam * g.vert -
        2 * Real.sign lam * Real.sqrt |lam| * inner ℝ u (horizIm g) -
        2 * lam * inner ℝ (horizRe g) (horizIm g) : ℝ) : ℂ)) *
        φ (u + (2 * Real.sqrt |lam|) • horizRe g) := rfl

theorem schrodingerRepFun_def (n : ℕ) (lam : ℝ) (g : CRHeisenberg n) (φ : EuclidRn n → ℂ)
    (u : EuclidRn n) :
    schrodingerRepFun n lam g φ u =
      Complex.exp (Complex.I * ((lam * g.vert -
        2 * Real.sign lam * Real.sqrt |lam| * inner ℝ u (horizIm g) -
        2 * lam * inner ℝ (horizRe g) (horizIm g) : ℝ) : ℂ)) *
        φ (u + (2 * Real.sqrt |lam|) • horizRe g) :=
  schrodingerRepFun_def_aux n lam g φ u

private lemma schrodingerRepFun_eq_phase (n : ℕ) (lam : ℝ) (g : CRHeisenberg n)
    (φ : EuclidRn n → ℂ) (u : EuclidRn n) :
    schrodingerRepFun n lam g φ u =
      schrodingerPhase n lam g u * φ (u + (2 * Real.sqrt |lam|) • horizRe g) := rfl

@[simp] theorem schrodingerRepFun_one (n : ℕ) (lam : ℝ) (φ : EuclidRn n → ℂ) (u : EuclidRn n) :
    schrodingerRepFun n lam 1 φ u = φ u := by simp [schrodingerRepFun]

theorem schrodingerRepFun_mul (n : ℕ) (lam : ℝ) (p q : CRHeisenberg n) (φ : EuclidRn n → ℂ)
    (u : EuclidRn n) :
    schrodingerRepFun n lam (p * q) φ u =
      schrodingerRepFun n lam p (schrodingerRepFun n lam q φ) u := by
  rw [schrodingerRepFun_eq_phase, schrodingerRepFun_eq_phase, schrodingerRepFun_eq_phase,
    ← mul_assoc]
  dsimp only [schrodingerPhase]
  rw [← Complex.exp_add]
  rw [show u + (2 * Real.sqrt |lam|) • horizRe (p * q) =
      (u + (2 * Real.sqrt |lam|) • horizRe p) + (2 * Real.sqrt |lam|) • horizRe q by
    rw [horizRe_mul, smul_add, add_assoc]]
  congr 2; rw [← mul_add, ← Complex.ofReal_add]; congr 2
  simp only [schrodingerPhaseAngle, mul_vert_eq_inner, horizRe_mul, horizIm_mul, inner_add_left,
    inner_add_right]
  have hsgn : Real.sign lam * Real.sqrt |lam| ^ 2 = lam := by
    rw [Real.sq_sqrt (abs_nonneg lam), real_sign_mul_abs]
  have hcomm : inner ℝ (horizIm p) (horizRe q) = inner ℝ (horizRe q) (horizIm p) :=
    real_inner_comm _ _
  rw [hcomm, real_inner_smul_left]
  linear_combination (4 * inner ℝ (horizRe p) (horizIm q)) * hsgn

private lemma schrodingerRepFun_add (n : ℕ) (lam : ℝ) (g : CRHeisenberg n)
    (φ ψ : EuclidRn n → ℂ) (u : EuclidRn n) :
    schrodingerRepFun n lam g (φ + ψ) u =
      schrodingerRepFun n lam g φ u + schrodingerRepFun n lam g ψ u := by
  simp [schrodingerRepFun, mul_add]

private lemma schrodingerRepFun_smul (n : ℕ) (lam : ℝ) (g : CRHeisenberg n) (c : ℂ)
    (φ : EuclidRn n → ℂ) (u : EuclidRn n) :
    schrodingerRepFun n lam g (fun v ↦ c * φ v) u = c * schrodingerRepFun n lam g φ u := by
  simp [schrodingerRepFun]; ring

private lemma norm_schrodingerPhase (n : ℕ) (lam : ℝ) (g : CRHeisenberg n) (u : EuclidRn n) :
    ‖schrodingerPhase n lam g u‖ = 1 := by
  rw [schrodingerPhase, mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma continuous_schrodingerPhase (n : ℕ) (lam : ℝ) (g : CRHeisenberg n) :
    Continuous (schrodingerPhase n lam g) :=
  Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    ((continuous_const.sub (continuous_const.mul (continuous_id.inner continuous_const))).sub
      continuous_const)))

private lemma memLp_schrodingerPhase (n : ℕ) (lam : ℝ) (g : CRHeisenberg n) :
    MemLp (schrodingerPhase n lam g) ∞ (volume : Measure (EuclidRn n)) :=
  memLp_top_of_bound (continuous_schrodingerPhase n lam g).aestronglyMeasurable 1
    (ae_of_all _ fun u ↦ (norm_schrodingerPhase n lam g u).le)

private def schrodingerPhaseLp (n : ℕ) (lam : ℝ) (g : CRHeisenberg n) :
    Lp ℂ ∞ (volume : Measure (EuclidRn n)) :=
  (memLp_schrodingerPhase n lam g).toLp (schrodingerPhase n lam g)

private def schrodingerShiftOp (n : ℕ) (lam : ℝ) (g : CRHeisenberg n) :
    SchrodingerHilbert n ≃ₗᵢ[ℂ] SchrodingerHilbert n :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ
    (measurePreserving_add_right volume ((2 * Real.sqrt |lam|) • horizRe g))
    (measurePreserving_add_right volume (-((2 * Real.sqrt |lam|) • horizRe g)))
    (Filter.EventuallyEq.of_eq (funext fun x ↦ by simp))

private def schrodingerMultOp (n : ℕ) (lam : ℝ) (g : CRHeisenberg n) :
    SchrodingerHilbert n →L[ℂ] SchrodingerHilbert n :=
  Lp.multiplicationOperator (E := ℂ) (schrodingerPhaseLp n lam g)

private lemma coeFn_schrodingerRep_aux (n : ℕ) (lam : ℝ) (g : CRHeisenberg n)
    (ψ : SchrodingerHilbert n) :
    ⇑(schrodingerMultOp n lam g (schrodingerShiftOp n lam g ψ)) =ᵐ[volume]
      fun u ↦ schrodingerRepFun n lam g ψ u := by
  have h1 := Lp.multiplicationOperator_ae (schrodingerPhaseLp n lam g)
    (schrodingerShiftOp n lam g ψ)
  have h2 := (memLp_schrodingerPhase n lam g).coeFn_toLp
  have h3 := Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ
    (measurePreserving_add_right (volume : Measure (EuclidRn n))
      ((2 * Real.sqrt |lam|) • horizRe g))
    (measurePreserving_add_right volume (-((2 * Real.sqrt |lam|) • horizRe g)))
    (Filter.EventuallyEq.of_eq (funext fun x ↦ by simp)) ψ
  filter_upwards [h1, h2, h3] with u hu1 hu2 hu3
  change (Lp.multiplicationOperator (E := ℂ) (schrodingerPhaseLp n lam g)
      (schrodingerShiftOp n lam g ψ) : EuclidRn n → ℂ) u = _
  rw [hu1, smul_eq_mul]
  change ((memLp_schrodingerPhase n lam g).toLp (schrodingerPhase n lam g) : _ → ℂ) u * _ = _
  rw [hu2]
  change schrodingerPhase n lam g u * (schrodingerShiftOp n lam g ψ : EuclidRn n → ℂ) u = _
  rw [show (schrodingerShiftOp n lam g ψ : EuclidRn n → ℂ) u =
    ψ (u + (2 * Real.sqrt |lam|) • horizRe g) from hu3]; rfl

/-- Schrödinger representation $\pi_\lambda : \mathbb{H}_n \to \mathcal{U}(L^2(\mathbb{R}^n))$
(`L166–187` adapted to `CRHeisenberg n`). -/
def schrodingerRep (n : ℕ) (lam : ℝ) :
    CRHeisenberg n →* (SchrodingerHilbert n →L[ℂ] SchrodingerHilbert n) where
  toFun g := (schrodingerMultOp n lam g).comp
    (schrodingerShiftOp n lam g).toLinearIsometry.toContinuousLinearMap
  map_one' := by
    ext1 ψ; apply Lp.ext
    filter_upwards [coeFn_schrodingerRep_aux n lam 1 ψ] with u hu
    change (schrodingerMultOp n lam 1 (schrodingerShiftOp n lam 1 ψ) : _ → ℂ) u = (ψ : _ → ℂ) u
    rw [hu, schrodingerRepFun_one]
  map_mul' p q := by
    ext1 ψ; apply Lp.ext
    have hmp := (measurePreserving_add_right (volume : Measure (EuclidRn n))
      ((2 * Real.sqrt |lam|) • horizRe p)).quasiMeasurePreserving
    filter_upwards [coeFn_schrodingerRep_aux n lam (p * q) ψ,
      coeFn_schrodingerRep_aux n lam p (schrodingerMultOp n lam q (schrodingerShiftOp n lam q ψ)),
      hmp.ae_eq_comp (coeFn_schrodingerRep_aux n lam q ψ)] with u hpq hp hq
    change (schrodingerMultOp n lam (p * q) (schrodingerShiftOp n lam (p * q) ψ) : _ → ℂ) u =
      (schrodingerMultOp n lam p (schrodingerShiftOp n lam p
        (schrodingerMultOp n lam q (schrodingerShiftOp n lam q ψ))) : _ → ℂ) u
    dsimp only [Function.comp_apply] at hq
    rw [hpq, hp, schrodingerRepFun_mul, schrodingerRepFun_eq_phase,
      schrodingerRepFun_eq_phase n lam p, hq]

theorem coeFn_schrodingerRep (n : ℕ) (lam : ℝ) (g : CRHeisenberg n) (ψ : SchrodingerHilbert n) :
    (schrodingerRep n lam g ψ : EuclidRn n → ℂ) =ᵐ[volume]
      fun u ↦ schrodingerRepFun n lam g ψ u :=
  coeFn_schrodingerRep_aux n lam g ψ

private lemma norm_schrodingerRep (n : ℕ) (lam : ℝ) (g : CRHeisenberg n)
    (ψ : SchrodingerHilbert n) : ‖schrodingerRep n lam g ψ‖ = ‖ψ‖ := by
  change ‖schrodingerMultOp n lam g (schrodingerShiftOp n lam g ψ)‖ = ‖ψ‖
  have hu : ∀ᵐ u ∂(volume : Measure (EuclidRn n)), ‖schrodingerPhaseLp n lam g u‖ = 1 := by
    filter_upwards [(memLp_schrodingerPhase n lam g).coeFn_toLp] with u hu
    change ‖((memLp_schrodingerPhase n lam g).toLp (schrodingerPhase n lam g) :
        EuclidRn n → ℂ) u‖ = 1
    rw [hu, norm_schrodingerPhase]
  rw [schrodingerMultOp, Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one hu,
    (schrodingerShiftOp n lam g).norm_map]

private lemma norm_sq_Lp_eq_integral (n : ℕ) (f : SchrodingerHilbert n) :
    ‖f‖ ^ 2 = ∫ u : EuclidRn n, ‖(f : EuclidRn n → ℂ) u‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← RCLike.reCLM_apply,
    ← RCLike.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) f f)]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  change RCLike.re ⟪(f : EuclidRn n → ℂ) u, (f : EuclidRn n → ℂ) u⟫_ℂ = ‖(f : EuclidRn n → ℂ) u‖ ^ 2
  rw [inner_self_eq_norm_sq_to_K]; norm_cast

private lemma tendsto_schrodingerRep_one (n : ℕ) (lam : ℝ) (ψ : SchrodingerHilbert n) :
    Tendsto (fun g : CRHeisenberg n ↦ schrodingerRep n lam g ψ) (𝓝 1) (𝓝 ψ) := by
  have hshift_eq : ∀ g : CRHeisenberg n,
      schrodingerShiftOp n lam g ψ =
        MeasureTheory.Measure.translateLp volume 2 ((2 * Real.sqrt |lam|) • horizRe g) ψ := by
    intro g; apply Lp.ext
    have h1 := Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ
      (measurePreserving_add_right (volume : Measure (EuclidRn n))
        ((2 * Real.sqrt |lam|) • horizRe g))
      (measurePreserving_add_right volume (-((2 * Real.sqrt |lam|) • horizRe g)))
      (Filter.EventuallyEq.of_eq (funext fun x ↦ by simp)) ψ
    exact h1.trans (MeasureTheory.Measure.coeFn_translateLp _ ψ).symm
  have hshift_tend : Tendsto (fun g : CRHeisenberg n ↦ ‖schrodingerShiftOp n lam g ψ - ψ‖)
      (𝓝 1) (𝓝 0) := by
    simp_rw [hshift_eq]
    have hcont_tr := (MeasureTheory.Measure.continuous_translateLp
      (mu := (volume : Measure (EuclidRn n))) (p := 2) (F := ℂ) (by simp) ψ).comp
      ((continuous_const (y := 2 * Real.sqrt |lam|)).smul (continuous_horizRe n))
    simpa using ((hcont_tr.tendsto 1).sub_const ψ).norm
  have hmult_sq : Tendsto (fun g : CRHeisenberg n ↦ ‖schrodingerMultOp n lam g ψ - ψ‖ ^ 2)
      (𝓝 1) (𝓝 0) := by
    have heq : ∀ g : CRHeisenberg n,
        ‖schrodingerMultOp n lam g ψ - ψ‖ ^ 2 =
          ∫ u : EuclidRn n, ‖(schrodingerPhase n lam g u - 1) * ψ u‖ ^ 2 := fun g ↦ by
      rw [norm_sq_Lp_eq_integral]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (schrodingerMultOp n lam g ψ) ψ,
        Lp.multiplicationOperator_ae (schrodingerPhaseLp n lam g) ψ,
        (memLp_schrodingerPhase n lam g).coeFn_toLp] with u hu1 hu2 hu3
      rw [hu1, Pi.sub_apply]
      change ‖(Lp.multiplicationOperator (E := ℂ) (schrodingerPhaseLp n lam g) ψ :
          EuclidRn n → ℂ) u - ψ u‖ ^ 2 = _
      rw [hu2, smul_eq_mul]
      change ‖((memLp_schrodingerPhase n lam g).toLp (schrodingerPhase n lam g) :
          EuclidRn n → ℂ) u * ψ u - ψ u‖ ^ 2 = _
      rw [hu3]; ring_nf
    simp_rw [heq]
    have hdom_int : Integrable (fun u : EuclidRn n ↦ 4 * ‖(ψ : EuclidRn n → ℂ) u‖ ^ 2) volume :=
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable ψ)).mp
        (Lp.memLp ψ)).const_mul 4
    have h0 : (∫ u : EuclidRn n, ‖(schrodingerPhase n lam 1 u - 1) * ψ u‖ ^ 2) = 0 := by
      simp [schrodingerPhase, schrodingerPhaseAngle]
    rw [← h0]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u ↦ 4 * ‖(ψ : EuclidRn n → ℂ) u‖ ^ 2)
      (Eventually.of_forall fun g ↦
        ((((continuous_schrodingerPhase n lam g).sub
          (continuous_const (y := (1 : ℂ)))).norm.pow 2).aestronglyMeasurable.mul
          ((Lp.aestronglyMeasurable ψ).norm.pow 2)).congr (ae_of_all _ fun u ↦ by
            simp only [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, norm_mul, mul_pow]))
      (Eventually.of_forall fun g ↦ ae_of_all _ fun u ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
        have hph : ‖schrodingerPhase n lam g u - 1‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by rw [norm_schrodingerPhase, norm_one]; norm_num)
        exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hph 2)
          (sq_nonneg _)).trans_eq (by norm_num))
      hdom_int (ae_of_all _ fun u ↦ ?_)
    have h1 : Continuous fun g : CRHeisenberg n ↦ lam * g.vert :=
      continuous_const.mul CRHeisenberg.continuous_vert
    have h2 : Continuous fun g : CRHeisenberg n ↦
        2 * Real.sign lam * Real.sqrt |lam| * inner ℝ u (horizIm g) :=
      continuous_const.mul (continuous_const.inner (continuous_horizIm n))
    have h3 : Continuous fun g : CRHeisenberg n ↦ 2 * lam * inner ℝ (horizRe g) (horizIm g) :=
      continuous_const.mul ((continuous_horizRe n).inner (continuous_horizIm n))
    exact (((((Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp ((h1.sub h2).sub h3)))).sub continuous_const).mul
        continuous_const).norm.pow 2).tendsto 1)
  have hmult_tend : Tendsto (fun g : CRHeisenberg n ↦ ‖schrodingerMultOp n lam g ψ - ψ‖)
      (𝓝 1) (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hmult_sq).congr
        fun g ↦ Real.sqrt_sq (norm_nonneg _)
  have hle : ∀ g : CRHeisenberg n,
      ‖schrodingerRep n lam g ψ - ψ‖ ≤
        ‖schrodingerShiftOp n lam g ψ - ψ‖ + ‖schrodingerMultOp n lam g ψ - ψ‖ := fun g ↦ by
    have h1 : schrodingerRep n lam g ψ - ψ =
        schrodingerMultOp n lam g (schrodingerShiftOp n lam g ψ - ψ) +
          (schrodingerMultOp n lam g ψ - ψ) := by
      change schrodingerMultOp n lam g (schrodingerShiftOp n lam g ψ) - ψ = _
      rw [map_sub]; abel
    have hu : ∀ᵐ u ∂(volume : Measure (EuclidRn n)), ‖schrodingerPhaseLp n lam g u‖ = 1 := by
      filter_upwards [(memLp_schrodingerPhase n lam g).coeFn_toLp] with u hu
      change ‖((memLp_schrodingerPhase n lam g).toLp (schrodingerPhase n lam g) : _ → ℂ) u‖ = 1
      rw [hu, norm_schrodingerPhase]
    exact (h1 ▸ norm_add_le _ _).trans_eq (by
      rw [schrodingerMultOp, Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one hu])
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hle
    (by simpa only [add_zero] using hshift_tend.add hmult_tend)

/-- `schrodingerRep n lam` is strongly continuous and unitary for every `lam : ℝ`. -/
theorem isStronglyContinuousUnitary_schrodingerRep (n : ℕ) (lam : ℝ) :
    HomogeneousGroup.IsStronglyContinuousUnitary (schrodingerRep n lam) := by
  refine isStronglyContinuousUnitary_of_isometry (schrodingerRep n lam)
    (norm_schrodingerRep n lam) fun ψ ↦ continuous_iff_continuousAt.mpr fun g₀ ↦ ?_
  have hcont_mul : Continuous (fun g : CRHeisenberg n ↦ g₀⁻¹ * g) :=
    continuous_const.mul continuous_id
  have hmul : Tendsto (fun g : CRHeisenberg n ↦ g₀⁻¹ * g) (𝓝 g₀) (𝓝 1) := by
    simpa only [inv_mul_cancel] using hcont_mul.tendsto g₀
  have hdiff : Tendsto (fun g : CRHeisenberg n ↦
      ‖schrodingerRep n lam g ψ - schrodingerRep n lam g₀ ψ‖) (𝓝 g₀) (𝓝 0) := by
    have heq : (fun g : CRHeisenberg n ↦
          ‖schrodingerRep n lam g ψ - schrodingerRep n lam g₀ ψ‖) =
        fun g ↦ ‖schrodingerRep n lam (g₀⁻¹ * g) ψ - ψ‖ := by
      ext g
      have hfactor : schrodingerRep n lam g ψ - schrodingerRep n lam g₀ ψ =
          schrodingerRep n lam g₀ (schrodingerRep n lam (g₀⁻¹ * g) ψ - ψ) := by
        rw [map_sub]; congr 1
        change schrodingerRep n lam g ψ =
          (schrodingerRep n lam g₀ * schrodingerRep n lam (g₀⁻¹ * g)) ψ
        rw [← map_mul, mul_inv_cancel_left]
      rw [hfactor, norm_schrodingerRep]
    rw [heq]
    exact (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_schrodingerRep_one n lam ψ)).comp hmul
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hdiff

end SchrodingerRep

/-! ### 3. Infinitesimal Action on `𝓢(EuclidRn n, ℂ)`, Homogeneity Scaling, and Duality -/

section SchrodingerSchwartzAction

private lemma hasTemperateGrowth_coord_complex {n : ℕ} (j : Fin n) :
    Function.HasTemperateGrowth (fun u : EuclidRn n ↦ ((u j : ℝ) : ℂ)) :=
  (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) j)).hasTemperateGrowth

private def coordMulCLM {n : ℕ} (j : Fin n) : 𝓢(EuclidRn n, ℂ) →L[ℂ] 𝓢(EuclidRn n, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun u : EuclidRn n ↦ ((u j : ℝ) : ℂ))

private lemma coordMulCLM_apply {n : ℕ} (j : Fin n) (φ : 𝓢(EuclidRn n, ℂ)) (u : EuclidRn n) :
    coordMulCLM j φ u = ((u j : ℝ) : ℂ) * φ u := by
  rw [coordMulCLM, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coord_complex j)]; rfl

/-- Symbolic Schrödinger representation action of `PDOExpr n` on `𝓢(EuclidRn n, ℂ)` (`L184–186`). -/
def schrodingerExprOp (n : ℕ) (lam : ℝ) :
    PDOExpr n → (𝓢(EuclidRn n, ℂ) →L[ℂ] 𝓢(EuclidRn n, ℂ))
  | .zero => 0
  | .const c => c • ContinuousLinearMap.id ℂ 𝓢(EuclidRn n, ℂ)
  | .genX j => (2 * Real.sqrt |lam| : ℂ) •
      LineDeriv.lineDerivOpCLM ℂ 𝓢(EuclidRn n, ℂ) (EuclideanSpace.single j (1 : ℝ))
  | .genY j => (-2 * Complex.I * Real.sign lam * Real.sqrt |lam| : ℂ) • coordMulCLM j
  | .genT => (Complex.I * lam : ℂ) • ContinuousLinearMap.id ℂ 𝓢(EuclidRn n, ℂ)
  | .add a b => schrodingerExprOp n lam a + schrodingerExprOp n lam b
  | .smul c a => c • schrodingerExprOp n lam a
  | .mul a b => (schrodingerExprOp n lam a).comp (schrodingerExprOp n lam b)

private lemma schrodingerExprOp_zero_aux (n : ℕ) (lam : ℝ) :
    schrodingerExprOp n lam .zero = 0 := rfl
private lemma schrodingerExprOp_const_aux (n : ℕ) (lam : ℝ) (c : ℂ) :
    schrodingerExprOp n lam (.const c) = c • ContinuousLinearMap.id ℂ 𝓢(EuclidRn n, ℂ) := rfl
private lemma schrodingerExprOp_genX_aux (n : ℕ) (lam : ℝ) (j : Fin n) :
    schrodingerExprOp n lam (.genX j) = (2 * Real.sqrt |lam| : ℂ) •
      LineDeriv.lineDerivOpCLM ℂ 𝓢(EuclidRn n, ℂ) (EuclideanSpace.single j (1 : ℝ)) := rfl
private lemma schrodingerExprOp_genT_aux (n : ℕ) (lam : ℝ) :
    schrodingerExprOp n lam .genT =
      (Complex.I * lam : ℂ) • ContinuousLinearMap.id ℂ 𝓢(EuclidRn n, ℂ) := rfl
private lemma schrodingerExprOp_add_aux (n : ℕ) (lam : ℝ) (a b : PDOExpr n) :
    schrodingerExprOp n lam (.add a b) =
      schrodingerExprOp n lam a + schrodingerExprOp n lam b := rfl
private lemma schrodingerExprOp_smul_aux (n : ℕ) (lam : ℝ) (c : ℂ) (a : PDOExpr n) :
    schrodingerExprOp n lam (.smul c a) = c • schrodingerExprOp n lam a := rfl
private lemma schrodingerExprOp_mul_aux (n : ℕ) (lam : ℝ) (a b : PDOExpr n) :
    schrodingerExprOp n lam (.mul a b) =
      (schrodingerExprOp n lam a).comp (schrodingerExprOp n lam b) := rfl

@[simp] theorem schrodingerExprOp_zero (n : ℕ) (lam : ℝ) :
    schrodingerExprOp n lam .zero = 0 := schrodingerExprOp_zero_aux n lam
@[simp] theorem schrodingerExprOp_const (n : ℕ) (lam : ℝ) (c : ℂ) :
    schrodingerExprOp n lam (.const c) = c • ContinuousLinearMap.id ℂ 𝓢(EuclidRn n, ℂ) :=
  schrodingerExprOp_const_aux n lam c
@[simp] theorem schrodingerExprOp_genX (n : ℕ) (lam : ℝ) (j : Fin n) :
    schrodingerExprOp n lam (.genX j) = (2 * Real.sqrt |lam| : ℂ) •
      LineDeriv.lineDerivOpCLM ℂ 𝓢(EuclidRn n, ℂ) (EuclideanSpace.single j (1 : ℝ)) :=
  schrodingerExprOp_genX_aux n lam j
@[simp] theorem schrodingerExprOp_genY (n : ℕ) (lam : ℝ) (j : Fin n) (φ : 𝓢(EuclidRn n, ℂ))
    (u : EuclidRn n) :
    schrodingerExprOp n lam (.genY j) φ u =
      (-2 * Complex.I * Real.sign lam * Real.sqrt |lam| : ℂ) * ((u j : ℝ) : ℂ) * φ u := by
  change ((-2 * Complex.I * Real.sign lam * Real.sqrt |lam| : ℂ) • coordMulCLM j) φ u = _
  rw [smul_apply, smul_apply, smul_eq_mul, coordMulCLM_apply]; ring
@[simp] theorem schrodingerExprOp_genT (n : ℕ) (lam : ℝ) :
    schrodingerExprOp n lam .genT =
      (Complex.I * lam : ℂ) • ContinuousLinearMap.id ℂ 𝓢(EuclidRn n, ℂ) :=
  schrodingerExprOp_genT_aux n lam
@[simp] theorem schrodingerExprOp_add (n : ℕ) (lam : ℝ) (a b : PDOExpr n) :
    schrodingerExprOp n lam (.add a b) =
      schrodingerExprOp n lam a + schrodingerExprOp n lam b :=
  schrodingerExprOp_add_aux n lam a b
@[simp] theorem schrodingerExprOp_smul (n : ℕ) (lam : ℝ) (c : ℂ) (a : PDOExpr n) :
    schrodingerExprOp n lam (.smul c a) = c • schrodingerExprOp n lam a :=
  schrodingerExprOp_smul_aux n lam c a
@[simp] theorem schrodingerExprOp_mul (n : ℕ) (lam : ℝ) (a b : PDOExpr n) :
    schrodingerExprOp n lam (.mul a b) =
      (schrodingerExprOp n lam a).comp (schrodingerExprOp n lam b) :=
  schrodingerExprOp_mul_aux n lam a b

private def coordPullHorizReCLM (n : ℕ) : EuclideanSpace ℝ (Fin (2 * n + 1)) →L[ℝ] EuclidRn n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ WithLp.toLp 2 fun j ↦ xCoord j w
      map_add' := fun _ _ ↦ by ext _; rfl
      map_smul' := fun _ _ ↦ by ext _; rfl }

private def coordPullHorizImCLM (n : ℕ) : EuclideanSpace ℝ (Fin (2 * n + 1)) →L[ℝ] EuclidRn n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ WithLp.toLp 2 fun j ↦ yCoord j w
      map_add' := fun _ _ ↦ by ext _; rfl
      map_smul' := fun _ _ ↦ by ext _; rfl }

/-- For every Schwartz function `φ` and `u : EuclidRn n`, `g ↦ schrodingerRepFun n lam g φ u`
is smooth on `CRHeisenberg n`. -/
theorem isSmoothHn_schrodingerRepFun (n : ℕ) (lam : ℝ) (φ : 𝓢(EuclidRn n, ℂ)) (u : EuclidRn n) :
    IsSmoothHn n (fun g ↦ schrodingerRepFun n lam g φ u) := by
  rw [isSmoothHn_iff]
  have hre_eq : ∀ w, horizRe ((CRHeisenberg.euclidCoords n).symm w) = coordPullHorizReCLM n w :=
    fun w ↦ by
      ext j; rw [horizRe_apply, ← xCoord_euclidCoords j ((CRHeisenberg.euclidCoords n).symm w),
        (CRHeisenberg.euclidCoords n).apply_symm_apply w]; rfl
  have him_eq : ∀ w, horizIm ((CRHeisenberg.euclidCoords n).symm w) = coordPullHorizImCLM n w :=
    fun w ↦ by
      ext j; rw [horizIm_apply, ← yCoord_euclidCoords j ((CRHeisenberg.euclidCoords n).symm w),
        (CRHeisenberg.euclidCoords n).apply_symm_apply w]; rfl
  have hv_eq : ∀ w, ((CRHeisenberg.euclidCoords n).symm w).vert = tCoord w := fun w ↦ by
    rw [← tCoord_euclidCoords ((CRHeisenberg.euclidCoords n).symm w),
      (CRHeisenberg.euclidCoords n).apply_symm_apply w]
  have heq : ((fun g ↦ schrodingerRepFun n lam g φ u) ∘ (CRHeisenberg.euclidCoords n).symm) =
      fun w : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
        Complex.exp (Complex.I * ((lam * tCoord w -
          2 * Real.sign lam * Real.sqrt |lam| * inner ℝ u (coordPullHorizImCLM n w) -
          2 * lam * inner ℝ (coordPullHorizReCLM n w) (coordPullHorizImCLM n w) : ℝ) : ℂ)) *
          φ (u + (2 * Real.sqrt |lam|) • coordPullHorizReCLM n w) := by
    ext w; dsimp only [Function.comp_apply]; rw [schrodingerRepFun, hre_eq, him_eq, hv_eq]
  rw [heq]
  have hre : ContDiff ℝ (⊤ : ℕ∞) (coordPullHorizReCLM n) :=
    (coordPullHorizReCLM n).contDiff.of_le (by exact_mod_cast le_top)
  have him : ContDiff ℝ (⊤ : ℕ∞) (coordPullHorizImCLM n) :=
    (coordPullHorizImCLM n).contDiff.of_le (by exact_mod_cast le_top)
  have hang : ContDiff ℝ (⊤ : ℕ∞) (fun w : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
      lam * tCoord w - 2 * Real.sign lam * Real.sqrt |lam| * inner ℝ u (coordPullHorizImCLM n w) -
      2 * lam * inner ℝ (coordPullHorizReCLM n w) (coordPullHorizImCLM n w)) :=
    ((contDiff_const.mul contDiff_tCoord).sub
      (contDiff_const.mul ((contDiff_const (c := u)).inner ℝ him))).sub
      (contDiff_const.mul (hre.inner ℝ him))
  have hexp := ((Complex.contDiff_exp : ContDiff ℂ (⊤ : ℕ∞) Complex.exp).restrict_scalars ℝ).comp
    ((contDiff_const (c := Complex.I)).mul
      ((Complex.ofRealCLM.contDiff.of_le (by exact_mod_cast le_top)).comp hang))
  exact hexp.mul ((φ.smooth ⊤).comp
    ((contDiff_const (c := u)).add ((contDiff_const (c := 2 * Real.sqrt |lam|)).smul hre)))

private lemma eval_genX_schrodingerRepFun_one (n : ℕ) (lam : ℝ) (j : Fin n)
    (φ : 𝓢(EuclidRn n, ℂ)) (u : EuclidRn n) :
    (PDOExpr.genX j).eval (fun q ↦ schrodingerRepFun n lam q φ u) 1 =
      schrodingerExprOp n lam (.genX j) φ u := by
  rw [PDOExpr.eval_genX, leftXC_def]
  have hfun : (fun s : ℝ ↦ schrodingerRepFun n lam (1 * CRHeisenberg.horizBasisRe j s) φ u) =
      fun s : ℝ ↦ φ (u + s • ((2 * Real.sqrt |lam|) • EuclideanSpace.single j (1 : ℝ))) := by
    ext s
    have hm : (1 : CRHeisenberg n) * CRHeisenberg.horizBasisRe j s =
        ⟨s • EuclideanSpace.single j (1 : ℂ), 0⟩ := by rw [CRHeisenberg.mul_horizBasisRe]; simp
    have hr : horizRe ⟨s • EuclideanSpace.single j (1 : ℂ), 0⟩ =
        s • EuclideanSpace.single j (1 : ℝ) := by
      ext k; simp [Complex.real_smul, PiLp.single_apply]; split_ifs <;> simp
    have hi : horizIm ⟨s • EuclideanSpace.single j (1 : ℂ), 0⟩ = 0 := by
      ext k; simp [Complex.real_smul, PiLp.single_apply]; split_ifs <;> simp
    rw [hm, schrodingerRepFun, hr, hi]; dsimp only; simp [smul_smul, mul_comm]
  have hline : HasDerivAt (fun s : ℝ ↦ u + s • ((2 * Real.sqrt |lam|) •
      EuclideanSpace.single j (1 : ℝ)))
      ((2 * Real.sqrt |lam|) • EuclideanSpace.single j (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      ((2 * Real.sqrt |lam|) • EuclideanSpace.single j (1 : ℝ))).const_add u
  have hphi : HasFDerivAt (φ : EuclidRn n → ℂ) (fderiv ℝ φ u)
      (u + (0 : ℝ) • ((2 * Real.sqrt |lam|) • EuclideanSpace.single j (1 : ℝ))) := by
    simpa using ((φ.smooth ⊤).differentiable (by simp) u).hasFDerivAt
  rw [hfun, show (fun s : ℝ ↦ φ (u + s • ((2 * Real.sqrt |lam|) •
      EuclideanSpace.single j (1 : ℝ)))) = (φ : EuclidRn n → ℂ) ∘ _ from rfl,
    (hphi.comp_hasDerivAt 0 hline).deriv, map_smul, Complex.real_smul, schrodingerExprOp_genX,
    smul_apply, smul_apply, smul_eq_mul,
    LineDeriv.lineDerivOpCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]; push_cast; rfl

private lemma eval_genY_schrodingerRepFun_one (n : ℕ) (lam : ℝ) (j : Fin n)
    (φ : 𝓢(EuclidRn n, ℂ)) (u : EuclidRn n) :
    (PDOExpr.genY j).eval (fun q ↦ schrodingerRepFun n lam q φ u) 1 =
      schrodingerExprOp n lam (.genY j) φ u := by
  rw [PDOExpr.eval_genY, leftYC_def]
  let c : ℂ := (-2 * Real.sign lam * Real.sqrt |lam| * (u j : ℝ) : ℂ) * Complex.I
  have hfun : (fun s : ℝ ↦ schrodingerRepFun n lam (1 * CRHeisenberg.horizBasisIm j s) φ u) =
      fun s : ℝ ↦ Complex.exp (c * (s : ℂ)) * φ u := by
    ext s
    have hm : (1 : CRHeisenberg n) * CRHeisenberg.horizBasisIm j s =
        ⟨s • EuclideanSpace.single j Complex.I, 0⟩ := by rw [CRHeisenberg.mul_horizBasisIm]; simp
    have hr : horizRe ⟨s • EuclideanSpace.single j Complex.I, 0⟩ = 0 := by
      ext k; simp [Complex.real_smul, PiLp.single_apply]; split_ifs <;> simp
    have hi : horizIm ⟨s • EuclideanSpace.single j Complex.I, 0⟩ =
        s • EuclideanSpace.single j (1 : ℝ) := by
      ext k; simp [Complex.real_smul, PiLp.single_apply]; split_ifs <;> simp
    have hinn : inner ℝ u (s • EuclideanSpace.single j (1 : ℝ)) = s * u j := by
      rw [inner_smul_right, PiLp.inner_apply,
        Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp)]; simp
    rw [hm, schrodingerRepFun, hr, hi, hinn]; dsimp only
    simp only [mul_zero, zero_sub, sub_zero, inner_zero_left, smul_zero, add_zero]
    congr 2; push_cast; dsimp only [c]; ring
  have hlin : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c 0 := by
    simpa [c] using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hasDerivAt_id (0 : ℝ))).const_mul c
  rw [hfun, ((hlin.cexp).mul_const (φ u)).deriv, schrodingerExprOp_genY]
  simp only [c, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]; ring

private lemma eval_genT_schrodingerRepFun_one (n : ℕ) (lam : ℝ)
    (φ : 𝓢(EuclidRn n, ℂ)) (u : EuclidRn n) :
    PDOExpr.genT.eval (fun q ↦ schrodingerRepFun n lam q φ u) 1 =
      schrodingerExprOp n lam .genT φ u := by
  rw [PDOExpr.eval_genT, vertTC_def]
  have hfun : (fun s : ℝ ↦ schrodingerRepFun n lam (1 * CRHeisenberg.vertBasis s) φ u) =
      fun s : ℝ ↦ Complex.exp ((Complex.I * (lam : ℂ)) * (s : ℂ)) * φ u := by
    ext s
    have hm : (1 : CRHeisenberg n) * CRHeisenberg.vertBasis s = ⟨0, s⟩ := by
      rw [CRHeisenberg.mul_vertBasis]; simp
    have hr : horizRe (⟨0, s⟩ : CRHeisenberg n) = 0 := by ext k; simp
    have hi : horizIm (⟨0, s⟩ : CRHeisenberg n) = 0 := by ext k; simp
    rw [hm, schrodingerRepFun, hr, hi]; dsimp only
    simp only [inner_zero_right, mul_zero, sub_zero, smul_zero, add_zero]
    congr 2; push_cast; ring
  have hlin : HasDerivAt (fun s : ℝ ↦ (Complex.I * (lam : ℂ)) * (s : ℂ))
      (Complex.I * (lam : ℂ)) 0 := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hasDerivAt_id (0 : ℝ))).const_mul (Complex.I * (lam : ℂ))
  rw [hfun, ((hlin.cexp).mul_const (φ u)).deriv, schrodingerExprOp_genT]; simp [mul_comm]

private lemma eval_schrodingerRepFun_upgrade (n : ℕ) (lam : ℝ) (e : PDOExpr n)
    (h1 : ∀ (φ : 𝓢(EuclidRn n, ℂ)) (u : EuclidRn n),
      e.eval (fun q ↦ schrodingerRepFun n lam q φ u) 1 = schrodingerExprOp n lam e φ u)
    (φ : 𝓢(EuclidRn n, ℂ)) (g : CRHeisenberg n) (u : EuclidRn n) :
    e.eval (fun q ↦ schrodingerRepFun n lam q φ u) g =
      schrodingerRepFun n lam g (schrodingerExprOp n lam e φ) u := by
  have hm := PDOExpr.eval_mul_left e (fun q ↦ schrodingerRepFun n lam q φ u) g 1
  rw [mul_one] at hm; rw [← hm]
  have hfun : (fun q ↦ schrodingerRepFun n lam (g * q) φ u) =
      fun q ↦ schrodingerPhase n lam g u *
        schrodingerRepFun n lam q φ (u + (2 * Real.sqrt |lam|) • horizRe g) := by
    ext q; rw [schrodingerRepFun_mul, schrodingerRepFun_eq_phase]
  rw [hfun, PDOExpr.eval_fun_smul e (schrodingerPhase n lam g u)
    (isSmoothHn_schrodingerRepFun n lam φ _)]
  dsimp only; rw [h1 φ _, schrodingerRepFun_eq_phase]

/-- Intertwining of symbolic left-invariant operators with `schrodingerExprOp`. -/
theorem eval_schrodingerRepFun (n : ℕ) (lam : ℝ) (e : PDOExpr n) (φ : 𝓢(EuclidRn n, ℂ))
    (g : CRHeisenberg n) (u : EuclidRn n) :
    e.eval (fun q ↦ schrodingerRepFun n lam q φ u) g =
      schrodingerRepFun n lam g (schrodingerExprOp n lam e φ) u := by
  induction e generalizing φ g u with
  | zero => simp [schrodingerRepFun]
  | const c => simp [schrodingerRepFun]; ring
  | genX j =>
    exact eval_schrodingerRepFun_upgrade n lam (.genX j)
      (eval_genX_schrodingerRepFun_one n lam j) φ g u
  | genY j =>
    exact eval_schrodingerRepFun_upgrade n lam (.genY j)
      (eval_genY_schrodingerRepFun_one n lam j) φ g u
  | genT =>
    exact eval_schrodingerRepFun_upgrade n lam .genT
      (eval_genT_schrodingerRepFun_one n lam) φ g u
  | add a b iha ihb =>
    simp only [PDOExpr.eval_add, Pi.add_apply, iha φ g u, ihb φ g u, schrodingerExprOp_add,
      add_apply]
    exact (schrodingerRepFun_add n lam g _ _ u).symm
  | smul c a iha =>
    simp only [PDOExpr.eval_smul, iha φ g u, schrodingerExprOp_smul, smul_apply]
    exact (schrodingerRepFun_smul n lam g c _ u).symm
  | mul a b iha ihb =>
    rw [PDOExpr.eval_mul, show b.eval (fun q ↦ schrodingerRepFun n lam q φ u) =
        fun q ↦ schrodingerRepFun n lam q (schrodingerExprOp n lam b φ) u from
      funext fun q ↦ ihb φ q u]
    exact iha (schrodingerExprOp n lam b φ) g u

private lemma schrodingerExprOp_wd (n : ℕ) (lam : ℝ) {e₁ e₂ : PDOExpr n}
    (h : evalSetoid n e₁ e₂) : schrodingerExprOp n lam e₁ = schrodingerExprOp n lam e₂ := by
  ext φ u
  have h1 := eval_schrodingerRepFun n lam e₁ φ 1 u
  have h2 := eval_schrodingerRepFun n lam e₂ φ 1 u
  rw [schrodingerRepFun_one] at h1 h2
  rw [← h1, ← h2, h _ (isSmoothHn_schrodingerRepFun n lam φ u)]

/-- Schrödinger infinitesimal representation `LeftInvariantPDO n →ₐ[ℂ] (𝓢(ℝ^n) →L[ℂ] 𝓢(ℝ^n))`. -/
def schrodingerSchwartzOp (n : ℕ) (lam : ℝ) :
    LeftInvariantPDO n →ₐ[ℂ] (𝓢(EuclidRn n, ℂ) →L[ℂ] 𝓢(EuclidRn n, ℂ)) where
  toFun := Quotient.lift (schrodingerExprOp n lam) fun _ _ h ↦ schrodingerExprOp_wd n lam h
  map_one' := by
    rw [← LeftInvariantPDO.toPDO_const_one]
    change schrodingerExprOp n lam (.const 1) = 1
    rw [schrodingerExprOp_const, one_smul]; rfl
  map_mul' P Q := by
    refine Quotient.inductionOn₂ P Q fun e₁ e₂ ↦ ?_
    change Quotient.lift (schrodingerExprOp n lam) _ (toPDO e₁ * toPDO e₂) =
      Quotient.lift (schrodingerExprOp n lam) _ (toPDO e₁) *
        Quotient.lift (schrodingerExprOp n lam) _ (toPDO e₂)
    rw [← LeftInvariantPDO.toPDO_mul]; rfl
  map_zero' := by
    rw [← LeftInvariantPDO.toPDO_zero]
    change schrodingerExprOp n lam .zero = 0
    rw [schrodingerExprOp_zero]
  map_add' P Q := by
    refine Quotient.inductionOn₂ P Q fun e₁ e₂ ↦ ?_
    change Quotient.lift (schrodingerExprOp n lam) _ (toPDO e₁ + toPDO e₂) =
      Quotient.lift (schrodingerExprOp n lam) _ (toPDO e₁) +
        Quotient.lift (schrodingerExprOp n lam) _ (toPDO e₂)
    rw [← LeftInvariantPDO.toPDO_add]; rfl
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, ← LeftInvariantPDO.toPDO_const_one,
      ← LeftInvariantPDO.toPDO_smul, Algebra.algebraMap_eq_smul_one]
    change schrodingerExprOp n lam (.smul c (.const 1)) = c • 1
    rw [schrodingerExprOp_smul, schrodingerExprOp_const, one_smul]; rfl

private lemma schrodingerSchwartzOp_toPDO_aux (n : ℕ) (lam : ℝ) (e : PDOExpr n) :
    schrodingerSchwartzOp n lam (toPDO e) = schrodingerExprOp n lam e := rfl

theorem schrodingerSchwartzOp_toPDO (n : ℕ) (lam : ℝ) (e : PDOExpr n) :
    schrodingerSchwartzOp n lam (toPDO e) = schrodingerExprOp n lam e :=
  schrodingerSchwartzOp_toPDO_aux n lam e

@[simp] theorem schrodingerSchwartzOp_pdoX (n : ℕ) (lam : ℝ) (j : Fin n) :
    schrodingerSchwartzOp n lam (pdoX j) = (2 * Real.sqrt |lam| : ℂ) •
      LineDeriv.lineDerivOpCLM ℂ 𝓢(EuclidRn n, ℂ) (EuclideanSpace.single j (1 : ℝ)) := by
  rw [pdoX_def, schrodingerSchwartzOp_toPDO, schrodingerExprOp_genX]

@[simp] theorem schrodingerSchwartzOp_pdoY (n : ℕ) (lam : ℝ) (j : Fin n) (φ : 𝓢(EuclidRn n, ℂ))
    (u : EuclidRn n) :
    schrodingerSchwartzOp n lam (pdoY j) φ u =
      (-2 * Complex.I * Real.sign lam * Real.sqrt |lam| : ℂ) * ((u j : ℝ) : ℂ) * φ u := by
  rw [pdoY_def, schrodingerSchwartzOp_toPDO, schrodingerExprOp_genY]

@[simp] theorem schrodingerSchwartzOp_pdoT (n : ℕ) (lam : ℝ) :
    schrodingerSchwartzOp n lam (pdoT n) =
      (Complex.I * lam : ℂ) • ContinuousLinearMap.id ℂ 𝓢(EuclidRn n, ℂ) := by
  rw [pdoT_def, schrodingerSchwartzOp_toPDO, schrodingerExprOp_genT]

private lemma abs_sign_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) : |Real.sign lam| = 1 := by
  rcases lt_or_gt_of_ne hlam with h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]

private lemma sign_sign_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) :
    Real.sign (Real.sign lam) = Real.sign lam := by
  rcases lt_or_gt_of_ne hlam with h | h
  · rw [Real.sign_of_neg h, Real.sign_of_neg (by norm_num)]
  · rw [Real.sign_of_pos h, Real.sign_of_pos zero_lt_one]

private lemma schrodingerExprOp_foldAdd_range {n : ℕ} (lam : ℝ) (k : ℕ) (F : ℕ → PDOExpr n) :
    schrodingerExprOp n lam (PDOExpr.foldAdd ((List.range k).map F)) =
      ∑ i ∈ Finset.range k, schrodingerExprOp n lam (F i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hfold : ∀ xs ys : List (PDOExpr n), schrodingerExprOp n lam (PDOExpr.foldAdd (xs ++ ys)) =
        schrodingerExprOp n lam (PDOExpr.foldAdd xs) +
          schrodingerExprOp n lam (PDOExpr.foldAdd ys) := fun xs ys ↦ by
      induction xs with
      | nil => rw [List.nil_append]; change _ = 0 + _; rw [zero_add]
      | cons x xs ihxs =>
        change schrodingerExprOp n lam (.add x (PDOExpr.foldAdd (xs ++ ys))) =
          schrodingerExprOp n lam (.add x (PDOExpr.foldAdd xs)) + _
        simp [schrodingerExprOp_add, ihxs, add_assoc]
    rw [List.range_succ, List.map_append, List.map_singleton, hfold, ih, Finset.sum_range_succ]
    change _ + (schrodingerExprOp n lam (F k) + 0) = _; rw [add_zero]

private lemma schrodingerExprOp_homPart_scale {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0) :
    ∀ (e : PDOExpr n) (k : ℕ),
      schrodingerExprOp n lam (e.homPart k) =
        (Real.sqrt |lam| : ℂ) ^ k • schrodingerExprOp n (Real.sign lam) (e.homPart k)
  | .zero, _ | .const _, _ + 1 | .genX _, 0 | .genX _, _ + 2
  | .genY _, 0 | .genY _, _ + 2 | .genT, 0 | .genT, 1 | .genT, _ + 3 => by
    change schrodingerExprOp n lam .zero = _ • schrodingerExprOp n _ .zero; simp
  | .const _, 0 => by
    change schrodingerExprOp n lam (.const _) = _ • schrodingerExprOp n _ (.const _); simp
  | .genX j, 1 => by
    change schrodingerExprOp n lam (.genX j) =
      (Real.sqrt |lam| : ℂ) ^ 1 • schrodingerExprOp n (Real.sign lam) (.genX j)
    rw [schrodingerExprOp_genX, schrodingerExprOp_genX, abs_sign_of_ne_zero hlam, Real.sqrt_one,
      Complex.ofReal_one, mul_one, pow_one, smul_smul, mul_comm]
  | .genY j, 1 => by
    ext φ u
    change schrodingerExprOp n lam (.genY j) φ u =
      ((Real.sqrt |lam| : ℂ) ^ 1 • schrodingerExprOp n (Real.sign lam) (.genY j)) φ u
    simp only [schrodingerExprOp_genY, smul_apply, smul_eq_mul, abs_sign_of_ne_zero hlam,
      sign_sign_of_ne_zero hlam, Real.sqrt_one, Complex.ofReal_one, pow_one]
    ring
  | .genT, 2 => by
    have hsq : ((Real.sqrt |lam| : ℝ) : ℂ) ^ 2 = ((|lam| : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt (abs_nonneg lam)
    ext φ u
    change schrodingerExprOp n lam .genT φ u =
      ((Real.sqrt |lam| : ℂ) ^ 2 • schrodingerExprOp n (Real.sign lam) .genT) φ u
    simp only [schrodingerExprOp_genT, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, hsq]
    conv_lhs => rw [← real_sign_mul_abs lam]
    push_cast; ring
  | .add a b, k => by
    change schrodingerExprOp n lam (.add (a.homPart k) (b.homPart k)) =
      (Real.sqrt |lam| : ℂ) ^ k •
        schrodingerExprOp n (Real.sign lam) (.add (a.homPart k) (b.homPart k))
    simp only [schrodingerExprOp_add, smul_add,
      schrodingerExprOp_homPart_scale hlam a k, schrodingerExprOp_homPart_scale hlam b k]
  | .smul c a, k => by
    change schrodingerExprOp n lam (.smul c (a.homPart k)) =
      (Real.sqrt |lam| : ℂ) ^ k • schrodingerExprOp n (Real.sign lam) (.smul c (a.homPart k))
    rw [schrodingerExprOp_smul, schrodingerExprOp_smul, schrodingerExprOp_homPart_scale hlam a k,
      smul_comm]
  | .mul a b, k => by
    change schrodingerExprOp n lam
        (PDOExpr.foldAdd ((List.range (k + 1)).map
          fun i ↦ .mul (a.homPart i) (b.homPart (k - i)))) =
      (Real.sqrt |lam| : ℂ) ^ k • schrodingerExprOp n (Real.sign lam)
        (PDOExpr.foldAdd ((List.range (k + 1)).map
          fun i ↦ .mul (a.homPart i) (b.homPart (k - i))))
    rw [schrodingerExprOp_foldAdd_range, schrodingerExprOp_foldAdd_range, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hi
    rw [schrodingerExprOp_mul, schrodingerExprOp_mul, schrodingerExprOp_homPart_scale hlam a i,
      schrodingerExprOp_homPart_scale hlam b (k - i)]
    ext φ u
    simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, map_smul]
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hi]

/-- Carnot homogeneity scaling of `schrodingerSchwartzOp` (`L205–210`): if `IsHomogeneous P d`
and `λ ≠ 0`, then `π_λ(P) = |λ|^{d/2} π_{sgn λ}(P)`. -/
theorem schrodingerSchwartzOp_of_isHomogeneous (n : ℕ) {lam : ℝ} (hlam : lam ≠ 0)
    {P : LeftInvariantPDO n} {d : ℕ} (hP : IsHomogeneous P d) :
    schrodingerSchwartzOp n lam P =
      (Real.sqrt |lam| : ℂ) ^ d • schrodingerSchwartzOp n (Real.sign lam) P := by
  induction P using Quotient.inductionOn with
  | h e =>
    change IsHomogeneous (toPDO e) d at hP
    have heq := hP.eq_toPDO_homPart
    change schrodingerSchwartzOp n lam (toPDO e) =
      (Real.sqrt |lam| : ℂ) ^ d • schrodingerSchwartzOp n (Real.sign lam) (toPDO e)
    rw [heq, schrodingerSchwartzOp_toPDO, schrodingerSchwartzOp_toPDO]
    exact schrodingerExprOp_homPart_scale hlam e d

private lemma lineDerivOp_postcomp_conj {n : ℕ} (v : EuclidRn n) (φ : 𝓢(EuclidRn n, ℂ))
    (u : EuclidRn n) :
    ∂_{v} (φ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)) u = starRingEnd ℂ (∂_{v} φ u) := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hcomp : ⇑(φ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)) =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ φ := rfl
  rw [hcomp, ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp u
    ((φ.smooth ⊤).differentiable (by simp) u).hasFDerivAt).fderiv]; rfl

private lemma schwartz_toLp_add {n : ℕ} (φ ψ : 𝓢(EuclidRn n, ℂ)) :
    (φ + ψ).toLp 2 (volume : Measure (EuclidRn n)) = φ.toLp 2 volume + ψ.toLp 2 volume := by
  simpa only [SchwartzMap.toLpCLM_apply] using
    map_add (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (EuclidRn n))) φ ψ

private lemma schwartz_toLp_smul {n : ℕ} (c : ℂ) (φ : 𝓢(EuclidRn n, ℂ)) :
    (c • φ).toLp 2 (volume : Measure (EuclidRn n)) = c • φ.toLp 2 volume := by
  simpa only [SchwartzMap.toLpCLM_apply] using
    map_smul (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (EuclidRn n))) c φ

private lemma inner_schrodingerExprOp_toLp (n : ℕ) (lam : ℝ) (e : PDOExpr n)
    (φ ψ : 𝓢(EuclidRn n, ℂ)) :
    ⟪(schrodingerExprOp n lam e φ).toLp 2, ψ.toLp 2⟫_ℂ =
      ⟪φ.toLp 2, (schrodingerExprOp n lam e.formalAdjoint ψ).toLp 2⟫_ℂ := by
  induction e generalizing φ ψ with
  | zero => simp [PDOExpr.formalAdjoint_def]
  | const c =>
    rw [PDOExpr.formalAdjoint_def, PDOExpr.conjCoeffs_const, PDOExpr.transpose_const,
      schrodingerExprOp_const, schrodingerExprOp_const]
    simp only [smul_apply, ContinuousLinearMap.id_apply, schwartz_toLp_smul, inner_smul_left,
      inner_smul_right]
  | genX j =>
    rw [PDOExpr.formalAdjoint_def, PDOExpr.conjCoeffs_genX, PDOExpr.transpose_genX,
      schrodingerExprOp_smul, schrodingerExprOp_genX]
    simp only [smul_apply, schwartz_toLp_smul, inner_smul_left, inner_smul_right, neg_mul,
      one_mul, map_mul, map_ofNat, Complex.conj_ofReal, LineDeriv.lineDerivOpCLM_apply]
    rw [SchwartzMap.inner_toL2_toL2_eq (μ := volume),
      SchwartzMap.inner_toL2_toL2_eq (μ := volume)]
    let φc : 𝓢(EuclidRn n, ℂ) := φ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)
    have hL : (∫ u : EuclidRn n, ⟪∂_{EuclideanSpace.single j (1 : ℝ)} φ u, ψ u⟫_ℂ) =
        ∫ u : EuclidRn n, ∂_{EuclideanSpace.single j (1 : ℝ)} φc u * ψ u :=
      integral_congr_ae (ae_of_all _ fun u ↦ by
        dsimp only; rw [RCLike.inner_apply, mul_comm, lineDerivOp_postcomp_conj])
    have hR : (∫ u : EuclidRn n, ⟪φ u, ∂_{EuclideanSpace.single j (1 : ℝ)} ψ u⟫_ℂ) =
        ∫ u : EuclidRn n, φc u * ∂_{EuclideanSpace.single j (1 : ℝ)} ψ u :=
      integral_congr_ae (ae_of_all _ fun u ↦ by dsimp only; rw [RCLike.inner_apply, mul_comm]; rfl)
    rw [hL, hR, SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left φc ψ _]; ring
  | genY j =>
    rw [PDOExpr.formalAdjoint_def, PDOExpr.conjCoeffs_genY, PDOExpr.transpose_genY,
      schrodingerExprOp_smul, SchwartzMap.inner_toL2_toL2_eq (μ := volume),
      SchwartzMap.inner_toL2_toL2_eq (μ := volume)]
    simp only [smul_apply, smul_eq_mul, neg_mul, one_mul, schrodingerExprOp_genY,
      RCLike.inner_apply, map_neg, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
    exact integral_congr_ae (ae_of_all _ fun u ↦ by ring)
  | genT =>
    rw [PDOExpr.formalAdjoint_def, PDOExpr.conjCoeffs_genT, PDOExpr.transpose_genT,
      schrodingerExprOp_smul, schrodingerExprOp_genT]
    simp only [smul_apply, ContinuousLinearMap.id_apply, schwartz_toLp_smul, inner_smul_left,
      inner_smul_right, neg_mul, one_mul, map_mul, Complex.conj_I, Complex.conj_ofReal]
  | add a b iha ihb =>
    rw [PDOExpr.formalAdjoint_def, PDOExpr.conjCoeffs_add, PDOExpr.transpose_add,
      ← PDOExpr.formalAdjoint_def, ← PDOExpr.formalAdjoint_def, schrodingerExprOp_add,
      schrodingerExprOp_add]
    simp only [add_apply, schwartz_toLp_add, inner_add_left, inner_add_right, iha φ ψ, ihb φ ψ]
  | smul c a iha =>
    rw [PDOExpr.formalAdjoint_def, PDOExpr.conjCoeffs_smul, PDOExpr.transpose_smul,
      ← PDOExpr.formalAdjoint_def, schrodingerExprOp_smul, schrodingerExprOp_smul]
    simp only [smul_apply, schwartz_toLp_smul, inner_smul_left, inner_smul_right, iha φ ψ]
  | mul a b iha ihb =>
    rw [PDOExpr.formalAdjoint_def, PDOExpr.conjCoeffs_mul, PDOExpr.transpose_mul,
      ← PDOExpr.formalAdjoint_def, ← PDOExpr.formalAdjoint_def, schrodingerExprOp_mul,
      schrodingerExprOp_mul]
    exact (iha (schrodingerExprOp n lam b φ) ψ).trans
      (ihb φ (schrodingerExprOp n lam a.formalAdjoint ψ))

/-- Formal-adjoint duality for `schrodingerSchwartzOp` on `𝓢(EuclidRn n, ℂ)`. -/
theorem inner_schrodingerSchwartzOp_toLp (n : ℕ) (lam : ℝ) (P : LeftInvariantPDO n)
    (φ ψ : 𝓢(EuclidRn n, ℂ)) :
    ⟪(schrodingerSchwartzOp n lam P φ).toLp 2, ψ.toLp 2⟫_ℂ =
      ⟪φ.toLp 2, (schrodingerSchwartzOp n lam (formalAdjointPDO P) ψ).toLp 2⟫_ℂ := by
  induction P using Quotient.inductionOn with
  | h e =>
    change ⟪(schrodingerSchwartzOp n lam (toPDO e) φ).toLp 2, ψ.toLp 2⟫_ℂ =
      ⟪φ.toLp 2, (schrodingerSchwartzOp n lam (formalAdjointPDO (toPDO e)) ψ).toLp 2⟫_ℂ
    rw [formalAdjointPDO_toPDO, schrodingerSchwartzOp_toPDO, schrodingerSchwartzOp_toPDO]
    exact inner_schrodingerExprOp_toLp n lam e φ ψ

end SchrodingerSchwartzAction

/-! ### 4. Hermite Basis, Harmonic Oscillator, and Trace-Class Inverse -/

section HermiteAndTraceClass

/-- Multidimensional Hermite Schwartz function `Ψ_a(x) = ∏ j, (ψ_{a j}(x j) : ℂ)` on
`EuclidRn n`. -/
def hermitePiSchwartz (n : ℕ) (a : Fin n → ℕ) : 𝓢(EuclidRn n, ℂ) :=
  SchwartzMap.hermitePiSchwartz n a

private lemma hermitePiSchwartz_def_aux (n : ℕ) (a : Fin n → ℕ) :
    hermitePiSchwartz n a = SchwartzMap.hermitePiSchwartz n a := rfl

theorem hermitePiSchwartz_def (n : ℕ) (a : Fin n → ℕ) :
    hermitePiSchwartz n a = SchwartzMap.hermitePiSchwartz n a := hermitePiSchwartz_def_aux n a

@[simp] theorem hermitePiSchwartz_apply (n : ℕ) (a : Fin n → ℕ) (u : EuclidRn n) :
    hermitePiSchwartz n a u = ∏ j : Fin n, ((TauCeti.hermiteFunction (a j) (u j) : ℝ) : ℂ) :=
  SchwartzMap.hermitePiSchwartz_apply n a u

/-- Isometric equivalence `L²(Fin n → ℝ, ℂ) ≃ₗᵢ[ℂ] SchrodingerHilbert n`. -/
def euclidL2Equiv (n : ℕ) :
    Lp ℂ 2 (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) ≃ₗᵢ[ℂ] SchrodingerHilbert n :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n))
    (PiLp.volume_preserving_toLp (ι := Fin n)) (Filter.EventuallyEq.of_eq rfl)

/-- Multidimensional Hermite orthonormal Hilbert basis of `SchrodingerHilbert n`. -/
def hermitePiBasis (n : ℕ) : HilbertBasis (Fin n → ℕ) ℂ (SchrodingerHilbert n) :=
  (TauCeti.hermiteFunctionPiBasis ℂ (Fin n)).mapₗᵢ (euclidL2Equiv n)

theorem hermitePiBasis_eq_toLp (n : ℕ) (a : Fin n → ℕ) :
    hermitePiBasis n a = (hermitePiSchwartz n a).toLp 2 := by
  apply Lp.ext
  have h1 : ⇑(euclidL2Equiv n (TauCeti.hermiteFunctionPiBasis ℂ (Fin n) a)) =ᵐ[volume] _ :=
    Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n))
      (PiLp.volume_preserving_toLp (ι := Fin n)) (Filter.EventuallyEq.of_eq rfl) _
  have h2 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin n)).quasiMeasurePreserving.ae_eq_comp
    (TauCeti.coeFn_hermiteFunctionPiBasis ℂ (Fin n) a)
  have h3 := (hermitePiSchwartz n a).coeFn_toLp 2 (volume : Measure (EuclidRn n))
  rw [hermitePiBasis, HilbertBasis.mapₗᵢ_apply]
  filter_upwards [h1, h2, h3] with u hu1 hu2 hu3
  rw [hu1, hu3, Function.comp_apply]
  change ⇑(TauCeti.hermiteFunctionPiBasis ℂ (Fin n) a) _ = _ at hu2
  rw [Function.comp_apply] at hu2; rw [hu2, hermitePiSchwartz_apply]; rfl

private lemma schrodingerSchwartzOp_pdoX_sq_hermite (n : ℕ) {s : ℝ} (hs : s ∈ ({1, -1} : Set ℝ))
    (a : Fin n → ℕ) (j : Fin n) (u : EuclidRn n) :
    schrodingerSchwartzOp n s (pdoX j ^ 2) (hermitePiSchwartz n a) u =
      4 * (((u j : ℝ) ^ 2 - (2 * (a j : ℝ) + 1) : ℝ) : ℂ) * hermitePiSchwartz n a u := by
  have habs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hj : schrodingerSchwartzOp n s (pdoX j ^ 2) =
      (4 : ℂ) • (LineDeriv.lineDerivOpCLM ℂ 𝓢(EuclidRn n, ℂ)
          (EuclideanSpace.single j (1 : ℝ))).comp
        (LineDeriv.lineDerivOpCLM ℂ 𝓢(EuclidRn n, ℂ) (EuclideanSpace.single j (1 : ℝ))) := by
    rw [sq, map_mul, schrodingerSchwartzOp_pdoX, habs, Real.sqrt_one]
    ext1 φ; simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
      smul_apply, map_smul, smul_smul]; norm_num
  rw [hj, smul_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    LineDeriv.lineDerivOpCLM_apply, LineDeriv.lineDerivOpCLM_apply]
  let g : (Fin n → ℝ) → ℝ := fun y ↦ ∏ k : Fin n, TauCeti.hermiteFunction (a k) (1 * y k)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := TauCeti.contDiff_prod_hermiteFunction_comp_mul (fun _ ↦ 1) a
  let L : EuclidRn n →L[ℝ] (Fin n → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hLs : L (EuclideanSpace.single j (1 : ℝ)) = Pi.single j (1 : ℝ) := by
    ext k; simp [L, Pi.single_apply, PiLp.single_apply]
  have hd1 : ∀ y : EuclidRn n, ∂_{EuclideanSpace.single j (1 : ℝ)} (hermitePiSchwartz n a) y =
        Complex.ofRealCLM (fderiv ℝ g (L y) (Pi.single j 1)) := fun y ↦ by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, show ⇑(hermitePiSchwartz n a) =
        Complex.ofRealCLM ∘ g ∘ L from funext fun z ↦ by simp [g, L, hermitePiSchwartz_apply]]
    rw [(Complex.ofRealCLM.hasFDerivAt.comp y
      (((hg.differentiable (by simp) (L y)).hasFDerivAt).comp y L.hasFDerivAt)).fderiv]
    simp [hLs]
  have hfun1 : ⇑(∂_{EuclideanSpace.single j (1 : ℝ)} (hermitePiSchwartz n a) :
        𝓢(EuclidRn n, ℂ)) =
      ⇑Complex.ofRealCLM ∘ (⇑(ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)) ∘ fderiv ℝ g) ∘ ⇑L :=
    funext hd1
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hfun1]
  have hg1 : DifferentiableAt ℝ (fderiv ℝ g) (L u) :=
    ((hg.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero) (L u)
  rw [(Complex.ofRealCLM.hasFDerivAt.comp u (((ContinuousLinearMap.apply ℝ ℝ
    (Pi.single j 1)).hasFDerivAt.comp (L u) hg1.hasFDerivAt).comp u L.hasFDerivAt)).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, hLs,
    Complex.ofRealCLM_apply]
  change (4 : ℂ) * ((fderiv ℝ (fderiv ℝ g) (L u) (Pi.single j 1) (Pi.single j 1) : ℝ) : ℂ) = _
  rw [TauCeti.fderiv_fderiv_prod_hermiteFunction_comp_mul_apply_single_single
    (fun _ : Fin n ↦ (1 : ℝ)) a (L u) j]
  have hLu : ∀ k, L u k = u k := fun _ ↦ rfl
  simp only [one_pow, one_mul, Complex.ofReal_mul, Complex.ofReal_prod, hermitePiSchwartz_apply,
    hLu]
  ring

private lemma schrodingerSchwartzOp_pdoY_sq_hermite (n : ℕ) {s : ℝ} (hs : s ∈ ({1, -1} : Set ℝ))
    (a : Fin n → ℕ) (j : Fin n) (u : EuclidRn n) :
    schrodingerSchwartzOp n s (pdoY j ^ 2) (hermitePiSchwartz n a) u =
      -4 * ((u j : ℝ) ^ 2 : ℂ) * hermitePiSchwartz n a u := by
  have habs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsgn : Real.sign s = s := by
    rcases hs with rfl | rfl; exacts [Real.sign_one, Real.sign_of_neg (by norm_num)]
  rw [sq, map_mul, mul_apply_eq_comp, schrodingerSchwartzOp_pdoY, schrodingerSchwartzOp_pdoY,
    habs, hsgn, Real.sqrt_one, Complex.ofReal_one]
  rw [show (-2 * Complex.I * (s : ℂ) * 1) * ((u j : ℝ) : ℂ) *
      ((-2 * Complex.I * (s : ℂ) * 1) * ((u j : ℝ) : ℂ) * hermitePiSchwartz n a u) =
      4 * Complex.I ^ 2 * ((s ^ 2 : ℝ) : ℂ) * ((u j : ℝ) ^ 2 : ℂ) * hermitePiSchwartz n a u by
    push_cast; ring, Complex.I_sq, hsq]
  push_cast; ring

/-- Harmonic-oscillator eigenvalue identity (`L211–213`): for `s ∈ {1, -1}`,
`π_s(-Δ_H) Ψ_a = (8 |a| + 4n) Ψ_a`. -/
theorem schrodingerSchwartzOp_neg_heisenbergLaplacian_hermite (n : ℕ)
    {s : ℝ} (hs : s ∈ ({1, -1} : Set ℝ)) (a : Fin n → ℕ) :
    schrodingerSchwartzOp n s (-heisenbergLaplacian n) (hermitePiSchwartz n a) =
      ((8 * (∑ j : Fin n, a j) + 4 * n : ℕ) : ℂ) • hermitePiSchwartz n a := by
  ext u; rw [map_neg, heisenbergLaplacian_def, map_sum]
  simp only [neg_apply, sum_apply, smul_apply, smul_eq_mul]
  have hterm : ∀ j : Fin n,
      schrodingerSchwartzOp n s (pdoX j ^ 2 + pdoY j ^ 2) (hermitePiSchwartz n a) u =
        -(((8 * (a j : ℝ) + 4 : ℝ) : ℂ) * hermitePiSchwartz n a u) := fun j ↦ by
    rw [map_add, add_apply, add_apply, schrodingerSchwartzOp_pdoX_sq_hermite n hs a j u,
      schrodingerSchwartzOp_pdoY_sq_hermite n hs a j u]; push_cast; ring
  simp_rw [hterm, Finset.sum_neg_distrib, neg_neg, ← Finset.sum_mul]; congr 1; push_cast
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]; ring

private lemma schrodingerSchwartzOp_pow_neg_heisenbergLaplacian_hermite (n : ℕ)
    {s : ℝ} (hs : s ∈ ({1, -1} : Set ℝ)) (N' : ℕ) (a : Fin n → ℕ) :
    schrodingerSchwartzOp n s ((-heisenbergLaplacian n) ^ N') (hermitePiSchwartz n a) =
      (((8 * (∑ j : Fin n, a j) + 4 * n : ℕ) : ℂ) ^ N') • hermitePiSchwartz n a := by
  rw [map_pow]
  induction N' with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul,
      schrodingerSchwartzOp_neg_heisenbergLaplacian_hermite n hs a, smul_smul, ← pow_succ]

private lemma summable_pi_prod_of_nonneg {f : ℕ → ℝ} (hf0 : ∀ m, 0 ≤ f m) (hf : Summable f) :
    ∀ d : ℕ, Summable fun a : Fin d → ℕ ↦ ∏ j : Fin d, f (a j)
  | 0 => (hasSum_fintype _).summable
  | d + 1 => by
    let e : (Fin (d + 1) → ℕ) ≃ ℕ × (Fin d → ℕ) :=
      { toFun := fun a ↦ (a 0, fun j ↦ a j.succ), invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun a ↦ by ext j; refine Fin.cases ?_ ?_ j <;> simp
        right_inv := fun ⟨_, _⟩ ↦ by ext <;> simp }
    exact ((hf.mul_of_nonneg (summable_pi_prod_of_nonneg hf0 hf d) hf0
      (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ hf0 _)).comp_injective e.injective).congr
      fun a ↦ by simp [e, Fin.prod_univ_succ]

private lemma summable_inv_eig_pow (n : ℕ) [NeZero n] {N' : ℕ} (hn : n < N') :
    Summable fun a : Fin n → ℕ ↦ (((8 * (∑ j : Fin n, a j) + 4 * n : ℕ) : ℝ) ^ N')⁻¹ := by
  let p : ℝ := (N' : ℝ) / (n : ℝ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hp : 1 < p := by rwa [one_lt_div hn_pos, Nat.cast_lt]
  have hf : Summable fun m : ℕ ↦ (((m : ℝ) + 1) ^ p)⁻¹ := by
    have h := Real.summable_one_div_nat_rpow.mpr hp
    rw [← summable_nat_add_iff (f := fun m : ℕ ↦ 1 / (m : ℝ) ^ p) 1] at h
    exact h.congr fun m ↦ by simp [one_div]
  refine (summable_pi_prod_of_nonneg (fun _ ↦ by positivity) hf n).of_nonneg_of_le
    (fun _ ↦ by positivity) fun a ↦ ?_
  rw [Finset.prod_inv_distrib]
  set E : ℝ := ((8 * (∑ j : Fin n, a j) + 4 * n : ℕ) : ℝ)
  have hE_pos : 0 < E := Nat.cast_pos.mpr (by have := NeZero.pos n; omega)
  have hE_eq : E = ∑ j : Fin n, (8 * (a j : ℝ) + 4) := by
    simp only [E, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.mul_sum]; ring
  have hterm : ∀ j : Fin n, ((a j : ℝ) + 1) ^ p ≤ E ^ p := fun j ↦
    Real.rpow_le_rpow (by positivity) (by
      have hle := Finset.single_le_sum (f := fun j : Fin n ↦ 8 * (a j : ℝ) + 4)
        (fun _ _ ↦ by positivity) (Finset.mem_univ j)
      rw [← hE_eq] at hle; linarith [Nat.cast_nonneg (α := ℝ) (a j)]) (by positivity)
  have hprod_le : ∏ j : Fin n, ((a j : ℝ) + 1) ^ p ≤ E ^ N' := by
    calc ∏ j : Fin n, ((a j : ℝ) + 1) ^ p
        ≤ ∏ _ : Fin n, E ^ p := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ hterm j
      _ = E ^ (p * n) := by simp [← Real.rpow_natCast, ← Real.rpow_mul hE_pos.le]
      _ = E ^ N' := by
        rw [show p * (n : ℝ) = (N' : ℝ) by dsimp only [p]; field_simp [hn_pos.ne'],
          Real.rpow_natCast]
  exact inv_anti₀ (Finset.prod_pos fun _ _ ↦ by positivity) hprod_le

private def invHalfCoeff (n N' : ℕ) (a : Fin n → ℕ) : ℝ :=
  if n < N' then (Real.sqrt (((8 * (∑ j : Fin n, a j) + 4 * n : ℕ) : ℝ) ^ N'))⁻¹ else 0

private lemma memℓp_invHalfCol (n : ℕ) [NeZero n] (N' : ℕ) :
    Memℓp (fun a : Fin n → ℕ ↦ (invHalfCoeff n N' a : ℂ) • hermitePiBasis n a) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, Complex.norm_real,
    (hermitePiBasis n).orthonormal.norm_eq_one, mul_one, Real.norm_eq_abs, sq_abs]
  by_cases hn : n < N'
  · exact (summable_inv_eig_pow n hn).congr fun a ↦ by
      simp only [invHalfCoeff, hn, ↓reduceIte, inv_pow]
      rw [Real.sq_sqrt (pow_nonneg (Nat.cast_nonneg _) _)]
  · simp [invHalfCoeff, hn, summable_zero]

private def invLaplacianHalfOp (n : ℕ) [NeZero n] (N' : ℕ) :
    SchrodingerHilbert n →L[ℂ] SchrodingerHilbert n :=
  (hermitePiBasis n).columnOperator ⟨_, memℓp_invHalfCol n N'⟩

private lemma isHilbertSchmidt_invLaplacianHalfOp (n : ℕ) [NeZero n] (N' : ℕ) :
    (invLaplacianHalfOp n N').IsHilbertSchmidt := by
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ (hermitePiBasis n),
    invLaplacianHalfOp, HilbertBasis.hilbertSchmidtEnergy_columnOperator]
  exact ENNReal.pow_ne_top eNorm_ne_top

/-- Trace-class inverse of `π_s((-Δ_H)^{N'})` on `SchrodingerHilbert n` for `n < N'`
(`L211–213`). -/
def invLaplacianPowOp (n : ℕ) [NeZero n] (_s : ℝ) (N' : ℕ) :
    SchrodingerHilbert n →L[ℂ] SchrodingerHilbert n :=
  (invLaplacianHalfOp n N').comp (invLaplacianHalfOp n N')

theorem invLaplacianPowOp_hermitePiBasis (n : ℕ) [NeZero n] (s : ℝ) {N' : ℕ} (hn : n < N')
    (a : Fin n → ℕ) :
    invLaplacianPowOp n s N' (hermitePiBasis n a) =
      (((((8 * (∑ j : Fin n, a j) + 4 * n : ℕ) : ℝ) ^ N')⁻¹ : ℝ) : ℂ) •
        hermitePiBasis n a := by
  have h1 : invLaplacianHalfOp n N' (hermitePiBasis n a) =
      (invHalfCoeff n N' a : ℂ) • hermitePiBasis n a := by
    rw [invLaplacianHalfOp, HilbertBasis.columnOperator_apply_self]
  rw [invLaplacianPowOp, ContinuousLinearMap.comp_apply, h1, map_smul, h1, smul_smul,
    ← Complex.ofReal_mul]
  congr 2; simp only [invHalfCoeff, hn, ↓reduceIte, ← mul_inv,
    Real.mul_self_sqrt (by positivity : 0 ≤ ((8 * (∑ j : Fin n, a j) + 4 * n : ℕ) : ℝ) ^ N')]

/-- For `n < N'`, `invLaplacianPowOp n s N'` belongs to the trace-class ideal (`L211–213`). -/
theorem invLaplacianPowOp_mem_traceClass (n : ℕ) [NeZero n] (s : ℝ) (N' : ℕ) (_hn : n < N') :
    invLaplacianPowOp n s N' ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (SchrodingerHilbert n) (SchrodingerHilbert n)).finiteSubmodule :=
  (isHilbertSchmidt_invLaplacianHalfOp n N').comp_mem_traceClass
    (isHilbertSchmidt_invLaplacianHalfOp n N')

/-- Exact left-inverse identity `π_s((-Δ_H)^{N'})⁻¹ (π_s((-Δ_H)^{N'}) φ) = φ` in `L²(ℝ^n)`
for all `φ : 𝓢(EuclidRn n, ℂ)` (`L211–213`). -/
theorem invLaplacianPowOp_schrodingerSchwartzOp_Q (n : ℕ) [NeZero n]
    {s : ℝ} (hs : s ∈ ({1, -1} : Set ℝ)) {N' : ℕ} (hn : n < N') (φ : 𝓢(EuclidRn n, ℂ)) :
    invLaplacianPowOp n s N'
        ((schrodingerSchwartzOp n s ((-heisenbergLaplacian n) ^ N') φ).toLp 2) =
      φ.toLp 2 := by
  let L : 𝓢(EuclidRn n, ℂ) →L[ℂ] SchrodingerHilbert n := (invLaplacianPowOp n s N').comp
    ((SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (EuclidRn n))).comp
      (schrodingerSchwartzOp n s ((-heisenbergLaplacian n) ^ N')))
  have hexp := SchwartzMap.hasSum_hermite_expansion φ
  have h1 : HasSum (fun a : Fin n → ℕ ↦ SchwartzMap.hermiteCoeffCLM n a φ • hermitePiBasis n a)
      (invLaplacianPowOp n s N'
        ((schrodingerSchwartzOp n s ((-heisenbergLaplacian n) ^ N') φ).toLp 2)) := by
    have h1' := L.hasSum hexp
    dsimp only [L, ContinuousLinearMap.comp_apply] at h1'; rw [SchwartzMap.toLpCLM_apply] at h1'
    refine h1'.congr_fun fun a ↦ ?_
    rw [map_smul, map_smul, map_smul]; congr 1
    rw [SchwartzMap.toLpCLM_apply, ← hermitePiSchwartz_def n a,
      schrodingerSchwartzOp_pow_neg_heisenbergLaplacian_hermite n hs N' a, schwartz_toLp_smul,
      map_smul, ← hermitePiBasis_eq_toLp n a, invLaplacianPowOp_hermitePiBasis n s hn a, smul_smul]
    have hne : ((8 * (∑ j : Fin n, a j) + 4 * n : ℕ) : ℂ) ^ N' ≠ 0 :=
      pow_ne_zero N' (Nat.cast_ne_zero.mpr (by have := NeZero.pos n; omega))
    rw [show ((((((8 * (∑ j : Fin n, a j) + 4 * n : ℕ) : ℝ) ^ N')⁻¹ : ℝ) : ℂ)) =
        (((8 * (∑ j : Fin n, a j) + 4 * n : ℕ) : ℂ) ^ N')⁻¹ by push_cast; rfl,
      mul_inv_cancel₀ hne, one_smul]
  have h2 : HasSum (fun a : Fin n → ℕ ↦ SchwartzMap.hermiteCoeffCLM n a φ • hermitePiBasis n a)
      (φ.toLp 2) := by
    have h2' := (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (EuclidRn n))).hasSum hexp
    rw [SchwartzMap.toLpCLM_apply] at h2'
    exact h2'.congr_fun fun a ↦ by
      rw [map_smul, SchwartzMap.toLpCLM_apply, ← hermitePiSchwartz_def, ← hermitePiBasis_eq_toLp]
  exact h1.unique h2

end HermiteAndTraceClass

end Papers.arxiv_2512_11806

end
