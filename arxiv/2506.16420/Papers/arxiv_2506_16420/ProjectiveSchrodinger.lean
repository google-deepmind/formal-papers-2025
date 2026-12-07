module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Grazioli, Yukuan Hu, Eric Cancès,
   "Critical point search and linear response theory for computing electronic excitation
   energies of molecular systems. Part I: General framework, application to Hartree-Fock and
   DFT", arXiv:2506.16420 (v2), https://arxiv.org/abs/2506.16420, DOI:
   https://doi.org/10.1063/5.0302841. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import TauCeti.LinearAlgebra.Projectivization.HermitianProjector
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Projective Pure States and Schrödinger–Liouville Equivalence (Section 3.3a)

Formalization under standard Lean axioms of rank-one Hermitian projectors `ψ ψ*`, the canonical
bijection with complex projective space `ℙ ℂ (EuclideanSpace ℂ (Fin n))`, the linear FCI energy
functional and Rayleigh quotient, and the equivalence between the time-dependent Schrödinger
equation (in normalized and unnormalized gauges) and the quantum Liouville equation
`dΓ/dt = -i [H, Γ]` (`arXiv:2506.16420v2`, Section 3.3, lines 551–578).

## Main declarations

* `rankOneProjector`, `exists_unitVec_eq_rankOneProjector`, `rankOneProjector_eq_iff_exists_phase`,
  `projectivizationEquivRankOneProjector`.
* `fciEnergy`, `fciEnergy_rankOneProjector`, `fciEnergy_rankOneProjector_unnormalized`.
* `norm_eq_one_of_schrodinger`, `unnormalized_schrodinger_to_liouville`,
  `schrodinger_to_liouville`, `liouville_to_schrodinger`.

## Source correspondence

* `LR_Kahler_v2.tex` (`arXiv:2506.16420v2`), Section 3.3
  (`\label{subsec:linear_functionals}`, lines 551–578).

## Formalization Notes

None.
-/
@[expose] public section
noncomputable section
open Matrix
open scoped ComplexOrder InnerProductSpace Matrix.Norms.Frobenius
namespace Papers.arxiv_2506_16420
section RankOneProjector

variable {n : ℕ}

/-- Rank-one Hermitian projector `ψ ψ*` associated with `ψ : EuclideanSpace ℂ (Fin n)`. -/
def rankOneProjector (ψ : EuclideanSpace ℂ (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ ψ i * star (ψ j)

@[simp]
theorem rankOneProjector_apply (ψ : EuclideanSpace ℂ (Fin n)) (i j : Fin n) :
    rankOneProjector ψ i j = ψ i * star (ψ j) := rfl

@[simp]
theorem rankOneProjector_zero : rankOneProjector (0 : EuclideanSpace ℂ (Fin n)) = 0 := by
  ext i j; simp

theorem rankOneProjector_smul (c : ℂ) (ψ : EuclideanSpace ℂ (Fin n)) :
    rankOneProjector (c • ψ) = (c * star c) • rankOneProjector ψ := by
  ext i j; simp [mul_assoc, mul_left_comm]

theorem rankOneProjector_unit_smul {c : ℂ} (hc : ‖c‖ = 1) (ψ : EuclideanSpace ℂ (Fin n)) :
    rankOneProjector (c • ψ) = rankOneProjector ψ := by
  have hmul : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; simp
  rw [rankOneProjector_smul, hmul, one_smul]

theorem rankOneProjector_mulVec (ψ v : EuclideanSpace ℂ (Fin n)) :
    rankOneProjector ψ *ᵥ v.ofLp = (⟪ψ, v⟫_ℂ • ψ).ofLp := by
  ext i
  simp only [mulVec, dotProduct, rankOneProjector_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, Pi.star_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem rankOneProjector_isHermitian (ψ : EuclideanSpace ℂ (Fin n)) :
    (rankOneProjector ψ).IsHermitian := by
  ext i j; simp [mul_comm]

private theorem sum_mul_star_self_eq_norm_sq (ψ : EuclideanSpace ℂ (Fin n)) :
    ∑ k : Fin n, ψ k * star (ψ k) = (‖ψ‖ ^ 2 : ℂ) := by
  have h1 : (∑ k : Fin n, ψ k * star (ψ k)) = ⟪ψ, ψ⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; rfl
  rw [h1, inner_self_eq_norm_sq_to_K]; simp

theorem rankOneProjector_mul_self {ψ : EuclideanSpace ℂ (Fin n)} (hψ : ‖ψ‖ = 1) :
    rankOneProjector ψ * rankOneProjector ψ = rankOneProjector ψ := by
  ext i j
  simp only [Matrix.mul_apply, rankOneProjector_apply]
  calc
    ∑ k : Fin n, (ψ i * star (ψ k)) * (ψ k * star (ψ j))
      = ψ i * (∑ k : Fin n, ψ k * star (ψ k)) * star (ψ j) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ψ i * star (ψ j) := by rw [sum_mul_star_self_eq_norm_sq, hψ]; norm_num

theorem rankOneProjector_trace {ψ : EuclideanSpace ℂ (Fin n)} (hψ : ‖ψ‖ = 1) :
    (rankOneProjector ψ).trace = 1 := by
  change ∑ k : Fin n, ψ k * star (ψ k) = 1
  rw [sum_mul_star_self_eq_norm_sq, hψ]
  norm_num

theorem rankOneProjector_mem_hermitianProjectorLocus {ψ : EuclideanSpace ℂ (Fin n)}
    (hψ : ‖ψ‖ = 1) :
    rankOneProjector ψ ∈ TauCeti.hermitianProjectorLocus (Fin n) ℂ :=
  TauCeti.mem_hermitianProjectorLocus.mpr
    ⟨⟨rankOneProjector_mul_self hψ, rankOneProjector_isHermitian ψ⟩, rankOneProjector_trace hψ⟩

private theorem rankOneProjector_eq_tauCeti {ψ : EuclideanSpace ℂ (Fin n)} (hψ : ψ ≠ 0) :
    rankOneProjector (‖ψ‖⁻¹ • ψ) = TauCeti.rankOneHermitianProjector ψ.ofLp := by
  have hnorm : ‖ψ‖ ≠ 0 := norm_ne_zero_iff.mpr hψ
  have hdot : star ψ.ofLp ⬝ᵥ ψ.ofLp = (‖ψ‖ ^ 2 : ℂ) := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K]
    simp
  ext i j
  simp only [rankOneProjector_apply, PiLp.smul_apply, TauCeti.rankOneHermitianProjector_apply,
    hdot, Complex.real_smul]
  rw [star_mul', Complex.star_def, Complex.conj_ofReal]
  push_cast
  field_simp

/-- Every Hermitian idempotent matrix of trace `1` is `ψ ψ*` for a unit vector `ψ`. -/
theorem exists_unitVec_eq_rankOneProjector {Γ : Matrix (Fin n) (Fin n) ℂ}
    (hH : Γ.IsHermitian) (hIdem : Γ * Γ = Γ) (hTr : Γ.trace = 1) :
    ∃ ψ : EuclideanSpace ℂ (Fin n), ‖ψ‖ = 1 ∧ Γ = rankOneProjector ψ := by
  obtain ⟨x, hx, rfl⟩ := TauCeti.exists_rankOneHermitianProjector_eq_of_mem_hermitianProjectorLocus
    (TauCeti.mem_hermitianProjectorLocus.mpr ⟨⟨hIdem, hH⟩, hTr⟩)
  let v : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 x
  have hv : v ≠ 0 := fun h ↦ hx (congrArg WithLp.ofLp h)
  exact ⟨‖v‖⁻¹ • v, norm_smul_inv_norm hv, (rankOneProjector_eq_tauCeti hv).symm⟩

/-- Two unit vectors define the same rank-one projector iff they differ by a phase `e^{iθ}`. -/
theorem rankOneProjector_eq_iff_exists_phase {ψ₁ ψ₂ : EuclideanSpace ℂ (Fin n)}
    (h₁ : ‖ψ₁‖ = 1) (h₂ : ‖ψ₂‖ = 1) :
    rankOneProjector ψ₁ = rankOneProjector ψ₂ ↔
      ∃ θ : ℝ, Complex.exp (Complex.I * θ) • ψ₁ = ψ₂ := by
  constructor
  · intro h
    have hmv : rankOneProjector ψ₁ *ᵥ ψ₂.ofLp = rankOneProjector ψ₂ *ᵥ ψ₂.ofLp := by rw [h]
    rw [rankOneProjector_mulVec, rankOneProjector_mulVec, inner_self_eq_norm_sq_to_K, h₂] at hmv
    norm_num at hmv
    have hsmul : ⟪ψ₁, ψ₂⟫_ℂ • ψ₁ = ψ₂ := WithLp.ofLp_injective 2 hmv
    have hc : ‖⟪ψ₁, ψ₂⟫_ℂ‖ = 1 := by
      have hn := congrArg norm hsmul
      rwa [norm_smul, h₁, mul_one, h₂] at hn
    refine ⟨Complex.arg ⟪ψ₁, ψ₂⟫_ℂ, ?_⟩
    have hexp : Complex.exp (Complex.I * Complex.arg ⟪ψ₁, ψ₂⟫_ℂ) = ⟪ψ₁, ψ₂⟫_ℂ := by
      have hpolar := Complex.norm_mul_exp_arg_mul_I ⟪ψ₁, ψ₂⟫_ℂ
      rwa [hc, Complex.ofReal_one, one_mul, mul_comm] at hpolar
    rwa [hexp]
  · rintro ⟨θ, rfl⟩
    exact (rankOneProjector_unit_smul (by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]) ψ₁).symm

/-- Canonical bijection between `ℙ ℂ (EuclideanSpace ℂ (Fin n))` and rank-one Hermitian
projection matrices `{ Γ // Γ.IsHermitian ∧ Γ * Γ = Γ ∧ Γ.trace = 1 }`. -/
def projectivizationEquivRankOneProjector (n : ℕ) :
    Projectivization ℂ (EuclideanSpace ℂ (Fin n)) ≃
      { Γ : Matrix (Fin n) (Fin n) ℂ // Γ.IsHermitian ∧ Γ * Γ = Γ ∧ Γ.trace = 1 } :=
  let eLin : EuclideanSpace ℂ (Fin n) ≃ₗ[ℂ] (Fin n → ℂ) := WithLp.linearEquiv 2 ℂ (Fin n → ℂ)
  let eProj : Projectivization ℂ (EuclideanSpace ℂ (Fin n)) ≃ Projectivization ℂ (Fin n → ℂ) :=
    { toFun := Projectivization.map eLin.toLinearMap eLin.injective
      invFun := Projectivization.map eLin.symm.toLinearMap eLin.symm.injective
      left_inv := fun p ↦ by induction p using Projectivization.ind with
        | h x hx => simp [Projectivization.map_mk]
      right_inv := fun p ↦ by induction p using Projectivization.ind with
        | h x hx => simp [Projectivization.map_mk] }
  let eLoc : Projectivization ℂ (Fin n → ℂ) ≃ TauCeti.hermitianProjectorLocus (Fin n) ℂ :=
    Equiv.ofBijective
      (fun p ↦ ⟨Projectivization.hermitianProjector p,
        Projectivization.hermitianProjector_mem_hermitianProjectorLocus p⟩)
      ⟨fun p q h ↦ Projectivization.hermitianProjector_injective (Subtype.ext_iff.mp h),
        fun ⟨_, hA⟩ ↦ by
          obtain ⟨p, hp⟩ := Projectivization.range_hermitianProjector.symm.subset hA
          exact ⟨p, Subtype.ext hp⟩⟩
  let eSub : TauCeti.hermitianProjectorLocus (Fin n) ℂ ≃
      { Γ : Matrix (Fin n) (Fin n) ℂ // Γ.IsHermitian ∧ Γ * Γ = Γ ∧ Γ.trace = 1 } :=
    Equiv.subtypeEquivRight fun Γ ↦ by
      rw [TauCeti.mem_hermitianProjectorLocus, isStarProjection_iff, IsIdempotentElem,
        isSelfAdjoint_iff]
      have hH : Γ.IsHermitian ↔ star Γ = Γ := Iff.rfl
      rw [hH]
      tauto
  eProj.trans (eLoc.trans eSub)

@[simp]
theorem projectivizationEquivRankOneProjector_mk (ψ : EuclideanSpace ℂ (Fin n)) (hψ : ψ ≠ 0) :
    (projectivizationEquivRankOneProjector n (Projectivization.mk ℂ ψ hψ)).1 =
      rankOneProjector (‖ψ‖⁻¹ • ψ) := by
  change Projectivization.hermitianProjector
      (Projectivization.map (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).toLinearMap
        (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).injective (Projectivization.mk ℂ ψ hψ)) =
    rankOneProjector (‖ψ‖⁻¹ • ψ)
  rw [Projectivization.map_mk]
  exact (Projectivization.hermitianProjector_mk _ _).trans (rankOneProjector_eq_tauCeti hψ).symm

/-- Linear FCI energy functional `E(Γ) = Re Tr(H Γ)`. -/
def fciEnergy {n : ℕ} (H Γ : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  RCLike.re (H * Γ).trace

theorem fciEnergy_def {n : ℕ} (H Γ : Matrix (Fin n) (Fin n) ℂ) :
    fciEnergy H Γ = RCLike.re (H * Γ).trace := rfl

private theorem toEuclideanLin_apply' (M : Matrix (Fin n) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    Matrix.toEuclideanLin M v i = (M *ᵥ v.ofLp) i := rfl

/-- Expectation value `Tr(H ψ ψ*) = Re ⟨ψ, H ψ⟩` for any state vector `ψ`. -/
theorem fciEnergy_rankOneProjector (H : Matrix (Fin n) (Fin n) ℂ)
    (ψ : EuclideanSpace ℂ (Fin n)) :
    fciEnergy H (rankOneProjector ψ) = RCLike.re ⟪ψ, Matrix.toEuclideanLin H ψ⟫_ℂ := by
  rw [fciEnergy_def]
  congr 1
  simp only [toEuclideanLin_apply', mulVec, dotProduct, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, rankOneProjector_apply, EuclideanSpace.inner_eq_star_dotProduct,
    Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem real_smul_coe (a : ℝ) (v : EuclideanSpace ℂ (Fin n)) :
    a • v = (a : ℂ) • v := by
  ext i; simp [Complex.real_smul]

/-- Expectation value `Tr(H Γ) = Re ⟨ψ̃, H ψ̃⟩ / ‖ψ̃‖²` for an unnormalized vector `ψ̃ ≠ 0`. -/
theorem fciEnergy_rankOneProjector_unnormalized (H : Matrix (Fin n) (Fin n) ℂ)
    {ψ : EuclideanSpace ℂ (Fin n)} (hψ : ψ ≠ 0) :
    fciEnergy H (rankOneProjector (‖ψ‖⁻¹ • ψ)) =
      RCLike.re ⟪ψ, Matrix.toEuclideanLin H ψ⟫_ℂ / ‖ψ‖ ^ 2 := by
  have hre : ∀ (r : ℝ) (z : ℂ), RCLike.re ((r : ℂ) * z) = r * RCLike.re z :=
    fun r z ↦ by simp
  rw [real_smul_coe, fciEnergy_rankOneProjector H _, map_smul, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, hre, hre]
  have hn : ‖ψ‖ ≠ 0 := norm_ne_zero_iff.mpr hψ
  field_simp

end RankOneProjector

/-! ### Time-Dependent Schrödinger / Liouville Equivalence -/

section Dynamics

variable {n : ℕ}

private theorem hasDerivAt_euclideanCoord {ψ : ℝ → EuclideanSpace ℂ (Fin n)}
    (hψ : Differentiable ℝ ψ) (t : ℝ) (i : Fin n) :
    HasDerivAt (fun s ↦ ψ s i) (deriv ψ t i) t :=
  ((PiLp.proj 2 (fun _ : Fin n ↦ ℂ) i :
    EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (hψ t).hasDerivAt

private theorem hasDerivAt_matrix_of_entries {F : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {G : Matrix (Fin n) (Fin n) ℂ} {t : ℝ}
    (hF : ∀ i j, HasDerivAt (fun s ↦ F s i j) (G i j) t) :
    HasDerivAt F G t := by
  have hsum : F = fun s ↦ ∑ i : Fin n, ∑ j : Fin n, F s i j • Matrix.single i j (1 : ℂ) := by
    ext s i j; simp [Matrix.sum_apply, Matrix.single_apply, ite_and, eq_comm]
  have hG : G = ∑ i : Fin n, ∑ j : Fin n, G i j • Matrix.single i j (1 : ℂ) := by
    ext i j; simp [Matrix.sum_apply, Matrix.single_apply, ite_and, eq_comm]
  rw [hsum, hG]
  exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
    (hF i j).smul_const (Matrix.single i j (1 : ℂ))

/-- Norm conservation along the time-dependent Schrödinger equation with real gauge `β(t)`. -/
theorem norm_eq_one_of_schrodinger {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    {ψ : ℝ → EuclideanSpace ℂ (Fin n)} (hψ : Differentiable ℝ ψ) (h0 : ‖ψ 0‖ = 1)
    {β : ℝ → ℝ}
    (hEq : ∀ t, Complex.I • deriv ψ t = Matrix.toEuclideanLin H (ψ t) - (β t : ℂ) • ψ t) :
    ∀ t, ‖ψ t‖ = 1 := by
  let f : ℝ → ℝ := fun t ↦ ∑ i : Fin n, (ψ t i * star (ψ t i)).re
  have hf_eq : ∀ t, f t = ‖ψ t‖ ^ 2 := fun t ↦ by
    have h := congrArg Complex.re (sum_mul_star_self_eq_norm_sq (ψ t))
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at h
    dsimp only [f]
    change (∑ i : Fin n, Complex.reCLM (ψ t i * star (ψ t i))) = ‖ψ t‖ ^ 2
    rw [← map_sum Complex.reCLM]
    exact h
  have hf_deriv : ∀ t, HasDerivAt f 0 t := by
    intro t
    have hderiv_psi : deriv ψ t =
        (-Complex.I) • (Matrix.toEuclideanLin H (ψ t) - (β t : ℂ) • ψ t) := by
      simpa [smul_smul] using congrArg (fun v : EuclideanSpace ℂ (Fin n) ↦ (-Complex.I) • v) (hEq t)
    have hd_coord : ∀ i : Fin n,
        HasDerivAt (fun s ↦ (ψ s i * star (ψ s i)).re)
          ((deriv ψ t i * star (ψ t i) + ψ t i * star (deriv ψ t i)).re) t :=
      fun i ↦ Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_euclideanCoord hψ t i).mul (hasDerivAt_euclideanCoord hψ t i).star)
    convert HasDerivAt.fun_sum fun i _ ↦ hd_coord i
    have hcomm : ∑ i : Fin n, (deriv ψ t i * star (ψ t i) + ψ t i * star (deriv ψ t i)).re =
        (∑ i : Fin n, deriv ψ t i * star (ψ t i) +
          ∑ i : Fin n, ψ t i * star (deriv ψ t i)).re := by simp [Finset.sum_add_distrib]
    have hconj : ∑ i : Fin n, ψ t i * star (deriv ψ t i) =
        star (∑ i : Fin n, deriv ψ t i * star (ψ t i)) := by simp [star_sum, mul_comm]
    have hinner : ∑ i : Fin n, deriv ψ t i * star (ψ t i) =
        (-Complex.I) * (⟪ψ t, Matrix.toEuclideanLin H (ψ t)⟫_ℂ - (β t : ℂ) * ‖ψ t‖ ^ 2) := by
      rw [hderiv_psi, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        ← sum_mul_star_self_eq_norm_sq (ψ t)]
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Pi.star_apply, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have him : (⟪ψ t, Matrix.toEuclideanLin H (ψ t)⟫_ℂ).im = 0 := by
      have hsym := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH) (ψ t) (ψ t)
      exact Complex.conj_eq_iff_im.mp
        ((inner_conj_symm (Matrix.toEuclideanLin H (ψ t)) (ψ t)).trans hsym)
    rw [hcomm, hconj, hinner, ← Complex.ofReal_pow, Complex.star_def, Complex.add_conj,
      Complex.ofReal_re]
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, him]
    ring
  have hf_const := is_const_of_deriv_eq_zero (fun s ↦ (hf_deriv s).differentiableAt)
    (fun s ↦ (hf_deriv s).deriv)
  intro t
  have hsq : ‖ψ t‖ ^ 2 = 1 := by rw [← hf_eq t, hf_const t 0, hf_eq 0, h0, one_pow]
  nlinarith [norm_nonneg (ψ t)]

/-- Unnormalized gauge: if `ψ̃(t) ≠ 0` solves `i dψ̃/dt = H ψ̃(t) - μ(t) ψ̃(t)` (`μ : ℝ → ℂ`),
then `Γ(t) = (‖ψ̃(t)‖⁻¹ • ψ̃(t)) (‖ψ̃(t)‖⁻¹ • ψ̃(t))*` satisfies `dΓ/dt = -i [H, Γ]`. -/
theorem unnormalized_schrodinger_to_liouville {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    {ψ : ℝ → EuclideanSpace ℂ (Fin n)} (hψ : Differentiable ℝ ψ) (hne : ∀ t, ψ t ≠ 0)
    {μ : ℝ → ℂ}
    (hEq : ∀ t, Complex.I • deriv ψ t = Matrix.toEuclideanLin H (ψ t) - μ t • ψ t) :
    ∀ t, deriv (fun s ↦ rankOneProjector (‖ψ s‖⁻¹ • ψ s)) t =
      -Complex.I • (H * rankOneProjector (‖ψ t‖⁻¹ • ψ t) -
        rankOneProjector (‖ψ t‖⁻¹ • ψ t) * H) := by
  intro t
  let N : ℝ → ℂ := fun s ↦ ∑ k : Fin n, ψ s k * star (ψ s k)
  have hN_eq : ∀ s, N s = (‖ψ s‖ ^ 2 : ℂ) := fun s ↦ sum_mul_star_self_eq_norm_sq (ψ s)
  have hN_ne : ∀ s, N s ≠ 0 := fun s ↦ by
    rw [hN_eq]; exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne s)))
  have hP_eq : (fun s ↦ rankOneProjector (‖ψ s‖⁻¹ • ψ s)) =
      fun s ↦ (N s)⁻¹ • rankOneProjector (ψ s) := by
    ext s i j
    change ((‖ψ s‖⁻¹ : ℝ) : ℂ) * ψ s i * star (((‖ψ s‖⁻¹ : ℝ) : ℂ) * ψ s j) =
      (N s)⁻¹ * (ψ s i * star (ψ s j))
    have hinv : ((‖ψ s‖ : ℂ)⁻¹) * ((‖ψ s‖ : ℂ)⁻¹) = (N s)⁻¹ := by
      rw [hN_eq, sq, mul_inv]
    calc
      ((‖ψ s‖⁻¹ : ℝ) : ℂ) * ψ s i * star (((‖ψ s‖⁻¹ : ℝ) : ℂ) * ψ s j)
        = ((‖ψ s‖ : ℂ)⁻¹ * (‖ψ s‖ : ℂ)⁻¹) * (ψ s i * star (ψ s j)) := by
            rw [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_inv]; ring
      _ = (N s)⁻¹ * (ψ s i * star (ψ s j)) := by rw [hinv]
  rw [hP_eq]
  have hderiv_psi : deriv ψ t = (-Complex.I) • (Matrix.toEuclideanLin H (ψ t) - μ t • ψ t) := by
    simpa [smul_smul] using congrArg (fun v : EuclideanSpace ℂ (Fin n) ↦ (-Complex.I) • v) (hEq t)
  have hconjI : star (-Complex.I) = Complex.I := by
    rw [star_neg, Complex.star_def, Complex.conj_I, neg_neg]
  have hHij : ∀ p q, star (H p q) = H q p := fun p q ↦ congr_fun₂ hH.eq q p
  let dP : Matrix (Fin n) (Fin n) ℂ :=
    -Complex.I • (H * rankOneProjector (ψ t) - rankOneProjector (ψ t) * H) +
      (Complex.I * (μ t - star (μ t))) • rankOneProjector (ψ t)
  have hdP : HasDerivAt (fun s ↦ rankOneProjector (ψ s)) dP t := by
    refine hasDerivAt_matrix_of_entries fun i j ↦ ?_
    have hd_ij : HasDerivAt (fun s ↦ rankOneProjector (ψ s) i j)
        (deriv ψ t i * star (ψ t j) + ψ t i * star (deriv ψ t j)) t :=
      (hasDerivAt_euclideanCoord hψ t i).mul (hasDerivAt_euclideanCoord hψ t j).star
    convert hd_ij using 1
    have h1 : deriv ψ t i = -Complex.I * ((H *ᵥ (ψ t).ofLp) i - μ t * ψ t i) := by
      simpa [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, toEuclideanLin_apply'] using
        congrArg (fun v : EuclideanSpace ℂ (Fin n) ↦ v i) hderiv_psi
    have h2 : star (deriv ψ t j) =
        Complex.I * ((∑ k : Fin n, star (ψ t k) * H k j) - star (μ t) * star (ψ t j)) := by
      have hj : deriv ψ t j = -Complex.I * ((H *ᵥ (ψ t).ofLp) j - μ t * ψ t j) := by
        simpa [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, toEuclideanLin_apply'] using
          congrArg (fun v : EuclideanSpace ℂ (Fin n) ↦ v j) hderiv_psi
      have hsum_j : star ((H *ᵥ (ψ t).ofLp) j) = ∑ k : Fin n, star (ψ t k) * H k j := by
        simp only [mulVec, dotProduct, star_sum, star_mul']
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hHij j k, mul_comm]
      rw [hj, star_mul', hconjI, star_sub, star_mul', hsum_j]
    have h3 : (H * rankOneProjector (ψ t)) i j = (H *ᵥ (ψ t).ofLp) i * star (ψ t j) := by
      simp only [Matrix.mul_apply, rankOneProjector_apply, mulVec, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have h4 : (rankOneProjector (ψ t) * H) i j = ψ t i * ∑ k : Fin n, star (ψ t k) * H k j := by
      simp only [Matrix.mul_apply, rankOneProjector_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    dsimp only [dP]
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply,
      rankOneProjector_apply, smul_eq_mul, smul_eq_mul, h1, h2, h3, h4]
    ring
  have hdN : HasDerivAt N (Complex.I * (μ t - star (μ t)) * N t) t := by
    convert HasDerivAt.fun_sum fun k _ ↦
      (hasDerivAt_euclideanCoord hψ t k).mul (hasDerivAt_euclideanCoord hψ t k).star
    have hsym : (∑ k : Fin n, ψ t k * star ((H *ᵥ (ψ t).ofLp) k)) =
        ∑ k : Fin n, (H *ᵥ (ψ t).ofLp) k * star (ψ t k) := by
      simp only [mulVec, dotProduct, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hHij l k]; ring
    have hterm : ∀ k : Fin n,
        deriv ψ t k * star (ψ t k) + ψ t k * star (deriv ψ t k) =
          -Complex.I * ((H *ᵥ (ψ t).ofLp) k * star (ψ t k)) +
            Complex.I * (ψ t k * star ((H *ᵥ (ψ t).ofLp) k)) +
            Complex.I * (μ t - star (μ t)) * (ψ t k * star (ψ t k)) := fun k ↦ by
      have h1 : deriv ψ t k = -Complex.I * ((H *ᵥ (ψ t).ofLp) k - μ t * ψ t k) := by
        simpa [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, toEuclideanLin_apply'] using
          congrArg (fun v : EuclideanSpace ℂ (Fin n) ↦ v k) hderiv_psi
      have h2 : star (deriv ψ t k) =
          Complex.I * (star ((H *ᵥ (ψ t).ofLp) k) - star (μ t) * star (ψ t k)) := by
        rw [h1, star_mul', hconjI, star_sub, star_mul']
      rw [h2, h1]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsym]
    dsimp only [N]
    ring
  have hprod := (hdN.inv (hN_ne t)).smul hdP
  have hgoal : N⁻¹ t • dP +
      (-(Complex.I * (μ t - star (μ t)) * N t) / N t ^ 2) • rankOneProjector (ψ t) =
      -Complex.I • (H * ((N t)⁻¹ • rankOneProjector (ψ t)) -
        ((N t)⁻¹ • rankOneProjector (ψ t)) * H) := by
    have hNt := hN_ne t
    simp only [dP, Pi.inv_apply, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_add, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    field_simp
    ring
  have hPt : (N t)⁻¹ • rankOneProjector (ψ t) = rankOneProjector (‖ψ t‖⁻¹ • ψ t) :=
    (congrFun hP_eq t).symm
  rw [hPt] at hgoal
  change HasDerivAt (fun s ↦ (N s)⁻¹ • rankOneProjector (ψ s)) _ t at hprod
  rw [hgoal] at hprod
  exact hprod.deriv

/-- Forward equivalence: a solution to the normalized Schrödinger equation with real gauge `β(t)`
induces a solution `Γ(t) = ψ(t) ψ(t)*` to the quantum Liouville equation `dΓ/dt = -i [H, Γ]`. -/
theorem schrodinger_to_liouville {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    {ψ : ℝ → EuclideanSpace ℂ (Fin n)} (hψ : Differentiable ℝ ψ) (h0 : ‖ψ 0‖ = 1)
    {β : ℝ → ℝ}
    (hEq : ∀ t, Complex.I • deriv ψ t = Matrix.toEuclideanLin H (ψ t) - (β t : ℂ) • ψ t) :
    ∀ t, ‖ψ t‖ = 1 ∧
      deriv (fun s ↦ rankOneProjector (ψ s)) t =
        -Complex.I • (H * rankOneProjector (ψ t) - rankOneProjector (ψ t) * H) := by
  have hnorm := norm_eq_one_of_schrodinger hH hψ h0 hEq
  have hunnorm := unnormalized_schrodinger_to_liouville hH hψ
    (fun t ↦ norm_ne_zero_iff.mp (by simp [hnorm t])) (fun t ↦ hEq t)
  intro t
  refine ⟨hnorm t, ?_⟩
  simpa [hnorm] using hunnorm t

/-- Converse lifting: if `Γ(t)` solves `dΓ/dt = -i [H, Γ]` with `Γ(0) = ψ₀ ψ₀*` (`‖ψ₀‖ = 1`),
then `Γ(t) = ψ(t) ψ(t)*` where `ψ(t) = exp(-i t H) ψ₀` solves `i dψ/dt = H ψ(t)`. -/
theorem liouville_to_schrodinger {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    {Γ : ℝ → Matrix (Fin n) (Fin n) ℂ} (hΓ : Differentiable ℝ Γ)
    {ψ₀ : EuclideanSpace ℂ (Fin n)} (h0 : ‖ψ₀‖ = 1) (hΓ0 : Γ 0 = rankOneProjector ψ₀)
    (hEq : ∀ t, deriv Γ t = -Complex.I • (H * Γ t - Γ t * H)) :
    let ψ : ℝ → EuclideanSpace ℂ (Fin n) := fun t ↦
      Matrix.toEuclideanLin (NormedSpace.exp ((-Complex.I * t) • H)) ψ₀
    (∀ t, ‖ψ t‖ = 1) ∧
    (∀ t, Complex.I • deriv ψ t = Matrix.toEuclideanLin H (ψ t)) ∧
    (∀ t, Γ t = rankOneProjector (ψ t)) := by
  intro ψ
  let A : Matrix (Fin n) (Fin n) ℂ := (-Complex.I) • H
  let B : Matrix (Fin n) (Fin n) ℂ := Complex.I • H
  let U : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t ↦ NormedSpace.exp (t • A)
  let V : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t ↦ NormedSpace.exp (t • B)
  have hU_eq : ∀ t, U t = NormedSpace.exp ((-Complex.I * t) • H) := fun t ↦ by
    dsimp only [U, A]
    congr 1
    ext i j
    simp [Complex.real_smul]
    ring
  have hU_star : ∀ t, (U t)ᴴ = V t := fun t ↦ by
    rw [← Matrix.exp_conjTranspose]
    congr 1
    ext i j
    have hHij : star (H j i) = H i j := congr_fun₂ hH.eq i j
    simp [A, B, Complex.real_smul, conjTranspose_apply, star_mul', hHij]
  have hdU : ∀ t, HasDerivAt U (A * U t) t := fun t ↦ hasDerivAt_exp_smul_const' A t
  have hdV : ∀ t, HasDerivAt V (V t * B) t := fun t ↦ hasDerivAt_exp_smul_const B t
  have hVU : ∀ t, V t * U t = 1 := by
    have hdVU : ∀ t, HasDerivAt (fun s ↦ V s * U s) 0 t := fun t ↦ by
      have hmul := (hdV t).mul (hdU t)
      have hzero : V t * B * U t + V t * (A * U t) = 0 := by
        calc
          V t * B * U t + V t * (A * U t) = V t * (B + A) * U t := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
          _ = 0 := by
            have hBA : B + A = 0 := by simp [A, B]
            rw [hBA, Matrix.mul_zero, Matrix.zero_mul]
      rw [hzero] at hmul
      exact hmul
    have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hdVU s).differentiableAt)
      (fun s ↦ (hdVU s).deriv)
    intro t
    rw [hconst t 0]
    simp [V, U, NormedSpace.exp_zero]
  have hUV : ∀ t, U t * V t = 1 := fun t ↦ mul_eq_one_comm.mp (hVU t)
  have hpsi_eq : ∀ t, ψ t = Matrix.toEuclideanLin (U t) ψ₀ := fun t ↦ by simp only [ψ, hU_eq]
  have hdpsi : ∀ t, HasDerivAt ψ (Matrix.toEuclideanLin (A * U t) ψ₀) t := by
    intro t
    let L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] EuclideanSpace ℂ (Fin n) :=
      { toFun := fun M ↦ Matrix.toEuclideanLin M ψ₀
        map_add' := fun M₁ M₂ ↦ by ext i; simp [toEuclideanLin_apply']
        map_smul' := fun r M ↦ by
          ext i
          simp [toEuclideanLin_apply', mulVec, dotProduct, Complex.real_smul, Finset.mul_sum,
            mul_assoc] }
    have hpsi_fun : ψ = fun t ↦ L (U t) := funext hpsi_eq
    rw [hpsi_fun]
    exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hdU t)
  have hschrod : ∀ t, Complex.I • deriv ψ t = Matrix.toEuclideanLin H (ψ t) := by
    intro t
    rw [(hdpsi t).deriv, hpsi_eq t]
    ext i
    simp only [A, PiLp.smul_apply, smul_eq_mul, toEuclideanLin_apply', Matrix.smul_mul,
      Matrix.smul_apply, mulVec, dotProduct, Finset.mul_sum]
    calc
      ∑ j, Complex.I * ((-Complex.I * (H * U t) i j) * ψ₀ j)
        = ∑ j, (H * U t) i j * ψ₀ j :=
            Finset.sum_congr rfl fun j _ ↦ by
              calc
                Complex.I * ((-Complex.I * (H * U t) i j) * ψ₀ j)
                  = (Complex.I * (-Complex.I)) * (H * U t) i j * ψ₀ j := by ring
                _ = (H * U t) i j * ψ₀ j := by simp
      _ = ∑ x, ∑ y, H i x * (U t x y * ψ₀.ofLp y) := by
            simp_rw [Matrix.mul_apply, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  have hnorm_eq : ∀ t, ‖ψ t‖ = 1 :=
    norm_eq_one_of_schrodinger hH (fun t ↦ (hdpsi t).differentiableAt) (by simpa [ψ] using h0)
      (β := fun _ ↦ 0) (fun t ↦ by simp [hschrod t])
  have hGamma : ∀ t, Γ t = rankOneProjector (ψ t) := by
    let F : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t ↦ V t * Γ t * U t
    have hdF : ∀ t, HasDerivAt F 0 t := by
      intro t
      have hmul := ((hdV t).mul (hΓ t).hasDerivAt).mul (hdU t)
      have hzero : (V t * B * Γ t + V t * deriv Γ t) * U t + (V * Γ) t * (A * U t) = 0 := by
        have h1 : V t * B * Γ t = Complex.I • (V t * H * Γ t) := by
          simp [B, Matrix.mul_assoc]
        have h2 : V t * deriv Γ t =
            -(Complex.I • (V t * H * Γ t)) + Complex.I • (V t * Γ t * H) := by
          rw [hEq t, smul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
            Matrix.mul_assoc, Matrix.mul_assoc, sub_eq_add_neg, neg_smul, neg_smul, neg_neg]
        have h3 : (V * Γ) t * (A * U t) = -(Complex.I • (V t * Γ t * H * U t)) := by
          change (V t * Γ t) * ((-Complex.I • H) * U t) = _
          rw [neg_smul, Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul,
            ← Matrix.mul_assoc]
        rw [h1, h2, ← add_assoc, add_neg_cancel, zero_add, smul_mul_assoc, h3, add_neg_cancel]
      exact hzero ▸ hmul
    have hF_const := is_const_of_deriv_eq_zero (fun s ↦ (hdF s).differentiableAt)
      (fun s ↦ (hdF s).deriv)
    intro t
    have hconj : Γ t = U t * rankOneProjector ψ₀ * V t := by
      calc
        Γ t = (U t * V t) * Γ t * (U t * V t) := by rw [hUV t, one_mul, mul_one]
        _ = U t * F t * V t := by simp only [F, Matrix.mul_assoc]
        _ = U t * rankOneProjector ψ₀ * V t := by rw [hF_const t 0]; simp [F, V, U, hΓ0]
    rw [hconj, ← hU_star t, hpsi_eq t]
    ext i j
    simp only [Matrix.mul_apply, rankOneProjector_apply, toEuclideanLin_apply',
      conjTranspose_apply, mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  exact ⟨hnorm_eq, hschrod, hGamma⟩

end Dynamics
end Papers.arxiv_2506_16420
