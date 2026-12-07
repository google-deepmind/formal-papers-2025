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
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2506_16420.GrassmannDynamics
public import Papers.arxiv_2506_16420.ProjectiveSchrodinger
public import Papers.arxiv_2506_16420.WilliamsonNormalForm
import Mathlib.Data.Fintype.Sort
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Steady States, Global Minimizers, and CP-FCI = LR-FCI Equivalence (Section 3.3b)

Formalization under standard Lean axioms of the FCI steady-state characterization, absence of
spurious local minima on complex projective space, ground-state nondegeneracy (`E₀ < E₁`),
linearized FCI dynamics `dΨ/dt = -i (H|_{ψ_⋆^⊥} - E₀) Ψ`, and exact equality of CP-FCI and
LR-FCI excitation energies `ω_k^{CP-FCI} = ω_k^{LR-FCI} = E_k - E₀` (`arXiv:2506.16420v2`,
Section 3.3, lines 579–602).

## Main declarations

* `steadyState_rankOneProjector_iff`, `orderedEigenbasis`, `orderedEigenvalue`,
  `orderedEigenvector`, `fciEnergy_ge_groundState`, `fciEnergy_groundState_eq`,
  `fciEnergy_eq_groundState_iff`, `localMinimizer_fciEnergy_is_global`,
  `groundState_nondegenerate_iff`.
* `cpFCIExcitationEnergy`, `rankOneGrassmannProjector`, `fciPerpHamiltonian`,
  `fci_linear_response_equiv`, `fciBasisU`, `fciHessianMatrix`, `omega_CP_FCI_eq_omega_LR_FCI`.

## Source correspondence

* `LR_Kahler_v2.tex` (`arXiv:2506.16420v2`), Section 3.3
  (`\label{subsec:linear_functionals}`, lines 579–602).

## Formalization Notes

None.
-/
@[expose] public section
noncomputable section
open Matrix
open scoped ComplexOrder InnerProductSpace Matrix.Norms.Frobenius
namespace Papers.arxiv_2506_16420
private theorem toEuclideanLin_apply' {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    Matrix.toEuclideanLin M v i = (M *ᵥ v.ofLp) i := rfl
private theorem real_smul_coe {n : ℕ} (a : ℝ) (v : EuclideanSpace ℂ (Fin n)) :
    a • v = (a : ℂ) • v := by ext i; simp [Complex.real_smul]
section SteadyStateAndLR

variable {n : ℕ}

/-- Steady-state equivalence: `[H, ψ ψ*] = 0` iff `ψ` is an eigenvector of `H` with real
eigenvalue `E`. -/
theorem steadyState_rankOneProjector_iff {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    {ψ : EuclideanSpace ℂ (Fin n)} (hψ : ‖ψ‖ = 1) :
    H * rankOneProjector ψ = rankOneProjector ψ * H ↔
      ∃ E : ℝ, Matrix.toEuclideanLin H ψ = (E : ℂ) • ψ := by
  constructor
  · intro hcomm
    have hmv : (H * rankOneProjector ψ) *ᵥ ψ.ofLp = (rankOneProjector ψ * H) *ᵥ ψ.ofLp := by
      rw [hcomm]
    rw [← mulVec_mulVec, ← mulVec_mulVec, rankOneProjector_mulVec, inner_self_eq_norm_sq_to_K, hψ,
      rankOneProjector_mulVec] at hmv
    norm_num at hmv
    have hE_im : (⟪ψ, Matrix.toEuclideanLin H ψ⟫_ℂ).im = 0 := by
      have hsym := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH) ψ ψ
      exact Complex.conj_eq_iff_im.mp
        ((inner_conj_symm (Matrix.toEuclideanLin H ψ) ψ).trans hsym)
    have hE : ⟪ψ, Matrix.toEuclideanLin H ψ⟫_ℂ = ((⟪ψ, Matrix.toEuclideanLin H ψ⟫_ℂ).re : ℂ) :=
      Complex.ext rfl hE_im
    have hlin_eq : Matrix.toEuclideanLin H ψ = WithLp.toLp 2 (H *ᵥ ψ.ofLp) := by ext i; rfl
    refine ⟨(⟪ψ, Matrix.toEuclideanLin H ψ⟫_ℂ).re, ?_⟩
    conv_lhs => rw [hlin_eq, hmv, ← hlin_eq, hE]
    ext i; rfl
  · rintro ⟨E, hE⟩
    ext i j
    have hcol : ∀ k, (H *ᵥ ψ.ofLp) k = (E : ℂ) * ψ k := fun k ↦ by
      simpa [toEuclideanLin_apply'] using congrArg (fun v : EuclideanSpace ℂ (Fin n) ↦ v k) hE
    have hrow : (∑ l, rankOneProjector ψ i l * H l j) = (E : ℂ) * ψ i * star (ψ j) := by
      simp only [rankOneProjector_apply]
      have hHj : ∀ l, H l j = star (H j l) := fun l ↦ (congr_fun₂ hH.eq l j).symm
      calc
        ∑ l, ψ i * star (ψ l) * H l j
          = ψ i * star (∑ l, H j l * ψ l) := by
              simp_rw [hHj, star_sum, star_mul', Finset.mul_sum]
              exact Finset.sum_congr rfl fun l _ ↦ by ring
        _ = ψ i * star ((H *ᵥ ψ.ofLp) j) := rfl
        _ = ψ i * star ((E : ℂ) * ψ j) := by rw [hcol j]
        _ = (E : ℂ) * ψ i * star (ψ j) := by
              rw [star_mul', Complex.star_def, Complex.conj_ofReal]; ring
    simp only [Matrix.mul_apply, rankOneProjector_apply]
    calc
      ∑ k, H i k * (ψ k * star (ψ j))
        = (∑ k, H i k * ψ k) * star (ψ j) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (H *ᵥ ψ.ofLp) i * star (ψ j) := rfl
      _ = (E : ℂ) * ψ i * star (ψ j) := by rw [hcol i]
      _ = ∑ k, ψ i * star (ψ k) * H k j := hrow.symm

/-- Orthonormal eigenbasis of a Hermitian matrix ordered by nondecreasing eigenvalues. -/
noncomputable def orderedEigenbasis {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) :=
  ((isSymmetric_toEuclideanLin_iff.mpr hH).eigenvectorBasis finrank_euclideanSpace).reindex
    ((finCongr (Fintype.card_fin n)).trans Fin.revPerm)

/-- Eigenvalues of a Hermitian matrix ordered in nondecreasing order `E₀ ≤ E₁ ≤ ... ≤ E_{n-1}`. -/
def orderedEigenvalue {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) (k : Fin n) : ℝ :=
  hH.eigenvalues₀ (k.rev.cast (Fintype.card_fin n).symm)

theorem orderedEigenvalue_monotone {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) :
    Monotone (orderedEigenvalue hH) :=
  fun _ _ hij ↦ hH.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)

/-- Orthonormal eigenvectors corresponding to `orderedEigenvalue hH`. -/
def orderedEigenvector {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (k : Fin n) : EuclideanSpace ℂ (Fin n) :=
  orderedEigenbasis hH k

theorem orderedEigenvector_orthonormal {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) :
    Orthonormal ℂ (orderedEigenvector hH) :=
  (orderedEigenbasis hH).orthonormal

theorem toEuclideanLin_orderedEigenvector {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (k : Fin n) :
    Matrix.toEuclideanLin H (orderedEigenvector hH k) =
      (orderedEigenvalue hH k : ℂ) • orderedEigenvector hH k := by
  rw [orderedEigenvector, orderedEigenbasis, OrthonormalBasis.reindex_apply]
  simp [orderedEigenvalue, Matrix.IsHermitian.eigenvalues₀]

theorem mulVec_orderedEigenvector {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (k : Fin n) :
    H *ᵥ (orderedEigenvector hH k).ofLp =
      (orderedEigenvalue hH k : ℂ) • (orderedEigenvector hH k).ofLp :=
  congrArg WithLp.ofLp (toEuclideanLin_orderedEigenvector hH k)

private theorem spectral_rayleigh_expansion {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (ψ : EuclideanSpace ℂ (Fin n)) :
    RCLike.re ⟪ψ, Matrix.toEuclideanLin H ψ⟫_ℂ =
      ∑ k : Fin n, orderedEigenvalue hH k * ‖⟪orderedEigenvector hH k, ψ⟫_ℂ‖ ^ 2 := by
  let b := orderedEigenbasis hH
  have hexp : ψ = ∑ k : Fin n, ⟪orderedEigenvector hH k, ψ⟫_ℂ • orderedEigenvector hH k := by
    simpa [b, orderedEigenvector, OrthonormalBasis.repr_apply_apply] using (b.sum_repr ψ).symm
  conv_lhs => rw [hexp]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    toEuclideanLin_orderedEigenvector]
  have horth : ∀ j k : Fin n,
      ⟪orderedEigenvector hH j, orderedEigenvector hH k⟫_ℂ = if j = k then 1 else 0 :=
    orthonormal_iff_ite.mp (orderedEigenvector_orthonormal hH)
  simp only [horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmul : starRingEnd ℂ ⟪orderedEigenvector hH k, ψ⟫_ℂ * ⟪orderedEigenvector hH k, ψ⟫_ℂ =
      (‖⟪orderedEigenvector hH k, ψ⟫_ℂ‖ ^ 2 : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  calc
    RCLike.re (⟪orderedEigenvector hH k, ψ⟫_ℂ *
        ((orderedEigenvalue hH k : ℂ) * starRingEnd ℂ ⟪orderedEigenvector hH k, ψ⟫_ℂ))
      = ((starRingEnd ℂ ⟪orderedEigenvector hH k, ψ⟫_ℂ * ⟪orderedEigenvector hH k, ψ⟫_ℂ) *
          (orderedEigenvalue hH k : ℂ)).re := by
          change (⟪orderedEigenvector hH k, ψ⟫_ℂ *
            ((orderedEigenvalue hH k : ℂ) * starRingEnd ℂ ⟪orderedEigenvector hH k, ψ⟫_ℂ)).re = _
          ring_nf
    _ = orderedEigenvalue hH k * ‖⟪orderedEigenvector hH k, ψ⟫_ℂ‖ ^ 2 := by
          rw [hmul, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]

private theorem spectral_norm_sq_expansion {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (ψ : EuclideanSpace ℂ (Fin n)) :
    ‖ψ‖ ^ 2 = ∑ k : Fin n, ‖⟪orderedEigenvector hH k, ψ⟫_ℂ‖ ^ 2 := by
  let b := orderedEigenbasis hH
  simpa [b, orderedEigenvector, OrthonormalBasis.repr_apply_apply] using
    (b.sum_sq_norm_inner_right ψ).symm

/-- Variational lower bound: `E₀ ≤ Tr(H Γ)` for every rank-one Hermitian projector `Γ`. -/
theorem fciEnergy_ge_groundState {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (hn : 0 < n) {Γ : Matrix (Fin n) (Fin n) ℂ}
    (hΓ : Γ.IsHermitian) (hIdem : Γ * Γ = Γ) (hTr : Γ.trace = 1) :
    orderedEigenvalue hH ⟨0, hn⟩ ≤ fciEnergy H Γ := by
  obtain ⟨ψ, hψ, rfl⟩ := exists_unitVec_eq_rankOneProjector hΓ hIdem hTr
  rw [fciEnergy_rankOneProjector H ψ, spectral_rayleigh_expansion hH ψ]
  have h1 : (∑ k : Fin n, ‖⟪orderedEigenvector hH k, ψ⟫_ℂ‖ ^ 2) = 1 := by
    rw [← spectral_norm_sq_expansion hH ψ, hψ, one_pow]
  calc
    orderedEigenvalue hH ⟨0, hn⟩
      = ∑ k : Fin n, orderedEigenvalue hH ⟨0, hn⟩ * ‖⟪orderedEigenvector hH k, ψ⟫_ℂ‖ ^ 2 := by
          rw [← Finset.mul_sum, h1, mul_one]
    _ ≤ ∑ k : Fin n, orderedEigenvalue hH k * ‖⟪orderedEigenvector hH k, ψ⟫_ℂ‖ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
            (orderedEigenvalue_monotone hH (Fin.mk_le_mk.mpr (Nat.zero_le k.1))) (sq_nonneg _)

/-- The ground-state projector attains energy `E₀`. -/
theorem fciEnergy_groundState_eq {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (hn : 0 < n) :
    fciEnergy H (rankOneProjector (orderedEigenvector hH ⟨0, hn⟩)) =
      orderedEigenvalue hH ⟨0, hn⟩ := by
  have hnorm : ‖orderedEigenvector hH ⟨0, hn⟩‖ = 1 :=
    (orderedEigenvector_orthonormal hH).1 ⟨0, hn⟩
  rw [fciEnergy_rankOneProjector H _, toEuclideanLin_orderedEigenvector, inner_smul_right,
    inner_self_eq_norm_sq_to_K, hnorm]
  simp

/-- A normalized state attains energy `E₀` iff it is a ground-state eigenvector `H ψ = E₀ ψ`. -/
theorem fciEnergy_eq_groundState_iff {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (hn : 0 < n) {ψ : EuclideanSpace ℂ (Fin n)} (hψ : ‖ψ‖ = 1) :
    fciEnergy H (rankOneProjector ψ) = orderedEigenvalue hH ⟨0, hn⟩ ↔
      Matrix.toEuclideanLin H ψ = (orderedEigenvalue hH ⟨0, hn⟩ : ℂ) • ψ := by
  let E₀ := orderedEigenvalue hH ⟨0, hn⟩
  constructor
  · intro hE
    rw [fciEnergy_rankOneProjector H ψ, spectral_rayleigh_expansion hH ψ] at hE
    have h1 : (∑ k : Fin n, ‖⟪orderedEigenvector hH k, ψ⟫_ℂ‖ ^ 2) = 1 := by
      rw [← spectral_norm_sq_expansion hH ψ, hψ, one_pow]
    have hdiff : ∑ k : Fin n,
        (orderedEigenvalue hH k - E₀) * ‖⟪orderedEigenvector hH k, ψ⟫_ℂ‖ ^ 2 = 0 := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, mul_one]
      rw [hE]
      exact sub_self _
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg (sub_nonneg.mpr
      (orderedEigenvalue_monotone hH (Fin.mk_le_mk.mpr (Nat.zero_le k.1)))) (sq_nonneg _)).mp hdiff
    let b := orderedEigenbasis hH
    have hexp : ψ = ∑ k : Fin n, ⟪orderedEigenvector hH k, ψ⟫_ℂ • orderedEigenvector hH k := by
      simpa [b, orderedEigenvector, OrthonormalBasis.repr_apply_apply] using (b.sum_repr ψ).symm
    conv_lhs => rw [hexp]
    conv_rhs => rw [hexp]
    simp only [map_sum, map_smul, toEuclideanLin_orderedEigenvector, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases mul_eq_zero.mp (hzero k (Finset.mem_univ k)) with hk | hk
    · rw [sub_eq_zero.mp hk, mul_comm]
    · rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hk)]
      simp only [zero_mul, mul_zero]
  · intro hE
    rw [fciEnergy_rankOneProjector H ψ, hE, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]
    simp

/-- Every local minimizer of the FCI energy on the unit sphere is a global minimizer. -/
theorem localMinimizer_fciEnergy_is_global {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (hn : 0 < n) {ψ : EuclideanSpace ℂ (Fin n)} (hψ : ‖ψ‖ = 1)
    (hloc : ∃ r > 0, ∀ φ : EuclideanSpace ℂ (Fin n), ‖φ‖ = 1 → ‖φ - ψ‖ < r →
      fciEnergy H (rankOneProjector ψ) ≤ fciEnergy H (rankOneProjector φ)) :
    fciEnergy H (rankOneProjector ψ) = orderedEigenvalue hH ⟨0, hn⟩ := by
  by_contra hne
  have hge := fciEnergy_ge_groundState hH hn (rankOneProjector_isHermitian ψ)
    (rankOneProjector_mul_self hψ) (rankOneProjector_trace hψ)
  have hlt : orderedEigenvalue hH ⟨0, hn⟩ < fciEnergy H (rankOneProjector ψ) :=
    lt_of_le_of_ne hge (Ne.symm hne)
  let ψ₀ := orderedEigenvector hH ⟨0, hn⟩
  have hψ₀_norm : ‖ψ₀‖ = 1 := (orderedEigenvector_orthonormal hH).1 ⟨0, hn⟩
  obtain ⟨θ, hphase⟩ : ∃ θ : ℝ, 0 ≤ (⟪ψ, Complex.exp (Complex.I * θ) • ψ₀⟫_ℂ).re := by
    let z := ⟪ψ, ψ₀⟫_ℂ
    refine ⟨-Complex.arg z, ?_⟩
    have hprod : Complex.exp (Complex.I * ↑(-Complex.arg z)) * z = (‖z‖ : ℂ) := by
      conv_lhs => rhs; rw [← Complex.norm_mul_exp_arg_mul_I z]
      rw [mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add,
        show ↑(Complex.arg z) * Complex.I + Complex.I * ↑(-Complex.arg z) = 0 by push_cast; ring,
        Complex.exp_zero, mul_one]
    rw [inner_smul_right, hprod, Complex.ofReal_re]
    exact norm_nonneg z
  let φ₀ := Complex.exp (Complex.I * θ) • ψ₀
  have hφ₀_norm : ‖φ₀‖ = 1 := by
    have hcomm : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := mul_comm _ _
    rw [norm_smul, hcomm, Complex.norm_exp_ofReal_mul_I, one_mul, hψ₀_norm]
  have hφ₀_eig : Matrix.toEuclideanLin H φ₀ = (orderedEigenvalue hH ⟨0, hn⟩ : ℂ) • φ₀ := by
    rw [map_smul, toEuclideanLin_orderedEigenvector, smul_comm]
  let c : ℝ → EuclideanSpace ℂ (Fin n) := fun t ↦ (1 - t) • ψ + t • φ₀
  have hc_norm_sq : ∀ t : ℝ,
      ‖c t‖ ^ 2 = (1 - t) ^ 2 + 2 * t * (1 - t) * (⟪ψ, φ₀⟫_ℂ).re + t ^ 2 := fun t ↦ by
    have h1 : ((‖c t‖ ^ 2 : ℝ) : ℂ) = ⟪c t, c t⟫_ℂ := by
      simp [inner_self_eq_norm_sq_to_K]
    have h2 : ⟪c t, c t⟫_ℂ =
        (((1 - t) ^ 2 + 2 * t * (1 - t) * (⟪ψ, φ₀⟫_ℂ).re + t ^ 2 : ℝ) : ℂ) := by
      dsimp only [c]
      simp_rw [real_smul_coe, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        inner_self_eq_norm_sq_to_K, hψ, hφ₀_norm]
      have hconj : ⟪φ₀, ψ⟫_ℂ = starRingEnd ℂ ⟪ψ, φ₀⟫_ℂ := (inner_conj_symm φ₀ ψ).symm
      rw [hconj, Complex.conj_ofReal, Complex.conj_ofReal]
      have hadd : ⟪ψ, φ₀⟫_ℂ + starRingEnd ℂ ⟪ψ, φ₀⟫_ℂ = ↑(2 * (⟪ψ, φ₀⟫_ℂ).re) :=
        Complex.add_conj ⟪ψ, φ₀⟫_ℂ
      push_cast at hadd ⊢
      linear_combination (↑t * (1 - ↑t)) * hadd
    exact Complex.ofReal_injective (h1.trans h2)
  have hc_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < ‖c t‖ ^ 2 := fun t ⟨ht0, ht1⟩ ↦ by
    rw [hc_norm_sq t]
    have hmid := mul_nonneg (mul_nonneg (mul_nonneg two_pos.le ht0) (sub_nonneg.mpr ht1)) hphase
    have hsq : 0 < (1 - t) ^ 2 + t ^ 2 := by
      by_cases ht : t = 0
      · subst ht; norm_num
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero ht)
    linarith
  have hc_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, c t ≠ 0 := fun t ht h0 ↦ by
    have hp := hc_pos t ht; rw [h0, norm_zero, sq, mul_zero] at hp; exact lt_irrefl 0 hp
  have hc_cont : Continuous c :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hunit_at0 : ContinuousAt (fun t ↦ ‖c t‖⁻¹ • c t) 0 :=
    (hc_cont.norm.continuousAt.inv₀ (by simp [c, hψ])).smul hc_cont.continuousAt
  obtain ⟨r, hr, hmin⟩ := hloc
  have hlim : Filter.Tendsto (fun t ↦ ‖(‖c t‖⁻¹ • c t) - ψ‖) (nhds 0) (nhds 0) := by
    have hsub : ContinuousAt (fun t ↦ ‖(‖c t‖⁻¹ • c t) - ψ‖) 0 :=
      (hunit_at0.sub (continuousAt_const (y := ψ))).norm
    have hval0 : ‖(‖c 0‖⁻¹ • c 0) - ψ‖ = 0 := by simp [c, hψ]
    conv_rhs => rw [← hval0]
    exact hsub.tendsto
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp hlim r hr
  let t : ℝ := min (1 / 2) (δ / 2)
  have ht0 : 0 < t := lt_min (by norm_num) (half_pos hδ_pos)
  have ht1 : t ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have hdist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
  have hball : ‖(‖c t‖⁻¹ • c t) - ψ‖ < r := by
    have hd := hδ hdist
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hd
  have hle := hmin (‖c t‖⁻¹ • c t) (norm_smul_inv_norm (hc_ne t ⟨ht0.le, ht1⟩)) hball
  rw [fciEnergy_rankOneProjector_unnormalized H (hc_ne t ⟨ht0.le, ht1⟩)] at hle
  let E_star := fciEnergy H (rankOneProjector ψ)
  let E₀ := orderedEigenvalue hH ⟨0, hn⟩
  have hnum : RCLike.re ⟪c t, Matrix.toEuclideanLin H (c t)⟫_ℂ =
      (1 - t) ^ 2 * E_star + 2 * t * (1 - t) * E₀ * (⟪ψ, φ₀⟫_ℂ).re + t ^ 2 * E₀ := by
    have hE_star := (fciEnergy_rankOneProjector H ψ).symm
    have hcross : ⟪φ₀, Matrix.toEuclideanLin H ψ⟫_ℂ = E₀ * starRingEnd ℂ ⟪ψ, φ₀⟫_ℂ := by
      rw [← Matrix.isSymmetric_toEuclideanLin_iff.mpr hH φ₀ ψ, hφ₀_eig, inner_smul_left,
        inner_conj_symm]; simp [E₀]
    dsimp only [c]
    simp_rw [real_smul_coe]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, hφ₀_eig, inner_self_eq_norm_sq_to_K, hφ₀_norm, hcross]
    have hE_re : (⟪ψ, Matrix.toEuclideanLin H ψ⟫_ℂ).re = E_star := hE_star
    simp only [RCLike.re_to_complex, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_ofReal, Complex.conj_re, Complex.conj_im, hE_re]
    simp [E₀]; ring
  have hle' := (le_div_iff₀ (hc_pos t ⟨ht0.le, ht1⟩)).mp hle
  rw [hnum, hc_norm_sq t] at hle'
  have hpos_factor : 0 < 2 * t * (1 - t) * (⟪ψ, φ₀⟫_ℂ).re + t ^ 2 := by
    have h1 := mul_nonneg (mul_nonneg (mul_nonneg two_pos.le ht0.le) (sub_nonneg.mpr ht1)) hphase
    linarith [sq_pos_of_pos ht0]
  have hneg_factor := mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hpos_factor
  linarith

/-- Ground-state nondegeneracy equivalence: the ground-state projector is unique iff `E₀ < E₁`. -/
theorem groundState_nondegenerate_iff {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (hn : 1 < n) :
    (∀ ψ₁ ψ₂ : EuclideanSpace ℂ (Fin n), ‖ψ₁‖ = 1 → ‖ψ₂‖ = 1 →
      fciEnergy H (rankOneProjector ψ₁) = orderedEigenvalue hH ⟨0, Nat.zero_lt_of_lt hn⟩ →
      fciEnergy H (rankOneProjector ψ₂) = orderedEigenvalue hH ⟨0, Nat.zero_lt_of_lt hn⟩ →
      rankOneProjector ψ₁ = rankOneProjector ψ₂) ↔
      orderedEigenvalue hH ⟨0, Nat.zero_lt_of_lt hn⟩ < orderedEigenvalue hH ⟨1, hn⟩ := by
  have hn0 : 0 < n := Nat.zero_lt_of_lt hn
  let E₀ := orderedEigenvalue hH ⟨0, hn0⟩
  let E₁ := orderedEigenvalue hH ⟨1, hn⟩
  constructor
  · intro huniq
    by_contra hle
    have heq : E₀ = E₁ := le_antisymm
      (orderedEigenvalue_monotone hH (Fin.mk_le_mk.mpr zero_le_one)) (not_lt.mp hle)
    let ψ₀ := orderedEigenvector hH ⟨0, hn0⟩
    let ψ₁ := orderedEigenvector hH ⟨1, hn⟩
    have h0_norm : ‖ψ₀‖ = 1 := (orderedEigenvector_orthonormal hH).1 ⟨0, hn0⟩
    have h1_norm : ‖ψ₁‖ = 1 := (orderedEigenvector_orthonormal hH).1 ⟨1, hn⟩
    have h1_E : fciEnergy H (rankOneProjector ψ₁) = E₀ := by
      rw [fciEnergy_rankOneProjector H _, toEuclideanLin_orderedEigenvector, inner_smul_right,
        inner_self_eq_norm_sq_to_K, h1_norm]
      simpa [E₀, E₁] using heq.symm
    have hp := huniq ψ₀ ψ₁ h0_norm h1_norm (fciEnergy_groundState_eq hH hn0) h1_E
    have hmv : rankOneProjector ψ₀ *ᵥ ψ₁.ofLp = rankOneProjector ψ₁ *ᵥ ψ₁.ofLp := by rw [hp]
    rw [rankOneProjector_mulVec, rankOneProjector_mulVec, inner_self_eq_norm_sq_to_K, h1_norm,
      (orderedEigenvector_orthonormal hH).2 (Fin.ne_of_lt (Fin.mk_lt_mk.mpr zero_lt_one))] at hmv
    have hzero : ψ₁ = 0 := by ext i; simpa using (congr_fun hmv i).symm
    rw [hzero, norm_zero] at h1_norm
    exact one_ne_zero h1_norm.symm
  · intro hlt ψ₁ ψ₂ h1 h2 hE1 hE2
    let b := orderedEigenbasis hH
    have hrep : ∀ ψ : EuclideanSpace ℂ (Fin n), ‖ψ‖ = 1 →
        fciEnergy H (rankOneProjector ψ) = E₀ →
        ψ = ⟪orderedEigenvector hH ⟨0, hn0⟩, ψ⟫_ℂ • orderedEigenvector hH ⟨0, hn0⟩ := by
      intro ψ hnorm hE
      have hlin := (fciEnergy_eq_groundState_iff hH hn0 hnorm).mp hE
      have hsum : ψ = ∑ k : Fin n, ⟪orderedEigenvector hH k, ψ⟫_ℂ • orderedEigenvector hH k := by
        simpa [b, orderedEigenvector, OrthonormalBasis.repr_apply_apply] using (b.sum_repr ψ).symm
      have hsum_single :
          (∑ k : Fin n, ⟪orderedEigenvector hH k, ψ⟫_ℂ • orderedEigenvector hH k) =
            ⟪orderedEigenvector hH ⟨0, hn0⟩, ψ⟫_ℂ • orderedEigenvector hH ⟨0, hn0⟩ := by
        rw [Finset.sum_eq_single ⟨0, hn0⟩]
        · intro k _ hk
          have hk1 : (⟨1, hn⟩ : Fin n) ≤ k :=
            Fin.mk_le_mk.mpr (Nat.pos_of_ne_zero fun h ↦ hk (Fin.ext h))
          have hne_k := ne_of_gt (lt_of_lt_of_le hlt (orderedEigenvalue_monotone hH hk1))
          have hinner := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH) (orderedEigenvector hH k) ψ
          rw [toEuclideanLin_orderedEigenvector, hlin, inner_smul_left, inner_smul_right,
            Complex.conj_ofReal] at hinner
          have hmul :
              ((orderedEigenvalue hH k - E₀ : ℝ) : ℂ) * ⟪orderedEigenvector hH k, ψ⟫_ℂ = 0 := by
            push_cast; linear_combination hinner
          have hne_c : ((orderedEigenvalue hH k - E₀ : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne_k)
          rw [(mul_eq_zero.mp hmul).resolve_left hne_c, zero_smul]
        · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
      exact hsum.trans hsum_single
    have hc1 : ‖⟪orderedEigenvector hH ⟨0, hn0⟩, ψ₁⟫_ℂ‖ = 1 := by
      have hn1 := (congrArg norm (hrep ψ₁ h1 hE1)).symm
      rwa [norm_smul, (orderedEigenvector_orthonormal hH).1 ⟨0, hn0⟩, mul_one, h1] at hn1
    have hc2 : ‖⟪orderedEigenvector hH ⟨0, hn0⟩, ψ₂⟫_ℂ‖ = 1 := by
      have hn2 := (congrArg norm (hrep ψ₂ h2 hE2)).symm
      rwa [norm_smul, (orderedEigenvector_orthonormal hH).1 ⟨0, hn0⟩, mul_one, h2] at hn2
    rw [hrep ψ₁ h1 hE1, hrep ψ₂ h2 hE2, rankOneProjector_unit_smul hc1,
      rankOneProjector_unit_smul hc2]

/-- Critical-point FCI excitation energy `ω_k^{CP-FCI} = E_k - E_0`. -/
def cpFCIExcitationEnergy {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (hn : 0 < n) (k : Fin n) : ℝ :=
  orderedEigenvalue hH k - orderedEigenvalue hH ⟨0, hn⟩

/-- Canonical `GrassmannProjector 1 n` built from a unit state vector
`ψ : EuclideanSpace ℂ (Fin n)`. -/
def rankOneGrassmannProjector {ψ : EuclideanSpace ℂ (Fin n)} (hψ : ‖ψ‖ = 1) :
    GrassmannProjector 1 n :=
  ⟨rankOneProjector ψ,
    ⟨rankOneProjector_isHermitian ψ, rankOneProjector_mul_self hψ,
      by simpa using rankOneProjector_trace hψ⟩⟩

@[simp]
theorem coe_rankOneGrassmannProjector {ψ : EuclideanSpace ℂ (Fin n)} (hψ : ‖ψ‖ = 1) :
    (rankOneGrassmannProjector hψ).1 = rankOneProjector ψ := rfl

/-- Orthogonal projector `P_Γ(M)` on `T_Γ Gr_ℂ(r, n)_ℝ` (matrix formula). -/
abbrev fciGrassmannProj {n : ℕ} (Γ M : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Γ * M * (1 - Γ) + (1 - Γ) * M * Γ

/-- Symplectic operator `J_Γ(Q) = -i [Q, Γ]` on `T_Γ Gr_ℂ(r, n)_ℝ`. -/
abbrev fciSymplecticOp {n : ℕ} (Γ Q : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  -Complex.I • commutator Q Γ

/-- Riemannian Hessian `Hess_{Gr} E(Γ)(Q) = [Γ, [Q, H_Γ]] + P_Γ(D²E(Γ)(Q))`. -/
abbrev fciGrassmannHessian {n : ℕ} (Γ H_grad D2EQ Q : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  commutator Γ (commutator Q H_grad) + fciGrassmannProj Γ D2EQ

/-- Block matrix `[[0, Ψ*], [Ψ, 0]]` on `Fin (m + 1)` representing a tangent vector in
`T_{Γ_⋆} Gr_ℂ(1, m + 1)_ℝ` in an eigenbasis `(ψ_⋆, ψ_1, ..., ψ_m)`. -/
def fciBlockMatrix {m : ℕ} (Ψ : Fin m → ℂ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Matrix.of (Fin.cases (Fin.cases 0 (fun j ↦ star (Ψ j))) (fun i ↦ Fin.cases (Ψ i) (fun _ ↦ 0)))

@[simp]
theorem fciBlockMatrix_zero_zero {m : ℕ} (Ψ : Fin m → ℂ) : fciBlockMatrix Ψ 0 0 = 0 := rfl

@[simp]
theorem fciBlockMatrix_zero_succ {m : ℕ} (Ψ : Fin m → ℂ) (j : Fin m) :
    fciBlockMatrix Ψ 0 j.succ = star (Ψ j) := rfl

@[simp]
theorem fciBlockMatrix_succ_zero {m : ℕ} (Ψ : Fin m → ℂ) (i : Fin m) :
    fciBlockMatrix Ψ i.succ 0 = Ψ i := rfl

@[simp]
theorem fciBlockMatrix_succ_succ {m : ℕ} (Ψ : Fin m → ℂ) (i j : Fin m) :
    fciBlockMatrix Ψ i.succ j.succ = 0 := rfl

theorem fciBlockMatrix_isHermitian {m : ℕ} (Ψ : Fin m → ℂ) :
    (fciBlockMatrix Ψ).IsHermitian := by
  ext i j; induction i using Fin.cases <;> induction j using Fin.cases <;> simp

private theorem fciBlockMatrix_mem_tangent {m : ℕ} (Ψ : Fin m → ℂ) :
    let Γ₁ : GrassmannProjector 1 (m + 1) :=
      ⟨Matrix.single (0 : Fin (m + 1)) 0 (1 : ℂ), by
        refine ⟨by ext i j; simp [Matrix.single_apply, eq_comm, and_comm], ?_, ?_⟩
        · ext i j
          rw [Matrix.mul_apply, Finset.sum_eq_single 0]
          · by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
              simp [eq_comm, hi, hj]
          · intro k _ hk; simp [eq_comm, hk]
          · exact fun h ↦ False.elim (h (Finset.mem_univ _))
        · simp [Matrix.trace]⟩
    fciBlockMatrix Ψ ∈ grassmannTangentSpace Γ₁ := by
  refine ⟨fciBlockMatrix_isHermitian Ψ, ?_⟩
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [Matrix.mul_apply, Matrix.single_apply, Fin.succ_ne_zero, eq_comm]

/-- Unitary matrix whose columns are `orderedEigenvector hH`. -/
def eigenbasisUnitary {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) :
    Matrix (Fin n) (Fin n) ℂ :=
  (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.toMatrix (orderedEigenbasis hH).toBasis

private noncomputable def eigenbasisUnitaryGroup {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) : Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨eigenbasisUnitary hH,
    (EuclideanSpace.basisFun (Fin n) ℂ).toMatrix_orthonormalBasis_mem_unitary
      (orderedEigenbasis hH)⟩

private theorem eigenbasisUnitary_star_mul_self {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) : star (eigenbasisUnitary hH) * eigenbasisUnitary hH = 1 :=
  Unitary.coe_star_mul_self (eigenbasisUnitaryGroup hH)

private theorem eigenbasisUnitary_mul_star_self {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) : eigenbasisUnitary hH * star (eigenbasisUnitary hH) = 1 :=
  Unitary.coe_mul_star_self (eigenbasisUnitaryGroup hH)

@[simp]
private theorem eigenbasisUnitary_apply {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (i j : Fin n) : eigenbasisUnitary hH i j = orderedEigenvector hH j i := rfl

theorem star_eigenbasisUnitary_mul_H_mul {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) :
    star (eigenbasisUnitary hH) * H * eigenbasisUnitary hH =
      Matrix.diagonal (fun j ↦ (orderedEigenvalue hH j : ℂ)) := by
  let U := eigenbasisUnitary hH
  have hHU : H * U = U * Matrix.diagonal (fun j ↦ (orderedEigenvalue hH j : ℂ)) := by
    ext i j
    rw [Matrix.mul_diagonal]
    simpa [U, Matrix.mul_apply, mulVec, dotProduct, mul_comm] using
      congr_fun (mulVec_orderedEigenvector hH j) i
  rw [Matrix.mul_assoc, hHU, ← Matrix.mul_assoc, eigenbasisUnitary_star_mul_self hH, one_mul]

theorem star_eigenbasisUnitary_mul_proj_mul {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (k : Fin n) :
    star (eigenbasisUnitary hH) * rankOneProjector (orderedEigenvector hH k) *
      eigenbasisUnitary hH = Matrix.single k k (1 : ℂ) := by
  let U := eigenbasisUnitary hH
  have hcol : ∀ j, (star U *ᵥ (orderedEigenvector hH j).ofLp) = Pi.single j 1 := fun j ↦ by
    have hUj : U *ᵥ Pi.single j 1 = (orderedEigenvector hH j).ofLp := by ext i; simp [U]
    rw [← hUj, mulVec_mulVec, eigenbasisUnitary_star_mul_self hH, one_mulVec]
  ext i j
  simp only [Matrix.mul_apply, rankOneProjector_apply, Matrix.single_apply]
  have hi : ∀ i', ∑ p, star U i' p * orderedEigenvector hH k p = if i' = k then 1 else 0 :=
    fun i' ↦ by simpa [mulVec, dotProduct, Pi.single_apply, eq_comm] using congr_fun (hcol k) i'
  have hj : ∑ q, star (orderedEigenvector hH k q) * U q j = if k = j then 1 else 0 := by
    simpa [star_sum, star_mul', star_apply, mul_comm, eq_comm] using congrArg star (hi j)
  calc
    ∑ x, (∑ x_1, star U i x_1 * (orderedEigenvector hH k x_1 * star (orderedEigenvector hH k x))) *
        U x j
      = (∑ p, star U i p * orderedEigenvector hH k p) *
          (∑ q, star (orderedEigenvector hH k q) * U q j) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    _ = if k = i ∧ k = j then 1 else 0 := by
          rw [hi i, hj]
          by_cases hik : i = k <;> by_cases hjk : j = k <;> simp [hik, hjk] <;> tauto

private theorem eigenbasisUnitary_conj_eq {H M D : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (h : star (eigenbasisUnitary hH) * M * eigenbasisUnitary hH = D) :
    M = eigenbasisUnitary hH * D * star (eigenbasisUnitary hH) := by
  let U := eigenbasisUnitary hH
  calc
    M = (U * star U) * M * (U * star U) := by
          rw [eigenbasisUnitary_mul_star_self hH, one_mul, mul_one]
    _ = (U * (star U * M * U)) * star U := by simp only [Matrix.mul_assoc]
    _ = U * D * star U := by rw [h]

private theorem conj_unitary_mul {U A B : Matrix (Fin n) (Fin n) ℂ} (hU : star U * U = 1) :
    (U * A * star U) * (U * B * star U) = U * (A * B) * star U := by
  simp only [Matrix.mul_assoc]; congr 2; rw [← Matrix.mul_assoc _ U _, hU, one_mul]

/-- Restriction `H|_{ψ_⋆^⊥}` of `H` to the orthogonal complement of `ψ_⋆` in the eigenbasis. -/
def fciPerpHamiltonian {m : ℕ} {H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (hH : H.IsHermitian) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.diagonal (fun k : Fin m ↦ (orderedEigenvalue hH k.succ : ℂ))

private theorem fciBlockMatrix_comm_diag {m : ℕ} (Ψ : Fin m → ℂ) (d : Fin (m + 1) → ℝ) :
    let D := Matrix.diagonal (fun j ↦ (d j : ℂ))
    let J₀ := Matrix.single (0 : Fin (m + 1)) 0 (1 : ℂ)
    let Φ : Fin m → ℂ := fun j ↦ ((d j.succ - d 0 : ℝ) : ℂ) * Ψ j
    fciBlockMatrix Ψ * D - D * fciBlockMatrix Ψ =
      J₀ * fciBlockMatrix Φ - fciBlockMatrix Φ * J₀ := by
  intro D J₀ Φ
  ext i j
  simp only [D, J₀, Φ, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.mul_apply, Matrix.single_apply]
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [Fin.succ_ne_zero, eq_comm] <;> ring

private theorem I_smul_comm_fciBlockMatrix {m : ℕ} (Φ : Fin m → ℂ) :
    let J₀ := Matrix.single (0 : Fin (m + 1)) 0 (1 : ℂ)
    Complex.I • (J₀ * fciBlockMatrix Φ - fciBlockMatrix Φ * J₀) =
      fciBlockMatrix (-Complex.I • Φ) := by
  intro J₀
  ext i j
  simp only [J₀, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.single_apply,
    smul_eq_mul]
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [Fin.succ_ne_zero, eq_comm]

/-- Linear response FCI equivalence: in the eigenbasis `(ψ_⋆, ψ_1, ..., ψ_m)` around
`Γ_⋆ = ψ_⋆ ψ_⋆*`, `Q(t) = U [[0, Ψ(t)*], [Ψ(t), 0]] U*` lies in `T_{Γ_⋆} Gr_ℂ(1, m + 1)_ℝ` and
satisfies `dQ/dt = -i [H, Q]` iff `dΨ/dt = -i (H|_{ψ_⋆^⊥} - E₀) Ψ(t)`. -/
theorem fci_linear_response_equiv {m : ℕ} {H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (hH : H.IsHermitian) (Ψ : ℝ → Fin m → ℂ) :
    let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := eigenbasisUnitary hH
    let hψ₀ : ‖orderedEigenvector hH 0‖ = 1 := (orderedEigenvector_orthonormal hH).1 0
    let Γ₀ : GrassmannProjector 1 (m + 1) := rankOneGrassmannProjector hψ₀
    let Q : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := fun t ↦
      U * fciBlockMatrix (Ψ t) * star U
    (∀ t, Q t ∈ grassmannTangentSpace Γ₀) ∧
    (∀ t, -Complex.I • (H * Q t - Q t * H) =
      U * fciBlockMatrix
        (-Complex.I • ((fciPerpHamiltonian hH - (orderedEigenvalue hH 0 : ℂ) • 1) *ᵥ Ψ t)) *
        star U) := by
  intro U hψ₀ Γ₀ Q
  have hUstarU := eigenbasisUnitary_star_mul_self hH
  have hΓ₀ := eigenbasisUnitary_conj_eq hH (star_eigenbasisUnitary_mul_proj_mul hH 0)
  have hH_diag := eigenbasisUnitary_conj_eq hH (star_eigenbasisUnitary_mul_H_mul hH)
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have hmem := fciBlockMatrix_mem_tangent (Ψ t)
    refine ⟨?_, ?_⟩
    · dsimp only [Q]
      have hU_star : (star U)ᴴ = U := Matrix.conjTranspose_conjTranspose U
      have hU_herm : Uᴴ = star U := rfl
      rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hU_star, hU_herm, hmem.1.eq,
        Matrix.mul_assoc]
    · dsimp only [Γ₀, Q, rankOneGrassmannProjector]
      rw [hΓ₀, conj_unitary_mul hUstarU, conj_unitary_mul hUstarU, ← Matrix.add_mul,
        ← Matrix.mul_add, hmem.2]
  · dsimp only [Q]
    conv_lhs =>
      arg 2
      rw [hH_diag, conj_unitary_mul hUstarU, conj_unitary_mul hUstarU, ← Matrix.sub_mul,
        ← Matrix.mul_sub, ← neg_sub (fciBlockMatrix (Ψ t) * _), fciBlockMatrix_comm_diag]
    rw [Matrix.mul_neg, Matrix.neg_mul, smul_neg, neg_smul, neg_neg, ← Matrix.smul_mul,
      ← Matrix.mul_smul, I_smul_comm_fciBlockMatrix]
    congr 3
    ext j
    simp [fciPerpHamiltonian, Matrix.sub_mulVec, Matrix.smul_mulVec, smul_eq_mul, mulVec_diagonal]
    ring

/-- Real orthonormal basis vectors `u_k` (`k : Fin m`) of the real part of
`T_{Γ_⋆} Gr_ℂ(1, m + 1)_ℝ`. -/
def fciBasisU {m : ℕ} {H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (hH : H.IsHermitian) (k : Fin m) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  eigenbasisUnitary hH *
    fciBlockMatrix (fun j ↦ if j = k then (1 / Real.sqrt 2 : ℂ) else 0) *
    star (eigenbasisUnitary hH)

/-- Each `fciBasisU hH k` belongs to the Grassmann tangent space `T_{Γ_⋆} Gr_ℂ(1, m + 1)` from
`GrassmannBlockDiag`. -/
theorem fciBasisU_mem_tangent {m : ℕ} {H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (hH : H.IsHermitian) (k : Fin m) :
    fciBasisU hH k ∈
      grassmannTangentSpace (rankOneGrassmannProjector ((orderedEigenvector_orthonormal hH).1 0)) :=
  (fci_linear_response_equiv hH (fun _ j ↦ if j = k then (1 / Real.sqrt 2 : ℂ) else 0)).1 0

/-- Real `2m × 2m` Hessian matrix of the FCI energy at `Γ_⋆` in the canonical orthonormal basis
`(u_1, ..., u_m, -J_{Γ_⋆} u_1, ..., -J_{Γ_⋆} u_m)` of `T_{Γ_⋆} Gr_ℂ(1, m + 1)_ℝ`. -/
def fciHessianMatrix {m : ℕ} {H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (hH : H.IsHermitian) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  let Γ₀ := rankOneProjector (orderedEigenvector hH 0)
  let basis : Fin m ⊕ Fin m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    Sum.elim (fciBasisU hH) (fun k ↦ -fciSymplecticOp Γ₀ (fciBasisU hH k))
  Matrix.of fun p q ↦ RCLike.re (basis p * fciGrassmannHessian Γ₀ H 0 (basis q)).trace

/-- Direct bridge to Section 3.2: `fciHessianMatrix hH` coincides entry-by-entry with the
`grassmannMetric` representation of `grassmannHessian` (with `dH = 0`) in the Darboux basis
`(u_k, -grassmannJ Γ₀ u_k)` of `grassmannTangentSpace Γ₀`. -/
theorem fciHessianMatrix_eq_grassmannHessian {m : ℕ} {H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (hH : H.IsHermitian) (p q : Fin m ⊕ Fin m) :
    let Γ₀ : GrassmannProjector 1 (m + 1) :=
      rankOneGrassmannProjector ((orderedEigenvector_orthonormal hH).1 0)
    let u : Fin m → grassmannTangentSpace Γ₀ := fun k ↦ ⟨fciBasisU hH k, fciBasisU_mem_tangent hH k⟩
    let b : Fin m ⊕ Fin m → grassmannTangentSpace Γ₀ :=
      Sum.elim u (fun k ↦ -grassmannJ Γ₀ (u k))
    fciHessianMatrix hH p q =
      grassmannMetric Γ₀ (b p)
        (grassmannHessian Γ₀ H hH (fun _ ↦ 0) (fun _ ↦ Matrix.isHermitian_zero) (b q)) := by
  intro Γ₀ u b
  rw [grassmannMetric_eq_trace]
  rcases p with i | i <;> rcases q with j | j <;>
    simp [fciHessianMatrix, b, u, Γ₀, fciSymplecticOp, fciGrassmannHessian, fciGrassmannProj]

/-- Equivalence of CP-FCI and LR-FCI excitation energies: when `E₀ < E₁`, the Riemannian Hessian
of the FCI energy at `Γ_⋆` is `blockDiag(diag(ω), diag(ω))` with unique canonical symplectic
eigenvalues `E_k - E₀ = ω_k^{CP-FCI}` (`1 ≤ k ≤ m`). -/
theorem omega_CP_FCI_eq_omega_LR_FCI {m : ℕ} (hm : 0 < m)
    {H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} (hH : H.IsHermitian)
    (hgap : orderedEigenvalue hH 0 < orderedEigenvalue hH (⟨0, hm⟩ : Fin m).succ) :
    let ω : Fin m → ℝ := fun k ↦ cpFCIExcitationEnergy hH (Nat.succ_pos m) k.succ
    fciHessianMatrix hH =
      Matrix.fromBlocks (Matrix.diagonal ω) 0 0 (Matrix.diagonal ω) ∧
    (∃ S : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ, IsSymplecticMatrix m S ∧
      Sᵀ * fciHessianMatrix hH * S =
        Matrix.fromBlocks (Matrix.diagonal ω) 0 0 (Matrix.diagonal ω)) ∧
    (fciHessianMatrix hH).PosDef ∧
    (∀ hpos : (fciHessianMatrix hH).PosDef, hpos.symplecticEigenvalues = ω) := by
  intro ω
  let U := eigenbasisUnitary hH
  let Γ₀ := rankOneProjector (orderedEigenvector hH 0)
  have hUstarU := eigenbasisUnitary_star_mul_self hH
  have hΓ₀ := eigenbasisUnitary_conj_eq hH (star_eigenbasisUnitary_mul_proj_mul hH 0)
  have hH_diag := eigenbasisUnitary_conj_eq hH (star_eigenbasisUnitary_mul_H_mul hH)
  have hJ_block : ∀ Ψ : Fin m → ℂ,
      -fciSymplecticOp Γ₀ (U * fciBlockMatrix Ψ * star U) =
        U * fciBlockMatrix (Complex.I • Ψ) * star U := fun Ψ ↦ by
    dsimp only [Γ₀]
    rw [fciSymplecticOp, commutator_def, neg_smul, neg_neg, hΓ₀, conj_unitary_mul hUstarU,
      conj_unitary_mul hUstarU, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.smul_mul,
      ← Matrix.mul_smul]
    congr 2
    ext i j
    induction i using Fin.cases <;> induction j using Fin.cases <;>
      simp [Matrix.mul_apply, Matrix.single_apply, Fin.succ_ne_zero, eq_comm]
  have hHess_block : ∀ Ψ : Fin m → ℂ,
      fciGrassmannHessian Γ₀ H 0 (U * fciBlockMatrix Ψ * star U) =
        U * fciBlockMatrix (fun j ↦ (ω j : ℂ) * Ψ j) * star U := fun Ψ ↦ by
    simp only [fciGrassmannHessian, fciGrassmannProj, commutator_def, Matrix.mul_zero,
      Matrix.zero_mul, add_zero]
    let Φ : Fin m → ℂ := fun j ↦ (ω j : ℂ) * Ψ j
    have hcomm_H : U * fciBlockMatrix Ψ * star U * H - H * (U * fciBlockMatrix Ψ * star U) =
        U * (Matrix.single 0 0 (1 : ℂ) * fciBlockMatrix Φ -
          fciBlockMatrix Φ * Matrix.single 0 0 (1 : ℂ)) * star U := by
      conv_lhs =>
        rw [hH_diag, conj_unitary_mul hUstarU, conj_unitary_mul hUstarU, ← Matrix.sub_mul,
          ← Matrix.mul_sub, fciBlockMatrix_comm_diag]
      rfl
    dsimp only [Γ₀]
    rw [hcomm_H, hΓ₀, conj_unitary_mul hUstarU, conj_unitary_mul hUstarU, ← Matrix.sub_mul,
      ← Matrix.mul_sub]
    congr 2
    ext i j
    induction i using Fin.cases <;> induction j using Fin.cases <;>
      simp [Matrix.mul_apply, Matrix.single_apply, Fin.succ_ne_zero, eq_comm, Φ]
  have htr_block : ∀ Ψ₁ Ψ₂ : Fin m → ℂ,
      ((U * fciBlockMatrix Ψ₁ * star U) * (U * fciBlockMatrix Ψ₂ * star U)).trace =
        2 * ↑(∑ k : Fin m, (star (Ψ₁ k) * Ψ₂ k).re) := fun Ψ₁ Ψ₂ ↦ by
    rw [conj_unitary_mul hUstarU, Matrix.trace_mul_cycle, hUstarU, one_mul]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_succ, Matrix.mul_apply,
      fciBlockMatrix_zero_zero, fciBlockMatrix_zero_succ, fciBlockMatrix_succ_zero,
      fciBlockMatrix_succ_succ, mul_zero, zero_add]
    have hdiag : ∀ i : Fin m, (Ψ₁ i * star (Ψ₂ i) + ∑ _ : Fin m, (0 : ℂ)) = Ψ₁ i * star (Ψ₂ i) :=
      fun _ ↦ by simp
    simp_rw [hdiag]
    have hpair : (∑ x : Fin m, star (Ψ₁ x) * Ψ₂ x) + (∑ x : Fin m, Ψ₁ x * star (Ψ₂ x)) =
        ∑ k : Fin m, ((2 * (star (Ψ₁ k) * Ψ₂ k).re : ℝ) : ℂ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show Ψ₁ k * star (Ψ₂ k) = star (star (Ψ₁ k) * Ψ₂ k) by simp [mul_comm],
        Complex.star_def, Complex.add_conj]
    rw [hpair, ← Complex.ofReal_sum, ← Finset.mul_sum]
    push_cast; ring
  have hsingle : ∀ (c₁ c₂ : ℂ) (i j : Fin m),
      RCLike.re ((U * fciBlockMatrix (c₁ • Pi.single i 1) * star U) *
        fciGrassmannHessian Γ₀ H 0 (U * fciBlockMatrix (c₂ • Pi.single j 1) * star U)).trace =
        if i = j then ω i * (2 * (star c₁ * c₂).re) else 0 := by
    intro c₁ c₂ i j
    rw [hHess_block, htr_block]
    simp only [RCLike.re_to_complex]
    have hsum : (∑ k : Fin m, (star ((c₁ • Pi.single i (1 : ℂ)) k) *
        ((ω k : ℂ) * (c₂ • Pi.single j (1 : ℂ)) k)).re) =
        if i = j then ω i * (star c₁ * c₂).re else 0 := by
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst hij
          simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, ↓reduceIte]
          rw [show star c₁ * ((ω i : ℂ) * c₂) = ((ω i : ℂ) * (star c₁ * c₂)) by ring,
            Complex.re_ofReal_mul]
        · simp [hij]
      · exact fun k _ hki ↦ by simp [hki]
      · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
    rw [hsum]
    split_ifs
    · simp; ring
    · simp
  have hmat : fciHessianMatrix hH =
      Matrix.fromBlocks (Matrix.diagonal ω) 0 0 (Matrix.diagonal ω) := by
    let r : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
    have hrr : star r * r = (2⁻¹ : ℂ) := by
      calc
        star r * r = (((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by simp [r]
        _ = (2⁻¹ : ℂ) := by rw [← mul_inv, Real.mul_self_sqrt zero_le_two]; norm_num
    have hr2 : 2 * (star r * r).re = 1 := by rw [hrr]; norm_num
    have hri : 2 * (star r * (Complex.I * r)).re = 0 := by
      rw [show star r * (Complex.I * r) = Complex.I * (star r * r) by ring, hrr]; simp
    have hir : 2 * (star (Complex.I * r) * r).re = 0 := by
      rw [show star (Complex.I * r) * r = -Complex.I * (star r * r) by simp [star_mul']; ring, hrr]
      simp
    have hii : 2 * (star (Complex.I * r) * (Complex.I * r)).re = 1 := by
      have h : star (Complex.I * r) * (Complex.I * r) = star r * r := by
        simp only [Complex.star_def, map_mul, Complex.conj_I]
        linear_combination -(starRingEnd ℂ r * r) * Complex.I_sq
      rw [h, hr2]
    have hU_eq : ∀ k : Fin m, fciBasisU hH k = U * fciBlockMatrix (r • Pi.single k 1) * star U := by
      intro k
      have hvec : (fun j : Fin m ↦ if j = k then (1 / Real.sqrt 2 : ℂ) else 0) =
          r • Pi.single k 1 := by ext j; by_cases hjk : j = k <;> simp [hjk, r]
      rw [fciBasisU, hvec]
    have hJ_single : ∀ (c : ℂ) (k : Fin m),
        -fciSymplecticOp Γ₀ (U * fciBlockMatrix (c • Pi.single k 1) * star U) =
          U * fciBlockMatrix ((Complex.I * c) • Pi.single k 1) * star U := fun c k ↦ by
      rw [hJ_block, smul_smul]
    ext p q
    rcases p with i | i <;> rcases q with j | j
    · change RCLike.re (fciBasisU hH i * fciGrassmannHessian Γ₀ H 0 (fciBasisU hH j)).trace =
        Matrix.fromBlocks (Matrix.diagonal ω) 0 0 (Matrix.diagonal ω) (Sum.inl i) (Sum.inl j)
      rw [hU_eq i, hU_eq j, hsingle r r i j, hr2, mul_one, Matrix.fromBlocks_apply₁₁,
        Matrix.diagonal_apply]
    · change RCLike.re (fciBasisU hH i *
          fciGrassmannHessian Γ₀ H 0 (-fciSymplecticOp Γ₀ (fciBasisU hH j))).trace =
        Matrix.fromBlocks (Matrix.diagonal ω) 0 0 (Matrix.diagonal ω) (Sum.inl i) (Sum.inr j)
      rw [hU_eq i, hU_eq j, hJ_single r j, hsingle r (Complex.I * r) i j, hri]; simp
    · change RCLike.re (-fciSymplecticOp Γ₀ (fciBasisU hH i) *
          fciGrassmannHessian Γ₀ H 0 (fciBasisU hH j)).trace =
        Matrix.fromBlocks (Matrix.diagonal ω) 0 0 (Matrix.diagonal ω) (Sum.inr i) (Sum.inl j)
      rw [hU_eq i, hU_eq j, hJ_single r i, hsingle (Complex.I * r) r i j, hir]; simp
    · change RCLike.re (-fciSymplecticOp Γ₀ (fciBasisU hH i) *
          fciGrassmannHessian Γ₀ H 0 (-fciSymplecticOp Γ₀ (fciBasisU hH j))).trace =
        Matrix.fromBlocks (Matrix.diagonal ω) 0 0 (Matrix.diagonal ω) (Sum.inr i) (Sum.inr j)
      rw [hU_eq i, hU_eq j, hJ_single r i, hJ_single r j,
        hsingle (Complex.I * r) (Complex.I * r) i j, hii, mul_one, Matrix.fromBlocks_apply₂₂,
        Matrix.diagonal_apply]
  have hpos_ω : ∀ k : Fin m, 0 < ω k := fun k ↦ sub_pos.mpr (lt_of_lt_of_le hgap
    (orderedEigenvalue_monotone hH (Fin.succ_le_succ_iff.mpr (Fin.mk_le_mk.mpr (Nat.zero_le k.1)))))
  have hmono_ω : Monotone ω := fun j k hjk ↦
    sub_le_sub_right (orderedEigenvalue_monotone hH (Fin.succ_le_succ_iff.mpr hjk)) _
  have hW_pos : (fciHessianMatrix hH).PosDef := by
    rw [hmat, ← Matrix.williamsonDiag_def ω]
    exact Matrix.posDef_williamsonDiag_iff.mpr hpos_ω
  refine ⟨hmat, ⟨1, IsSymplecticMatrix.one m, by simp [hmat]⟩, hW_pos, fun hpos ↦ ?_⟩
  exact hpos.symplecticEigenvalues_eq_of_williamson (1 : Matrix.symplecticGroup (Fin m) ℝ).2
    hpos_ω hmono_ω (by simp [hmat, Matrix.williamsonDiag_def])

end SteadyStateAndLR
end Papers.arxiv_2506_16420
