module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akira Sone, Akram Touil, Kenji Maeda, Paola
   Cappellaro, Sebastian Deffner, "No-go theorem for environment-assisted invariance in
   non-unitary dynamics", arXiv:2503.10400 (v3), https://arxiv.org/abs/2503.10400, DOI:
   https://doi.org/10.1088/1367-2630/ade46f. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10400.Defs
public import Papers.arxiv_2503_10400.UnitaryEnvariance
public import Papers.arxiv_2503_10400.PreliminaryLemma
public import Papers.arxiv_2503_10400.BipartiteNoGo
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Physical Applications: EASTA and AdS/CFT Eternal Black Holes

Formalizes Section 4 (`\label{sec:implications}`: Section 4.1 `\label{sec:STA}`, Fig. 1, and
Section 4.2 `\label{sec:AdS/CFT}`, Fig. 2) of `arXiv:2503.10400v3` using standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Environment-assisted shortcuts to adiabaticity (EASTA)**: maximally entangled initial state
   `eastaInitialVec`, Berry connection and reality of the adiabatic phase `adiabaticPhase`
   (`re_inner_deriv_eq_zero_of_unit`, `theta_im_eq_zero`), counterdiabatic unitary
   `counterdiabaticUnitary`, projective measurement preparation of adiabatic states
   (`easta_projection_prepares_adiabatic_state`), the unique environment unitary `eastaEnvUnitary`
   repairing Eq. `(532)` (`easta_env_unitary_eq`, `easta_env_unitary_eq_539`,
   `easta_env_unitary_unique`), the non-unitary EASTA no-go theorem (`easta_no_go_nonunitary`),
   and the Eq. `(532)` extra-sum counterexample (`counterexample_eq532_extra_sum`).
2. **AdS/CFT eternal black hole and thermofield double (TFD)**: canonical partition function
   `tfdPartition`, TFD state `tfdVec` of full Schmidt rank with Gibbs reduced states
   (`reducedLeft_tfdVec`, `reducedRight_tfdVec`), thermofield Hamiltonian `thermofieldHamiltonian`
   and factorized unitary free evolution `freeEvolutionUnitary` preserving `tfdVec` (`eq:572`),
   the AdS/CFT static no-go theorem (`ads_cft_static_no_go`), commutation
   `[H, U_L] = [H, U_R] = 0` at `β ≠ 0` (`ads_cft_commute_hamiltonian`), and sharpness at
   `β = 0` (`ads_cft_beta_zero_counterexample`).

## Main declarations

- `Papers.«arxiv-2503.10400».eastaInitialVec`,
  `Papers.«arxiv-2503.10400».isUnitVec_eastaInitialVec`,
  `Papers.«arxiv-2503.10400».schmidtRank_eastaInitialVec`,
  `Papers.«arxiv-2503.10400».adiabaticPhase`,
  `Papers.«arxiv-2503.10400».re_inner_deriv_eq_zero_of_unit`,
  `Papers.«arxiv-2503.10400».theta_im_eq_zero`,
  `Papers.«arxiv-2503.10400».counterdiabaticUnitary`,
  `Papers.«arxiv-2503.10400».easta_projection_prepares_adiabatic_state`,
  `Papers.«arxiv-2503.10400».eastaEnvUnitary`,
  `Papers.«arxiv-2503.10400».easta_env_unitary_eq`,
  `Papers.«arxiv-2503.10400».easta_env_unitary_unique`,
  `Papers.«arxiv-2503.10400».easta_no_go_nonunitary`,
  `Papers.«arxiv-2503.10400».counterexample_eq532_extra_sum`.
- `Papers.«arxiv-2503.10400».tfdPartition`, `Papers.«arxiv-2503.10400».tfdVec`,
  `Papers.«arxiv-2503.10400».isUnitVec_tfdVec`, `Papers.«arxiv-2503.10400».schmidtRank_tfdVec`,
  `Papers.«arxiv-2503.10400».reducedLeft_tfdVec`, `Papers.«arxiv-2503.10400».reducedRight_tfdVec`,
  `Papers.«arxiv-2503.10400».thermofieldHamiltonian`,
  `Papers.«arxiv-2503.10400».freeEvolutionUnitary`,
  `Papers.«arxiv-2503.10400».freeEvolutionUnitary_eq_kronecker`,
  `Papers.«arxiv-2503.10400».freeEvolutionUnitary_mulVec_tfdVec`,
  `Papers.«arxiv-2503.10400».ads_cft_static_no_go`,
  `Papers.«arxiv-2503.10400».ads_cft_commute_hamiltonian`,
  `Papers.«arxiv-2503.10400».ads_cft_beta_zero_counterexample`.

## Source correspondence

Corresponds to `outputFinal.tex` (`arXiv:2503.10400v3`):
Section 4.1 (lines 492–542, Fig. 1) and Section 4.2 (lines 552–590, Fig. 2).

## Formalization notes

See `README.md#formalization-notes`. Eq. `(532)` writes an extraneous `∑_{m,n}` on the
right-hand side of the `(m, n)` entry formula `(U_E(t))_{m,n}`; removing the redundant summation
gives the unique unitary `eastaEnvUnitary` while `counterexample_eq532_extra_sum` witnesses the
non-unitarity of the literal `∑_{m,n}` expression.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_10400

open scoped CStarAlgebra ComplexOrder Kronecker Matrix MatrixOrder

open QuantumInformation

/-! ### Private Algebraic, Unitary, and Matrix-Exponential Helpers -/

section Helpers

private lemma unitary_mul_conj {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp U.2

private lemma unitary_conj_mul {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := by
  rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp U.2

private lemma isOrthonormalCols_mul_conjTranspose_eq_one {n : Type*} {d : ℕ}
    [Fintype n] [DecidableEq n] {V : Matrix n (Fin d) ℂ}
    (hV : IsOrthonormalCols V) (hd : d = Fintype.card n) : V * Vᴴ = 1 := by
  simpa only [subspaceProj_def] using (compProj_eq_zero_of_isOrthonormalCols_of_card_eq hV hd).1

private lemma starEntrywise_eq_conjTranspose_transpose {m n : Type*} (V : Matrix m n ℂ) :
    starEntrywise V = (Vᴴ)ᵀ := by
  ext i j; simp only [starEntrywise_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply]

private lemma transpose_mul_starEntrywise_of_cols {e : Type*} {d : ℕ} [Fintype e]
    {V : Matrix e (Fin d) ℂ} (hV : IsOrthonormalCols V) :
    Vᵀ * starEntrywise V = 1 := by
  rw [starEntrywise_eq_conjTranspose_transpose, ← Matrix.transpose_mul,
    isOrthonormalCols_iff.mp hV, Matrix.transpose_one]

private lemma unitaryQuantumChannel_comp {n : Type*} [Fintype n] [DecidableEq n]
    (U V : Matrix.unitaryGroup n ℂ) :
    (unitaryQuantumChannel U).comp (unitaryQuantumChannel V) = unitaryQuantumChannel (U * V) := by
  refine QuantumChannel.ext fun X ↦ ?_
  simp only [QuantumChannel.comp_apply, unitaryQuantumChannel_apply, Equiv.symm_apply_apply,
    Submonoid.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private lemma unitaryQuantumChannel_one {n : Type*} [Fintype n] [DecidableEq n] :
    unitaryQuantumChannel (1 : Matrix.unitaryGroup n ℂ) = QuantumChannel.id n := by
  refine QuantumChannel.ext fun X ↦ ?_
  simp only [unitaryQuantumChannel_apply, OneMemClass.coe_one, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one, Equiv.apply_symm_apply, QuantumChannel.id_apply]

private lemma quantumChannel_id_comp {m n : Type*} [Fintype m] [Fintype n]
    (Φ : QuantumChannel m n) : (QuantumChannel.id n).comp Φ = Φ :=
  QuantumChannel.ext fun _ ↦ rfl

private lemma quantumChannel_comp_assoc {a b c d : Type*} [Fintype a] [Fintype b] [Fintype c]
    [Fintype d] (Φ₃ : QuantumChannel c d) (Φ₂ : QuantumChannel b c) (Φ₁ : QuantumChannel a b) :
    (Φ₃.comp Φ₂).comp Φ₁ = Φ₃.comp (Φ₂.comp Φ₁) :=
  QuantumChannel.ext fun _ ↦ rfl

private lemma diagonal_const_eq_smul_one {n : Type*} [DecidableEq n] (c : ℂ) :
    Matrix.diagonal (fun _ : n ↦ c) = c • (1 : Matrix n n ℂ) := by
  ext a b; by_cases h : a = b <;> simp [h]

private lemma trace_bipartiteMatrix_mul_conjTranspose {s e : Type*} [Fintype s] [Fintype e]
    (ψ : s × e → ℂ) :
    (bipartiteMatrix ψ * (bipartiteMatrix ψ)ᴴ).trace = ((∑ p : s × e, ‖ψ p‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    bipartiteMatrix_apply, Complex.ofReal_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma schmidtRank_of_isSchmidtDecomp {s e : Type*} {d : ℕ} [Fintype s] [Fintype e]
    {ψ : s × e → ℂ} {c : Fin d → ℂ} {V_S : Matrix s (Fin d) ℂ} {V_E : Matrix e (Fin d) ℂ}
    (hsch : IsSchmidtDecomp ψ c V_S V_E) : schmidtRank ψ = d := by
  classical
  obtain ⟨hVS, hVE, hc, hbm⟩ := isSchmidtDecomp_iff.mp hsch
  let Ψ := bipartiteMatrix ψ
  have hrange : LinearMap.range Ψ.mulVecLin = LinearMap.range V_S.mulVecLin := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      refine ⟨(Matrix.diagonal c * V_Eᵀ) *ᵥ x, ?_⟩
      change V_S *ᵥ ((Matrix.diagonal c * V_Eᵀ) *ᵥ x) = Ψ *ᵥ x
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← hbm]
    · rintro _ ⟨y, rfl⟩
      let R : Matrix e (Fin d) ℂ := starEntrywise V_E * Matrix.diagonal (fun k ↦ (c k)⁻¹)
      have hΨR : Ψ * R = V_S := by
        rw [show Ψ = bipartiteMatrix ψ from rfl, hbm]
        simp only [R, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc V_Eᵀ (starEntrywise V_E),
          transpose_mul_starEntrywise_of_cols hVE, Matrix.one_mul]
        have hdiag : Matrix.diagonal c * Matrix.diagonal (fun k ↦ (c k)⁻¹) = 1 := by
          rw [Matrix.diagonal_mul_diagonal]
          ext a b
          by_cases hab : a = b
          · subst hab; simp [mul_inv_cancel₀ (hc a)]
          · simp [hab]
        rw [hdiag, Matrix.mul_one]
      refine ⟨R *ᵥ y, ?_⟩
      change Ψ *ᵥ (R *ᵥ y) = V_S *ᵥ y
      rw [Matrix.mulVec_mulVec, hΨR]
  have hinj : Function.Injective V_S.mulVecLin := fun x y hxy ↦ by
    have hmul := congrArg V_Sᴴ.mulVec hxy
    simp only [Matrix.mulVecLin_apply] at hmul
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, isOrthonormalCols_iff.mp hVS,
      Matrix.one_mulVec, Matrix.one_mulVec] at hmul
    exact hmul
  rw [schmidtRank_def, hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi,
    Fintype.card_fin]

private lemma kronecker_one_pow {s e : Type*} [Fintype s] [DecidableEq s]
    [Fintype e] [DecidableEq e] (A : Matrix s s ℂ) :
    ∀ k : ℕ, (A ⊗ₖ (1 : Matrix e e ℂ)) ^ k = (A ^ k) ⊗ₖ (1 : Matrix e e ℂ)
  | 0 => by simp only [pow_zero, Matrix.one_kronecker_one]
  | k + 1 => by
      rw [pow_succ, kronecker_one_pow A k, ← Matrix.mul_kronecker_mul, pow_succ, Matrix.mul_one]

private lemma one_kronecker_pow {s e : Type*} [Fintype s] [DecidableEq s]
    [Fintype e] [DecidableEq e] (B : Matrix e e ℂ) :
    ∀ k : ℕ, ((1 : Matrix s s ℂ) ⊗ₖ B) ^ k = (1 : Matrix s s ℂ) ⊗ₖ (B ^ k)
  | 0 => by simp only [pow_zero, Matrix.one_kronecker_one]
  | k + 1 => by
      rw [pow_succ, one_kronecker_pow B k, ← Matrix.mul_kronecker_mul, Matrix.mul_one, pow_succ]

private lemma exp_kronecker_one {s e : Type*} [Fintype s] [DecidableEq s]
    [Fintype e] [DecidableEq e] (A : Matrix s s ℂ) :
    NormedSpace.exp (A ⊗ₖ (1 : Matrix e e ℂ)) = NormedSpace.exp A ⊗ₖ (1 : Matrix e e ℂ) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  have hsum := Matrix.exp_series_hasSum_exp_apply (A ⊗ₖ (1 : Matrix e e ℂ)) (i₁, i₂) (j₁, j₂)
  simp_rw [kronecker_one_pow A, Matrix.kronecker_apply] at hsum
  simp only [Matrix.kronecker_apply, Matrix.one_apply] at hsum ⊢
  by_cases h2 : i₂ = j₂
  · subst h2
    simp only [↓reduceIte, mul_one] at hsum ⊢
    exact hsum.unique (Matrix.exp_series_hasSum_exp_apply A i₁ j₁)
  · simp only [h2, ↓reduceIte, mul_zero, smul_zero] at hsum ⊢
    exact hsum.unique hasSum_zero

private lemma exp_one_kronecker {s e : Type*} [Fintype s] [DecidableEq s]
    [Fintype e] [DecidableEq e] (B : Matrix e e ℂ) :
    NormedSpace.exp ((1 : Matrix s s ℂ) ⊗ₖ B) = (1 : Matrix s s ℂ) ⊗ₖ NormedSpace.exp B := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  have hsum := Matrix.exp_series_hasSum_exp_apply ((1 : Matrix s s ℂ) ⊗ₖ B) (i₁, i₂) (j₁, j₂)
  simp_rw [one_kronecker_pow B, Matrix.kronecker_apply] at hsum
  simp only [Matrix.kronecker_apply, Matrix.one_apply] at hsum ⊢
  by_cases h1 : i₁ = j₁
  · subst h1
    simp only [↓reduceIte, one_mul] at hsum ⊢
    exact hsum.unique (Matrix.exp_series_hasSum_exp_apply B i₂ j₂)
  · simp only [h1, ↓reduceIte, zero_mul, smul_zero] at hsum ⊢
    exact hsum.unique hasSum_zero

private lemma exp_smul_hermitian_spectral {s : Type*} [Fintype s] [DecidableEq s]
    {H : Matrix s s ℂ} (hH : H.IsHermitian) (z : ℂ) :
    NormedSpace.exp (z • H) =
      (hH.eigenvectorUnitary : Matrix s s ℂ) *
        Matrix.diagonal (fun k ↦ Complex.exp (z * (hH.eigenvalues k : ℂ))) *
        (hH.eigenvectorUnitary : Matrix s s ℂ)ᴴ := by
  let u : (Matrix s s ℂ)ˣ := Unitary.toUnits hH.eigenvectorUnitary
  have hu : (u : Matrix s s ℂ) = (hH.eigenvectorUnitary : Matrix s s ℂ) := rfl
  have hu_inv : ((u⁻¹ : (Matrix s s ℂ)ˣ) : Matrix s s ℂ) =
      (hH.eigenvectorUnitary : Matrix s s ℂ)ᴴ := by
    change ((star hH.eigenvectorUnitary : Matrix.unitaryGroup s ℂ) : Matrix s s ℂ) = _
    simp [Matrix.star_eq_conjTranspose]
  have hsp : H = (u : Matrix s s ℂ) *
      Matrix.diagonal (fun k ↦ (hH.eigenvalues k : ℂ)) *
      ((u⁻¹ : (Matrix s s ℂ)ˣ) : Matrix s s ℂ) := by
    have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h
    exact h
  have hspec : z • H = (u : Matrix s s ℂ) *
      Matrix.diagonal (fun k ↦ z * (hH.eigenvalues k : ℂ)) *
      ((u⁻¹ : (Matrix s s ℂ)ˣ) : Matrix s s ℂ) := by
    conv_lhs => rw [hsp]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    rfl
  rw [hspec, Matrix.exp_units_conj, Matrix.exp_diagonal, hu, hu_inv]
  have hexp : NormedSpace.exp (fun k ↦ z * (hH.eigenvalues k : ℂ)) =
      fun k ↦ Complex.exp (z * (hH.eigenvalues k : ℂ)) :=
    funext fun k ↦ (Pi.coe_exp _ k).trans (congrFun Complex.exp_eq_exp_ℂ.symm _)
  rw [hexp]

end Helpers

/-! ### Section 1: Environment-Assisted Shortcuts to Adiabaticity (Section 4.1) -/

section EASTA

/-- Maximally entangled initial state `|ψ(0)⟩ = (1/√d) ∑_k |s_k(0)⟩ ⊗ |e_k(0)⟩` (`eq:initial`) for
EASTA with orthonormal initial bases `V_S0` and `V_E0`. -/
def eastaInitialVec {s e : Type*} {d : ℕ} (V_S0 : Matrix s (Fin d) ℂ)
    (V_E0 : Matrix e (Fin d) ℂ) : s × e → ℂ :=
  fun p ↦ (Real.sqrt d : ℂ)⁻¹ * ∑ k : Fin d, V_S0 p.1 k * V_E0 p.2 k

/-- Definitional unfolding of `eastaInitialVec`. -/
theorem eastaInitialVec_def {s e : Type*} {d : ℕ} (V_S0 : Matrix s (Fin d) ℂ)
    (V_E0 : Matrix e (Fin d) ℂ) :
    eastaInitialVec V_S0 V_E0 =
      fun p ↦ (Real.sqrt d : ℂ)⁻¹ * ∑ k : Fin d, V_S0 p.1 k * V_E0 p.2 k := by rfl

/-- Entrywise evaluation of `eastaInitialVec`. -/
@[simp, grind =]
theorem eastaInitialVec_apply {s e : Type*} {d : ℕ} (V_S0 : Matrix s (Fin d) ℂ)
    (V_E0 : Matrix e (Fin d) ℂ) (p : s × e) :
    eastaInitialVec V_S0 V_E0 p =
      (Real.sqrt d : ℂ)⁻¹ * ∑ k : Fin d, V_S0 p.1 k * V_E0 p.2 k := by rfl

/-- Coefficient matrix of `eastaInitialVec V_S0 V_E0` is `V_S0 * diagonal (1/√d) * V_E0ᵀ`. -/
theorem bipartiteMatrix_eastaInitialVec {s e : Type*} {d : ℕ}
    (V_S0 : Matrix s (Fin d) ℂ) (V_E0 : Matrix e (Fin d) ℂ) :
    bipartiteMatrix (eastaInitialVec V_S0 V_E0) =
      V_S0 * Matrix.diagonal (fun _ : Fin d ↦ (Real.sqrt d : ℂ)⁻¹) * V_E0ᵀ := by
  ext i j
  simp only [bipartiteMatrix_apply, eastaInitialVec_apply, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Schmidt decomposition of `eastaInitialVec V_S0 V_E0`. -/
theorem isSchmidtDecomp_eastaInitialVec {s e : Type*} {d : ℕ} [Fintype s] [Fintype e]
    (hd : 0 < d) {V_S0 : Matrix s (Fin d) ℂ} {V_E0 : Matrix e (Fin d) ℂ}
    (hVS0 : IsOrthonormalCols V_S0) (hVE0 : IsOrthonormalCols V_E0) :
    IsSchmidtDecomp (eastaInitialVec V_S0 V_E0)
      (fun _ : Fin d ↦ (Real.sqrt d : ℂ)⁻¹) V_S0 V_E0 := by
  have hsq : (Real.sqrt d : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hd)))
  exact isSchmidtDecomp_iff.mpr
    ⟨hVS0, hVE0, fun _ ↦ hsq, bipartiteMatrix_eastaInitialVec V_S0 V_E0⟩

/-- `eastaInitialVec V_S0 V_E0` is a normalized unit vector for `0 < d`. -/
theorem isUnitVec_eastaInitialVec {s e : Type*} {d : ℕ} [Fintype s] [Fintype e]
    (hd : 0 < d) {V_S0 : Matrix s (Fin d) ℂ} {V_E0 : Matrix e (Fin d) ℂ}
    (hVS0 : IsOrthonormalCols V_S0) (hVE0 : IsOrthonormalCols V_E0) :
    IsUnitVec (eastaInitialVec V_S0 V_E0) := by
  let ψ := eastaInitialVec V_S0 V_E0
  let Ψ := bipartiteMatrix ψ
  have htr1 : (Ψ * Ψᴴ).trace = ((∑ p : s × e, ‖ψ p‖ ^ 2 : ℝ) : ℂ) :=
    trace_bipartiteMatrix_mul_conjTranspose ψ
  let D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun _ : Fin d ↦ (Real.sqrt d : ℂ)⁻¹
  have hbm : Ψ = V_S0 * D * V_E0ᵀ := bipartiteMatrix_eastaInitialVec V_S0 V_E0
  have hVEt : V_E0ᵀ * (V_E0ᵀ)ᴴ = 1 := by
    rw [show (V_E0ᵀ)ᴴ = (V_E0ᴴ)ᵀ from rfl, ← Matrix.transpose_mul,
      isOrthonormalCols_iff.mp hVE0, Matrix.transpose_one]
  have hD_norm : (Real.sqrt d : ℂ)⁻¹ * star ((Real.sqrt d : ℂ)⁻¹) = ((d : ℂ))⁻¹ := by
    have hstar : star ((Real.sqrt d : ℂ)⁻¹) = (Real.sqrt d : ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
    rw [hstar, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg d),
      Complex.ofReal_natCast]
  have htr2 : (Ψ * Ψᴴ).trace = 1 := by
    have hmul : Ψ * Ψᴴ = V_S0 * (D * Dᴴ) * V_S0ᴴ := by
      rw [hbm, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V_E0ᵀ (V_E0ᵀ)ᴴ, hVEt, Matrix.one_mul]
    rw [hmul, Matrix.trace_mul_cycle, isOrthonormalCols_iff.mp hVS0, Matrix.one_mul]
    simp only [D, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Pi.star_apply, hD_norm,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd.ne')
  rw [isUnitVec_iff]
  exact Complex.ofReal_inj.mp (htr1.symm.trans htr2)

/-- The Schmidt rank of `eastaInitialVec V_S0 V_E0` is full (`d = Fintype.card s`). -/
theorem schmidtRank_eastaInitialVec {s e : Type*} {d : ℕ} [Fintype s] [Fintype e]
    (hd : 0 < d) {V_S0 : Matrix s (Fin d) ℂ} {V_E0 : Matrix e (Fin d) ℂ}
    (hVS0 : IsOrthonormalCols V_S0) (hVE0 : IsOrthonormalCols V_E0) :
    schmidtRank (eastaInitialVec V_S0 V_E0) = d :=
  schmidtRank_of_isSchmidtDecomp (isSchmidtDecomp_eastaInitialVec hd hVS0 hVE0)

/-- If `s_k : ℝ → s → ℂ` is differentiable and normalized on `ℝ`, then the real part of the
Berry connection `⟨s_k(t), ∂_t s_k(t)⟩` vanishes identically: `Re ⟨s_k(t), ∂_t s_k(t)⟩ = 0`. -/
theorem re_inner_deriv_eq_zero_of_unit {s : Type*} [Fintype s]
    (s_k : ℝ → (s → ℂ)) (hs_diff : Differentiable ℝ s_k)
    (hs_unit : ∀ t : ℝ, IsUnitVec (s_k t)) (t : ℝ) :
    (∑ i : s, star (s_k t i) * deriv s_k t i).re = 0 := by
  have hcomp (i : s) : HasDerivAt (fun τ : ℝ ↦ s_k τ i) (deriv s_k t i) t :=
    hasDerivAt_pi.mp (hs_diff t).hasDerivAt i
  have hprod (i : s) :
      HasDerivAt (fun τ : ℝ ↦ star (s_k τ i) * s_k τ i)
        (star (deriv s_k t i) * s_k t i + star (s_k t i) * deriv s_k t i) t :=
    (hcomp i).star.mul (hcomp i)
  have hsum :
      HasDerivAt (fun τ : ℝ ↦ ∑ i : s, star (s_k τ i) * s_k τ i)
        (∑ i : s, (star (deriv s_k t i) * s_k t i + star (s_k t i) * deriv s_k t i)) t := by
    convert HasDerivAt.sum fun i _ ↦ hprod i using 1
    ext τ; simp
  have hconst : (fun τ : ℝ ↦ ∑ i : s, star (s_k τ i) * s_k τ i) = fun _ ↦ (1 : ℂ) := by
    ext τ
    simpa only [mul_comm] using (hs_unit τ).sum_mul_star
  rw [hconst] at hsum
  have hzero :
      (∑ i : s, (star (deriv s_k t i) * s_k t i + star (s_k t i) * deriv s_k t i)) = 0 :=
    hsum.unique (hasDerivAt_const t (1 : ℂ))
  have hre := congrArg Complex.re hzero
  simp only [Complex.re_sum, Complex.add_re, Complex.zero_re] at hre
  have hpair (i : s) :
      (star (deriv s_k t i) * s_k t i).re = (star (s_k t i) * deriv s_k t i).re := by
    have hst : star (star (s_k t i) * deriv s_k t i) = star (deriv s_k t i) * s_k t i := by
      simp [star_mul', mul_comm]
    rw [← hst, Complex.star_def, Complex.conj_re]
  simp_rw [hpair, ← two_mul, ← Finset.mul_sum] at hre
  rw [Complex.re_sum]
  linarith

/-- Total adiabatic phase `θ_k(t) = ∫_0^t E_k(τ) dτ - i ∫_0^t ⟨s_k(τ), ∂_τ s_k(τ)⟩ dτ`
(`eq:520`). -/
def adiabaticPhase {s : Type*} [Fintype s] (E_k : ℝ → ℝ) (s_k : ℝ → (s → ℂ)) (t : ℝ) : ℂ :=
  ((∫ τ in (0 : ℝ)..t, E_k τ : ℝ) : ℂ) -
    Complex.I * ∫ τ in (0 : ℝ)..t, ∑ i : s, star (s_k τ i) * deriv s_k τ i

/-- Definitional unfolding of `adiabaticPhase`. -/
theorem adiabaticPhase_def {s : Type*} [Fintype s] (E_k : ℝ → ℝ) (s_k : ℝ → (s → ℂ)) (t : ℝ) :
    adiabaticPhase E_k s_k t =
      ((∫ τ in (0 : ℝ)..t, E_k τ : ℝ) : ℂ) -
        Complex.I * ∫ τ in (0 : ℝ)..t, ∑ i : s, star (s_k τ i) * deriv s_k τ i := by rfl

/-- Evaluation of `adiabaticPhase`. -/
@[simp, grind =]
theorem adiabaticPhase_apply {s : Type*} [Fintype s] (E_k : ℝ → ℝ) (s_k : ℝ → (s → ℂ)) (t : ℝ) :
    adiabaticPhase E_k s_k t =
      ((∫ τ in (0 : ℝ)..t, E_k τ : ℝ) : ℂ) -
        Complex.I * ∫ τ in (0 : ℝ)..t, ∑ i : s, star (s_k τ i) * deriv s_k τ i := by rfl

/-- For any differentiable normalized eigenstate trajectory `s_k`, `adiabaticPhase E_k s_k t` is
purely real (`(adiabaticPhase E_k s_k t).im = 0`). -/
theorem theta_im_eq_zero {s : Type*} [Fintype s] (E_k : ℝ → ℝ) (s_k : ℝ → (s → ℂ))
    (hs_diff : Differentiable ℝ s_k) (hs_unit : ∀ τ : ℝ, IsUnitVec (s_k τ)) (t : ℝ) :
    (adiabaticPhase E_k s_k t).im = 0 := by
  let f : ℝ → ℂ := fun τ ↦ ∑ i : s, star (s_k τ i) * deriv s_k τ i
  rw [adiabaticPhase_def]
  change (((∫ τ in (0 : ℝ)..t, E_k τ : ℝ) : ℂ) - Complex.I * ∫ τ in (0 : ℝ)..t, f τ).im = 0
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.I_mul_im, zero_sub, neg_eq_zero]
  by_cases hf : IntervalIntegrable f MeasureTheory.volume 0 t
  · have hcomm := Complex.reCLM.intervalIntegral_comp_comm hf
    simp only [Complex.reCLM_apply] at hcomm
    rw [← hcomm]
    have hzero : (fun τ ↦ (f τ).re) = fun _ ↦ (0 : ℝ) :=
      funext fun τ ↦ re_inner_deriv_eq_zero_of_unit s_k hs_diff hs_unit τ
    rw [hzero, intervalIntegral.integral_zero]
  · rw [intervalIntegral.integral_undef hf, Complex.zero_re]

/-- Adiabatically evolved state `|φ_k(t)⟩ = e^{-i θ_k(t)} |s_k(t)⟩` (`eq:516`). -/
def adiabaticEvolvedVec {s : Type*} (θ : ℂ) (s_t : s → ℂ) : s → ℂ :=
  Complex.exp (-Complex.I * θ) • s_t

/-- Definitional unfolding of `adiabaticEvolvedVec`. -/
theorem adiabaticEvolvedVec_def {s : Type*} (θ : ℂ) (s_t : s → ℂ) :
    adiabaticEvolvedVec θ s_t = Complex.exp (-Complex.I * θ) • s_t := by rfl

/-- Entrywise evaluation of `adiabaticEvolvedVec`. -/
@[simp, grind =]
theorem adiabaticEvolvedVec_apply {s : Type*} (θ : ℂ) (s_t : s → ℂ) (i : s) :
    adiabaticEvolvedVec θ s_t i = Complex.exp (-Complex.I * θ) * s_t i := by rfl

/-- Counterdiabatic evolution matrix `U_cd(t) = ∑_k |φ_k(t)⟩⟨s_k(0)|` (`eq:512`). -/
def counterdiabaticMatrix {s : Type*} {d : ℕ} (V_S0 V_St : Matrix s (Fin d) ℂ)
    (θ : Fin d → ℂ) : Matrix s s ℂ :=
  ∑ k : Fin d, ketbra (adiabaticEvolvedVec (θ k) (fun i ↦ V_St i k)) (fun i ↦ V_S0 i k)

/-- Definitional unfolding of `counterdiabaticMatrix`. -/
theorem counterdiabaticMatrix_def {s : Type*} {d : ℕ} (V_S0 V_St : Matrix s (Fin d) ℂ)
    (θ : Fin d → ℂ) :
    counterdiabaticMatrix V_S0 V_St θ =
      ∑ k : Fin d, ketbra (adiabaticEvolvedVec (θ k) (fun i ↦ V_St i k)) (fun i ↦ V_S0 i k) := by
  rfl

/-- Matrix factorization `U_cd(t) = V_St * diagonal (e^{-i θ_k}) * V_S0ᴴ`. -/
theorem counterdiabaticMatrix_eq_mul {s : Type*} {d : ℕ} (V_S0 V_St : Matrix s (Fin d) ℂ)
    (θ : Fin d → ℂ) :
    counterdiabaticMatrix V_S0 V_St θ =
      V_St * Matrix.diagonal (fun k ↦ Complex.exp (-Complex.I * θ k)) * V_S0ᴴ := by
  ext i j
  simp only [counterdiabaticMatrix_def, Matrix.sum_apply, ketbra_apply, adiabaticEvolvedVec_apply,
    Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma exp_neg_I_mul_star_of_im_eq_zero {θ : ℂ} (hθ : θ.im = 0) :
    Complex.exp (-Complex.I * θ) * star (Complex.exp (-Complex.I * θ)) = 1 := by
  have hθ_real : θ = (θ.re : ℂ) := Complex.ext rfl hθ
  rw [hθ_real, Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg, ← Complex.exp_add]
  ring_nf
  simp

/-- `counterdiabaticMatrix` is unitary whenever `V_S0, V_St` are orthonormal bases and `θ` is
real. -/
theorem counterdiabaticMatrix_mem_unitaryGroup {s : Type*} {d : ℕ} [Fintype s] [DecidableEq s]
    (hdS : d = Fintype.card s) {V_S0 V_St : Matrix s (Fin d) ℂ}
    (hVS0 : IsOrthonormalCols V_S0) (hVSt : IsOrthonormalCols V_St)
    {θ : Fin d → ℂ} (hθ : ∀ k, (θ k).im = 0) :
    counterdiabaticMatrix V_S0 V_St θ ∈ Matrix.unitaryGroup s ℂ := by
  let D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun k ↦ Complex.exp (-Complex.I * θ k)
  have hDD : D * Dᴴ = 1 := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.diagonal_apply_eq, Pi.star_apply, Matrix.one_apply_eq]
      exact exp_neg_I_mul_star_of_im_eq_zero (hθ a)
    · simp [hab]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, counterdiabaticMatrix_eq_mul]
  calc (V_St * D * V_S0ᴴ) * (V_St * D * V_S0ᴴ)ᴴ
      = V_St * D * (V_S0ᴴ * V_S0) * Dᴴ * V_Stᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = V_St * (D * Dᴴ) * V_Stᴴ := by
        rw [isOrthonormalCols_iff.mp hVS0, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [hDD, Matrix.mul_one, isOrthonormalCols_mul_conjTranspose_eq_one hVSt hdS]

/-- Counterdiabatic unitary `U_cd(t) ∈ Matrix.unitaryGroup s ℂ` (`eq:512`). -/
def counterdiabaticUnitary {s : Type*} {d : ℕ} [Fintype s] [DecidableEq s]
    (hdS : d = Fintype.card s) {V_S0 V_St : Matrix s (Fin d) ℂ}
    (hVS0 : IsOrthonormalCols V_S0) (hVSt : IsOrthonormalCols V_St)
    {θ : Fin d → ℂ} (hθ : ∀ k, (θ k).im = 0) : Matrix.unitaryGroup s ℂ :=
  ⟨counterdiabaticMatrix V_S0 V_St θ,
    counterdiabaticMatrix_mem_unitaryGroup hdS hVS0 hVSt hθ⟩

/-- Underlying matrix of `counterdiabaticUnitary`. -/
@[simp, grind =]
theorem coe_counterdiabaticUnitary {s : Type*} {d : ℕ} [Fintype s] [DecidableEq s]
    (hdS : d = Fintype.card s) {V_S0 V_St : Matrix s (Fin d) ℂ}
    (hVS0 : IsOrthonormalCols V_S0) (hVSt : IsOrthonormalCols V_St)
    {θ : Fin d → ℂ} (hθ : ∀ k, (θ k).im = 0) :
    (counterdiabaticUnitary hdS hVS0 hVSt hθ : Matrix s s ℂ) =
      counterdiabaticMatrix V_S0 V_St θ := by rfl

/-- **Figure 1 Projective Measurement Step**: after evolving `|ψ(0)⟩` under `U_cd(t) ⊗ I_E`,
projecting `E` onto `|e_k(0)⟩⟨e_k(0)|` produces `d⁻¹ • |φ_k(t)⟩⟨φ_k(t)| ⊗ |e_k(0)⟩⟨e_k(0)|`
with outcome probability `(Fintype.card s : ℝ)⁻¹` and normalized conditional system state
`CStarMatrix.pureState (adiabaticEvolvedVec (θ k) s_k) = CStarMatrix.pureState s_k`. -/
theorem easta_projection_prepares_adiabatic_state {s e : Type*} {d : ℕ}
    [Fintype s] [Fintype e] [DecidableEq s] [DecidableEq e] [Nonempty s]
    (hdS : d = Fintype.card s) {V_S0 V_St : Matrix s (Fin d) ℂ} {V_E0 : Matrix e (Fin d) ℂ}
    (hVS0 : IsOrthonormalCols V_S0) (hVSt : IsOrthonormalCols V_St)
    (hVE0 : IsOrthonormalCols V_E0) {θ : Fin d → ℂ} (hθ : ∀ k, (θ k).im = 0) (k : Fin d) :
    let ψ₀ := eastaInitialVec V_S0 V_E0
    let U_cd := counterdiabaticUnitary hdS hVS0 hVSt hθ
    let ψ_t := ((U_cd : Matrix s s ℂ) ⊗ₖ (1 : Matrix e e ℂ)) *ᵥ ψ₀
    let e_k : e → ℂ := fun j ↦ V_E0 j k
    let s_k : s → ℂ := fun i ↦ V_St i k
    let φ_k := adiabaticEvolvedVec (θ k) s_k
    let P_k := (1 : Matrix s s ℂ) ⊗ₖ ketbra e_k e_k
    P_k *ᵥ ψ_t = (Real.sqrt d : ℂ)⁻¹ • (fun p ↦ φ_k p.1 * e_k p.2) ∧
    CStarMatrix.ofMatrix (P_k * Matrix.pureVecDensity ψ_t * P_kᴴ) =
      ((Fintype.card s : ℝ)⁻¹ : ℂ) •
        CStarMatrix.ofMatrix (Matrix.pureVecDensity φ_k ⊗ₖ Matrix.pureVecDensity e_k) ∧
    (P_k * Matrix.pureVecDensity ψ_t * P_kᴴ).trace = ((Fintype.card s : ℝ)⁻¹ : ℂ) ∧
    CStarMatrix.pureState φ_k = CStarMatrix.pureState s_k ∧
    (Fintype.card s : ℂ) •
      reducedLeft (CStarMatrix.ofMatrix (P_k * Matrix.pureVecDensity ψ_t * P_kᴴ)) =
      CStarMatrix.pureState s_k := by
  intro ψ₀ U_cd ψ_t e_k s_k φ_k P_k
  let D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun m ↦ Complex.exp (-Complex.I * θ m)
  have hbm_t : bipartiteMatrix ψ_t = (Real.sqrt d : ℂ)⁻¹ • (V_St * D * V_E0ᵀ) := by
    rw [show ψ_t = ((U_cd : Matrix s s ℂ) ⊗ₖ (1 : Matrix e e ℂ)) *ᵥ ψ₀ from rfl,
      bipartiteMatrix_kronecker_mulVec, Matrix.transpose_one, Matrix.mul_one,
      coe_counterdiabaticUnitary, counterdiabaticMatrix_eq_mul,
      bipartiteMatrix_eastaInitialVec, diagonal_const_eq_smul_one, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V_S0ᴴ V_S0, isOrthonormalCols_iff.mp hVS0, Matrix.one_mul]
  have hVE0_dot : V_E0ᵀ * starEntrywise V_E0 = 1 := transpose_mul_starEntrywise_of_cols hVE0
  have hmulVec : P_k *ᵥ ψ_t = (Real.sqrt d : ℂ)⁻¹ • (fun p ↦ φ_k p.1 * e_k p.2) := by
    rw [← bipartiteMatrix_inj, show P_k = (1 : Matrix s s ℂ) ⊗ₖ ketbra e_k e_k from rfl,
      bipartiteMatrix_kronecker_mulVec, Matrix.one_mul, hbm_t, Matrix.smul_mul,
      Matrix.mul_assoc (V_St * D)]
    ext i j
    have hmul_row (m : Fin d) :
        (V_E0ᵀ * (ketbra e_k e_k)ᵀ) m j = if m = k then e_k j else 0 := by
      rw [Matrix.mul_apply]
      have hdot := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M m k) hVE0_dot
      simp only [Matrix.mul_apply, Matrix.transpose_apply, starEntrywise_apply,
        Matrix.one_apply] at hdot
      calc ∑ x : e, V_E0ᵀ m x * (ketbra e_k e_k)ᵀ x j
          = (∑ x : e, V_E0 x m * star (V_E0 x k)) * V_E0 j k := by
            simp only [ketbra_apply, Matrix.transpose_apply, e_k]
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ ↦ by ring
        _ = (if m = k then 1 else 0) * V_E0 j k := by rw [hdot]
        _ = if m = k then e_k j else 0 := by split_ifs <;> simp [e_k]
    simp only [bipartiteMatrix_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    congr 1
    rw [Matrix.mul_apply]
    simp_rw [hmul_row]
    rw [Finset.sum_eq_single k (fun m _ hm ↦ by simp [hm]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [↓reduceIte, D, Matrix.mul_diagonal, φ_k, s_k, adiabaticEvolvedVec_apply]
    ring
  have hdens :
      P_k * Matrix.pureVecDensity ψ_t * P_kᴴ =
        ((Fintype.card s : ℝ)⁻¹ : ℂ) •
          (Matrix.pureVecDensity φ_k ⊗ₖ Matrix.pureVecDensity e_k) := by
    have hmul : P_k * Matrix.pureVecDensity ψ_t * P_kᴴ = Matrix.pureVecDensity (P_k *ᵥ ψ_t) := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.pureVecDensity_apply, Matrix.conjTranspose_apply,
        Matrix.mulVec, dotProduct]
      calc ∑ x, (∑ y, P_k a y * (ψ_t y * star (ψ_t x))) * star (P_k b x)
          = ∑ x, (∑ y, P_k a y * ψ_t y) * (star (ψ_t x) * star (P_k b x)) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            exact Finset.sum_congr rfl fun y _ ↦ by ring
        _ = (∑ y, P_k a y * ψ_t y) * star (∑ x, P_k b x * ψ_t x) := by
            rw [← Finset.mul_sum]; simp [star_mul', mul_comm]
    rw [hmul, hmulVec]
    have hsc : (Real.sqrt d : ℂ)⁻¹ * star ((Real.sqrt d : ℂ)⁻¹) =
        ((Fintype.card s : ℝ)⁻¹ : ℂ) := by
      have hstar : star ((Real.sqrt d : ℂ)⁻¹) = (Real.sqrt d : ℂ)⁻¹ := by
        rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
      rw [hstar, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg d), hdS]
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp only [Matrix.pureVecDensity_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply,
      Matrix.kronecker_apply, star_mul']
    rw [mul_mul_mul_comm ((Real.sqrt d : ℂ)⁻¹), hsc]; ring
  have hpure_eq : CStarMatrix.pureState φ_k = CStarMatrix.pureState s_k := by
    ext i j
    simp only [CStarMatrix.pureState_apply, φ_k, adiabaticEvolvedVec_apply, star_mul']
    rw [mul_mul_mul_comm, exp_neg_I_mul_star_of_im_eq_zero (hθ k), one_mul]
  have htr_e : (Matrix.pureVecDensity e_k).trace = 1 := by
    have hdot := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M k k)
      (isOrthonormalCols_iff.mp hVE0)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte] at hdot
    simpa only [Matrix.trace, Matrix.diag_apply, Matrix.pureVecDensity_apply, e_k, mul_comm] using
      hdot
  have htr_s : (Matrix.pureVecDensity φ_k).trace = 1 := by
    have hdot := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M k k)
      (isOrthonormalCols_iff.mp hVSt)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte] at hdot
    have h2 : Matrix.pureVecDensity φ_k = Matrix.pureVecDensity s_k := by
      simpa only [ofMatrix_symm_pureState] using congrArg CStarMatrix.ofMatrix.symm hpure_eq
    simpa only [h2, Matrix.trace, Matrix.diag_apply, Matrix.pureVecDensity_apply, s_k,
      mul_comm] using hdot
  have htr : (P_k * Matrix.pureVecDensity ψ_t * P_kᴴ).trace = ((Fintype.card s : ℝ)⁻¹ : ℂ) := by
    rw [hdens, Matrix.trace_smul, Matrix.trace_kronecker, htr_s, htr_e, mul_one, smul_eq_mul,
      mul_one]
  have hred : (Fintype.card s : ℂ) •
      reducedLeft (CStarMatrix.ofMatrix (P_k * Matrix.pureVecDensity ψ_t * P_kᴴ)) =
      CStarMatrix.pureState s_k := by
    rw [hdens, reducedLeft_def, CStarMatrix.partialTraceRightCP_def]
    simp only [Equiv.symm_apply_apply, Matrix.partialTraceRight_smul,
      Matrix.partialTraceRight_kronecker, htr_e, one_smul]
    have hc : (Fintype.card s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [← hpure_eq]; ext a b
    simp only [CStarMatrix.smul_apply, CStarMatrix.ofMatrix_apply, CStarMatrix.pureState_apply,
      Matrix.pureVecDensity_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_natCast,
      ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  exact ⟨hmulVec, by rw [hdens]; rfl, htr, hpure_eq, hred⟩

/-- Repaired Eq. `(532)` matrix elements
`(U_E(t))_{m,n} = e^{-i θ_m(t)} ⟨s_n(0)| U_S†(t) |s_m(t)⟩` in the `{|e_k(0)⟩}` basis
(removing the erroneous `∑_{m,n}`). -/
def eastaEnvBasisMatrix {s : Type*} {d : ℕ} [Fintype s] (V_S0 V_St : Matrix s (Fin d) ℂ)
    (θ : Fin d → ℂ) (U_S : Matrix s s ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun m n ↦ Complex.exp (-Complex.I * θ m) *
    ∑ i : s, ∑ j : s, star (V_S0 i n) * U_Sᴴ i j * V_St j m

/-- Definitional unfolding of `eastaEnvBasisMatrix`. -/
theorem eastaEnvBasisMatrix_def {s : Type*} {d : ℕ} [Fintype s]
    (V_S0 V_St : Matrix s (Fin d) ℂ) (θ : Fin d → ℂ) (U_S : Matrix s s ℂ) :
    eastaEnvBasisMatrix V_S0 V_St θ U_S =
      Matrix.of fun m n ↦ Complex.exp (-Complex.I * θ m) *
        ∑ i : s, ∑ j : s, star (V_S0 i n) * U_Sᴴ i j * V_St j m := by rfl

/-- Entrywise evaluation of `eastaEnvBasisMatrix`. -/
@[simp, grind =]
theorem eastaEnvBasisMatrix_apply {s : Type*} {d : ℕ} [Fintype s]
    (V_S0 V_St : Matrix s (Fin d) ℂ) (θ : Fin d → ℂ) (U_S : Matrix s s ℂ) (m n : Fin d) :
    eastaEnvBasisMatrix V_S0 V_St θ U_S m n =
      Complex.exp (-Complex.I * θ m) *
        ∑ i : s, ∑ j : s, star (V_S0 i n) * U_Sᴴ i j * V_St j m := by rfl

/-- `eastaEnvBasisMatrix` factors as `diagonal (e^{-i θ_m}) * (V_S0ᴴ * U_Sᴴ * V_St)ᵀ`. -/
theorem eastaEnvBasisMatrix_eq_mul {s : Type*} {d : ℕ} [Fintype s]
    (V_S0 V_St : Matrix s (Fin d) ℂ) (θ : Fin d → ℂ) (U_S : Matrix s s ℂ) :
    eastaEnvBasisMatrix V_S0 V_St θ U_S =
      Matrix.diagonal (fun m ↦ Complex.exp (-Complex.I * θ m)) * (V_S0ᴴ * U_Sᴴ * V_St)ᵀ := by
  ext m n
  rw [eastaEnvBasisMatrix_apply, Matrix.diagonal_mul]
  simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [Finset.sum_mul, mul_assoc]

/-- `eastaEnvBasisMatrix` is unitary whenever `V_S0, V_St` are orthonormal bases, `θ` is real,
and `U_S` is unitary. -/
theorem eastaEnvBasisMatrix_mem_unitaryGroup {s : Type*} {d : ℕ} [Fintype s] [DecidableEq s]
    (hdS : d = Fintype.card s) {V_S0 V_St : Matrix s (Fin d) ℂ}
    (hVS0 : IsOrthonormalCols V_S0) (hVSt : IsOrthonormalCols V_St)
    {θ : Fin d → ℂ} (hθ : ∀ k, (θ k).im = 0) (U_S : Matrix.unitaryGroup s ℂ) :
    eastaEnvBasisMatrix V_S0 V_St θ (U_S : Matrix s s ℂ) ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  let W : Matrix (Fin d) (Fin d) ℂ := V_S0ᴴ * (U_S : Matrix s s ℂ)ᴴ * V_St
  have hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    calc W * Wᴴ = V_S0ᴴ * (U_S : Matrix s s ℂ)ᴴ * (V_St * V_Stᴴ) *
            (U_S : Matrix s s ℂ) * V_S0 := by
          simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
      _ = V_S0ᴴ * ((U_S : Matrix s s ℂ)ᴴ * (U_S : Matrix s s ℂ)) * V_S0 := by
          rw [isOrthonormalCols_mul_conjTranspose_eq_one hVSt hdS, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [unitary_conj_mul U_S, Matrix.mul_one, isOrthonormalCols_iff.mp hVS0]
  have hWt : Wᵀ ∈ Matrix.unitaryGroup (Fin d) ℂ := Matrix.transpose_mem_unitaryGroup_iff.mpr hW
  let D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun m ↦ Complex.exp (-Complex.I * θ m)
  have hD : D ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.diagonal_apply_eq, Pi.star_apply, Matrix.one_apply_eq]
      exact exp_neg_I_mul_star_of_im_eq_zero (hθ a)
    · simp [hab]
  rw [eastaEnvBasisMatrix_eq_mul]
  exact Submonoid.mul_mem _ hD hWt

/-- The environment unitary operator `U_E(t) = V_E0 * eastaEnvBasisMatrix * V_E0ᴴ` on `e`. -/
def eastaEnvUnitaryMatrix {s e : Type*} {d : ℕ} [Fintype s]
    (V_S0 V_St : Matrix s (Fin d) ℂ) (V_E0 : Matrix e (Fin d) ℂ)
    (θ : Fin d → ℂ) (U_S : Matrix s s ℂ) : Matrix e e ℂ :=
  V_E0 * eastaEnvBasisMatrix V_S0 V_St θ U_S * V_E0ᴴ

/-- Definitional unfolding of `eastaEnvUnitaryMatrix`. -/
theorem eastaEnvUnitaryMatrix_def {s e : Type*} {d : ℕ} [Fintype s]
    (V_S0 V_St : Matrix s (Fin d) ℂ) (V_E0 : Matrix e (Fin d) ℂ)
    (θ : Fin d → ℂ) (U_S : Matrix s s ℂ) :
    eastaEnvUnitaryMatrix V_S0 V_St V_E0 θ U_S =
      V_E0 * eastaEnvBasisMatrix V_S0 V_St θ U_S * V_E0ᴴ := by rfl

/-- `eastaEnvUnitaryMatrix` belongs to `Matrix.unitaryGroup e ℂ`. -/
theorem eastaEnvUnitaryMatrix_mem_unitaryGroup {s e : Type*} {d : ℕ}
    [Fintype s] [Fintype e] [DecidableEq s] [DecidableEq e]
    (hdS : d = Fintype.card s) (hdE : d = Fintype.card e)
    {V_S0 V_St : Matrix s (Fin d) ℂ} {V_E0 : Matrix e (Fin d) ℂ}
    (hVS0 : IsOrthonormalCols V_S0) (hVSt : IsOrthonormalCols V_St)
    (hVE0 : IsOrthonormalCols V_E0) {θ : Fin d → ℂ} (hθ : ∀ k, (θ k).im = 0)
    (U_S : Matrix.unitaryGroup s ℂ) :
    eastaEnvUnitaryMatrix V_S0 V_St V_E0 θ (U_S : Matrix s s ℂ) ∈ Matrix.unitaryGroup e ℂ := by
  let M : Matrix.unitaryGroup (Fin d) ℂ :=
    ⟨eastaEnvBasisMatrix V_S0 V_St θ (U_S : Matrix s s ℂ),
      eastaEnvBasisMatrix_mem_unitaryGroup hdS hVS0 hVSt hθ U_S⟩
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, eastaEnvUnitaryMatrix_def]
  calc (V_E0 * (M : Matrix (Fin d) (Fin d) ℂ) * V_E0ᴴ) *
          (V_E0 * (M : Matrix (Fin d) (Fin d) ℂ) * V_E0ᴴ)ᴴ
      = V_E0 * (M : Matrix (Fin d) (Fin d) ℂ) * (V_E0ᴴ * V_E0) *
          (M : Matrix (Fin d) (Fin d) ℂ)ᴴ * V_E0ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = V_E0 * ((M : Matrix (Fin d) (Fin d) ℂ) * (M : Matrix (Fin d) (Fin d) ℂ)ᴴ) * V_E0ᴴ := by
        rw [isOrthonormalCols_iff.mp hVE0, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [unitary_mul_conj M, Matrix.mul_one,
                    isOrthonormalCols_mul_conjTranspose_eq_one hVE0 hdE]

/-- Bundled environment unitary `U_E(t) ∈ Matrix.unitaryGroup e ℂ` for EASTA. -/
def eastaEnvUnitary {s e : Type*} {d : ℕ} [Fintype s] [Fintype e] [DecidableEq s] [DecidableEq e]
    (hdS : d = Fintype.card s) (hdE : d = Fintype.card e)
    {V_S0 V_St : Matrix s (Fin d) ℂ} {V_E0 : Matrix e (Fin d) ℂ}
    (hVS0 : IsOrthonormalCols V_S0) (hVSt : IsOrthonormalCols V_St)
    (hVE0 : IsOrthonormalCols V_E0) {θ : Fin d → ℂ} (hθ : ∀ k, (θ k).im = 0)
    (U_S : Matrix.unitaryGroup s ℂ) : Matrix.unitaryGroup e ℂ :=
  ⟨eastaEnvUnitaryMatrix V_S0 V_St V_E0 θ (U_S : Matrix s s ℂ),
    eastaEnvUnitaryMatrix_mem_unitaryGroup hdS hdE hVS0 hVSt hVE0 hθ U_S⟩

/-- Underlying matrix of `eastaEnvUnitary`. -/
@[simp, grind =]
theorem coe_eastaEnvUnitary {s e : Type*} {d : ℕ} [Fintype s] [Fintype e]
    [DecidableEq s] [DecidableEq e] (hdS : d = Fintype.card s) (hdE : d = Fintype.card e)
    {V_S0 V_St : Matrix s (Fin d) ℂ} {V_E0 : Matrix e (Fin d) ℂ}
    (hVS0 : IsOrthonormalCols V_S0) (hVSt : IsOrthonormalCols V_St)
    (hVE0 : IsOrthonormalCols V_E0) {θ : Fin d → ℂ} (hθ : ∀ k, (θ k).im = 0)
    (U_S : Matrix.unitaryGroup s ℂ) :
    (eastaEnvUnitary hdS hdE hVS0 hVSt hVE0 hθ U_S : Matrix e e ℂ) =
      eastaEnvUnitaryMatrix V_S0 V_St V_E0 θ (U_S : Matrix s s ℂ) := by rfl

/-- **EASTA Unitary Realization (`eq:EASTA`)**: `(U_S ⊗ U_E) |ψ(0)⟩ = (U_cd ⊗ I_E) |ψ(0)⟩`
for `U_E = eastaEnvUnitary`. -/
theorem easta_env_unitary_eq {s e : Type*} {d : ℕ} [Fintype s] [Fintype e]
    [DecidableEq s] [DecidableEq e] (hdS : d = Fintype.card s) (hdE : d = Fintype.card e)
    {V_S0 V_St : Matrix s (Fin d) ℂ} {V_E0 : Matrix e (Fin d) ℂ}
    (hVS0 : IsOrthonormalCols V_S0) (hVSt : IsOrthonormalCols V_St)
    (hVE0 : IsOrthonormalCols V_E0) {θ : Fin d → ℂ} (hθ : ∀ k, (θ k).im = 0)
    (U_S : Matrix.unitaryGroup s ℂ) :
    ((U_S : Matrix s s ℂ) ⊗ₖ
      (eastaEnvUnitary hdS hdE hVS0 hVSt hVE0 hθ U_S : Matrix e e ℂ)) *ᵥ
        eastaInitialVec V_S0 V_E0 =
      ((counterdiabaticUnitary hdS hVS0 hVSt hθ : Matrix s s ℂ) ⊗ₖ (1 : Matrix e e ℂ)) *ᵥ
        eastaInitialVec V_S0 V_E0 := by
  rw [← bipartiteMatrix_inj, bipartiteMatrix_kronecker_mulVec, bipartiteMatrix_kronecker_mulVec,
    bipartiteMatrix_eastaInitialVec, Matrix.transpose_one, Matrix.mul_one,
    coe_counterdiabaticUnitary, counterdiabaticMatrix_eq_mul, coe_eastaEnvUnitary,
    eastaEnvUnitaryMatrix_def, eastaEnvBasisMatrix_eq_mul]
  let D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun m ↦ Complex.exp (-Complex.I * θ m)
  let c : ℂ := (Real.sqrt d : ℂ)⁻¹
  have hLHS :
      (U_S : Matrix s s ℂ) * (V_S0 * Matrix.diagonal (fun _ : Fin d ↦ c) * V_E0ᵀ) *
        (V_E0 * (D * (V_S0ᴴ * (U_S : Matrix s s ℂ)ᴴ * V_St)ᵀ) * V_E0ᴴ)ᵀ =
        c • (V_St * D * V_E0ᵀ) := by
    have hUt : (V_E0 * (D * (V_S0ᴴ * (U_S : Matrix s s ℂ)ᴴ * V_St)ᵀ) * V_E0ᴴ)ᵀ =
        starEntrywise V_E0 * ((V_S0ᴴ * (U_S : Matrix s s ℂ)ᴴ * V_St) * D) * V_E0ᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.diagonal_transpose,
        ← starEntrywise_eq_conjTranspose_transpose]
      simp only [D, Matrix.mul_assoc]
    rw [hUt, diagonal_const_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V_E0ᵀ (starEntrywise V_E0),
      transpose_mul_starEntrywise_of_cols hVE0, Matrix.one_mul,
      ← Matrix.mul_assoc V_S0 V_S0ᴴ,
      isOrthonormalCols_mul_conjTranspose_eq_one hVS0 hdS, Matrix.one_mul,
      ← Matrix.mul_assoc (U_S : Matrix s s ℂ) (U_S : Matrix s s ℂ)ᴴ, unitary_mul_conj U_S,
      Matrix.one_mul]
  have hRHS :
      V_St * D * V_S0ᴴ * (V_S0 * Matrix.diagonal (fun _ : Fin d ↦ c) * V_E0ᵀ) =
        c • (V_St * D * V_E0ᵀ) := by
    rw [diagonal_const_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V_S0ᴴ V_S0, isOrthonormalCols_iff.mp hVS0, Matrix.one_mul]
  exact hLHS.trans hRHS.symm

/-- Envariance formulation of EASTA (`eq:539`): `((U_cd† U_S) ⊗ U_E) |ψ(0)⟩ = |ψ(0)⟩`. -/
theorem easta_env_unitary_eq_539 {s e : Type*} {d : ℕ} [Fintype s] [Fintype e]
    [DecidableEq s] [DecidableEq e] (hdS : d = Fintype.card s) (hdE : d = Fintype.card e)
    {V_S0 V_St : Matrix s (Fin d) ℂ} {V_E0 : Matrix e (Fin d) ℂ}
    (hVS0 : IsOrthonormalCols V_S0) (hVSt : IsOrthonormalCols V_St)
    (hVE0 : IsOrthonormalCols V_E0) {θ : Fin d → ℂ} (hθ : ∀ k, (θ k).im = 0)
    (U_S : Matrix.unitaryGroup s ℂ) :
    ((((counterdiabaticUnitary hdS hVS0 hVSt hθ : Matrix s s ℂ)ᴴ * (U_S : Matrix s s ℂ)) ⊗ₖ
      (eastaEnvUnitary hdS hdE hVS0 hVSt hVE0 hθ U_S : Matrix e e ℂ))) *ᵥ
        eastaInitialVec V_S0 V_E0 =
      eastaInitialVec V_S0 V_E0 := by
  let U_cd := counterdiabaticUnitary hdS hVS0 hVSt hθ
  let U_E := eastaEnvUnitary hdS hdE hVS0 hVSt hVE0 hθ U_S
  have h1 := congrArg (((U_cd : Matrix s s ℂ)ᴴ ⊗ₖ (1 : Matrix e e ℂ)).mulVec)
    (easta_env_unitary_eq hdS hdE hVS0 hVSt hVE0 hθ U_S)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, unitary_conj_mul U_cd,
    Matrix.one_kronecker_one, Matrix.one_mulVec] at h1
  exact h1

/-- **Uniqueness of `eastaEnvUnitary`**: `eastaEnvUnitary` is the unique unitary `U_E` satisfying
`(U_S ⊗ U_E) |ψ(0)⟩ = (U_cd ⊗ I_E) |ψ(0)⟩` (`eq:EASTA`). -/
theorem easta_env_unitary_unique {s e : Type*} {d : ℕ} [Fintype s] [Fintype e]
    [DecidableEq s] [DecidableEq e] [Nonempty s]
    (hdS : d = Fintype.card s) (hdE : d = Fintype.card e)
    {V_S0 V_St : Matrix s (Fin d) ℂ} {V_E0 : Matrix e (Fin d) ℂ}
    (hVS0 : IsOrthonormalCols V_S0) (hVSt : IsOrthonormalCols V_St)
    (hVE0 : IsOrthonormalCols V_E0) {θ : Fin d → ℂ} (hθ : ∀ k, (θ k).im = 0)
    (U_S : Matrix.unitaryGroup s ℂ) (U_E : Matrix.unitaryGroup e ℂ)
    (hEASTA : ((U_S : Matrix s s ℂ) ⊗ₖ (U_E : Matrix e e ℂ)) *ᵥ eastaInitialVec V_S0 V_E0 =
      ((counterdiabaticUnitary hdS hVS0 hVSt hθ : Matrix s s ℂ) ⊗ₖ (1 : Matrix e e ℂ)) *ᵥ
        eastaInitialVec V_S0 V_E0) :
    U_E = eastaEnvUnitary hdS hdE hVS0 hVSt hVE0 hθ U_S := by
  have hd : 0 < d := hdS ▸ Fintype.card_pos
  let U_cd := counterdiabaticUnitary hdS hVS0 hVSt hθ
  let U_eff : Matrix.unitaryGroup s ℂ := star U_cd * U_S
  have hU_eff : (U_eff : Matrix s s ℂ) = (U_cd : Matrix s s ℂ)ᴴ * (U_S : Matrix s s ℂ) := by
    simp [U_eff, Matrix.star_eq_conjTranspose]
  have h1 : ((U_eff : Matrix s s ℂ) ⊗ₖ (U_E : Matrix e e ℂ)) *ᵥ eastaInitialVec V_S0 V_E0 =
      eastaInitialVec V_S0 V_E0 := by
    have hmul := congrArg (((U_cd : Matrix s s ℂ)ᴴ ⊗ₖ (1 : Matrix e e ℂ)).mulVec) hEASTA
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, unitary_conj_mul U_cd,
      Matrix.one_kronecker_one, Matrix.one_mulVec, ← hU_eff] at hmul
    exact hmul
  have h2 : ((U_eff : Matrix s s ℂ) ⊗ₖ
      (eastaEnvUnitary hdS hdE hVS0 hVSt hVE0 hθ U_S : Matrix e e ℂ)) *ᵥ
        eastaInitialVec V_S0 V_E0 = eastaInitialVec V_S0 V_E0 := by
    rw [hU_eff]
    exact easta_env_unitary_eq_539 hdS hdE hVS0 hVSt hVE0 hθ U_S
  exact unitary_envariance_unique_of_card_eq (isSchmidtDecomp_eastaInitialVec hd hVS0 hVE0) hdE
    U_eff U_E (eastaEnvUnitary hdS hdE hVS0 hVSt hVE0 hθ U_S) h1 h2

/-- **Non-Unitary EASTA No-Go Theorem** (Section 4.1, lines 537–540): if local CPTP channels
`(Φ_S, Φ_E)` reproduce the counterdiabatic evolution `(U_cd ⊗ I_E)` on `|ψ(0)⟩⟨ψ(0)|`, then both
`Φ_S` and `Φ_E` must be unitary channels. -/
theorem easta_no_go_nonunitary {s e : Type*} {d : ℕ} [Fintype s] [Fintype e]
    [DecidableEq s] [DecidableEq e] [Nonempty s]
    (hdS : d = Fintype.card s) (hdE : d = Fintype.card e)
    {V_S0 V_St : Matrix s (Fin d) ℂ} {V_E0 : Matrix e (Fin d) ℂ}
    (hVS0 : IsOrthonormalCols V_S0) (hVSt : IsOrthonormalCols V_St)
    (hVE0 : IsOrthonormalCols V_E0) {θ : Fin d → ℂ} (hθ : ∀ k, (θ k).im = 0)
    {Φ_S : QuantumChannel s s} {Φ_E : QuantumChannel e e}
    (h : (Φ_S.kronecker Φ_E) (CStarMatrix.pureState (eastaInitialVec V_S0 V_E0)) =
      ((unitaryQuantumChannel (counterdiabaticUnitary hdS hVS0 hVSt hθ)).kronecker
        (QuantumChannel.id e)) (CStarMatrix.pureState (eastaInitialVec V_S0 V_E0))) :
    (∃ U_S' : Matrix.unitaryGroup s ℂ, Φ_S = unitaryQuantumChannel U_S') ∧
    (∃ U_E' : Matrix.unitaryGroup e ℂ, Φ_E = unitaryQuantumChannel U_E') := by
  have hd : 0 < d := hdS ▸ Fintype.card_pos
  let U_cd := counterdiabaticUnitary hdS hVS0 hVSt hθ
  let ψ₀ := eastaInitialVec V_S0 V_E0
  have hU1 : star U_cd * counterdiabaticUnitary hdS hVS0 hVSt hθ = 1 :=
    Subtype.ext (by simp [U_cd])
  have hU2 : U_cd * star U_cd = 1 := Subtype.ext (by simp [U_cd])
  have hcomp := congrArg
    (fun X ↦ ((unitaryQuantumChannel (star U_cd)).kronecker (QuantumChannel.id e)) X) h
  rw [← QuantumChannel.comp_apply, ← QuantumChannel.comp_apply,
    ← QuantumChannel.kronecker_comp, ← QuantumChannel.kronecker_comp,
    quantumChannel_id_comp, quantumChannel_id_comp,
    unitaryQuantumChannel_comp, hU1, unitaryQuantumChannel_one,
    QuantumChannel.kronecker_id_id, QuantumChannel.id_apply] at hcomp
  have henv : IsEnvariancePair (CStarMatrix.pureState ψ₀)
      ((unitaryQuantumChannel (star U_cd)).comp Φ_S) Φ_E :=
    isEnvariancePair_iff.mpr hcomp
  obtain ⟨⟨W_S, hWS⟩, hE, _, _⟩ := fullRank_envariance_unitary
    (isUnitVec_eastaInitialVec hd hVS0 hVE0) (isSchmidtDecomp_eastaInitialVec hd hVS0 hVE0)
    hdS hdE henv
  refine ⟨⟨U_cd * W_S, ?_⟩, hE⟩
  have hmul := congrArg (fun Γ : QuantumChannel s s ↦ (unitaryQuantumChannel U_cd).comp Γ) hWS
  rw [← quantumChannel_comp_assoc, unitaryQuantumChannel_comp, hU2,
    unitaryQuantumChannel_one, quantumChannel_id_comp, unitaryQuantumChannel_comp] at hmul
  exact hmul

/-- Literal formula of Eq. `(532)` WITH the erroneous outer summation `∑_{m,n}` on the
right-hand side of `(U_E(t))_{m,n}`. -/
def eq532LiteralMatrix {s : Type*} {d : ℕ} [Fintype s]
    (V_S0 V_St : Matrix s (Fin d) ℂ) (θ : Fin d → ℂ) (U_S : Matrix s s ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun _ _ ↦ ∑ m : Fin d, ∑ n : Fin d, Complex.exp (-Complex.I * θ m) *
    ∑ i : s, ∑ j : s, star (V_S0 i n) * U_Sᴴ i j * V_St j m

/-- Definitional unfolding of `eq532LiteralMatrix`. -/
theorem eq532LiteralMatrix_def {s : Type*} {d : ℕ} [Fintype s]
    (V_S0 V_St : Matrix s (Fin d) ℂ) (θ : Fin d → ℂ) (U_S : Matrix s s ℂ) :
    eq532LiteralMatrix V_S0 V_St θ U_S =
      Matrix.of fun _ _ ↦ ∑ m : Fin d, ∑ n : Fin d, Complex.exp (-Complex.I * θ m) *
        ∑ i : s, ∑ j : s, star (V_S0 i n) * U_Sᴴ i j * V_St j m := by rfl

/-- Entrywise evaluation of `eq532LiteralMatrix`. -/
@[simp, grind =]
theorem eq532LiteralMatrix_apply {s : Type*} {d : ℕ} [Fintype s]
    (V_S0 V_St : Matrix s (Fin d) ℂ) (θ : Fin d → ℂ) (U_S : Matrix s s ℂ) (a b : Fin d) :
    eq532LiteralMatrix V_S0 V_St θ U_S a b =
      ∑ m : Fin d, ∑ n : Fin d, Complex.exp (-Complex.I * θ m) *
        ∑ i : s, ∑ j : s, star (V_S0 i n) * U_Sᴴ i j * V_St j m := by rfl

/-- **Erratum Witness for Eq. `(532)`**: for `d = 2`, `U_S = 1`, `θ = 0`, and standard basis
eigenstates `V_S0 = V_St = 1`, the literal formula `eq532LiteralMatrix` with `∑_{m,n}` evaluates
to the rank-1 matrix `!![2, 2; 2, 2]`, which is NOT unitary, whereas the repaired Eq. `(532)`
matrix `eastaEnvBasisMatrix` evaluates to the unitary identity `1`. -/
theorem counterexample_eq532_extra_sum :
    let I₂ : Matrix (Fin 2) (Fin 2) ℂ := 1
    let M_lit := eq532LiteralMatrix I₂ I₂ 0 I₂
    let M_rep := eastaEnvBasisMatrix I₂ I₂ 0 I₂
    M_lit = !![(2 : ℂ), 2; 2, 2] ∧
    M_lit ∉ Matrix.unitaryGroup (Fin 2) ℂ ∧
    M_rep = I₂ ∧
    M_rep ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  intro I₂ M_lit M_rep
  have hlit : M_lit = !![(2 : ℂ), 2; 2, 2] := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [M_lit, eq532LiteralMatrix_apply, I₂, Fin.sum_univ_two] <;> norm_num
  have hnot_u : M_lit ∉ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hlit]
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, map_ofNat] at h00
    norm_num at h00
  have hrep : M_rep = I₂ := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [M_rep, eastaEnvBasisMatrix_apply, I₂, Fin.sum_univ_two]
  have hrep_u : M_rep ∈ Matrix.unitaryGroup (Fin 2) ℂ := hrep ▸ OneMemClass.one_mem _
  exact ⟨hlit, hnot_u, hrep, hrep_u⟩

end EASTA

/-! ### Section 2: AdS/CFT Eternal Black Hole and TFD Static Condition (Section 4.2) -/

section AdSCFT

/-- Canonical partition function `Z = Re Tr[e^{-β H}]` of a Hamiltonian `H` at inverse
temperature `β`. -/
def tfdPartition {s : Type*} [Fintype s] [DecidableEq s] (H : Matrix s s ℂ) (β : ℝ) : ℝ :=
  (NormedSpace.exp (-(β • H))).trace.re

/-- Definitional unfolding of `tfdPartition`. -/
theorem tfdPartition_def {s : Type*} [Fintype s] [DecidableEq s] (H : Matrix s s ℂ) (β : ℝ) :
    tfdPartition H β = (NormedSpace.exp (-(β • H))).trace.re := by rfl

/-- Spectral evaluation of `tfdPartition`: `Z = ∑ k, exp (-β * E_k)`. -/
theorem tfdPartition_eq_sum_exp {s : Type*} [Fintype s] [DecidableEq s]
    {H : Matrix s s ℂ} (hH : H.IsHermitian) (β : ℝ) :
    tfdPartition H β = ∑ k : s, Real.exp (-β * hH.eigenvalues k) := by
  rw [tfdPartition_def]
  have hK : -(β • H) = (-(β : ℂ)) • H := by
    ext i j; simp [Complex.real_smul]
  rw [hK, exp_smul_hermitian_spectral hH]
  have hU : (hH.eigenvectorUnitary : Matrix s s ℂ)ᴴ *
      (hH.eigenvectorUnitary : Matrix s s ℂ) = 1 :=
    unitary_conj_mul hH.eigenvectorUnitary
  rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal]
  have hterm (k : s) :
      Complex.exp (-(β : ℂ) * (hH.eigenvalues k : ℂ)) =
        ((Real.exp (-β * hH.eigenvalues k) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  simp_rw [hterm, ← Complex.ofReal_sum, Complex.ofReal_re]

/-- For a Hermitian Hamiltonian `H` on a nonempty index type `s`, `0 < tfdPartition H β`. -/
theorem tfdPartition_pos {s : Type*} [Fintype s] [DecidableEq s] [Nonempty s]
    {H : Matrix s s ℂ} (hH : H.IsHermitian) (β : ℝ) : 0 < tfdPartition H β := by
  rw [tfdPartition_eq_sum_exp hH β]
  exact Finset.sum_pos (fun k _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- The thermofield double (TFD) state `|ψ_β⟩ = Z^{-1/2} ∑_k e^{-β E_k / 2} |E_k⟩_L ⊗ |E_k⟩_R`
(`eq:TFD`). -/
def tfdVec {s : Type*} [Fintype s] [DecidableEq s]
    (H : Matrix s s ℂ) (hH : H.IsHermitian) (β : ℝ) : s × s → ℂ :=
  fun p ↦ (Real.sqrt (tfdPartition H β) : ℂ)⁻¹ *
    ∑ k : s, (Real.exp (-(β / 2) * hH.eigenvalues k) : ℂ) *
      (hH.eigenvectorBasis k) p.1 * (hH.eigenvectorBasis k) p.2

/-- Definitional unfolding of `tfdVec`. -/
theorem tfdVec_def {s : Type*} [Fintype s] [DecidableEq s]
    (H : Matrix s s ℂ) (hH : H.IsHermitian) (β : ℝ) :
    tfdVec H hH β = fun p ↦ (Real.sqrt (tfdPartition H β) : ℂ)⁻¹ *
      ∑ k : s, (Real.exp (-(β / 2) * hH.eigenvalues k) : ℂ) *
        (hH.eigenvectorBasis k) p.1 * (hH.eigenvectorBasis k) p.2 := by rfl

/-- Entrywise evaluation of `tfdVec`. -/
@[simp, grind =]
theorem tfdVec_apply {s : Type*} [Fintype s] [DecidableEq s]
    (H : Matrix s s ℂ) (hH : H.IsHermitian) (β : ℝ) (p : s × s) :
    tfdVec H hH β p = (Real.sqrt (tfdPartition H β) : ℂ)⁻¹ *
      ∑ k : s, (Real.exp (-(β / 2) * hH.eigenvalues k) : ℂ) *
        (hH.eigenvectorBasis k) p.1 * (hH.eigenvectorBasis k) p.2 := by rfl

/-- Spectral matrix factorization of `bipartiteMatrix (tfdVec H hH β)`. -/
theorem bipartiteMatrix_tfdVec {s : Type*} [Fintype s] [DecidableEq s]
    {H : Matrix s s ℂ} (hH : H.IsHermitian) (β : ℝ) :
    bipartiteMatrix (tfdVec H hH β) =
      (hH.eigenvectorUnitary : Matrix s s ℂ) *
        Matrix.diagonal (fun k ↦ (Real.sqrt (tfdPartition H β) : ℂ)⁻¹ *
          (Real.exp (-(β / 2) * hH.eigenvalues k) : ℂ)) *
        (hH.eigenvectorUnitary : Matrix s s ℂ)ᵀ := by
  ext i j
  simp only [bipartiteMatrix_apply, tfdVec_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.transpose_apply, Matrix.IsHermitian.eigenvectorUnitary_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma tfd_basis_isOrthonormalCols {s : Type*} [Fintype s] [DecidableEq s]
    {H : Matrix s s ℂ} (hH : H.IsHermitian) :
    IsOrthonormalCols
      ((hH.eigenvectorUnitary : Matrix s s ℂ).submatrix id (Fintype.equivFin s).symm) := by
  let eqv := Fintype.equivFin s
  rw [isOrthonormalCols_iff]
  ext a b
  have h1 := congrArg (fun M : Matrix s s ℂ ↦ M (eqv.symm a) (eqv.symm b))
    (unitary_conj_mul hH.eigenvectorUnitary)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply] at h1 ⊢
  simpa only [eqv.symm.apply_eq_iff_eq] using h1

/-- Schmidt decomposition of the thermofield double state `tfdVec H hH β`. -/
theorem isSchmidtDecomp_tfdVec {s : Type*} [Fintype s] [DecidableEq s] [Nonempty s]
    {H : Matrix s s ℂ} (hH : H.IsHermitian) (β : ℝ) :
    let eqv := Fintype.equivFin s
    let V_H : Matrix s (Fin (Fintype.card s)) ℂ :=
      (hH.eigenvectorUnitary : Matrix s s ℂ).submatrix id eqv.symm
    let c : Fin (Fintype.card s) → ℂ := fun k ↦
      (Real.sqrt (tfdPartition H β) : ℂ)⁻¹ *
        (Real.exp (-(β / 2) * hH.eigenvalues (eqv.symm k)) : ℂ)
    IsSchmidtDecomp (tfdVec H hH β) c V_H V_H := by
  intro eqv V_H c
  have hZpos : 0 < tfdPartition H β := tfdPartition_pos hH β
  refine isSchmidtDecomp_iff.mpr ⟨tfd_basis_isOrthonormalCols hH,
    tfd_basis_isOrthonormalCols hH, fun k ↦ mul_ne_zero
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hZpos)))
      (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)), ?_⟩
  rw [bipartiteMatrix_tfdVec]
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, V_H,
    Matrix.submatrix_apply, id_eq, c, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  exact (Fintype.sum_equiv eqv.symm _ (fun k ↦ (hH.eigenvectorUnitary : Matrix s s ℂ) i k *
    ((Real.sqrt (tfdPartition H β) : ℂ)⁻¹ * (Real.exp (-(β / 2) * hH.eigenvalues k) : ℂ)) *
    (hH.eigenvectorUnitary : Matrix s s ℂ) j k) fun _ ↦ rfl).symm

private lemma tfd_diag_sq {Z : ℝ} (hZ : 0 ≤ Z) (β E : ℝ) :
    ((Real.sqrt Z : ℂ)⁻¹ * (Real.exp (-(β / 2) * E) : ℂ)) *
      star ((Real.sqrt Z : ℂ)⁻¹ * (Real.exp (-(β / 2) * E) : ℂ)) =
      ((Z⁻¹ * Real.exp (-β * E) : ℝ) : ℂ) := by
  rw [star_mul', ← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt hZ, ← Real.exp_add]
  congr 2; ring

/-- The thermofield double state `tfdVec H hH β` is normalized (`IsUnitVec`). -/
theorem isUnitVec_tfdVec {s : Type*} [Fintype s] [DecidableEq s] [Nonempty s]
    {H : Matrix s s ℂ} (hH : H.IsHermitian) (β : ℝ) : IsUnitVec (tfdVec H hH β) := by
  let ψ := tfdVec H hH β
  let Ψ := bipartiteMatrix ψ
  have htr1 : (Ψ * Ψᴴ).trace = ((∑ p : s × s, ‖ψ p‖ ^ 2 : ℝ) : ℂ) :=
    trace_bipartiteMatrix_mul_conjTranspose ψ
  let U := (hH.eigenvectorUnitary : Matrix s s ℂ)
  let D : Matrix s s ℂ := Matrix.diagonal fun k ↦
    (Real.sqrt (tfdPartition H β) : ℂ)⁻¹ * (Real.exp (-(β / 2) * hH.eigenvalues k) : ℂ)
  have hUt : Uᵀ * (Uᵀ)ᴴ = 1 := by
    rw [show (Uᵀ)ᴴ = (Uᴴ)ᵀ from rfl, ← Matrix.transpose_mul,
      unitary_conj_mul hH.eigenvectorUnitary, Matrix.transpose_one]
  have hZ : 0 ≤ tfdPartition H β := (tfdPartition_pos hH β).le
  have htr2 : (Ψ * Ψᴴ).trace = 1 := by
    have hmul : Ψ * Ψᴴ = U * (D * Dᴴ) * Uᴴ := by
      rw [show Ψ = U * D * Uᵀ from bipartiteMatrix_tfdVec hH β, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᵀ (Uᵀ)ᴴ, hUt, Matrix.one_mul]
    rw [hmul, Matrix.trace_mul_cycle, unitary_conj_mul hH.eigenvectorUnitary, Matrix.one_mul]
    simp only [D, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Pi.star_apply,
      fun k ↦ tfd_diag_sq hZ β (hH.eigenvalues k), ← Complex.ofReal_sum, ← Finset.mul_sum,
      ← tfdPartition_eq_sum_exp hH β, inv_mul_cancel₀ (tfdPartition_pos hH β).ne',
      Complex.ofReal_one]
  rw [isUnitVec_iff]
  exact Complex.ofReal_inj.mp (htr1.symm.trans htr2)

/-- The thermofield double state `tfdVec H hH β` has full Schmidt rank `Fintype.card s`. -/
theorem schmidtRank_tfdVec {s : Type*} [Fintype s] [DecidableEq s] [Nonempty s]
    {H : Matrix s s ℂ} (hH : H.IsHermitian) (β : ℝ) :
    schmidtRank (tfdVec H hH β) = Fintype.card s :=
  schmidtRank_of_isSchmidtDecomp (isSchmidtDecomp_tfdVec hH β)

private lemma tfd_exp_neg_beta_smul {s : Type*} [Fintype s] [DecidableEq s]
    {H : Matrix s s ℂ} (hH : H.IsHermitian) (β : ℝ) :
    NormedSpace.exp (-(β • H)) =
      (hH.eigenvectorUnitary : Matrix s s ℂ) *
        Matrix.diagonal (fun k ↦ (Real.exp (-β * hH.eigenvalues k) : ℂ)) *
        (hH.eigenvectorUnitary : Matrix s s ℂ)ᴴ := by
  have hK : -(β • H) = (-(β : ℂ)) • H := by ext i j; simp [Complex.real_smul]
  rw [hK, exp_smul_hermitian_spectral hH]
  congr 2; ext a b; by_cases hab : a = b <;> simp [hab, Complex.ofReal_exp]

/-- Left reduced density matrix of `tfdVec H hH β` equals the Gibbs state
`Matrix.gibbsDensity H β⁻¹` (`L567`). -/
theorem reducedLeft_tfdVec {s : Type*} [Fintype s] [DecidableEq s] [Nonempty s]
    {H : Matrix s s ℂ} (hH : H.IsHermitian) (β : ℝ) :
    reducedLeft (CStarMatrix.pureState (tfdVec H hH β)) =
      CStarMatrix.ofMatrix (Matrix.gibbsDensity H β⁻¹) := by
  rw [reducedLeft_def, CStarMatrix.partialTraceRightCP_def, ofMatrix_symm_pureState,
    Matrix.partialTraceRight_pureVecDensity, ← bipartiteMatrix_def, bipartiteMatrix_tfdVec]
  congr 1
  let U := (hH.eigenvectorUnitary : Matrix s s ℂ)
  let D : Matrix s s ℂ := Matrix.diagonal fun k ↦
    (Real.sqrt (tfdPartition H β) : ℂ)⁻¹ * (Real.exp (-(β / 2) * hH.eigenvalues k) : ℂ)
  have hUt : Uᵀ * (Uᵀ)ᴴ = 1 := by
    rw [show (Uᵀ)ᴴ = (Uᴴ)ᵀ from rfl, ← Matrix.transpose_mul,
      unitary_conj_mul hH.eigenvectorUnitary, Matrix.transpose_one]
  have hDD : D * Dᴴ = (tfdPartition H β : ℂ)⁻¹ •
      Matrix.diagonal (fun k ↦ (Real.exp (-β * hH.eigenvalues k) : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab
      have hZ : 0 ≤ tfdPartition H β := (tfdPartition_pos hH β).le
      simp only [Matrix.diagonal_apply_eq, Pi.star_apply, Matrix.smul_apply, smul_eq_mul,
        tfd_diag_sq hZ β (hH.eigenvalues a), Complex.ofReal_mul, Complex.ofReal_inv]
    · simp [hab]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᵀ (Uᵀ)ᴴ, hUt, Matrix.one_mul, ← Matrix.mul_assoc D Dᴴ, hDD,
    Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc U (Matrix.diagonal _),
    ← tfd_exp_neg_beta_smul hH β, Matrix.gibbsDensity_def, inv_inv]
  ext i j; simp [tfdPartition_def, Complex.real_smul]

/-- Right reduced density matrix of `tfdVec H hH β` equals the Gibbs state
`Matrix.gibbsDensity H β⁻¹` (`L567`). -/
theorem reducedRight_tfdVec {s : Type*} [Fintype s] [DecidableEq s] [Nonempty s]
    {H : Matrix s s ℂ} (hH : H.IsHermitian) (β : ℝ) :
    reducedRight (CStarMatrix.pureState (tfdVec H hH β)) =
      CStarMatrix.ofMatrix (Matrix.gibbsDensity H β⁻¹) := by
  rw [reducedRight_def, CStarMatrix.partialTraceLeftCP_def, ofMatrix_symm_pureState,
    Matrix.partialTraceLeft_pureVecDensity, ← bipartiteMatrix_def, bipartiteMatrix_tfdVec]
  congr 1
  let U := (hH.eigenvectorUnitary : Matrix s s ℂ)
  let D : Matrix s s ℂ := Matrix.diagonal fun k ↦
    (Real.sqrt (tfdPartition H β) : ℂ)⁻¹ * (Real.exp (-(β / 2) * hH.eigenvalues k) : ℂ)
  have hDD : Dᴴ * D = (tfdPartition H β : ℂ)⁻¹ •
      Matrix.diagonal (fun k ↦ (Real.exp (-β * hH.eigenvalues k) : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab
      have hZ : 0 ≤ tfdPartition H β := (tfdPartition_pos hH β).le
      simp only [Matrix.diagonal_apply_eq, Pi.star_apply, Matrix.smul_apply, smul_eq_mul]
      rw [mul_comm, tfd_diag_sq hZ β (hH.eigenvalues a), Complex.ofReal_mul, Complex.ofReal_inv]
    · simp [hab]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  have hinner : (Uᵀ)ᴴ * (Dᴴ * Uᴴ) * (U * D * Uᵀ) = (Uᵀ)ᴴ * (Dᴴ * D) * Uᵀ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, unitary_conj_mul hH.eigenvectorUnitary, Matrix.one_mul]
  rw [hinner, hDD, Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose]
  have hUt_conj : ((Uᵀ)ᴴ)ᵀ = Uᴴ := by ext i j; simp
  rw [hUt_conj, ← Matrix.mul_assoc, ← tfd_exp_neg_beta_smul hH β, Matrix.gibbsDensity_def,
    inv_inv]
  ext i j; simp [tfdPartition_def, Complex.real_smul]

/-- Thermofield total Hamiltonian `H_tot = H ⊗ I_R - I_L ⊗ H` (`L571`). -/
def thermofieldHamiltonian {s : Type*} [DecidableEq s] (H : Matrix s s ℂ) :
    Matrix (s × s) (s × s) ℂ :=
  H ⊗ₖ (1 : Matrix s s ℂ) - (1 : Matrix s s ℂ) ⊗ₖ H

/-- Definitional unfolding of `thermofieldHamiltonian`. -/
theorem thermofieldHamiltonian_def {s : Type*} [DecidableEq s] (H : Matrix s s ℂ) :
    thermofieldHamiltonian H = H ⊗ₖ (1 : Matrix s s ℂ) - (1 : Matrix s s ℂ) ⊗ₖ H := by rfl

/-- Free time-evolution unitary `exp (-i t H_tot)` generated by `thermofieldHamiltonian H`
(`L572`). -/
def freeEvolutionUnitary {s : Type*} [Fintype s] [DecidableEq s] (H : Matrix s s ℂ) (t : ℝ) :
    Matrix (s × s) (s × s) ℂ :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • thermofieldHamiltonian H)

/-- Definitional unfolding of `freeEvolutionUnitary`. -/
theorem freeEvolutionUnitary_def {s : Type*} [Fintype s] [DecidableEq s]
    (H : Matrix s s ℂ) (t : ℝ) :
    freeEvolutionUnitary H t =
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • thermofieldHamiltonian H) := by rfl

/-- Factorization `exp (-i t H_tot) = exp (-i t H) ⊗ exp (i t H)` (`L572`). -/
theorem freeEvolutionUnitary_eq_kronecker {s : Type*} [Fintype s] [DecidableEq s]
    (H : Matrix s s ℂ) (t : ℝ) :
    freeEvolutionUnitary H t =
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) ⊗ₖ
        NormedSpace.exp ((Complex.I * (t : ℂ)) • H) := by
  have hneg : -((1 : Matrix s s ℂ) ⊗ₖ ((-Complex.I * (t : ℂ)) • H)) =
      (1 : Matrix s s ℂ) ⊗ₖ (-((-Complex.I * (t : ℂ)) • H)) := by ext ⟨_, _⟩ ⟨_, _⟩; simp
  rw [freeEvolutionUnitary_def, thermofieldHamiltonian_def, smul_sub, ← Matrix.smul_kronecker,
    ← Matrix.kronecker_smul, sub_eq_add_neg, hneg, ← neg_smul, neg_mul, neg_neg]
  have hcomm : Commute ((-(Complex.I * (t : ℂ)) • H) ⊗ₖ (1 : Matrix s s ℂ))
      ((1 : Matrix s s ℂ) ⊗ₖ ((Complex.I * (t : ℂ)) • H)) := by
    simp only [Commute, SemiconjBy, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [Matrix.exp_add_of_commute _ _ hcomm, exp_kronecker_one, exp_one_kronecker,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- For a Hermitian matrix `H` and real `r`, `exp ((I * r) • H)` is unitary. -/
theorem exp_I_smul_hermitian_mem_unitaryGroup {s : Type*} [Fintype s] [DecidableEq s]
    {H : Matrix s s ℂ} (hH : H.IsHermitian) (r : ℝ) :
    NormedSpace.exp ((Complex.I * (r : ℂ)) • H) ∈ Matrix.unitaryGroup s ℂ := by
  have hconj : ((Complex.I * (r : ℂ)) • H)ᴴ = -((Complex.I * (r : ℂ)) • H) := by
    rw [Matrix.conjTranspose_smul, hH.eq,
      show star (Complex.I * (r : ℂ)) = -(Complex.I * (r : ℂ)) by simp [neg_mul], neg_smul]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose,
    hconj, Matrix.exp_mul_exp_neg]

/-- `freeEvolutionUnitary H t` is unitary on `s × s`. -/
theorem freeEvolutionUnitary_mem_unitaryGroup {s : Type*} [Fintype s] [DecidableEq s]
    {H : Matrix s s ℂ} (hH : H.IsHermitian) (t : ℝ) :
    freeEvolutionUnitary H t ∈ Matrix.unitaryGroup (s × s) ℂ := by
  have hL : NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) ∈ Matrix.unitaryGroup s ℂ := by
    simpa only [neg_mul, ← mul_neg, Complex.ofReal_neg] using
      exp_I_smul_hermitian_mem_unitaryGroup hH (-t)
  have hR := exp_I_smul_hermitian_mem_unitaryGroup hH t
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    freeEvolutionUnitary_eq_kronecker, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose,
    Matrix.mem_unitaryGroup_iff.mp hL, Matrix.mem_unitaryGroup_iff.mp hR,
    Matrix.one_kronecker_one]

/-- **TFD Free-Evolution Invariance (`eq:572`)**: `e^{-i H_tot t} |ψ_β⟩ = |ψ_β⟩` and
`(e^{-i H t} ⊗ e^{+i H t}) |ψ_β⟩ = |ψ_β⟩` for all `t : ℝ`. -/
theorem freeEvolutionUnitary_mulVec_tfdVec {s : Type*} [Fintype s] [DecidableEq s]
    {H : Matrix s s ℂ} (hH : H.IsHermitian) (β t : ℝ) :
    freeEvolutionUnitary H t *ᵥ tfdVec H hH β = tfdVec H hH β ∧
    (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) ⊗ₖ
      NormedSpace.exp ((Complex.I * (t : ℂ)) • H)) *ᵥ tfdVec H hH β = tfdVec H hH β := by
  have hstep :
      (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) ⊗ₖ
        NormedSpace.exp ((Complex.I * (t : ℂ)) • H)) *ᵥ tfdVec H hH β = tfdVec H hH β := by
    rw [← bipartiteMatrix_inj, bipartiteMatrix_kronecker_mulVec, bipartiteMatrix_tfdVec,
      exp_smul_hermitian_spectral hH (-Complex.I * (t : ℂ)),
      exp_smul_hermitian_spectral hH (Complex.I * (t : ℂ))]
    let U := (hH.eigenvectorUnitary : Matrix s s ℂ)
    let D := Matrix.diagonal fun k ↦ (Real.sqrt (tfdPartition H β) : ℂ)⁻¹ *
      (Real.exp (-(β / 2) * hH.eigenvalues k) : ℂ)
    let EL := Matrix.diagonal fun k ↦ Complex.exp (-Complex.I * (t : ℂ) * (hH.eigenvalues k : ℂ))
    let ER := Matrix.diagonal fun k ↦ Complex.exp (Complex.I * (t : ℂ) * (hH.eigenvalues k : ℂ))
    have hRt : (U * ER * Uᴴ)ᵀ = starEntrywise U * ER * Uᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
        ← starEntrywise_eq_conjTranspose_transpose, Matrix.mul_assoc]
    have hUtstar : Uᵀ * starEntrywise U = 1 := by
      rw [starEntrywise_eq_conjTranspose_transpose, ← Matrix.transpose_mul,
        unitary_conj_mul hH.eigenvectorUnitary, Matrix.transpose_one]
    have hEL_D_ER : EL * D * ER = D := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext a b
      by_cases hab : a = b
      · subst hab; simp only [D, Matrix.diagonal_apply_eq]
        rw [mul_right_comm, ← Complex.exp_add]; simp [neg_mul]
      · simp [D, hab]
    change (U * EL * Uᴴ) * (U * D * Uᵀ) * (U * ER * Uᴴ)ᵀ = U * D * Uᵀ
    rw [hRt]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, unitary_conj_mul hH.eigenvectorUnitary, Matrix.one_mul,
      ← Matrix.mul_assoc Uᵀ (starEntrywise U), hUtstar, Matrix.one_mul,
      ← Matrix.mul_assoc EL D, ← Matrix.mul_assoc (EL * D) ER, hEL_D_ER]
  exact ⟨by rw [freeEvolutionUnitary_eq_kronecker, hstep], hstep⟩

/-- **AdS/CFT Static No-Go Theorem** (Section 4.2, lines 575–582, Fig. 2): if local CPTP channels
`(Φ_L, Φ_R)` leave the thermofield double state `tfdVec H hH β` invariant, then both `Φ_L` and
`Φ_R` must be unitary channels. -/
theorem ads_cft_static_no_go {s : Type*} [Fintype s] [DecidableEq s] [Nonempty s]
    {H : Matrix s s ℂ} (hH : H.IsHermitian) (β : ℝ)
    {Φ_L Φ_R : QuantumChannel s s}
    (henv : IsEnvariancePair (CStarMatrix.pureState (tfdVec H hH β)) Φ_L Φ_R) :
    (∃ U_L : Matrix.unitaryGroup s ℂ, Φ_L = unitaryQuantumChannel U_L) ∧
    (∃ U_R : Matrix.unitaryGroup s ℂ, Φ_R = unitaryQuantumChannel U_R) := by
  obtain ⟨hUL, hUR, _, _⟩ := fullRank_envariance_unitary (isUnitVec_tfdVec hH β)
    (isSchmidtDecomp_tfdVec hH β) rfl rfl henv
  exact ⟨hUL, hUR⟩

private lemma commute_hamiltonian_of_unitary_fixes_gibbs {s : Type*}
    [Fintype s] [DecidableEq s] [Nonempty s]
    {H : Matrix s s ℂ} (hH : H.IsHermitian) {β : ℝ} (hβ : β ≠ 0)
    (U : Matrix.unitaryGroup s ℂ)
    (hfix : unitaryQuantumChannel U (CStarMatrix.ofMatrix (Matrix.gibbsDensity H β⁻¹)) =
      CStarMatrix.ofMatrix (Matrix.gibbsDensity H β⁻¹)) :
    H * (U : Matrix s s ℂ) = (U : Matrix s s ℂ) * H := by
  have hmat := congrArg CStarMatrix.ofMatrix.symm hfix
  rw [unitaryQuantumChannel_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hmat
  have hcomm_gibbs :
      (U : Matrix s s ℂ) * Matrix.gibbsDensity H β⁻¹ =
        Matrix.gibbsDensity H β⁻¹ * (U : Matrix s s ℂ) := by
    have hmul := congrArg (fun M : Matrix s s ℂ ↦ M * (U : Matrix s s ℂ)) hmat
    simpa only [Matrix.mul_assoc, unitary_conj_mul U, Matrix.mul_one] using hmul
  let K : Matrix s s ℂ := -(β • H)
  have hK : K.IsHermitian := (hH.smul (IsSelfAdjoint.all β)).neg
  have hZ : (NormedSpace.exp K).trace.re ≠ 0 := (tfdPartition_pos hH β).ne'
  have hK_def : -(β • H) = K := rfl
  rw [Matrix.gibbsDensity_def, inv_inv, hK_def, Matrix.mul_smul, Matrix.smul_mul] at hcomm_gibbs
  have hcomm_exp : (U : Matrix s s ℂ) * NormedSpace.exp K =
      NormedSpace.exp K * (U : Matrix s s ℂ) := by
    have hsm := congrArg (fun M : Matrix s s ℂ ↦ (NormedSpace.exp K).trace.re • M) hcomm_gibbs
    simpa only [RCLike.re_to_complex, smul_smul, mul_inv_cancel₀ hZ, one_smul] using hsm
  have hcomm_log : cfc Real.log (NormedSpace.exp K) * (U : Matrix s s ℂ) =
      (U : Matrix s s ℂ) * cfc Real.log (NormedSpace.exp K) :=
    hK.exp.cfc_mul_eq_mul_cfc hK.exp hcomm_exp.symm Real.log
  rw [hK.cfc_log_exp] at hcomm_log
  have hcancel := congrArg (fun M : Matrix s s ℂ ↦ (-β)⁻¹ • M) hcomm_log
  have hK_eq : K = (-β) • H := by ext i j; simp [K, Complex.real_smul]
  rw [hK_eq] at hcancel
  simpa only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_mul_cancel₀ (neg_ne_zero.mpr hβ), one_smul] using hcancel

/-- **AdS/CFT Static Commutation Condition (`eq:staticcondition`, L584–589)**: when `β ≠ 0`,
any local unitaries `(U_L, U_R)` preserving `|ψ_β⟩⟨ψ_β|` must satisfy `[H, U_L] = [H, U_R] = 0`.
-/
theorem ads_cft_commute_hamiltonian {s : Type*} [Fintype s] [DecidableEq s] [Nonempty s]
    {H : Matrix s s ℂ} (hH : H.IsHermitian) {β : ℝ} (hβ : β ≠ 0)
    {U_L U_R : Matrix.unitaryGroup s ℂ}
    (henv : IsEnvariancePair (CStarMatrix.pureState (tfdVec H hH β))
      (unitaryQuantumChannel U_L) (unitaryQuantumChannel U_R)) :
    H * (U_L : Matrix s s ℂ) = (U_L : Matrix s s ℂ) * H ∧
    H * (U_R : Matrix s s ℂ) = (U_R : Matrix s s ℂ) * H := by
  have hfixL := reducedLeft_fixed_of_isEnvariancePair henv
  have hfixR := reducedRight_fixed_of_isEnvariancePair henv
  rw [reducedLeft_tfdVec] at hfixL; rw [reducedRight_tfdVec] at hfixR
  exact ⟨commute_hamiltonian_of_unitary_fixes_gibbs hH hβ U_L hfixL,
    commute_hamiltonian_of_unitary_fixes_gibbs hH hβ U_R hfixR⟩

/-- **Sharpness Witness at `β = 0`**: when `β = 0` on `Fin 2` with the non-scalar Pauli-Z
Hamiltonian `H = diag(1, -1)`, there exist local unitaries `(U_L, U_R)` preserving `tfdVec H hH 0`
that fail to commute with `H`, justifying `β ≠ 0` in `ads_cft_commute_hamiltonian`. -/
theorem ads_cft_beta_zero_counterexample :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℂ) (hH : H.IsHermitian)
      (U_L U_R : Matrix.unitaryGroup (Fin 2) ℂ),
      (∀ c : ℂ, H ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      IsEnvariancePair (CStarMatrix.pureState (tfdVec H hH 0))
        (unitaryQuantumChannel U_L) (unitaryQuantumChannel U_R) ∧
      H * (U_L : Matrix (Fin 2) (Fin 2) ℂ) ≠ (U_L : Matrix (Fin 2) (Fin 2) ℂ) * H ∧
      H * (U_R : Matrix (Fin 2) (Fin 2) ℂ) ≠ (U_R : Matrix (Fin 2) (Fin 2) ℂ) * H := by
  let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]
  have hH : H.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  have hH_nonscalar : ∀ c : ℂ, H ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := fun c hc ↦ by
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hc
    have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) hc
    simp only [H, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h0 h1
    rw [← h0] at h1; norm_num at h1
  let Xm : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
  have hXm : Xm ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Xm, Matrix.mul_apply]
  let X : Matrix.unitaryGroup (Fin 2) ℂ := ⟨Xm, hXm⟩
  let V := hH.eigenvectorUnitary
  let U := V * X * star V
  have hU_coe : (U : Matrix (Fin 2) (Fin 2) ℂ) =
      (V : Matrix (Fin 2) (Fin 2) ℂ) * Xm * (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
    simp [U, X, Matrix.star_eq_conjTranspose]
  have henv : IsEnvariancePair (CStarMatrix.pureState (tfdVec H hH 0))
      (unitaryQuantumChannel U) (unitaryQuantumChannel U) := by
    refine isEnvariancePair_unitary_of_mulVec_eq ?_
    rw [← bipartiteMatrix_inj, bipartiteMatrix_kronecker_mulVec, bipartiteMatrix_tfdVec]
    have hD : Matrix.diagonal (fun k : Fin 2 ↦ (Real.sqrt (tfdPartition H 0) : ℂ)⁻¹ *
        (Real.exp (-(0 / 2) * hH.eigenvalues k) : ℂ)) =
        (Real.sqrt (tfdPartition H 0) : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext a b; by_cases h : a = b <;> simp [h]
    have hUt : ((V : Matrix (Fin 2) (Fin 2) ℂ) * Xm * (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ)ᵀ =
        starEntrywise (V : Matrix (Fin 2) (Fin 2) ℂ) * Xm * (V : Matrix (Fin 2) (Fin 2) ℂ)ᵀ := by
      have hXmt : Xmᵀ = Xm := by ext i j; fin_cases i <;> fin_cases j <;> simp [Xm]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, ← starEntrywise_eq_conjTranspose_transpose,
        hXmt, Matrix.mul_assoc]
    have hVtstar : (V : Matrix (Fin 2) (Fin 2) ℂ)ᵀ *
        starEntrywise (V : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      rw [starEntrywise_eq_conjTranspose_transpose, ← Matrix.transpose_mul, unitary_conj_mul V,
        Matrix.transpose_one]
    have hXm_sq : Xm * Xm = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Xm, Matrix.mul_apply]
    rw [hD, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    congr 1; rw [hU_coe, hUt]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ (V : Matrix (Fin 2) (Fin 2) ℂ),
      unitary_conj_mul V, Matrix.one_mul, ← Matrix.mul_assoc (V : Matrix (Fin 2) (Fin 2) ℂ)ᵀ
        (starEntrywise (V : Matrix (Fin 2) (Fin 2) ℂ)), hVtstar, Matrix.one_mul,
      ← Matrix.mul_assoc Xm Xm, hXm_sq, Matrix.one_mul]
  have hsp : H = (V : Matrix (Fin 2) (Fin 2) ℂ) *
      Matrix.diagonal (fun k ↦ (hH.eigenvalues k : ℂ)) *
      (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
    have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h
    exact h
  have heig_ne : hH.eigenvalues 0 ≠ hH.eigenvalues 1 := fun heq ↦ by
    apply hH_nonscalar (hH.eigenvalues 0 : ℂ)
    have hdiag : Matrix.diagonal (fun k ↦ (hH.eigenvalues k : ℂ)) =
        (hH.eigenvalues 0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [heq]
    simpa only [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, unitary_mul_conj V]
      using hsp
  have hnot_comm : H * (U : Matrix (Fin 2) (Fin 2) ℂ) ≠ (U : Matrix (Fin 2) (Fin 2) ℂ) * H := by
    intro hcomm
    have hconj := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦
      (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * M * (V : Matrix (Fin 2) (Fin 2) ℂ)) hcomm
    rw [hsp, hU_coe] at hconj
    have hVV : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
        (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * ((V : Matrix (Fin 2) (Fin 2) ℂ) * M) = M :=
      fun M ↦ by rw [← Matrix.mul_assoc, unitary_conj_mul V, Matrix.one_mul]
    have hVV1 : (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (V : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
      unitary_conj_mul V
    simp only [Matrix.mul_assoc] at hconj; simp only [hVV, hVV1, Matrix.mul_one] at hconj
    have h01 : (hH.eigenvalues 0 : ℂ) = (hH.eigenvalues 1 : ℂ) := by
      simpa [Xm, Matrix.mul_diagonal, Matrix.diagonal_mul] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hconj
    exact heig_ne (Complex.ofReal_inj.mp h01)
  exact ⟨H, hH, U, U, hH_nonscalar, henv, hnot_comm, hnot_comm⟩

/-- Non-vacuity witness for Section 4.2: the non-scalar qubit Hamiltonian `H = diag(1, -1)` at
`β = 1` admits a normalized rank-2 TFD state `tfdVec H hH 1`, nontrivial unitary evolution
`freeEvolutionUnitary H 1`, and commuting local envariant unitaries. -/
theorem ads_cft_static_nonvacuity_witness :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℂ) (hH : H.IsHermitian)
      (U_L U_R : Matrix.unitaryGroup (Fin 2) ℂ),
      IsUnitVec (tfdVec H hH 1) ∧
      schmidtRank (tfdVec H hH 1) = 2 ∧
      reducedLeft (CStarMatrix.pureState (tfdVec H hH 1)) =
        CStarMatrix.ofMatrix (Matrix.gibbsDensity H 1) ∧
      IsEnvariancePair (CStarMatrix.pureState (tfdVec H hH 1))
        (unitaryQuantumChannel U_L) (unitaryQuantumChannel U_R) ∧
      H * (U_L : Matrix (Fin 2) (Fin 2) ℂ) = (U_L : Matrix (Fin 2) (Fin 2) ℂ) * H ∧
      H * (U_R : Matrix (Fin 2) (Fin 2) ℂ) = (U_R : Matrix (Fin 2) (Fin 2) ℂ) * H := by
  let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]
  have hH : H.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  let U_L : Matrix.unitaryGroup (Fin 2) ℂ :=
    ⟨NormedSpace.exp ((-Complex.I * (1 : ℂ)) • H), by
      simpa only [neg_mul, ← mul_neg, Complex.ofReal_neg, Complex.ofReal_one] using
        exp_I_smul_hermitian_mem_unitaryGroup hH (-1)⟩
  let U_R : Matrix.unitaryGroup (Fin 2) ℂ :=
    ⟨NormedSpace.exp ((Complex.I * (1 : ℂ)) • H), by
      simpa only [Complex.ofReal_one] using exp_I_smul_hermitian_mem_unitaryGroup hH 1⟩
  have henv : IsEnvariancePair (CStarMatrix.pureState (tfdVec H hH 1))
      (unitaryQuantumChannel U_L) (unitaryQuantumChannel U_R) :=
    isEnvariancePair_unitary_of_mulVec_eq (freeEvolutionUnitary_mulVec_tfdVec hH 1 1).2
  obtain ⟨hcommL, hcommR⟩ := ads_cft_commute_hamiltonian hH one_ne_zero henv
  exact ⟨H, hH, U_L, U_R, isUnitVec_tfdVec hH 1, schmidtRank_tfdVec hH 1,
    by simpa only [inv_one] using reducedLeft_tfdVec hH 1, henv, hcommL, hcommR⟩

end AdSCFT

end Papers.arxiv_2503_10400
