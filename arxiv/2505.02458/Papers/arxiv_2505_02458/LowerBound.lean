module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anouar Kouraich, Chokri Manai, Simone
   Warzel, "The Quantum Random Energy Model is the Limit of Quantum $ p $-Spin Glasses",
   arXiv:2505.02458 (v2), https://arxiv.org/abs/2505.02458. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02458.Defs

import PaperLib.InformationTheory.QuantumEntropy.Gibbs
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# Variational Lower Bound on the Quantum $p$-Spin Pressure

Proof of Proposition 2.1 (`\label{prop:lower}`) of Kouraich, Manai, and Warzel,
*The Quantum Random Energy Model is the Limit of Quantum $p$-Spin Glasses*
(`arXiv:2505.02458v2`):

1. **Pointwise Gibbs variational lower bounds** (`classicalPressure_le_quantumPressure`,
   `ln_cosh_sub_mean_le_quantumPressure`, Equation (2.2)): applying the Gibbs variational
   principle (`Matrix.IsHermitian.gibbsFreeEnergy_le`) to the quantum $p$-spin Hamiltonian
   $H_{p,N} = U_p - \Gamma T$ with the classical Gibbs state $\varrho \propto e^{-\beta U_p}$
   and the paramagnetic Gibbs state $\varrho \propto e^{\beta \Gamma T}$ yields
   $$\Phi_{p,N}(\beta, \Gamma) \ge
     \max\Big\{\Phi_{p,N}(\beta, 0),\; \ln\cosh(\beta\Gamma) - \frac{\beta}{N 2^N}
     \sum_{\sigma \in \mathcal{Q}_N} U_p(\sigma)\Big\}.$$
2. **Expectation finite-volume lower bound** (`integrable_classicalPressure`,
   `integrable_quantumPressure`, `zero_le_integral_classicalPressure`,
   `expected_quantumPressure_ge_max`, Equation (2.3)): integrability of the finite-volume
   pressures for Gaussian processes and taking expectations for centered $U_p$ gives
   $$\mathbb{E}[\Phi_{p,N}(\beta, \Gamma)] \ge
     \max\big\{\mathbb{E}[\Phi_{p,N}(\beta, 0)],\; \ln\cosh(\beta\Gamma)\big\}.$$
3. **Asymptotic lower bound** (`quantumPressure_liminf_ge_qremPressure`, Proposition 2.1,
   Equation (2.1)): passing to $\liminf_{N \to \infty}$ and $\liminf_{p \to \infty}$ yields
   $$\liminf_{p \to \infty} \liminf_{N \to \infty} \mathbb{E}[\Phi_{p,N}(\beta, \Gamma)] \ge
     \Phi_\infty(\beta, \Gamma).$$

## Source correspondence

`PSpinLimit_v2.tex`:
- Section 2.1 (`\label{prop:lower}`, `\label{eq:Gibbs}`):
  `classicalPressure_le_quantumPressure`, `ln_cosh_sub_mean_le_quantumPressure`,
  `integrable_classicalPressure`, `integrable_quantumPressure`,
  `zero_le_integral_classicalPressure`, `expected_quantumPressure_ge_max`,
  `quantumPressure_liminf_ge_qremPressure`.
-/

@[expose] public section

namespace Papers.arxiv_2505_02458

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real Topology
open scoped ComplexOrder Matrix.Norms.Operator NNReal

noncomputable section

/-! ### Private Matrix, Spectral, and Continuity Helpers -/

private lemma exp_diagonal_real {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    NormedSpace.exp (Matrix.diagonal (fun i ↦ (d i : ℂ))) =
      Matrix.diagonal (fun i ↦ (Real.exp (d i) : ℂ)) := by
  rw [Matrix.exp_diagonal]
  congr 1
  ext i
  have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) i).hasSum
    (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (fun j ↦ (d j : ℂ)))
  have h2 := Complex.ofRealCLM.hasSum (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (d i))
  have hterm : (fun k : ℕ ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) i)
        (NormedSpace.expSeries ℝ (ι → ℂ) k fun _ ↦ fun j ↦ (d j : ℂ))) =
      fun k : ℕ ↦ Complex.ofRealCLM (NormedSpace.expSeries ℝ ℝ k fun _ ↦ d i) := by
    ext k
    dsimp only [ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply]
    rw [NormedSpace.expSeries_apply_eq, NormedSpace.expSeries_apply_eq]
    simp [Pi.pow_apply]
  have heq := (hterm ▸ h1).unique h2
  dsimp only [ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply] at heq
  rw [heq, Real.exp_eq_exp_ℝ]

private lemma exp_real_smul_one {m : Type*} [Fintype m] [DecidableEq m] (r : ℝ) :
    NormedSpace.exp (r • (1 : Matrix m m ℂ)) = Real.exp r • (1 : Matrix m m ℂ) := by
  have h1 : r • (1 : Matrix m m ℂ) = Matrix.diagonal (fun _ : m ↦ (r : ℂ)) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, Complex.real_smul]
    split_ifs <;> simp
  have h2 : Real.exp r • (1 : Matrix m m ℂ) = Matrix.diagonal (fun _ : m ↦ (Real.exp r : ℂ)) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, Complex.real_smul]
    split_ifs <;> simp
  rw [h1, h2, exp_diagonal_real]

private def walshMatrix (N : ℕ) : Matrix (SpinConfig N) (Finset (Fin N)) ℂ :=
  Matrix.of fun σ S ↦ (((2 : ℝ) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) * ∏ j ∈ S, (spinVal (σ j) : ℂ)

private lemma rpow_neg_half_mul_self (N : ℕ) :
    (((2 : ℝ) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) * (((2 : ℝ) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) =
      (((2 : ℝ) ^ N)⁻¹ : ℂ) := by
  rw [← Complex.ofReal_mul, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have hexp : -(N : ℝ) / 2 + -(N : ℝ) / 2 = -(N : ℝ) := by ring
  rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, Complex.ofReal_inv,
    Complex.ofReal_pow, Complex.ofReal_ofNat]

private lemma prod_spinVal_spinFlip {N : ℕ} (j₀ : Fin N) (σ : SpinConfig N) (S : Finset (Fin N)) :
    (∏ j ∈ S, (spinVal (spinFlip j₀ σ j) : ℂ)) =
      (if j₀ ∈ S then (-1 : ℂ) else 1) * ∏ j ∈ S, (spinVal (σ j) : ℂ) := by
  by_cases hj₀ : j₀ ∈ S
  · rw [ite_eq_left hj₀, ← Finset.mul_prod_erase S _ hj₀, ← Finset.mul_prod_erase S _ hj₀,
      spinFlip_apply_self, spinVal_not, Complex.ofReal_neg]
    have herase : ∏ j ∈ S.erase j₀, (spinVal (spinFlip j₀ σ j) : ℂ) =
        ∏ j ∈ S.erase j₀, (spinVal (σ j) : ℂ) :=
      Finset.prod_congr rfl fun j hj ↦ by
        rw [spinFlip_apply_of_ne (Finset.ne_of_mem_erase hj)]
    rw [herase]; ring
  · rw [ite_eq_right hj₀, one_mul]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hne : j ≠ j₀ := by rintro rfl; exact hj₀ hj
    rw [spinFlip_apply_of_ne hne]

private lemma walshMatrix_conjTranspose_mul_self (N : ℕ) :
    (walshMatrix N)ᴴ * walshMatrix N = 1 := by
  ext S S'
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, walshMatrix, Matrix.of_apply,
    star_mul', Complex.star_def, Complex.conj_ofReal]
  have hterm : ∀ σ : SpinConfig N,
      ((((2 : ℝ) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) *
          starRingEnd ℂ (∏ j ∈ S, (spinVal (σ j) : ℂ))) *
        ((((2 : ℝ) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) * ∏ j ∈ S', (spinVal (σ j) : ℂ)) =
      (((2 : ℝ) ^ N)⁻¹ : ℂ) *
        ((∏ j ∈ S, (spinVal (σ j) : ℂ)) * ∏ j ∈ S', (spinVal (σ j) : ℂ)) := fun σ ↦ by
    have hstar : starRingEnd ℂ (∏ j ∈ S, (spinVal (σ j) : ℂ)) =
        ∏ j ∈ S, (spinVal (σ j) : ℂ) := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun j _ ↦ Complex.conj_ofReal _
    rw [hstar]
    calc ((((2 : ℝ) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) * ∏ j ∈ S, (spinVal (σ j) : ℂ)) *
            ((((2 : ℝ) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) * ∏ j ∈ S', (spinVal (σ j) : ℂ))
        = ((((2 : ℝ) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) * (((2 : ℝ) ^ (-(N : ℝ) / 2) : ℝ) : ℂ)) *
            ((∏ j ∈ S, (spinVal (σ j) : ℂ)) * ∏ j ∈ S', (spinVal (σ j) : ℂ)) := by ring
      _ = (((2 : ℝ) ^ N)⁻¹ : ℂ) *
            ((∏ j ∈ S, (spinVal (σ j) : ℂ)) * ∏ j ∈ S', (spinVal (σ j) : ℂ)) := by
          rw [rpow_neg_half_mul_self]
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  by_cases hSS' : S = S'
  · subst hSS'
    rw [ite_eq_left rfl]
    have hprod : ∀ σ : SpinConfig N,
        (∏ j ∈ S, (spinVal (σ j) : ℂ)) * ∏ j ∈ S, (spinVal (σ j) : ℂ) = 1 := fun σ ↦ by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun j _ ↦ ?_
      rw [← Complex.ofReal_mul, ← sq, spinVal_sq, Complex.ofReal_one]
    simp only [hprod, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    exact inv_mul_cancel₀ (pow_ne_zero N (two_ne_zero : (2 : ℂ) ≠ 0))
  · rw [ite_eq_right hSS']
    obtain ⟨j₀, hj₀⟩ := Finset.symmDiff_nonempty.mpr hSS'
    let f : SpinConfig N → ℂ := fun σ ↦
      (∏ j ∈ S, (spinVal (σ j) : ℂ)) * ∏ j ∈ S', (spinVal (σ j) : ℂ)
    have hflip : ∀ σ : SpinConfig N, f (spinFlip j₀ σ) = -f σ := fun σ ↦ by
      dsimp only [f]
      rw [prod_spinVal_spinFlip, prod_spinVal_spinFlip, Finset.mem_symmDiff] at *
      rcases hj₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    have hsum_eq : ∑ σ : SpinConfig N, f σ = ∑ σ : SpinConfig N, f (spinFlip j₀ σ) :=
      (Fintype.sum_bijective (spinFlip j₀)
        (Function.Involutive.bijective (spinFlip_involutive j₀)) _ _ fun _ ↦ rfl).symm
    simp_rw [hflip, Finset.sum_neg_distrib] at hsum_eq
    have hzero : ∑ σ : SpinConfig N, f σ = 0 := CharZero.eq_neg_self_iff.mp hsum_eq
    change (((2 : ℝ) ^ N)⁻¹ : ℂ) * ∑ σ : SpinConfig N, f σ = 0
    rw [hzero, mul_zero]

private def spinConfigEquivFinset (N : ℕ) : SpinConfig N ≃ Finset (Fin N) where
  toFun σ := Finset.univ.filter fun j ↦ σ j = true
  invFun S j := decide (j ∈ S)
  left_inv σ := funext fun j ↦ by cases h : σ j <;> simp [h]
  right_inv S := by ext j; simp

private lemma walshMatrix_mul_conjTranspose (N : ℕ) :
    walshMatrix N * (walshMatrix N)ᴴ = 1 := by
  let e := spinConfigEquivFinset N
  let U : Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ := (walshMatrix N).submatrix e.symm id
  have hU_left : Uᴴ * U = 1 := by
    ext S S'
    simp only [U, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq]
    rw [Fintype.sum_equiv e.symm _ (fun σ ↦ star (walshMatrix N σ S) * walshMatrix N σ S')
      (fun _ ↦ rfl)]
    exact congrFun (congrFun (walshMatrix_conjTranspose_mul_self N) S) S'
  have hU_right : U * Uᴴ = 1 := mul_eq_one_comm.mp hU_left
  ext σ σ'
  have h := congrFun (congrFun hU_right (e σ)) (e σ')
  simp only [U, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq,
    Equiv.symm_apply_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq] at h
  exact h

private lemma transverseField_mul_walshMatrix (N : ℕ) :
    transverseField N * walshMatrix N =
      walshMatrix N *
        Matrix.diagonal (fun S : Finset (Fin N) ↦ (((N : ℝ) - 2 * (S.card : ℝ) : ℝ) : ℂ)) := by
  ext σ S
  simp only [Matrix.mul_apply, transverseField_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hsum : ∑ τ ∈ Finset.univ.filter (fun τ ↦ hammingDist σ τ = 1), walshMatrix N τ S =
      ∑ j : Fin N, walshMatrix N (spinFlip j σ) S := by
    refine Finset.sum_bij (fun j _ ↦ spinFlip j σ) ?_ ?_ ?_ ?_ |>.symm
    · intro j _
      rw [Finset.mem_filter, hammingDist_comm]
      exact ⟨Finset.mem_univ _, hammingDist_spinFlip_self j σ⟩
    · intro i _ j _ hij
      by_contra hne
      have hval := congrFun hij i
      rw [spinFlip_apply_self, spinFlip_apply_of_ne hne] at hval
      cases h : σ i <;> simp [h] at hval
    · intro τ hτ
      obtain ⟨j, rfl⟩ :=
        (eq_spinFlip_iff_hammingDist_eq_one σ τ).mpr (Finset.mem_filter.mp hτ).2
      exact ⟨j, Finset.mem_univ j, rfl⟩
    · intro _ _; rfl
  rw [hsum]
  have hflip : ∀ j : Fin N,
      walshMatrix N (spinFlip j σ) S = (if j ∈ S then (-1 : ℂ) else 1) * walshMatrix N σ S :=
    fun j ↦ by
      simp only [walshMatrix, Matrix.of_apply, prod_spinVal_spinFlip]
      ring
  simp_rw [hflip, ← Finset.sum_mul]
  rw [mul_comm _ (walshMatrix N σ S)]
  congr 1
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  have hcompl : (Finset.univ.filter fun j : Fin N ↦ j ∉ S).card = N - S.card := by
    rw [← Finset.sdiff_eq_filter, Finset.card_sdiff, Finset.card_univ, Fintype.card_fin,
      Finset.inter_univ]
  have hle : S.card ≤ N := by simpa using Finset.card_le_univ S
  rw [hcompl, nsmul_eq_mul, nsmul_eq_mul, mul_neg_one, mul_one, Nat.cast_sub hle]
  push_cast
  ring

private lemma exp_smul_transverseField_eq_conj (N : ℕ) (t : ℝ) :
    NormedSpace.exp (t • transverseField N) =
      walshMatrix N *
        Matrix.diagonal (fun S : Finset (Fin N) ↦
          (Real.exp (t * ((N : ℝ) - 2 * (S.card : ℝ))) : ℂ)) *
        (walshMatrix N)ᴴ := by
  set A : Matrix (SpinConfig N) (SpinConfig N) ℂ := t • transverseField N
  set d : Finset (Fin N) → ℝ := fun S ↦ t * ((N : ℝ) - 2 * (S.card : ℝ))
  set B : Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ := Matrix.diagonal (fun S ↦ (d S : ℂ))
  have hAW : A * walshMatrix N = walshMatrix N * B := by
    dsimp only [A, B, d]
    rw [Matrix.smul_mul, transverseField_mul_walshMatrix, ← Matrix.mul_smul]
    congr 1
    ext S S'
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, Complex.real_smul, Complex.ofReal_mul]
    split_ifs <;> simp
  have hpow : ∀ k : ℕ, A ^ k = walshMatrix N * B ^ k * (walshMatrix N)ᴴ := by
    have hpowW : ∀ k : ℕ, A ^ k * walshMatrix N = walshMatrix N * B ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          calc A ^ (k + 1) * walshMatrix N
              = A ^ k * (A * walshMatrix N) := by rw [pow_succ, Matrix.mul_assoc]
            _ = (A ^ k * walshMatrix N) * B := by rw [hAW, Matrix.mul_assoc]
            _ = walshMatrix N * B ^ (k + 1) := by rw [ih, pow_succ, Matrix.mul_assoc]
    intro k
    calc A ^ k = A ^ k * (walshMatrix N * (walshMatrix N)ᴴ) := by
          rw [walshMatrix_mul_conjTranspose, Matrix.mul_one]
      _ = (A ^ k * walshMatrix N) * (walshMatrix N)ᴴ := (Matrix.mul_assoc _ _ _).symm
      _ = walshMatrix N * B ^ k * (walshMatrix N)ᴴ := by rw [hpowW k]
  let conjLM : Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ →ₗ[ℝ]
      Matrix (SpinConfig N) (SpinConfig N) ℂ :=
    { toFun := fun M ↦ walshMatrix N * M * (walshMatrix N)ᴴ
      map_add' := fun M₁ M₂ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r M ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  have hsumB := conjLM.toContinuousLinearMap.hasSum
    (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) B)
  have hterm : (fun k : ℕ ↦
      conjLM.toContinuousLinearMap (NormedSpace.expSeries ℝ _ k fun _ ↦ B)) =
      fun k : ℕ ↦ NormedSpace.expSeries ℝ _ k fun _ ↦ A := by
    ext k
    dsimp only [conjLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    simp [NormedSpace.expSeries_apply_eq, hpow, Matrix.mul_smul, Matrix.smul_mul]
  have hsumA : HasSum (fun k : ℕ ↦ NormedSpace.expSeries ℝ _ k fun _ ↦ A)
      (conjLM.toContinuousLinearMap (NormedSpace.exp B)) := hterm ▸ hsumB
  have hexp_eq := hsumA.unique (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) A)
  dsimp only [conjLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    at hexp_eq
  exact hexp_eq.symm.trans (by dsimp only [B, d]; rw [exp_diagonal_real])

private lemma re_trace_exp_transverseField (N : ℕ) (t : ℝ) :
    Complex.re (NormedSpace.exp (t • transverseField N)).trace = (2 * Real.cosh t) ^ N := by
  rw [exp_smul_transverseField_eq_conj,
    Matrix.trace_conj_of_conjTranspose_mul_self (walshMatrix_conjTranspose_mul_self N),
    Matrix.trace_diagonal]
  have hre : Complex.re (∑ S : Finset (Fin N),
      (Real.exp (t * ((N : ℝ) - 2 * (S.card : ℝ))) : ℂ)) =
      ∑ S : Finset (Fin N), Real.exp (t * ((N : ℝ) - 2 * (S.card : ℝ))) := by
    change Complex.reCLM (∑ S : Finset (Fin N), _) = _
    rw [map_sum Complex.reCLM]
    exact Finset.sum_congr rfl fun S _ ↦ Complex.ofReal_re _
  rw [hre]
  have hmaps : ∀ S ∈ (Finset.univ : Finset (Finset (Fin N))), S.card ∈ Finset.range (N + 1) := by
    intro S _
    rw [Finset.mem_range, Nat.lt_succ_iff]
    simpa using Finset.card_le_univ S
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ k ∈ Finset.range (N + 1),
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) ↦ S.card = k),
        Real.exp (t * ((N : ℝ) - 2 * (S.card : ℝ)))) =
      Real.exp (-t) ^ k * Real.exp t ^ (N - k) * (N.choose k : ℝ) := by
    intro k hk
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hfilter : Finset.univ.filter (fun S : Finset (Fin N) ↦ S.card = k) =
        (Finset.univ : Finset (Fin N)).powersetCard k := by ext S; simp
    have hexp_k : Real.exp (t * ((N : ℝ) - 2 * (k : ℝ))) =
        Real.exp (-t) ^ k * Real.exp t ^ (N - k) := by
      have harg : t * ((N : ℝ) - 2 * (k : ℝ)) =
          (k : ℝ) * (-t) + ((N - k : ℕ) : ℝ) * t := by
        rw [Nat.cast_sub hkN]; ring
      rw [harg, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul]
    calc (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) ↦ S.card = k),
            Real.exp (t * ((N : ℝ) - 2 * (S.card : ℝ))))
        = ∑ _S ∈ Finset.univ.filter (fun S : Finset (Fin N) ↦ S.card = k),
            Real.exp (t * ((N : ℝ) - 2 * (k : ℝ))) :=
          Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]
      _ = ((Finset.univ : Finset (Fin N)).powersetCard k).card *
            Real.exp (t * ((N : ℝ) - 2 * (k : ℝ))) := by
          rw [hfilter, Finset.sum_const, nsmul_eq_mul]
      _ = Real.exp (-t) ^ k * Real.exp t ^ (N - k) * (N.choose k : ℝ) := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, hexp_k]; ring
  rw [Finset.sum_congr rfl hfiber, ← add_pow (Real.exp (-t)) (Real.exp t) N, add_comm,
    Real.cosh_eq, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]

private lemma gibbsDensity_transverseField_diag (N : ℕ) (β Γ : ℝ) (σ : SpinConfig N) :
    Matrix.gibbsDensity (-Γ • transverseField N) β⁻¹ σ σ = (((2 : ℝ) ^ N)⁻¹ : ℂ) := by
  have harg : -((β⁻¹)⁻¹ • (-Γ • transverseField N)) = (β * Γ) • transverseField N := by
    rw [inv_inv, ← neg_smul, smul_smul]; congr 1; ring
  set K : Matrix (SpinConfig N) (SpinConfig N) ℂ := (β * Γ) • transverseField N
  have hK : K.IsHermitian := (isHermitian_transverseField N).smul (IsSelfAdjoint.all (β * Γ))
  have hdiag_eq : (NormedSpace.exp K) σ σ = (((2 : ℝ) ^ N)⁻¹ : ℂ) * (NormedSpace.exp K).trace := by
    dsimp only [K]
    rw [exp_smul_transverseField_eq_conj,
      Matrix.trace_conj_of_conjTranspose_mul_self (walshMatrix_conjTranspose_mul_self N),
      Matrix.trace_diagonal]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, conjTranspose_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hsq : walshMatrix N σ S * star (walshMatrix N σ S) = (((2 : ℝ) ^ N)⁻¹ : ℂ) := by
      simp only [walshMatrix, Matrix.of_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
      have hstar : starRingEnd ℂ (∏ j ∈ S, (spinVal (σ j) : ℂ)) =
          ∏ j ∈ S, (spinVal (σ j) : ℂ) := by
        rw [map_prod]
        exact Finset.prod_congr rfl fun j _ ↦ Complex.conj_ofReal _
      rw [hstar]
      calc ((((2 : ℝ) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) * ∏ j ∈ S, (spinVal (σ j) : ℂ)) *
              ((((2 : ℝ) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) * ∏ j ∈ S, (spinVal (σ j) : ℂ))
          = ((((2 : ℝ) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) * (((2 : ℝ) ^ (-(N : ℝ) / 2) : ℝ) : ℂ)) *
              ((∏ j ∈ S, (spinVal (σ j) : ℂ)) * ∏ j ∈ S, (spinVal (σ j) : ℂ)) := by ring
        _ = (((2 : ℝ) ^ N)⁻¹ : ℂ) * 1 := by
            rw [rpow_neg_half_mul_self, ← Finset.prod_mul_distrib]
            congr 1
            refine Finset.prod_eq_one fun j _ ↦ ?_
            rw [← Complex.ofReal_mul, ← sq, spinVal_sq, Complex.ofReal_one]
        _ = (((2 : ℝ) ^ N)⁻¹ : ℂ) := mul_one _
    calc walshMatrix N σ S *
            (Real.exp ((β * Γ) * ((N : ℝ) - 2 * (S.card : ℝ))) : ℂ) *
            star (walshMatrix N σ S)
        = (walshMatrix N σ S * star (walshMatrix N σ S)) *
            (Real.exp ((β * Γ) * ((N : ℝ) - 2 * (S.card : ℝ))) : ℂ) := by ring
      _ = (((2 : ℝ) ^ N)⁻¹ : ℂ) *
            (Real.exp ((β * Γ) * ((N : ℝ) - 2 * (S.card : ℝ))) : ℂ) := by rw [hsq]
  rw [Matrix.gibbsDensity_def, harg]
  change ((RCLike.re (NormedSpace.exp K).trace)⁻¹ • NormedSpace.exp K) σ σ = _
  rw [Matrix.smul_apply, Complex.real_smul, hdiag_eq, hK.trace_exp_eq_ofReal_re]
  simp only [RCLike.re_to_complex, RCLike.ofReal_re]
  have hpos : (NormedSpace.exp K).trace.re ≠ 0 := by simpa using hK.re_trace_exp_pos.ne'
  change (((NormedSpace.exp K).trace.re⁻¹ : ℝ) : ℂ) *
      ((((2 : ℝ) ^ N)⁻¹ : ℂ) * (((NormedSpace.exp K).trace.re : ℝ) : ℂ)) = (((2 : ℝ) ^ N)⁻¹ : ℂ)
  rw [mul_left_comm, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos, Complex.ofReal_one, mul_one]

private lemma re_trace_diagonal_mul_gibbsDensity_transverseField (N : ℕ) (β Γ : ℝ)
    (U : SpinConfig N → ℝ) :
    Complex.re
      (Matrix.diagonal (fun σ ↦ (U σ : ℂ)) *
        Matrix.gibbsDensity (-Γ • transverseField N) β⁻¹).trace =
      ((2 : ℝ) ^ N)⁻¹ * ∑ σ : SpinConfig N, U σ := by
  have htr : (Matrix.diagonal (fun σ ↦ (U σ : ℂ)) *
      Matrix.gibbsDensity (-Γ • transverseField N) β⁻¹).trace =
      ((((2 : ℝ) ^ N)⁻¹ * ∑ σ : SpinConfig N, U σ : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      gibbsDensity_transverseField_diag N β Γ, ← Finset.sum_mul, mul_comm,
      Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat,
      Complex.ofReal_sum]
  rw [htr, Complex.ofReal_re]

private lemma integrable_sum_of_mem {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset α) {f : α → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_of_mem {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset α) {f : α → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [h1, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_of_mem s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma aemeasurable_sup'_of_mem {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset α) (hs : s.Nonempty) {f : α → Ω → ℝ} (hf : ∀ i ∈ s, AEMeasurable (f i) P) :
    AEMeasurable (fun ω ↦ s.sup' hs fun i ↦ f i ω) P := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have h1 : (fun ω ↦ (Finset.cons a s ha).sup' (by simp) fun i ↦ f i ω) =
        fun ω ↦ f a ω ⊔ s.sup' hs fun i ↦ f i ω := by
      ext ω; exact Finset.sup'_cons hs _
    rw [h1]
    exact (hf a (Finset.mem_cons_self a s)).sup
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma inv_natCast_le_one (N : ℕ) : (N : ℝ)⁻¹ ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hN)

private lemma abs_classicalPressure_le (N : ℕ) (u : SpinConfig N → ℝ) (β : ℝ) :
    |classicalPressure N u β| ≤ |β| * ∑ σ : SpinConfig N, |u σ| := by
  set S : ℝ := |β| * ∑ σ : SpinConfig N, |u σ|
  have hS_nonneg : 0 ≤ S := by positivity
  have h2N_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hterm_upper : ∀ σ : SpinConfig N, Real.exp (-β * u σ) ≤ Real.exp S := by
    intro σ
    refine Real.exp_le_exp.mpr ?_
    calc -β * u σ ≤ |-β * u σ| := le_abs_self _
      _ = |β| * |u σ| := by rw [abs_mul, abs_neg]
      _ ≤ |β| * ∑ τ : SpinConfig N, |u τ| :=
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun τ : SpinConfig N ↦ |u τ|)
              (fun τ _ ↦ abs_nonneg (u τ)) (Finset.mem_univ σ)) (abs_nonneg β)
  have hterm_lower : ∀ σ : SpinConfig N, Real.exp (-S) ≤ Real.exp (-β * u σ) := by
    intro σ
    refine Real.exp_le_exp.mpr ?_
    have habs : |-β * u σ| ≤ S := by
      rw [abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun τ : SpinConfig N ↦ |u τ|)
          (fun τ _ ↦ abs_nonneg (u τ)) (Finset.mem_univ σ)) (abs_nonneg β)
    linarith [neg_abs_le (-β * u σ)]
  have hpart_upper : classicalPartition N u β ≤ Real.exp S := by
    rw [classicalPartition_def]
    calc ((2 : ℝ) ^ N)⁻¹ * ∑ σ : SpinConfig N, Real.exp (-β * u σ)
        ≤ ((2 : ℝ) ^ N)⁻¹ * ∑ _σ : SpinConfig N, Real.exp S :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hterm_upper σ) (by positivity)
      _ = ((2 : ℝ) ^ N)⁻¹ * ((2 : ℝ) ^ N * Real.exp S) := by simp [Finset.sum_const]
      _ = Real.exp S := inv_mul_cancel_left₀ h2N_pos.ne' _
  have hpart_lower : Real.exp (-S) ≤ classicalPartition N u β := by
    rw [classicalPartition_def]
    calc Real.exp (-S) = ((2 : ℝ) ^ N)⁻¹ * ((2 : ℝ) ^ N * Real.exp (-S)) :=
          (inv_mul_cancel_left₀ h2N_pos.ne' _).symm
      _ = ((2 : ℝ) ^ N)⁻¹ * ∑ _σ : SpinConfig N, Real.exp (-S) := by simp [Finset.sum_const]
      _ ≤ ((2 : ℝ) ^ N)⁻¹ * ∑ σ : SpinConfig N, Real.exp (-β * u σ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hterm_lower σ) (by positivity)
  have hlog_abs : |Real.log (classicalPartition N u β)| ≤ S := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have h1 := Real.log_le_log (Real.exp_pos (-S)) hpart_lower
      rwa [Real.log_exp] at h1
    · have h2 := Real.log_le_log (classicalPartition_pos N u β) hpart_upper
      rwa [Real.log_exp] at h2
  rw [classicalPressure_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
  calc (N : ℝ)⁻¹ * |Real.log (classicalPartition N u β)|
      ≤ 1 * S := mul_le_mul (inv_natCast_le_one N) hlog_abs (abs_nonneg _) zero_le_one
    _ = S := one_mul S

private lemma quantumPressure_sub_le_sum_abs (N : ℕ) (β Γ : ℝ) (u₁ u₂ : SpinConfig N → ℝ) :
    quantumPressure N u₁ β Γ - quantumPressure N u₂ β Γ ≤
      |β| * ∑ σ : SpinConfig N, |u₁ σ - u₂ σ| := by
  set δ : ℝ := |β| * ∑ σ : SpinConfig N, |u₁ σ - u₂ σ|
  have hδ_nonneg : 0 ≤ δ := by positivity
  set A₁ : Matrix (SpinConfig N) (SpinConfig N) ℂ := -(β • quantumPSpinHamiltonian N u₁ Γ)
  set A₂ : Matrix (SpinConfig N) (SpinConfig N) ℂ := -(β • quantumPSpinHamiltonian N u₂ Γ)
  set B : Matrix (SpinConfig N) (SpinConfig N) ℂ := A₂ + δ • 1
  have hA₁ : A₁.IsHermitian :=
    ((isHermitian_quantumPSpinHamiltonian N u₁ Γ).smul (IsSelfAdjoint.all β)).neg
  have hdiff : B - A₁ =
      Matrix.diagonal (fun σ : SpinConfig N ↦ ((δ - β * (u₂ σ - u₁ σ) : ℝ) : ℂ)) := by
    ext σ σ'
    simp only [B, A₁, A₂, quantumPSpinHamiltonian_def, Matrix.add_apply, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
      Complex.real_smul]
    split_ifs with h
    · subst h; push_cast; ring
    · simp
  have hpsd : (B - A₁).PosSemidef := by
    rw [hdiff]
    refine Matrix.PosSemidef.diagonal fun σ ↦ ?_
    dsimp only [Pi.zero_apply]
    rw [Complex.nonneg_iff]
    refine ⟨?_, by simp⟩
    have hle_δ : β * (u₂ σ - u₁ σ) ≤ δ := by
      calc β * (u₂ σ - u₁ σ) ≤ |β * (u₂ σ - u₁ σ)| := le_abs_self _
        _ = |β| * |u₁ σ - u₂ σ| := by rw [abs_mul, abs_sub_comm]
        _ ≤ δ := mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun τ : SpinConfig N ↦ |u₁ τ - u₂ τ|)
              (fun τ _ ↦ abs_nonneg _) (Finset.mem_univ σ)) (abs_nonneg β)
    simp only [Complex.ofReal_re]
    linarith
  have hmono := hA₁.re_trace_exp_mono hpsd
  simp only [RCLike.re_to_complex] at hmono
  have hcomm : Commute A₂ (δ • (1 : Matrix (SpinConfig N) (SpinConfig N) ℂ)) :=
    (Commute.one_right A₂).smul_right δ
  have hexpB : NormedSpace.exp B = Real.exp δ • NormedSpace.exp A₂ := by
    dsimp [B]
    rw [Matrix.exp_add_of_commute _ _ hcomm, exp_real_smul_one, Algebra.mul_smul_comm, mul_one]
  have htrB : Complex.re (NormedSpace.exp B).trace =
      Real.exp δ * Complex.re (NormedSpace.exp A₂).trace := by
    rw [hexpB, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
  rw [htrB] at hmono
  have hpart_le : quantumPartition N u₁ β Γ ≤ Real.exp δ * quantumPartition N u₂ β Γ := by
    rw [quantumPartition_def, quantumPartition_def]
    calc ((2 : ℝ) ^ N)⁻¹ * Complex.re (NormedSpace.exp A₁).trace
        ≤ ((2 : ℝ) ^ N)⁻¹ * (Real.exp δ * Complex.re (NormedSpace.exp A₂).trace) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = Real.exp δ * (((2 : ℝ) ^ N)⁻¹ * Complex.re (NormedSpace.exp A₂).trace) := by ring
  have hlog_le : Real.log (quantumPartition N u₁ β Γ) ≤
      δ + Real.log (quantumPartition N u₂ β Γ) := by
    have h1 := Real.log_le_log (quantumPartition_pos N u₁ β Γ) hpart_le
    rwa [Real.log_mul (Real.exp_pos δ).ne' (quantumPartition_pos N u₂ β Γ).ne',
      Real.log_exp] at h1
  rw [quantumPressure_def, quantumPressure_def, ← mul_sub]
  calc (N : ℝ)⁻¹ * (Real.log (quantumPartition N u₁ β Γ) - Real.log (quantumPartition N u₂ β Γ))
      ≤ (N : ℝ)⁻¹ * δ :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (Nat.cast_nonneg N))
    _ ≤ 1 * δ := mul_le_mul_of_nonneg_right (inv_natCast_le_one N) hδ_nonneg
    _ = δ := one_mul δ

private lemma abs_quantumPressure_le (N : ℕ) (u : SpinConfig N → ℝ) (β Γ : ℝ) :
    |quantumPressure N u β Γ| ≤
      |quantumPressure N 0 β Γ| + |β| * ∑ σ : SpinConfig N, |u σ| := by
  have hsum_comm : (∑ σ : SpinConfig N, |(0 : SpinConfig N → ℝ) σ - u σ|) =
      ∑ σ : SpinConfig N, |u σ| :=
    Finset.sum_congr rfl fun σ _ ↦ by simp
  have hdiff : |quantumPressure N u β Γ - quantumPressure N 0 β Γ| ≤
      |β| * ∑ σ : SpinConfig N, |u σ| := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have h1 := quantumPressure_sub_le_sum_abs N β Γ 0 u
      rw [hsum_comm] at h1
      linarith
    · have h2 := quantumPressure_sub_le_sum_abs N β Γ u 0
      simpa using h2
  have h1 := (abs_le.mp hdiff).2
  have h2 := abs_sub_abs_le_abs_sub (quantumPressure N u β Γ) (quantumPressure N 0 β Γ)
  linarith

private lemma continuous_classicalPressure (N : ℕ) (β : ℝ) :
    Continuous fun u : SpinConfig N → ℝ ↦ classicalPressure N u β := by
  have hpart : Continuous fun u : SpinConfig N → ℝ ↦ classicalPartition N u β := by
    have heq : (fun u : SpinConfig N → ℝ ↦ classicalPartition N u β) =
        fun u ↦ ((2 : ℝ) ^ N)⁻¹ * ∑ σ : SpinConfig N, Real.exp (-β * u σ) :=
      funext fun u ↦ classicalPartition_def N u β
    rw [heq]
    fun_prop
  have heq : (fun u : SpinConfig N → ℝ ↦ classicalPressure N u β) =
      fun u ↦ (N : ℝ)⁻¹ * Real.log (classicalPartition N u β) :=
    funext fun u ↦ classicalPressure_def N u β
  rw [heq]
  exact continuous_const.mul (hpart.log fun u ↦ (classicalPartition_pos N u β).ne')

private lemma continuous_quantumPressure (N : ℕ) (β Γ : ℝ) :
    Continuous fun u : SpinConfig N → ℝ ↦ quantumPressure N u β Γ := by
  have hmat : Continuous fun u : SpinConfig N → ℝ ↦
      -(β • quantumPSpinHamiltonian N u Γ) := by
    refine continuous_matrix fun σ σ' ↦ ?_
    simp only [quantumPSpinHamiltonian_def, Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.diagonal_apply, Complex.real_smul]
    by_cases h : σ = σ'
    · subst h; simp only [↓reduceIte]; fun_prop
    · simp only [h, ↓reduceIte]; fun_prop
  have hexp : Continuous fun u : SpinConfig N → ℝ ↦
      NormedSpace.exp (-(β • quantumPSpinHamiltonian N u Γ)) :=
    NormedSpace.exp_continuous.comp hmat
  have htr : Continuous fun u : SpinConfig N → ℝ ↦
      Complex.re (NormedSpace.exp (-(β • quantumPSpinHamiltonian N u Γ))).trace := by
    refine Complex.continuous_re.comp ?_
    change Continuous fun u ↦
      ∑ σ : SpinConfig N, (NormedSpace.exp (-(β • quantumPSpinHamiltonian N u Γ))) σ σ
    fun_prop
  have hpart : Continuous fun u : SpinConfig N → ℝ ↦ quantumPartition N u β Γ := by
    have heq : (fun u : SpinConfig N → ℝ ↦ quantumPartition N u β Γ) =
        fun u ↦ ((2 : ℝ) ^ N)⁻¹ *
          Complex.re (NormedSpace.exp (-(β • quantumPSpinHamiltonian N u Γ))).trace :=
      funext fun u ↦ quantumPartition_def N u β Γ
    rw [heq]
    exact continuous_const.mul htr
  have heq : (fun u : SpinConfig N → ℝ ↦ quantumPressure N u β Γ) =
      fun u ↦ (N : ℝ)⁻¹ * Real.log (quantumPartition N u β Γ) :=
    funext fun u ↦ quantumPressure_def N u β Γ
  rw [heq]
  exact continuous_const.mul (hpart.log fun u ↦ (quantumPartition_pos N u β Γ).ne')

/-! ### Section 1: Pointwise Gibbs Variational Lower Bounds (Equation 2.2) -/

/-- **Classical-to-quantum pressure lower bound** (Equation (2.2), first branch): for $N \ge 1$,
$\beta \ge 0$, and $\Gamma \in \mathbb{R}$,
$$\Phi_{p,N}(\beta, 0) \le \Phi_{p,N}(\beta, \Gamma),$$
obtained from the Gibbs variational principle evaluated at the classical Gibbs state
$\varrho_1 \propto \exp(-\beta U_p)$. -/
theorem classicalPressure_le_quantumPressure {N : ℕ} (hN : 1 ≤ N) (U : SpinConfig N → ℝ)
    {β : ℝ} (hβ : 0 ≤ β) (Γ : ℝ) :
    classicalPressure N U β ≤ quantumPressure N U β Γ := by
  rcases hβ.eq_or_lt with rfl | hβ_pos
  · simp
  · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hN)
    set ε : ℝ := β⁻¹
    have hε : 0 < ε := inv_pos.mpr hβ_pos
    set H : Matrix (SpinConfig N) (SpinConfig N) ℂ := quantumPSpinHamiltonian N U Γ
    have hH : H.IsHermitian := isHermitian_quantumPSpinHamiltonian N U Γ
    set D : Matrix (SpinConfig N) (SpinConfig N) ℂ := Matrix.diagonal fun σ ↦ (U σ : ℂ)
    have hD : D.IsHermitian := by
      rw [isHermitian_diagonal_iff]; intro σ; exact Complex.conj_ofReal (U σ)
    set ρ₁ : Matrix (SpinConfig N) (SpinConfig N) ℂ := Matrix.gibbsDensity D ε
    have hρ₁ : ρ₁.IsDensityMatrix := hD.isDensityMatrix_gibbsDensity ε
    have hvar := hH.gibbsFreeEnergy_le hε hρ₁
    simp only [RCLike.re_to_complex] at hvar
    have harg_D : -(ε⁻¹ • D) = Matrix.diagonal fun σ ↦ ((-β * U σ : ℝ) : ℂ) := by
      ext σ σ'
      simp only [D, ε, inv_inv, Matrix.neg_apply, Matrix.smul_apply, Matrix.diagonal_apply,
        Complex.real_smul]
      split_ifs with h
      · subst h; push_cast; ring
      · simp
    have hexp_D : NormedSpace.exp (-(ε⁻¹ • D)) =
        Matrix.diagonal fun σ ↦ (Real.exp (-β * U σ) : ℂ) := by
      rw [harg_D, exp_diagonal_real]
    have htr_D : Complex.re (NormedSpace.exp (-(ε⁻¹ • D))).trace =
        (2 : ℝ) ^ N * classicalPartition N U β := by
      rw [hexp_D, Matrix.trace_diagonal, classicalPartition_def]
      have hre : Complex.re (∑ σ : SpinConfig N, (Real.exp (-β * U σ) : ℂ)) =
          ∑ σ : SpinConfig N, Real.exp (-β * U σ) := by
        change Complex.reCLM (∑ σ : SpinConfig N, _) = _
        rw [map_sum Complex.reCLM]
        exact Finset.sum_congr rfl fun σ _ ↦ Complex.ofReal_re _
      rw [hre, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero N (two_ne_zero : (2 : ℝ) ≠ 0)), one_mul]
    have hT_trace : Complex.re (transverseField N * ρ₁).trace = 0 := by
      have htr0 : (transverseField N * ρ₁).trace = 0 := by
        have hdiag0 : (transverseField N *
            Matrix.diagonal fun σ : SpinConfig N ↦ (Real.exp (-β * U σ) : ℂ)).trace = 0 := by
          simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
            transverseField_apply]
        calc (transverseField N * ρ₁).trace
            = (RCLike.re (NormedSpace.exp (-(ε⁻¹ • D))).trace)⁻¹ •
                (transverseField N *
                  Matrix.diagonal fun σ : SpinConfig N ↦ (Real.exp (-β * U σ) : ℂ)).trace := by
              dsimp only [ρ₁]
              rw [Matrix.gibbsDensity_def, hexp_D, Matrix.mul_smul, Matrix.trace_smul]
          _ = 0 := by rw [hdiag0, smul_zero]
      rw [htr0, Complex.zero_re]
    have hH_trace : Complex.re (H * ρ₁).trace = Complex.re (D * ρ₁).trace := by
      have hsplit : (H * ρ₁).trace =
          (D * ρ₁).trace - (Γ : ℂ) * (transverseField N * ρ₁).trace := by
        have hmul : H * ρ₁ = D * ρ₁ - Γ • (transverseField N * ρ₁) := by
          simp only [H, D, quantumPSpinHamiltonian_def, sub_mul, smul_mul_assoc]
        rw [hmul, trace_sub, trace_smul, Complex.real_smul]
      rw [hsplit, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        hT_trace, zero_mul, mul_zero, sub_zero, sub_zero]
    have hD_free := hD.gibbsFreeEnergy_eq_re_trace_sub_vonNeumannEntropy hε
    simp only [RCLike.re_to_complex] at hD_free
    rw [hH_trace, hD_free] at hvar
    have harg_H : -(ε⁻¹ • H) = -(β • quantumPSpinHamiltonian N U Γ) := by
      simp [H, ε]
    have htr_H : Complex.re (NormedSpace.exp (-(ε⁻¹ • H))).trace =
        (2 : ℝ) ^ N * quantumPartition N U β Γ := by
      rw [harg_H, quantumPartition_def, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero N (two_ne_zero : (2 : ℝ) ≠ 0)), one_mul]
    rw [Matrix.gibbsFreeEnergy_def, Matrix.gibbsFreeEnergy_def] at hvar
    simp only [RCLike.re_to_complex] at hvar
    rw [htr_H, htr_D,
      Real.log_mul (pow_ne_zero N (two_ne_zero : (2 : ℝ) ≠ 0)) (quantumPartition_pos N U β Γ).ne',
      Real.log_mul (pow_ne_zero N (two_ne_zero : (2 : ℝ) ≠ 0)) (classicalPartition_pos N U β).ne']
      at hvar
    have hlog_le : Real.log (classicalPartition N U β) ≤ Real.log (quantumPartition N U β Γ) := by
      have h1 : ε * Real.log (classicalPartition N U β) ≤
          ε * Real.log (quantumPartition N U β Γ) := by
        linarith
      exact le_of_mul_le_mul_left h1 hε
    rw [classicalPressure_def, quantumPressure_def]
    exact mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hN_pos.le)

/-- **Paramagnetic Gibbs variational lower bound** (Equation (2.2), second branch): for $N \ge 1$,
$\beta \ge 0$, and $\Gamma \in \mathbb{R}$,
$$\ln\cosh(\beta\Gamma) - \frac{\beta}{N 2^N} \sum_{\sigma \in \mathcal{Q}_N} U_p(\sigma) \le
  \Phi_{p,N}(\beta, \Gamma),$$
obtained from the Gibbs variational principle evaluated at the paramagnetic Gibbs state
$\varrho_2 \propto \exp(\beta\Gamma T)$. -/
theorem ln_cosh_sub_mean_le_quantumPressure {N : ℕ} (hN : 1 ≤ N) (U : SpinConfig N → ℝ)
    {β : ℝ} (hβ : 0 ≤ β) (Γ : ℝ) :
    Real.log (Real.cosh (β * Γ)) -
      β * (N : ℝ)⁻¹ * (((2 : ℝ) ^ N)⁻¹ * ∑ σ : SpinConfig N, U σ) ≤
    quantumPressure N U β Γ := by
  rcases hβ.eq_or_lt with rfl | hβ_pos
  · simp
  · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hN)
    set ε : ℝ := β⁻¹
    have hε : 0 < ε := inv_pos.mpr hβ_pos
    set H : Matrix (SpinConfig N) (SpinConfig N) ℂ := quantumPSpinHamiltonian N U Γ
    have hH : H.IsHermitian := isHermitian_quantumPSpinHamiltonian N U Γ
    set H₀ : Matrix (SpinConfig N) (SpinConfig N) ℂ := -Γ • transverseField N
    have hH₀ : H₀.IsHermitian := by
      dsimp only [H₀]
      rw [neg_smul]
      exact ((isHermitian_transverseField N).smul (IsSelfAdjoint.all Γ)).neg
    set ρ₂ : Matrix (SpinConfig N) (SpinConfig N) ℂ := Matrix.gibbsDensity H₀ ε
    have hρ₂ : ρ₂.IsDensityMatrix := hH₀.isDensityMatrix_gibbsDensity ε
    have hvar := hH.gibbsFreeEnergy_le hε hρ₂
    simp only [RCLike.re_to_complex] at hvar
    have hH_split : H = Matrix.diagonal (fun σ ↦ (U σ : ℂ)) + H₀ := by
      simp only [H, H₀, quantumPSpinHamiltonian_def, sub_eq_add_neg, neg_smul]
    have hH_trace : Complex.re (H * ρ₂).trace =
        ((2 : ℝ) ^ N)⁻¹ * ∑ σ : SpinConfig N, U σ + Complex.re (H₀ * ρ₂).trace := by
      have hsplit : (H * ρ₂).trace =
          (Matrix.diagonal (fun σ ↦ (U σ : ℂ)) * ρ₂).trace + (H₀ * ρ₂).trace := by
        rw [hH_split, add_mul, trace_add]
      rw [hsplit, Complex.add_re]
      congr 1
      simpa [ρ₂, H₀, ε] using re_trace_diagonal_mul_gibbsDensity_transverseField N β Γ U
    have hH₀_free := hH₀.gibbsFreeEnergy_eq_re_trace_sub_vonNeumannEntropy hε
    simp only [RCLike.re_to_complex] at hH₀_free
    rw [hH_trace, add_sub_assoc, hH₀_free] at hvar
    have harg_H₀ : -(ε⁻¹ • H₀) = (β * Γ) • transverseField N := by
      simp only [H₀, ε, inv_inv, ← neg_smul, smul_smul]; congr 1; ring
    have htr_H₀ : Complex.re (NormedSpace.exp (-(ε⁻¹ • H₀))).trace =
        (2 : ℝ) ^ N * (Real.cosh (β * Γ)) ^ N := by
      rw [harg_H₀, re_trace_exp_transverseField, mul_pow]
    have harg_H : -(ε⁻¹ • H) = -(β • quantumPSpinHamiltonian N U Γ) := by
      simp [H, ε]
    have htr_H : Complex.re (NormedSpace.exp (-(ε⁻¹ • H))).trace =
        (2 : ℝ) ^ N * quantumPartition N U β Γ := by
      rw [harg_H, quantumPartition_def, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero N (two_ne_zero : (2 : ℝ) ≠ 0)), one_mul]
    rw [Matrix.gibbsFreeEnergy_def, Matrix.gibbsFreeEnergy_def] at hvar
    simp only [RCLike.re_to_complex] at hvar
    rw [htr_H, htr_H₀,
      Real.log_mul (pow_ne_zero N (two_ne_zero : (2 : ℝ) ≠ 0)) (quantumPartition_pos N U β Γ).ne',
      Real.log_mul (pow_ne_zero N (two_ne_zero : (2 : ℝ) ≠ 0))
        (pow_ne_zero N (Real.cosh_pos _).ne'),
      Real.log_pow (Real.cosh (β * Γ)) N] at hvar
    have hscaled : β * (N : ℝ)⁻¹ *
        (-ε * Real.log (quantumPartition N U β Γ)) ≤
        β * (N : ℝ)⁻¹ *
          (((2 : ℝ) ^ N)⁻¹ * ∑ σ : SpinConfig N, U σ -
            ε * ((N : ℝ) * Real.log (Real.cosh (β * Γ)))) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
    have hcancel_lhs : β * (N : ℝ)⁻¹ * (-ε * Real.log (quantumPartition N U β Γ)) =
        -quantumPressure N U β Γ := by
      rw [quantumPressure_def]
      dsimp only [ε]
      field_simp [hβ_pos.ne', hN_pos.ne']
    have hcancel_rhs : β * (N : ℝ)⁻¹ *
        (((2 : ℝ) ^ N)⁻¹ * ∑ σ : SpinConfig N, U σ -
          ε * ((N : ℝ) * Real.log (Real.cosh (β * Γ)))) =
        β * (N : ℝ)⁻¹ * (((2 : ℝ) ^ N)⁻¹ * ∑ σ : SpinConfig N, U σ) -
          Real.log (Real.cosh (β * Γ)) := by
      dsimp only [ε]
      field_simp [hβ_pos.ne', hN_pos.ne']
    rw [hcancel_lhs, hcancel_rhs] at hscaled
    linarith

/-! ### Section 2: Finite-Volume Expected Lower Bound (Equation 2.3) -/

/-- Bochner integrability of the classical finite-volume pressure $\Phi_{p,N}(\beta, 0)$ for a
Gaussian potential $U : \mathcal{Q}_N \to \Omega \to \mathbb{R}$. -/
theorem integrable_classicalPressure {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : SpinConfig N → Ω → ℝ}
    (hU : IsGaussianProcess U P) (β : ℝ) :
    Integrable (fun ω ↦ classicalPressure N (U · ω) β) P := by
  have hmeas_vec : AEMeasurable (fun ω (σ : SpinConfig N) ↦ U σ ω) P :=
    AEMeasurable.of_eval fun σ ↦ (hU.hasGaussianLaw_eval σ).aemeasurable
  have hmeas : AEStronglyMeasurable (fun ω ↦ classicalPressure N (U · ω) β) P :=
    ((continuous_classicalPressure N β).measurable.comp_aemeasurable hmeas_vec).aestronglyMeasurable
  have hdom : Integrable (fun ω ↦ |β| * ∑ σ : SpinConfig N, |U σ ω|) P :=
    (integrable_sum_of_mem Finset.univ fun σ _ ↦
      (hU.hasGaussianLaw_eval σ).integrable.norm).const_mul _
  refine hdom.mono' hmeas (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_classicalPressure_le N (U · ω) β

/-- Bochner integrability of the quantum finite-volume pressure $\Phi_{p,N}(\beta, \Gamma)$ for a
Gaussian potential $U : \mathcal{Q}_N \to \Omega \to \mathbb{R}$. -/
theorem integrable_quantumPressure {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : SpinConfig N → Ω → ℝ}
    (hU : IsGaussianProcess U P) (β Γ : ℝ) :
    Integrable (fun ω ↦ quantumPressure N (U · ω) β Γ) P := by
  have hmeas_vec : AEMeasurable (fun ω (σ : SpinConfig N) ↦ U σ ω) P :=
    AEMeasurable.of_eval fun σ ↦ (hU.hasGaussianLaw_eval σ).aemeasurable
  have hmeas : AEStronglyMeasurable (fun ω ↦ quantumPressure N (U · ω) β Γ) P :=
    ((continuous_quantumPressure N β Γ).measurable.comp_aemeasurable
      hmeas_vec).aestronglyMeasurable
  have hdom : Integrable
      (fun ω ↦ |quantumPressure N 0 β Γ| + |β| * ∑ σ : SpinConfig N, |U σ ω|) P :=
    (integrable_const _).add
      ((integrable_sum_of_mem Finset.univ fun σ _ ↦
        (hU.hasGaussianLaw_eval σ).integrable.norm).const_mul _)
  refine hdom.mono' hmeas (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_quantumPressure_le N (U · ω) β Γ

/-- Nonnegativity of the expected classical pressure for a centered Gaussian potential:
$0 \le \mathbb{E}[\Phi_{p,N}(\beta, 0)]$, by convexity of the exponential. -/
theorem zero_le_integral_classicalPressure {N : ℕ} (hN : 1 ≤ N)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : SpinConfig N → Ω → ℝ} (hU : IsGaussianProcess U P)
    (hmean : ∀ σ : SpinConfig N, ∫ ω, U σ ω ∂P = 0) (β : ℝ) :
    0 ≤ ∫ ω, classicalPressure N (U · ω) β ∂P := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hN)
  have h2N_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  let avg : Ω → ℝ := fun ω ↦ ((2 : ℝ) ^ N)⁻¹ * ∑ σ : SpinConfig N, U σ ω
  have hpt : ∀ ω : Ω, -β * (N : ℝ)⁻¹ * avg ω ≤ classicalPressure N (U · ω) β := by
    intro ω
    have hsum_exp : (2 : ℝ) ^ N * Real.exp (-β * avg ω) ≤
        ∑ σ : SpinConfig N, Real.exp (-β * U σ ω) := by
      have hlin : ∑ σ : SpinConfig N, (-β * (U σ ω - avg ω)) = 0 := by
        have h1 : (∑ σ : SpinConfig N, (-β * (U σ ω - avg ω))) =
            -β * (∑ σ : SpinConfig N, U σ ω - ∑ _σ : SpinConfig N, avg ω) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib]
        rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        dsimp only [avg]
        rw [← mul_assoc, mul_inv_cancel₀ h2N_pos.ne', one_mul, sub_self, mul_zero]
      have hsum_id : (∑ σ : SpinConfig N, (-β * (U σ ω - avg ω) + 1)) = (2 : ℝ) ^ N := by
        rw [Finset.sum_add_distrib, hlin, zero_add, Finset.sum_const, Finset.card_univ,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one,
          Nat.cast_pow, Nat.cast_ofNat]
      calc (2 : ℝ) ^ N * Real.exp (-β * avg ω)
          = (∑ σ : SpinConfig N, (-β * (U σ ω - avg ω) + 1)) * Real.exp (-β * avg ω) := by
            rw [hsum_id]
        _ ≤ (∑ σ : SpinConfig N, Real.exp (-β * (U σ ω - avg ω))) * Real.exp (-β * avg ω) :=
            mul_le_mul_of_nonneg_right
              (Finset.sum_le_sum fun σ _ ↦ Real.add_one_le_exp _) (Real.exp_pos _).le
        _ = ∑ σ : SpinConfig N, Real.exp (-β * U σ ω) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            rw [← Real.exp_add]; congr 1; ring
    have hpart_ge : Real.exp (-β * avg ω) ≤ classicalPartition N (U · ω) β := by
      rw [classicalPartition_def, inv_mul_eq_div, le_div_iff₀ h2N_pos, mul_comm]
      exact hsum_exp
    have hlog_ge : -β * avg ω ≤ Real.log (classicalPartition N (U · ω) β) := by
      have h1 := Real.log_le_log (Real.exp_pos _) hpart_ge
      rwa [Real.log_exp] at h1
    rw [classicalPressure_def]
    calc -β * (N : ℝ)⁻¹ * avg ω = (N : ℝ)⁻¹ * (-β * avg ω) := by ring
      _ ≤ (N : ℝ)⁻¹ * Real.log (classicalPartition N (U · ω) β) :=
          mul_le_mul_of_nonneg_left hlog_ge (inv_nonneg.mpr hN_pos.le)
  have hint_avg : Integrable avg P :=
    (integrable_sum_of_mem Finset.univ fun σ _ ↦ (hU.hasGaussianLaw_eval σ).integrable).const_mul _
  have hint_lhs : Integrable (fun ω ↦ -β * (N : ℝ)⁻¹ * avg ω) P :=
    hint_avg.const_mul _
  have hmono := integral_mono hint_lhs (integrable_classicalPressure hU β) hpt
  have hzero : ∫ ω, (-β * (N : ℝ)⁻¹ * avg ω) ∂P = 0 := by
    rw [integral_const_mul, integral_const_mul,
      integral_sum_of_mem Finset.univ fun σ _ ↦ (hU.hasGaussianLaw_eval σ).integrable]
    simp [hmean]
  rwa [hzero] at hmono

private lemma integral_quantumPressure_le_const {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β)
    (Γ : ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : SpinConfig N → Ω → ℝ} (hU : IsGaussianProcess U P)
    (hmean : ∀ σ : SpinConfig N, ∫ ω, U σ ω ∂P = 0)
    (hvar : ∀ σ : SpinConfig N, ∫ ω, (U σ ω) ^ 2 ∂P ≤ (N : ℝ)) :
    ∫ ω, quantumPressure N (U · ω) β Γ ∂P ≤
      Real.log (Real.cosh (β * Γ)) + β * (Real.log 2 + 1 / 2) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hN)
  have h2N_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  let M : Ω → ℝ := fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun σ : SpinConfig N ↦ -U σ ω
  have hM_meas : AEMeasurable M P :=
    aemeasurable_sup'_of_mem Finset.univ Finset.univ_nonempty fun σ _ ↦
      (hU.hasGaussianLaw_eval σ).fun_neg.aemeasurable
  have hM_dom : Integrable (fun ω ↦ ∑ σ : SpinConfig N, |U σ ω|) P :=
    integrable_sum_of_mem Finset.univ fun σ _ ↦ (hU.hasGaussianLaw_eval σ).integrable.norm
  have hM_int : Integrable M P := by
    refine hM_dom.mono' hM_meas.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · obtain ⟨σ₀, _, hσ₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun σ ↦ -U σ ω)
      have hle : -∑ σ : SpinConfig N, |U σ ω| ≤ -U σ₀ ω := by
        have h1 : U σ₀ ω ≤ |U σ₀ ω| := le_abs_self _
        have h2 : |U σ₀ ω| ≤ ∑ σ : SpinConfig N, |U σ ω| :=
          Finset.single_le_sum (f := fun σ : SpinConfig N ↦ |U σ ω|)
            (fun σ _ ↦ abs_nonneg _) (Finset.mem_univ σ₀)
        linarith
      simpa [M, hσ₀] using hle
    · refine Finset.sup'_le _ _ fun σ _ ↦ ?_
      calc -U σ ω ≤ |U σ ω| := neg_le_abs _
        _ ≤ ∑ τ : SpinConfig N, |U τ ω| :=
            Finset.single_le_sum (f := fun τ : SpinConfig N ↦ |U τ ω|)
              (fun τ _ ↦ abs_nonneg _) (Finset.mem_univ σ)
  have hexp_M_le : ∀ ω, Real.exp (M ω) ≤ ∑ σ : SpinConfig N, Real.exp (-U σ ω) := by
    intro ω
    obtain ⟨σ₀, _, hσ₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun σ ↦ -U σ ω)
    have hM_eq : M ω = -U σ₀ ω := hσ₀
    rw [hM_eq]
    exact Finset.single_le_sum (f := fun σ : SpinConfig N ↦ Real.exp (-U σ ω))
      (fun σ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ σ₀)
  have hexp_int_σ : ∀ σ : SpinConfig N, Integrable (fun ω ↦ Real.exp (-U σ ω)) P := by
    intro σ
    have hneg := (hU.hasGaussianLaw_eval σ).fun_neg
    let v : ℝ≥0 := Var[fun ω ↦ -U σ ω; P].toNNReal
    have hlaw : HasLaw (fun ω ↦ -U σ ω) (gaussianReal 0 v) P :=
      { aemeasurable := hneg.aemeasurable
        map_eq := by
          have hm : ∫ ω, -U σ ω ∂P = 0 := by rw [integral_neg, hmean σ, neg_zero]
          simpa [hm, v] using hneg.map_eq_gaussianReal }
    have hcomp : Integrable ((fun x : ℝ ↦ Real.exp (1 * x)) ∘ fun ω ↦ -U σ ω) P :=
      hlaw.integrable_comp (integrable_exp_mul_gaussianReal 1)
    simpa [Function.comp_def, one_mul] using hcomp
  have hexp_sum_int : Integrable (fun ω ↦ ∑ σ : SpinConfig N, Real.exp (-U σ ω)) P :=
    integrable_sum_of_mem Finset.univ fun σ _ ↦ hexp_int_σ σ
  have hexp_M_int : Integrable (fun ω ↦ Real.exp (M ω)) P :=
    hexp_sum_int.mono' hM_meas.exp.aestronglyMeasurable (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hexp_M_le ω)
  set m := ∫ ω, M ω ∂P
  have hjensen : 1 ≤ Real.exp (-m) * ∫ ω, Real.exp (M ω) ∂P := by
    have hint_lhs : Integrable (fun ω ↦ (M ω - m) + 1) P :=
      (hM_int.sub (integrable_const m)).add (integrable_const 1)
    have hmono := integral_mono hint_lhs (hexp_M_int.const_mul (Real.exp (-m))) fun ω ↦ by
      have h1 := Real.add_one_le_exp (M ω - m)
      have h2 : Real.exp (M ω - m) = Real.exp (-m) * Real.exp (M ω) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    have hsub : ∫ ω, (M ω - m) ∂P = 0 := by
      rw [integral_sub hM_int (integrable_const m)]; simp [m]
    have hlhs_val : ∫ ω, ((M ω - m) + 1) ∂P = 1 := by
      rw [integral_add (f := fun ω ↦ M ω - m) (g := fun _ ↦ (1 : ℝ))
        (hM_int.sub (integrable_const m)) (integrable_const 1), hsub]
      simp
    rw [integral_const_mul] at hmono
    linarith
  have hexp_m_le : Real.exp m ≤ (2 : ℝ) ^ N * Real.exp ((N : ℝ) / 2) := by
    have h1 : Real.exp m ≤ ∫ ω, Real.exp (M ω) ∂P := by
      calc Real.exp m = Real.exp m * 1 := (mul_one _).symm
        _ ≤ Real.exp m * (Real.exp (-m) * ∫ ω, Real.exp (M ω) ∂P) :=
            mul_le_mul_of_nonneg_left hjensen (Real.exp_pos m).le
        _ = (Real.exp m * Real.exp (-m)) * ∫ ω, Real.exp (M ω) ∂P := by ring
        _ = ∫ ω, Real.exp (M ω) ∂P := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    have h2 : ∫ ω, Real.exp (M ω) ∂P ≤ (2 : ℝ) ^ N * Real.exp ((N : ℝ) / 2) := by
      calc ∫ ω, Real.exp (M ω) ∂P
          ≤ ∫ ω, ∑ σ : SpinConfig N, Real.exp (-U σ ω) ∂P :=
            integral_mono hexp_M_int hexp_sum_int hexp_M_le
        _ = ∑ σ : SpinConfig N, ∫ ω, Real.exp (-U σ ω) ∂P :=
            integral_sum_of_mem Finset.univ fun σ _ ↦ hexp_int_σ σ
        _ ≤ ∑ _σ : SpinConfig N, Real.exp ((N : ℝ) / 2) := by
            refine Finset.sum_le_sum fun σ _ ↦ ?_
            have hneg := (hU.hasGaussianLaw_eval σ).fun_neg
            have hm : ∫ ω, -U σ ω ∂P = 0 := by rw [integral_neg, hmean σ, neg_zero]
            let v : ℝ≥0 := Var[fun ω ↦ -U σ ω; P].toNNReal
            have hv_coe : (v : ℝ) = ∫ ω, (U σ ω) ^ 2 ∂P := by
              rw [Real.coe_toNNReal _ (variance_nonneg _ _), variance_eq_integral hneg.aemeasurable,
                hm]
              simp
            have hlaw : HasLaw (fun ω ↦ -U σ ω) (gaussianReal 0 v) P :=
              { aemeasurable := hneg.aemeasurable
                map_eq := by simpa [hm, v] using hneg.map_eq_gaussianReal }
            have hmgf : ∫ ω, Real.exp (-U σ ω) ∂P = Real.exp ((v : ℝ) / 2) := by
              have h := mgf_gaussianReal hlaw 1
              simpa [mgf] using h
            rw [hmgf]
            exact Real.exp_le_exp.mpr (by linarith [hv_coe, hvar σ])
        _ = (2 : ℝ) ^ N * Real.exp ((N : ℝ) / 2) := by simp [Finset.sum_const]
    exact h1.trans h2
  have hm_le : m ≤ (N : ℝ) * (Real.log 2 + 1 / 2) := by
    have hlog := Real.log_le_log (Real.exp_pos m) hexp_m_le
    rw [Real.log_exp, Real.log_mul h2N_pos.ne' (Real.exp_pos _).ne', Real.log_pow,
      Real.log_exp] at hlog
    linarith
  have hpt_qu : ∀ ω, quantumPressure N (U · ω) β Γ ≤
      Real.log (Real.cosh (β * Γ)) + β * (N : ℝ)⁻¹ * M ω := by
    intro ω
    set A : Matrix (SpinConfig N) (SpinConfig N) ℂ :=
      -(β • quantumPSpinHamiltonian N (U · ω) Γ)
    set T₀ : Matrix (SpinConfig N) (SpinConfig N) ℂ := (β * Γ) • transverseField N
    set B : Matrix (SpinConfig N) (SpinConfig N) ℂ := T₀ + (β * M ω) • 1
    have hA : A.IsHermitian :=
      ((isHermitian_quantumPSpinHamiltonian N (U · ω) Γ).smul (IsSelfAdjoint.all β)).neg
    have hdiff : B - A =
        Matrix.diagonal fun σ : SpinConfig N ↦ ((β * (M ω - (-U σ ω)) : ℝ) : ℂ) := by
      ext σ σ'
      simp only [B, T₀, A, quantumPSpinHamiltonian_def, Matrix.add_apply, Matrix.sub_apply,
        Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
        Complex.real_smul]
      split_ifs with h
      · subst h; push_cast; ring
      · push_cast; ring
    have hpsd : (B - A).PosSemidef := by
      rw [hdiff]
      refine Matrix.PosSemidef.diagonal fun σ ↦ ?_
      dsimp only [Pi.zero_apply]
      rw [Complex.nonneg_iff]
      refine ⟨?_, by simp⟩
      have hle : -U σ ω ≤ M ω := Finset.le_sup' (fun τ ↦ -U τ ω) (Finset.mem_univ σ)
      simp only [Complex.ofReal_re]
      exact mul_nonneg hβ (sub_nonneg.mpr hle)
    have hmono := hA.re_trace_exp_mono hpsd
    simp only [RCLike.re_to_complex] at hmono
    have hcomm : Commute T₀ ((β * M ω) • (1 : Matrix (SpinConfig N) (SpinConfig N) ℂ)) :=
      (Commute.one_right T₀).smul_right (β * M ω)
    have hexpB : NormedSpace.exp B = Real.exp (β * M ω) • NormedSpace.exp T₀ := by
      dsimp [B]
      rw [Matrix.exp_add_of_commute _ _ hcomm, exp_real_smul_one, Algebra.mul_smul_comm, mul_one]
    have htrB : Complex.re (NormedSpace.exp B).trace =
        Real.exp (β * M ω) * (2 * Real.cosh (β * Γ)) ^ N := by
      rw [hexpB, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul,
        re_trace_exp_transverseField]
    rw [htrB] at hmono
    have hpart_le : quantumPartition N (U · ω) β Γ ≤
        Real.exp (β * M ω) * (Real.cosh (β * Γ)) ^ N := by
      rw [quantumPartition_def]
      calc ((2 : ℝ) ^ N)⁻¹ * Complex.re (NormedSpace.exp A).trace
          ≤ ((2 : ℝ) ^ N)⁻¹ * (Real.exp (β * M ω) * (2 * Real.cosh (β * Γ)) ^ N) :=
            mul_le_mul_of_nonneg_left hmono (by positivity)
        _ = Real.exp (β * M ω) * (((2 : ℝ) ^ N)⁻¹ * ((2 : ℝ) ^ N * (Real.cosh (β * Γ)) ^ N)) := by
            rw [mul_pow]; ring
        _ = Real.exp (β * M ω) * (Real.cosh (β * Γ)) ^ N := by
            rw [inv_mul_cancel_left₀ h2N_pos.ne']
    have hlog := Real.log_le_log (quantumPartition_pos N (U · ω) β Γ) hpart_le
    rw [Real.log_mul (Real.exp_pos _).ne' (pow_ne_zero N (Real.cosh_pos _).ne'),
      Real.log_exp, Real.log_pow] at hlog
    rw [quantumPressure_def]
    calc (N : ℝ)⁻¹ * Real.log (quantumPartition N (U · ω) β Γ)
        ≤ (N : ℝ)⁻¹ * (β * M ω + (N : ℝ) * Real.log (Real.cosh (β * Γ))) :=
          mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hN_pos.le)
      _ = Real.log (Real.cosh (β * Γ)) + β * (N : ℝ)⁻¹ * M ω := by
          field_simp [hN_pos.ne']; ring
  have hint_rhs : Integrable (fun ω ↦ Real.log (Real.cosh (β * Γ)) + β * (N : ℝ)⁻¹ * M ω) P :=
    (integrable_const _).add (hM_int.const_mul _)
  have hmono_int := integral_mono (integrable_quantumPressure hU β Γ) hint_rhs hpt_qu
  rw [integral_add (integrable_const _) (hM_int.const_mul _), integral_const_mul] at hmono_int
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hmono_int
  have hscaled : β * (N : ℝ)⁻¹ * m ≤ β * (Real.log 2 + 1 / 2) := by
    calc β * (N : ℝ)⁻¹ * m
        ≤ β * (N : ℝ)⁻¹ * ((N : ℝ) * (Real.log 2 + 1 / 2)) :=
          mul_le_mul_of_nonneg_left hm_le (by positivity)
      _ = β * (Real.log 2 + 1 / 2) := by field_simp [hN_pos.ne']
  linarith

/-- **Expected finite-volume lower bound** (Equation (2.3)): for $N \ge 1$, $\beta, \Gamma \ge 0$,
and a centered Gaussian process $U : \mathcal{Q}_N \to \Omega \to \mathbb{R}$,
$$\mathbb{E}[\Phi_{p,N}(\beta, \Gamma)] \ge
  \max\big\{\mathbb{E}[\Phi_{p,N}(\beta, 0)],\; \ln\cosh(\beta\Gamma)\big\}.$$ -/
theorem expected_quantumPressure_ge_max {N : ℕ} (hN : 1 ≤ N) {β Γ : ℝ} (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : SpinConfig N → Ω → ℝ} (hU : IsGaussianProcess U P)
    (hmean : ∀ σ : SpinConfig N, ∫ ω, U σ ω ∂P = 0) :
    max (∫ ω, classicalPressure N (U · ω) β ∂P) (Real.log (Real.cosh (β * Γ))) ≤
      ∫ ω, quantumPressure N (U · ω) β Γ ∂P := by
  have _ := hΓ
  have hint_cl := integrable_classicalPressure hU β
  have hint_qu := integrable_quantumPressure hU β Γ
  refine max_le ?_ ?_
  · exact integral_mono hint_cl hint_qu fun ω ↦
      classicalPressure_le_quantumPressure hN (U · ω) hβ Γ
  · let meanTerm : Ω → ℝ := fun ω ↦
      β * (N : ℝ)⁻¹ * (((2 : ℝ) ^ N)⁻¹ * ∑ σ : SpinConfig N, U σ ω)
    have hint_mean : Integrable meanTerm P :=
      ((integrable_sum_of_mem Finset.univ fun σ _ ↦
        (hU.hasGaussianLaw_eval σ).integrable).const_mul _).const_mul _
    have hint_lhs : Integrable (fun ω ↦ Real.log (Real.cosh (β * Γ)) - meanTerm ω) P :=
      (integrable_const _).sub hint_mean
    have hmono := integral_mono hint_lhs hint_qu fun ω ↦
      ln_cosh_sub_mean_le_quantumPressure hN (U · ω) hβ Γ
    have hlhs_val : ∫ ω, (Real.log (Real.cosh (β * Γ)) - meanTerm ω) ∂P =
        Real.log (Real.cosh (β * Γ)) := by
      rw [integral_sub (integrable_const _) hint_mean]
      have hzero : ∫ ω, meanTerm ω ∂P = 0 := by
        dsimp only [meanTerm]
        rw [integral_const_mul, integral_const_mul,
          integral_sum_of_mem Finset.univ fun σ _ ↦ (hU.hasGaussianLaw_eval σ).integrable]
        simp [hmean]
      simp [hzero]
    rwa [hlhs_val] at hmono

/-! ### Section 3: Asymptotic Lower Bound (Proposition 2.1 / `prop:lower`, Equation 2.1) -/

/-- **Asymptotic lower bound on the quantum $p$-spin pressure** (Proposition 2.1, Equation (2.1)):
for any $\beta, \Gamma \ge 0$, assuming the classical $p$-spin lower bound
$$\Phi_\infty(\beta, 0) \le
  \liminf_{p \to \infty} \liminf_{N \to \infty} \mathbb{E}[\Phi_{p,N}(\beta, 0)],$$
$$\Phi_\infty(\beta, \Gamma) = \max\{\Phi_\infty(\beta, 0), \ln\cosh(\beta\Gamma)\} \le
  \liminf_{p \to \infty} \liminf_{N \to \infty} \mathbb{E}[\Phi_{p,N}(\beta, \Gamma)].$$ -/
theorem quantumPressure_liminf_ge_qremPressure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → ∀ N : ℕ, SpinConfig N → Ω → ℝ} {c : ℕ → ℕ → ℝ → ℝ}
    (hU : IsPSpinProcess P U c)
    (hcl : ∀ β : ℝ, 0 ≤ β →
      remPressure β ≤
        Filter.liminf (fun p ↦ Filter.liminf (fun N ↦ ∫ ω, classicalPressure N (U p N · ω) β ∂P)
          Filter.atTop) Filter.atTop)
    {β Γ : ℝ} (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) :
    qremPressure β Γ ≤
      Filter.liminf (fun p ↦ Filter.liminf (fun N ↦ ∫ ω, quantumPressure N (U p N · ω) β Γ ∂P)
        Filter.atTop) Filter.atTop := by
  let f : ℕ → ℕ → ℝ := fun p N ↦ ∫ ω, classicalPressure N (U p N · ω) β ∂P
  let g : ℕ → ℕ → ℝ := fun p N ↦ ∫ ω, quantumPressure N (U p N · ω) β Γ ∂P
  let F : ℕ → ℝ := fun p ↦ Filter.liminf (f p) Filter.atTop
  let G : ℕ → ℝ := fun p ↦ Filter.liminf (g p) Filter.atTop
  set L : ℝ := Real.log (Real.cosh (β * Γ))
  set C : ℝ := L + β * (Real.log 2 + 1 / 2)
  have hvar_bound : ∀ p : ℕ, 2 ≤ p → ∀ N : ℕ, 1 ≤ N → ∀ σ : SpinConfig N,
      ∫ ω, (U p N σ ω) ^ 2 ∂P ≤ (N : ℝ) := by
    intro p hp N hN σ
    have hcov := hU.cov_eq p hp N hN σ σ
    simp_rw [← sq] at hcov
    rw [hcov, ProbabilityTheory.PSpin.overlap_self (Nat.zero_lt_of_lt hN) σ]
    have hc1 : c p N 1 ≤ 1 := (hU.mapsTo_Icc p hp N hN ⟨by norm_num, le_rfl⟩).2
    nlinarith
  have hmax_ev : ∀ p : ℕ, 2 ≤ p → ∀ N : ℕ, 1 ≤ N → max (f p N) L ≤ g p N :=
    fun p hp N hN ↦ expected_quantumPressure_ge_max hN hβ hΓ
      (hU.isGaussianProcess p hp N hN) (hU.mean_zero p hp N hN)
  have hf_nonneg : ∀ p : ℕ, 2 ≤ p → ∀ N : ℕ, 1 ≤ N → 0 ≤ f p N :=
    fun p hp N hN ↦ zero_le_integral_classicalPressure hN
      (hU.isGaussianProcess p hp N hN) (hU.mean_zero p hp N hN) β
  have hg_ge_L : ∀ p : ℕ, 2 ≤ p → ∀ N : ℕ, 1 ≤ N → L ≤ g p N :=
    fun p hp N hN ↦ le_trans (le_max_right _ _) (hmax_ev p hp N hN)
  have hg_le_C : ∀ p : ℕ, 2 ≤ p → ∀ N : ℕ, 1 ≤ N → g p N ≤ C :=
    fun p hp N hN ↦ integral_quantumPressure_le_const hN hβ Γ
      (hU.isGaussianProcess p hp N hN) (hU.mean_zero p hp N hN) (hvar_bound p hp N hN)
  have hFG_ev : ∀ p : ℕ, 2 ≤ p → F p ≤ G p := by
    intro p hp
    have hf_bdd_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (f p) :=
      ⟨0, Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ hf_nonneg p hp N hN⟩⟩
    have hg_bdd_above : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (g p) :=
      ⟨C, Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ hg_le_C p hp N hN⟩⟩
    exact Filter.liminf_le_liminf
      (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ le_trans (le_max_left _ _) (hmax_ev p hp N hN)⟩)
      hf_bdd_below hg_bdd_above.isCoboundedUnder_ge
  have hG_ge_L : ∀ p : ℕ, 2 ≤ p → L ≤ G p := by
    intro p hp
    have hg_bdd_above : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (g p) :=
      ⟨C, Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ hg_le_C p hp N hN⟩⟩
    exact Filter.le_liminf_of_le hg_bdd_above.isCoboundedUnder_ge
      (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ hg_ge_L p hp N hN⟩)
  have hG_le_C : ∀ p : ℕ, 2 ≤ p → G p ≤ C := by
    intro p hp
    have hg_bdd_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (g p) :=
      ⟨L, Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ hg_ge_L p hp N hN⟩⟩
    refine Filter.liminf_le_of_le hg_bdd_below fun b hb ↦ ?_
    obtain ⟨N, hbN, hNC⟩ :=
      (hb.and (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ hg_le_C p hp N hN⟩)).exists
    exact hbN.trans hNC
  have hF_nonneg : ∀ p : ℕ, 2 ≤ p → 0 ≤ F p := by
    intro p hp
    have hf_bdd_above : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (f p) :=
      ⟨C, Filter.eventually_atTop.mpr ⟨1, fun N hN ↦
        (le_trans (le_max_left _ _) (hmax_ev p hp N hN)).trans (hg_le_C p hp N hN)⟩⟩
    exact Filter.le_liminf_of_le hf_bdd_above.isCoboundedUnder_ge
      (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ hf_nonneg p hp N hN⟩)
  have hG_bdd_above : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop G :=
    ⟨C, Filter.eventually_atTop.mpr ⟨2, fun p hp ↦ hG_le_C p hp⟩⟩
  have hF_bdd_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop F :=
    ⟨0, Filter.eventually_atTop.mpr ⟨2, fun p hp ↦ hF_nonneg p hp⟩⟩
  rw [qremPressure_def]
  refine max_le ?_ ?_
  · exact (hcl β hβ).trans (Filter.liminf_le_liminf
      (Filter.eventually_atTop.mpr ⟨2, fun p hp ↦ hFG_ev p hp⟩)
      hF_bdd_below hG_bdd_above.isCoboundedUnder_ge)
  · exact Filter.le_liminf_of_le hG_bdd_above.isCoboundedUnder_ge
      (Filter.eventually_atTop.mpr ⟨2, fun p hp ↦ hG_ge_L p hp⟩)

end

end Papers.arxiv_2505_02458
