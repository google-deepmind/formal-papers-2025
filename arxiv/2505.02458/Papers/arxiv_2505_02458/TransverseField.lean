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

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Papers.arxiv_2505_02458.Defs

/-!
# Spectral Decomposition and Restricted Operator Norm of the Transverse Field

Spectral analysis and domain-restriction bounds for the transverse magnetic field operator $T$ on
$\ell^2(\mathcal{Q}_N)$ in Kouraich, Manai, and Warzel,
*The Quantum Random Energy Model is the Limit of Quantum $p$-Spin Glasses*
(`arXiv:2505.02458v2`):

## Main declarations

- `walshMatrix`, `walshMatrix_conjTranspose_mul_self`, `walshMatrix_mul_conjTranspose`:
  unitary Walsh–Hadamard transform on $\ell^2(\mathcal{Q}_N)$.
- `transverseField_mul_walshMatrix`,
  `conjTranspose_walshMatrix_mul_transverseField_mul_walshMatrix`:
  exact diagonalization of $T$ with eigenvalues $N - 2|S|$ for $S \subseteq \{1, \dots, N\}$.
- `re_trace_exp_transverseField`, `log_normalized_trace_exp_transverseField`:
  exact paramagnetic partition function $\mathrm{Tr}\exp(tT) = (2\cosh t)^N$.
- `gibbsDensity_transverseField_diag`,
  `re_trace_diagonal_mul_gibbsDensity_transverseField`:
  diagonal uniformity of the paramagnetic Gibbs state $\varrho \propto \exp(\beta\Gamma T)$.
- `restrictedTransverseField`, `isHermitian_restrictedTransverseField`,
  `re_trace_exp_restrictedTransverseField_le`:
  restricted transverse field $T_S$ and entrywise trace-exponential monotonicity.
- `opNorm_restrictedTransverseField_mono`, `opNorm_restrictedTransverseField_biUnion_le`,
  `opNorm_restrictedTransverseField_closedBall_le`,
  `opNorm_restrictedTransverseField_le_of_diam`:
  domain monotonicity, cluster decoupling, Hamming-ball bound, and Lemma 2.3
  ($\|T_{\mathcal{L}_\varepsilon^+}\| \le 2 N \sqrt{rL}$).

## Source correspondence

`PSpinLimit_v2.tex`:
- Section 2.1 (`\label{prop:lower}`): `re_trace_exp_transverseField`,
  `log_normalized_trace_exp_transverseField`, `gibbsDensity_transverseField_diag`,
  `re_trace_diagonal_mul_gibbsDensity_transverseField`.
- Section 2.2 (`\label{lem:opnormT}`): `restrictedTransverseField`,
  `opNorm_restrictedTransverseField_mono`, `opNorm_restrictedTransverseField_biUnion_le`,
  `opNorm_restrictedTransverseField_closedBall_le`,
  `opNorm_restrictedTransverseField_le_of_diam`.
- Section 2.3 (Eq. 2.12): `re_trace_exp_restrictedTransverseField_le`.
-/

@[expose] public section

namespace Papers.arxiv_2505_02458

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real Topology

noncomputable section

/-! ### Section 1: Walsh–Hadamard Transform and Spectral Decomposition of $T$ -/

/-- The unitary Walsh–Hadamard matrix $W$ on $\ell^2(\mathcal{Q}_N)$ indexed by spin
configurations $\sigma \in \mathcal{Q}_N$ and subsets $S \subseteq \{1, \dots, N\}$, with entries
$$W_{\sigma, S} = 2^{-N/2} \prod_{j \in S} s(\sigma_j).$$ -/
def walshMatrix (N : ℕ) : Matrix (SpinConfig N) (Finset (Fin N)) ℂ :=
  Matrix.of fun σ S ↦ (((2 : ℝ) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) * ∏ j ∈ S, (spinVal (σ j) : ℂ)

theorem walshMatrix_def (N : ℕ) :
    walshMatrix N =
      Matrix.of fun σ S ↦
        (((2 : ℝ) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) * ∏ j ∈ S, (spinVal (σ j) : ℂ) :=
  rfl

theorem walshMatrix_apply (N : ℕ) (σ : SpinConfig N) (S : Finset (Fin N)) :
    walshMatrix N σ S =
      (((2 : ℝ) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) * ∏ j ∈ S, (spinVal (σ j) : ℂ) :=
  rfl

private lemma rpow_neg_half_mul_self (N : ℕ) :
    (((2 : ℝ) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) * (((2 : ℝ) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) =
      (((2 : ℝ) ^ N)⁻¹ : ℂ) := by
  rw [← Complex.ofReal_mul, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have hexp : -(N : ℝ) / 2 + -(N : ℝ) / 2 = -(N : ℝ) := by ring
  rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, Complex.ofReal_inv,
    Complex.ofReal_pow, Complex.ofReal_ofNat]

private lemma star_walshMatrix_apply (N : ℕ) (σ : SpinConfig N) (S : Finset (Fin N)) :
    star (walshMatrix N σ S) = walshMatrix N σ S := by
  simp [walshMatrix_apply]

private lemma prod_spinVal_spinFlip {N : ℕ} (j₀ : Fin N) (σ : SpinConfig N) (S : Finset (Fin N)) :
    (∏ j ∈ S, (spinVal (spinFlip j₀ σ j) : ℂ)) =
      (if j₀ ∈ S then (-1 : ℂ) else 1) * ∏ j ∈ S, (spinVal (σ j) : ℂ) := by
  by_cases hj₀ : j₀ ∈ S
  · rw [ite_eq_left hj₀, ← Finset.mul_prod_erase S _ hj₀, ← Finset.mul_prod_erase S _ hj₀,
      spinFlip_apply_self, spinVal_not, Complex.ofReal_neg]
    have herase : ∏ j ∈ S.erase j₀, (spinVal (spinFlip j₀ σ j) : ℂ) =
        ∏ j ∈ S.erase j₀, (spinVal (σ j) : ℂ) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [spinFlip_apply_of_ne (Finset.ne_of_mem_erase hj)]
    rw [herase]
    ring
  · rw [ite_eq_right hj₀, one_mul]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hne : j ≠ j₀ := fun h ↦ hj₀ (h ▸ hj)
    rw [spinFlip_apply_of_ne hne]

/-- The columns of `walshMatrix N` are orthonormal: $W^* W = I$. -/
theorem walshMatrix_conjTranspose_mul_self (N : ℕ) :
    (walshMatrix N)ᴴ * walshMatrix N = 1 := by
  ext S S'
  simp only [Matrix.mul_apply, conjTranspose_apply, star_walshMatrix_apply, Matrix.one_apply]
  simp only [walshMatrix_apply]
  have hterm : ∀ σ : SpinConfig N,
      ((((2 : ℝ) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) * ∏ j ∈ S, (spinVal (σ j) : ℂ)) *
        ((((2 : ℝ) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) * ∏ j ∈ S', (spinVal (σ j) : ℂ)) =
      (((2 : ℝ) ^ N)⁻¹ : ℂ) *
        ((∏ j ∈ S, (spinVal (σ j) : ℂ)) * ∏ j ∈ S', (spinVal (σ j) : ℂ)) := fun σ ↦ by
    calc ((((2 : ℝ) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) * ∏ j ∈ S, (spinVal (σ j) : ℂ)) *
            ((((2 : ℝ) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) * ∏ j ∈ S', (spinVal (σ j) : ℂ))
        = ((((2 : ℝ) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) * (((2 : ℝ) ^ (-(N : ℝ) / 2) : ℝ) : ℂ)) *
            ((∏ j ∈ S, (spinVal (σ j) : ℂ)) * ∏ j ∈ S', (spinVal (σ j) : ℂ)) := by ring
      _ = (((2 : ℝ) ^ N)⁻¹ : ℂ) *
            ((∏ j ∈ S, (spinVal (σ j) : ℂ)) * ∏ j ∈ S', (spinVal (σ j) : ℂ)) := by
          rw [rpow_neg_half_mul_self]
  simp_rw [hterm, ← Finset.mul_sum]
  by_cases hSS' : S = S'
  · subst hSS'
    rw [ite_eq_left rfl]
    have hprod : ∀ σ : SpinConfig N,
        (∏ j ∈ S, (spinVal (σ j) : ℂ)) * ∏ j ∈ S, (spinVal (σ j) : ℂ) = 1 := fun σ ↦ by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun j _ ↦ ?_
      rw [← Complex.ofReal_mul, ← sq, spinVal_sq, Complex.ofReal_one]
    have hcard : Fintype.card (SpinConfig N) = 2 ^ N := by simp
    simp only [hprod, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
    exact inv_mul_cancel₀ (pow_ne_zero N (two_ne_zero : (2 : ℂ) ≠ 0))
  · rw [ite_eq_right hSS']
    obtain ⟨j₀, hj₀⟩ := Finset.symmDiff_nonempty.mpr hSS'
    let f : SpinConfig N → ℂ := fun σ ↦
      (∏ j ∈ S, (spinVal (σ j) : ℂ)) * ∏ j ∈ S', (spinVal (σ j) : ℂ)
    have hflip : ∀ σ : SpinConfig N, f (spinFlip j₀ σ) = -f σ := fun σ ↦ by
      dsimp only [f]
      rw [prod_spinVal_spinFlip, prod_spinVal_spinFlip]
      rw [Finset.mem_symmDiff] at hj₀
      rcases hj₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1, h2]
      · simp [h1, h2]
    have hsum_eq : ∑ σ : SpinConfig N, f σ = ∑ σ : SpinConfig N, f (spinFlip j₀ σ) :=
      (Fintype.sum_bijective (spinFlip j₀) (Function.Involutive.bijective (spinFlip_involutive j₀))
        _ _ fun _ ↦ rfl).symm
    simp_rw [hflip, Finset.sum_neg_distrib] at hsum_eq
    have hzero : ∑ σ : SpinConfig N, f σ = 0 := CharZero.eq_neg_self_iff.mp hsum_eq
    change (((2 : ℝ) ^ N)⁻¹ : ℂ) * ∑ σ : SpinConfig N, f σ = 0
    rw [hzero, mul_zero]

private def spinConfigEquivFinset (N : ℕ) : SpinConfig N ≃ Finset (Fin N) where
  toFun σ := Finset.univ.filter fun j ↦ σ j = true
  invFun S j := decide (j ∈ S)
  left_inv σ := funext fun j ↦ by cases h : σ j <;> simp [h]
  right_inv S := by ext j; simp

/-- The Walsh–Hadamard matrix $W$ is unitary: $W W^* = I$. -/
theorem walshMatrix_mul_conjTranspose (N : ℕ) :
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

private lemma spinFlip_injective {N : ℕ} (σ : SpinConfig N) :
    Function.Injective (fun j : Fin N ↦ spinFlip j σ) := by
  intro i j hij
  by_contra hne
  have hval := congrFun hij i
  dsimp only at hval
  rw [spinFlip_apply_self, spinFlip_apply_of_ne hne] at hval
  cases h : σ i <;> simp [h] at hval

/-- Each Walsh–Hadamard column $|w_S\rangle$ is an eigenvector of $T$ with eigenvalue
$N - 2|S|$: $T W = W \mathrm{diag}(N - 2|S|)$. -/
theorem transverseField_mul_walshMatrix (N : ℕ) :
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
      exact spinFlip_injective σ hij
    · intro τ hτ
      have hdist : hammingDist σ τ = 1 := (Finset.mem_filter.mp hτ).2
      obtain ⟨j, rfl⟩ := (eq_spinFlip_iff_hammingDist_eq_one σ τ).mpr hdist
      exact ⟨j, Finset.mem_univ j, rfl⟩
    · intro _ _; rfl
  rw [hsum]
  have hflip : ∀ j : Fin N,
      walshMatrix N (spinFlip j σ) S = (if j ∈ S then (-1 : ℂ) else 1) * walshMatrix N σ S :=
    fun j ↦ by
      simp only [walshMatrix_apply, prod_spinVal_spinFlip]
      ring
  simp_rw [hflip, ← Finset.sum_mul]
  rw [mul_comm _ (walshMatrix N σ S)]
  congr 1
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  have hcompl : (Finset.univ.filter fun j : Fin N ↦ j ∉ S).card = N - S.card := by
    rw [← Finset.sdiff_eq_filter, Finset.card_sdiff, Finset.card_univ, Fintype.card_fin,
      Finset.inter_univ]
  have hle : S.card ≤ N := by
    simpa using Finset.card_le_univ S
  rw [hcompl, nsmul_eq_mul, nsmul_eq_mul, mul_neg_one, mul_one, Nat.cast_sub hle]
  push_cast
  ring

/-- Spectral decomposition of the transverse field operator:
$$W^* T W = \mathrm{diag}(N - 2|S|)_{S \subseteq \{1,\dots,N\}}.$$ -/
theorem conjTranspose_walshMatrix_mul_transverseField_mul_walshMatrix (N : ℕ) :
    (walshMatrix N)ᴴ * transverseField N * walshMatrix N =
      Matrix.diagonal (fun S : Finset (Fin N) ↦ (((N : ℝ) - 2 * (S.card : ℝ) : ℝ) : ℂ)) := by
  rw [Matrix.mul_assoc, transverseField_mul_walshMatrix, ← Matrix.mul_assoc,
    walshMatrix_conjTranspose_mul_self, Matrix.one_mul]

private lemma exp_diagonal_real {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    NormedSpace.exp (Matrix.diagonal (fun i ↦ (d i : ℂ))) =
      Matrix.diagonal (fun i ↦ (Real.exp (d i) : ℂ)) := by
  set A : Matrix ι ι ℂ := Matrix.diagonal (fun i ↦ (d i : ℂ))
  have hA : A.IsHermitian := by
    rw [isHermitian_diagonal_iff]; intro i; exact Complex.conj_ofReal (d i)
  rw [← hA.cfc_exp]
  ext i j
  let B : Matrix Unit Unit ℂ := algebraMap ℝ (Matrix Unit Unit ℂ) (d j)
  have hB : B.IsHermitian := by ext ⟨⟩ ⟨⟩; exact Complex.conj_ofReal (d j)
  let V : Matrix ι Unit ℂ := Matrix.of fun k _ ↦ if k = j then 1 else 0
  have hAV : A * V = V * B := by
    ext k ⟨⟩
    simp only [A, B, V, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply,
      Fintype.univ_punit, Finset.sum_singleton]
    have hB0 : (algebraMap ℝ (Matrix Unit Unit ℂ)) (d j) () () = (d j : ℂ) := rfl
    rw [hB0]
    by_cases hkj : k = j <;> simp [hkj]
  have hcfc := congrFun (congrFun (hA.cfc_mul_eq_mul_cfc hB hAV Real.exp) i) ()
  have hcfcB : cfc Real.exp B = algebraMap ℝ (Matrix Unit Unit ℂ) (Real.exp (d j)) :=
    cfc_algebraMap ..
  rw [hcfcB] at hcfc
  have hB1 : (algebraMap ℝ (Matrix Unit Unit ℂ) (Real.exp (d j))) () () = (Real.exp (d j) : ℂ) :=
    rfl
  simp only [Matrix.mul_apply, Fintype.univ_punit, Finset.sum_singleton, V, Matrix.of_apply,
    hB1] at hcfc
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    ite_mul, one_mul, zero_mul] at hcfc
  rw [hcfc, Matrix.diagonal_apply]
  by_cases hij : i = j <;> simp [hij]

private lemma exp_smul_transverseField_eq_conj (N : ℕ) (t : ℝ) :
    NormedSpace.exp (t • transverseField N) =
      walshMatrix N *
        Matrix.diagonal (fun S : Finset (Fin N) ↦
          (Real.exp (t * ((N : ℝ) - 2 * (S.card : ℝ))) : ℂ)) *
        (walshMatrix N)ᴴ := by
  set A : Matrix (SpinConfig N) (SpinConfig N) ℂ := t • transverseField N
  set d : Finset (Fin N) → ℝ := fun S ↦ t * ((N : ℝ) - 2 * (S.card : ℝ))
  set B : Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ := Matrix.diagonal (fun S ↦ (d S : ℂ))
  have hA : A.IsHermitian := (isHermitian_transverseField N).smul (IsSelfAdjoint.all t)
  have hB : B.IsHermitian := by
    rw [isHermitian_diagonal_iff]; intro S; exact Complex.conj_ofReal (d S)
  have hAW : A * walshMatrix N = walshMatrix N * B := by
    dsimp only [A, B, d]
    rw [Matrix.smul_mul, transverseField_mul_walshMatrix, ← Matrix.mul_smul]
    congr 1
    ext S S'
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, Complex.real_smul, Complex.ofReal_mul]
    split_ifs <;> simp
  have hcfc := hA.cfc_mul_eq_mul_cfc hB hAW Real.exp
  rw [hA.cfc_exp, hB.cfc_exp] at hcfc
  calc NormedSpace.exp A = NormedSpace.exp A * 1 := (Matrix.mul_one _).symm
    _ = NormedSpace.exp A * (walshMatrix N * (walshMatrix N)ᴴ) := by
        rw [walshMatrix_mul_conjTranspose]
    _ = (NormedSpace.exp A * walshMatrix N) * (walshMatrix N)ᴴ := (Matrix.mul_assoc _ _ _).symm
    _ = (walshMatrix N * NormedSpace.exp B) * (walshMatrix N)ᴴ := by rw [hcfc]
    _ = walshMatrix N * Matrix.diagonal (fun S ↦ (Real.exp (d S) : ℂ)) * (walshMatrix N)ᴴ := by
        rw [exp_diagonal_real]

/-- Exact trace of the paramagnetic exponential:
$\mathrm{Re}\,\mathrm{Tr} \exp(tT) = (2\cosh t)^N$. -/
theorem re_trace_exp_transverseField (N : ℕ) (t : ℝ) :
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
        (Finset.univ : Finset (Fin N)).powersetCard k := by
      ext S; simp
    have hexp_k : Real.exp (t * ((N : ℝ) - 2 * (k : ℝ))) =
        Real.exp (-t) ^ k * Real.exp t ^ (N - k) := by
      have harg : t * ((N : ℝ) - 2 * (k : ℝ)) =
          (k : ℝ) * (-t) + ((N - k : ℕ) : ℝ) * t := by
        rw [Nat.cast_sub hkN]
        ring
      rw [harg, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul]
    calc (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) ↦ S.card = k),
            Real.exp (t * ((N : ℝ) - 2 * (S.card : ℝ))))
        = ∑ _S ∈ Finset.univ.filter (fun S : Finset (Fin N) ↦ S.card = k),
            Real.exp (t * ((N : ℝ) - 2 * (k : ℝ))) := by
          refine Finset.sum_congr rfl fun S hS ↦ ?_
          rw [(Finset.mem_filter.mp hS).2]
      _ = ((Finset.univ : Finset (Fin N)).powersetCard k).card *
            Real.exp (t * ((N : ℝ) - 2 * (k : ℝ))) := by
          rw [hfilter, Finset.sum_const, nsmul_eq_mul]
      _ = Real.exp (-t) ^ k * Real.exp t ^ (N - k) * (N.choose k : ℝ) := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, hexp_k]
          ring
  rw [Finset.sum_congr rfl hfiber, ← add_pow (Real.exp (-t)) (Real.exp t) N, add_comm,
    Real.cosh_eq, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]

/-- Normalized log-trace of the paramagnetic exponential:
$\frac{1}{N} \ln \left(\frac{1}{2^N} \mathrm{Re}\,\mathrm{Tr} \exp(tT)\right) = \ln\cosh t$.
-/
theorem log_normalized_trace_exp_transverseField {N : ℕ} (hN : 0 < N) (t : ℝ) :
    (N : ℝ)⁻¹ *
      Real.log
        (((2 : ℝ) ^ N)⁻¹ * Complex.re (NormedSpace.exp (t • transverseField N)).trace) =
      Real.log (Real.cosh t) := by
  rw [re_trace_exp_transverseField, mul_pow,
    inv_mul_cancel_left₀ (pow_ne_zero N (two_ne_zero : (2 : ℝ) ≠ 0)),
    Real.log_pow, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hN.ne')]

/-- Diagonal uniformity of the paramagnetic Gibbs density matrix:
$$\langle \sigma | \varrho_{\mathrm{para}} | \sigma \rangle = 2^{-N}, \qquad
\varrho_{\mathrm{para}} = \frac{\exp(\beta\Gamma T)}{\mathrm{Tr}\exp(\beta\Gamma T)}.$$ -/
theorem gibbsDensity_transverseField_diag {N : ℕ} {β : ℝ} (hβ : 0 < β) (Γ : ℝ)
    (σ : SpinConfig N) :
    Matrix.gibbsDensity (-Γ • transverseField N) β⁻¹ σ σ = (((2 : ℝ) ^ N)⁻¹ : ℂ) := by
  have _ := hβ
  have harg : -((β⁻¹)⁻¹ • (-Γ • transverseField N)) = (β * Γ) • transverseField N := by
    rw [inv_inv, ← neg_smul, smul_smul]
    congr 1
    ring
  rw [Matrix.gibbsDensity_def, harg, Matrix.smul_apply, Complex.real_smul,
    RCLike.re_to_complex, re_trace_exp_transverseField, exp_smul_transverseField_eq_conj]
  have hdiag_entry : (walshMatrix N *
      Matrix.diagonal (fun S : Finset (Fin N) ↦
        (Real.exp ((β * Γ) * ((N : ℝ) - 2 * (S.card : ℝ))) : ℂ)) *
      (walshMatrix N)ᴴ) σ σ = (Real.cosh (β * Γ) : ℂ) ^ N := by
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, conjTranspose_apply,
      star_walshMatrix_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hterm : ∀ S : Finset (Fin N),
        walshMatrix N σ S *
          (Real.exp ((β * Γ) * ((N : ℝ) - 2 * (S.card : ℝ))) : ℂ) *
          walshMatrix N σ S =
        (((2 : ℝ) ^ N)⁻¹ : ℂ) *
          (Real.exp ((β * Γ) * ((N : ℝ) - 2 * (S.card : ℝ))) : ℂ) := fun S ↦ by
      have hsq : walshMatrix N σ S * walshMatrix N σ S = (((2 : ℝ) ^ N)⁻¹ : ℂ) := by
        rw [walshMatrix_apply]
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
              walshMatrix N σ S
          = (walshMatrix N σ S * walshMatrix N σ S) *
              (Real.exp ((β * Γ) * ((N : ℝ) - 2 * (S.card : ℝ))) : ℂ) := by ring
        _ = (((2 : ℝ) ^ N)⁻¹ : ℂ) *
              (Real.exp ((β * Γ) * ((N : ℝ) - 2 * (S.card : ℝ))) : ℂ) := by rw [hsq]
    simp_rw [hterm, ← Finset.mul_sum]
    have hsum_cast : (∑ S : Finset (Fin N),
        (Real.exp ((β * Γ) * ((N : ℝ) - 2 * (S.card : ℝ))) : ℂ)) =
        ((2 * Real.cosh (β * Γ)) ^ N : ℂ) := by
      have hre := re_trace_exp_transverseField N (β * Γ)
      rw [exp_smul_transverseField_eq_conj,
        Matrix.trace_conj_of_conjTranspose_mul_self (walshMatrix_conjTranspose_mul_self N),
        Matrix.trace_diagonal] at hre
      have hre' : (∑ S : Finset (Fin N),
          Real.exp ((β * Γ) * ((N : ℝ) - 2 * (S.card : ℝ)))) =
          (2 * Real.cosh (β * Γ)) ^ N := by
        rw [← hre]
        change _ = Complex.reCLM (∑ S : Finset (Fin N), _)
        rw [map_sum Complex.reCLM]
        exact Finset.sum_congr rfl fun S _ ↦ (Complex.ofReal_re _).symm
      exact_mod_cast hre'
    rw [hsum_cast]
    simp only [Complex.ofReal_ofNat, mul_pow]
    exact inv_mul_cancel_left₀ (pow_ne_zero N (two_ne_zero : (2 : ℂ) ≠ 0)) _
  rw [hdiag_entry]
  simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
    mul_pow, mul_inv]
  exact inv_mul_cancel_right₀
    (pow_ne_zero N (Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne')) _

/-- Expectation of a diagonal classical potential $U$ in the paramagnetic Gibbs state:
$$\mathrm{Re}\,\mathrm{Tr}(U \varrho_{\mathrm{para}}) =
\frac{1}{2^N} \sum_{\sigma \in \mathcal{Q}_N} U(\sigma).$$ -/
theorem re_trace_diagonal_mul_gibbsDensity_transverseField {N : ℕ} {β : ℝ} (hβ : 0 < β) (Γ : ℝ)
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
      gibbsDensity_transverseField_diag hβ Γ, ← Finset.sum_mul, mul_comm,
      Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat,
      Complex.ofReal_sum]
  rw [htr, Complex.ofReal_re]

/-! ### Section 2: Restricted Transverse Field and Lemma 2.3 (`lem:opnormT`) -/

/-- Transverse field operator $T_S$ restricted to a subset $S \subseteq \mathcal{Q}_N$
(Equation (2.10)): $(T_S)_{\sigma, \sigma'} = 1$ if $\sigma, \sigma' \in S$ and
$\mathrm{dist}(\sigma, \sigma') = 1$, and $0$ otherwise. -/
def restrictedTransverseField (N : ℕ) (S : Set (SpinConfig N)) :
    Matrix (SpinConfig N) (SpinConfig N) ℂ := by
  classical
  exact Matrix.of fun σ σ' ↦ if σ ∈ S ∧ σ' ∈ S ∧ hammingDist σ σ' = 1 then 1 else 0

theorem restrictedTransverseField_def (N : ℕ) (S : Set (SpinConfig N)) :
    restrictedTransverseField N S = by
      classical
      exact Matrix.of fun σ σ' ↦ if σ ∈ S ∧ σ' ∈ S ∧ hammingDist σ σ' = 1 then 1 else 0 :=
  rfl

theorem restrictedTransverseField_apply (N : ℕ) (S : Set (SpinConfig N))
    (σ σ' : SpinConfig N) :
    restrictedTransverseField N S σ σ' = by
      classical
      exact if σ ∈ S ∧ σ' ∈ S ∧ hammingDist σ σ' = 1 then 1 else 0 :=
  rfl

/-- For every subset $S \subseteq \mathcal{Q}_N$, the restricted transverse field $T_S$ is
Hermitian. -/
theorem isHermitian_restrictedTransverseField (N : ℕ) (S : Set (SpinConfig N)) :
    (restrictedTransverseField N S).IsHermitian := by
  classical
  ext σ σ'
  simp only [conjTranspose_apply, restrictedTransverseField_apply, hammingDist_comm]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd ⟨h1.2.1, h1.1, h1.2.2⟩ h2
  · exact absurd ⟨h2.2.1, h2.1, h2.2.2⟩ h1
  · simp

private lemma pow_restrictedTransverseField_entry_bounds {N : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (S : Set (SpinConfig N)) (k : ℕ) (σ σ' : SpinConfig N) :
    0 ≤ (((t • restrictedTransverseField N S) ^ k) σ σ').re ∧
    (((t • restrictedTransverseField N S) ^ k) σ σ').re ≤
      (((t • transverseField N) ^ k) σ σ').re ∧
    (((t • restrictedTransverseField N S) ^ k) σ σ').im = 0 ∧
    (((t • transverseField N) ^ k) σ σ').im = 0 := by
  classical
  induction k generalizing σ σ' with
  | zero =>
      simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> simp
  | succ k ih =>
      rw [pow_succ, Matrix.mul_apply, pow_succ, Matrix.mul_apply]
      have hsum_re : ∀ f : SpinConfig N → ℂ, (∑ τ, f τ).re = ∑ τ, (f τ).re := fun f ↦ by
        change Complex.reCLM (∑ τ, f τ) = _
        rw [map_sum Complex.reCLM]; rfl
      have hsum_im : ∀ f : SpinConfig N → ℂ, (∑ τ, f τ).im = ∑ τ, (f τ).im := fun f ↦ by
        change Complex.imCLM (∑ τ, f τ) = _
        rw [map_sum Complex.imCLM]; rfl
      rw [hsum_re, hsum_re, hsum_im, hsum_im]
      have hbase : ∀ τ : SpinConfig N,
          0 ≤ ((t • restrictedTransverseField N S) τ σ').re ∧
          ((t • restrictedTransverseField N S) τ σ').re ≤
            ((t • transverseField N) τ σ').re ∧
          ((t • restrictedTransverseField N S) τ σ').im = 0 ∧
          ((t • transverseField N) τ σ').im = 0 := fun τ ↦ by
        simp only [Matrix.smul_apply, restrictedTransverseField_apply, transverseField_apply,
          Complex.real_smul]
        split_ifs with h1 h2 h2
        · simp [ht]
        · exact absurd h1.2.2 h2
        · simp [ht]
        · simp
      refine ⟨Finset.sum_nonneg fun τ _ ↦ ?_, Finset.sum_le_sum fun τ _ ↦ ?_,
        Finset.sum_eq_zero fun τ _ ↦ ?_, Finset.sum_eq_zero fun τ _ ↦ ?_⟩
      · obtain ⟨h1, _, him1, _⟩ := ih σ τ
        obtain ⟨h2, _, him2, _⟩ := hbase τ
        rw [Complex.mul_re, him1, him2, mul_zero, sub_zero]
        exact mul_nonneg h1 h2
      · obtain ⟨h1, hle1, him1, him1'⟩ := ih σ τ
        obtain ⟨h2, hle2, him2, him2'⟩ := hbase τ
        rw [Complex.mul_re, Complex.mul_re, him1, him2, him1', him2', mul_zero,
          sub_zero, sub_zero]
        exact mul_le_mul hle1 hle2 h2 (h1.trans hle1)
      · obtain ⟨_, _, him1, _⟩ := ih σ τ
        obtain ⟨_, _, him2, _⟩ := hbase τ
        rw [Complex.mul_im, him1, him2, mul_zero, zero_mul, add_zero]
      · obtain ⟨_, _, _, him1'⟩ := ih σ τ
        obtain ⟨_, _, _, him2'⟩ := hbase τ
        rw [Complex.mul_im, him1', him2', mul_zero, zero_mul, add_zero]

section OpNormBounds

open scoped Matrix.Norms.L2Operator

/-- Domain monotonicity of the paramagnetic partition function (Equation (2.12)): for $t \ge 0$ and
any $S \subseteq \mathcal{Q}_N$,
$$\mathrm{Re}\,\mathrm{Tr} \exp(t T_S) \le \mathrm{Re}\,\mathrm{Tr} \exp(t T).$$ -/
theorem re_trace_exp_restrictedTransverseField_le {N : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (S : Set (SpinConfig N)) :
    Complex.re (NormedSpace.exp (t • restrictedTransverseField N S)).trace ≤
      Complex.re (NormedSpace.exp (t • transverseField N)).trace := by
  let L : Matrix (SpinConfig N) (SpinConfig N) ℂ →L[ℝ] ℝ :=
    Complex.reCLM.comp
      ((Matrix.traceLinearMap (SpinConfig N) ℂ ℂ).restrictScalars ℝ).toContinuousLinearMap
  have hL_A :=
    L.hasSum (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • restrictedTransverseField N S))
  have hL_B := L.hasSum (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • transverseField N))
  refine hasSum_mono hL_A hL_B fun k ↦ ?_
  dsimp only [Function.comp_apply, L]
  rw [NormedSpace.expSeries_apply_eq, NormedSpace.expSeries_apply_eq]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_restrictScalars,
    Matrix.traceLinearMap_apply, Matrix.trace_smul, Complex.reCLM_apply, Complex.real_smul,
    Complex.re_ofReal_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg k.factorial))
  have hsum : ∀ M : Matrix (SpinConfig N) (SpinConfig N) ℂ,
      (Matrix.trace M).re = ∑ σ : SpinConfig N, (M σ σ).re := fun M ↦ by
    change Complex.reCLM (∑ σ, M σ σ) = _
    rw [map_sum Complex.reCLM]; rfl
  rw [hsum, hsum]
  exact Finset.sum_le_sum fun σ _ ↦ (pow_restrictedTransverseField_entry_bounds ht S k σ σ).2.1

/-- Operator-norm domain monotonicity: $A \subseteq B \implies \|T_A\| \le \|T_B\|$. -/
theorem opNorm_restrictedTransverseField_mono {N : ℕ} {A B : Set (SpinConfig N)} (hAB : A ⊆ B) :
    ‖restrictedTransverseField N A‖ ≤ ‖restrictedTransverseField N B‖ := by
  classical
  let op (M : Matrix (SpinConfig N) (SpinConfig N) ℂ) :=
    toEuclideanCLM (n := SpinConfig N) (𝕜 := ℂ) M
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (restrictedTransverseField N B))
    fun x ↦ ?_
  let y : EuclideanSpace ℂ (SpinConfig N) := WithLp.toLp 2 fun σ ↦ (‖x.ofLp σ‖ : ℂ)
  have hy_norm : ‖y‖ = ‖x‖ := by
    refine le_antisymm ?_ ?_ <;>
    · refine le_of_sq_le_sq ?_ (norm_nonneg _)
      simp [EuclideanSpace.norm_sq_eq, y]
  have hvec : ‖op (restrictedTransverseField N A) x‖ ≤
      ‖op (restrictedTransverseField N B) y‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun σ _ ↦ ?_
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have hcomp : ‖(op (restrictedTransverseField N A) x).ofLp σ‖ ≤
        ∑ σ' : SpinConfig N,
          (restrictedTransverseField N B σ σ').re * ‖x.ofLp σ'‖ := by
      calc ‖(op (restrictedTransverseField N A) x).ofLp σ‖
          = ‖∑ σ' : SpinConfig N, restrictedTransverseField N A σ σ' * x.ofLp σ'‖ := rfl
        _ ≤ ∑ σ' : SpinConfig N, ‖restrictedTransverseField N A σ σ' * x.ofLp σ'‖ :=
            norm_sum_le _ _
        _ ≤ ∑ σ' : SpinConfig N, (restrictedTransverseField N B σ σ').re * ‖x.ofLp σ'‖ := by
            refine Finset.sum_le_sum fun σ' _ ↦ ?_
            rw [norm_mul]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            simp only [restrictedTransverseField_apply]
            split_ifs with h1 h2 h2
            · norm_num
            · exact absurd ⟨hAB h1.1, hAB h1.2.1, h1.2.2⟩ h2
            · norm_num
            · norm_num
    have hy_comp : ‖(op (restrictedTransverseField N B) y).ofLp σ‖ =
        ∑ σ' : SpinConfig N, (restrictedTransverseField N B σ σ').re * ‖x.ofLp σ'‖ := by
      have hsum_eq : (op (restrictedTransverseField N B) y).ofLp σ =
          ((∑ σ' : SpinConfig N,
            (restrictedTransverseField N B σ σ').re * ‖x.ofLp σ'‖ : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun σ' _ ↦ ?_
        simp only [y, restrictedTransverseField_apply]
        split_ifs <;> simp
      rw [hsum_eq, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun σ' _ ↦ ?_)]
      refine mul_nonneg ?_ (norm_nonneg _)
      simp only [restrictedTransverseField_apply]
      split_ifs <;> norm_num
    exact hcomp.trans_eq hy_comp.symm
  calc ‖op (restrictedTransverseField N A) x‖
      ≤ ‖op (restrictedTransverseField N B) y‖ := hvec
    _ ≤ ‖op (restrictedTransverseField N B)‖ * ‖y‖ :=
        (op (restrictedTransverseField N B)).le_opNorm y
    _ = ‖restrictedTransverseField N B‖ * ‖x‖ := by
        rw [Matrix.l2_opNorm_toEuclideanCLM, hy_norm]

/-- Block-diagonal operator norm bound over pairwise $2$-separated clusters: if every pair of
distinct clusters $C_1 \neq C_2$ in $\mathcal{F}$ has Hamming distance $\ge 2$, then
$\|T_{\bigcup_{C \in \mathcal{F}} C}\| \le \max_{C \in \mathcal{F}} \|T_C\|$. -/
theorem opNorm_restrictedTransverseField_biUnion_le {N : ℕ}
    {ℱ : Finset (Set (SpinConfig N))}
    (hsep : (ℱ : Set (Set (SpinConfig N))).Pairwise fun C₁ C₂ ↦
      ∀ σ ∈ C₁, ∀ σ' ∈ C₂, 2 ≤ hammingDist σ σ')
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ C ∈ ℱ, ‖restrictedTransverseField N C‖ ≤ M) :
    ‖restrictedTransverseField N (⋃ C ∈ ℱ, C)‖ ≤ M := by
  classical
  let op (A : Matrix (SpinConfig N) (SpinConfig N) ℂ) :=
    toEuclideanCLM (n := SpinConfig N) (𝕜 := ℂ) A
  have hdisj : (ℱ : Set (Set (SpinConfig N))).PairwiseDisjoint id := by
    intro C₁ hC₁ C₂ hC₂ hne
    change Disjoint C₁ C₂
    rw [Set.disjoint_left]
    intro σ h1 h2
    have h2le := hsep hC₁ hC₂ hne σ h1 σ h2
    simp at h2le
  have hsplit : restrictedTransverseField N (⋃ C ∈ ℱ, C) =
      ∑ C ∈ ℱ, restrictedTransverseField N C := by
    ext σ σ'
    rw [Matrix.sum_apply]
    simp only [restrictedTransverseField_apply]
    by_cases hdist : hammingDist σ σ' = 1
    · by_cases hmem : (∃ C ∈ ℱ, σ ∈ C) ∧ (∃ C ∈ ℱ, σ' ∈ C)
      · obtain ⟨⟨C₀, hC₀, hσ₀⟩, ⟨C₁, hC₁, hσ'₁⟩⟩ := hmem
        have hC_eq : C₀ = C₁ := by
          by_contra hne
          have h2le := hsep hC₀ hC₁ hne σ hσ₀ σ' hσ'₁
          omega
        subst hC_eq
        have h1 : σ ∈ ⋃ C ∈ ℱ, C := Set.mem_iUnion₂.mpr ⟨C₀, hC₀, hσ₀⟩
        have h2 : σ' ∈ ⋃ C ∈ ℱ, C := Set.mem_iUnion₂.mpr ⟨C₀, hC₀, hσ'₁⟩
        rw [ite_eq_left ⟨h1, h2, hdist⟩, Finset.sum_eq_single C₀]
        · rw [ite_eq_left ⟨hσ₀, hσ'₁, hdist⟩]
        · intro C hC hne
          have hnot : σ ∉ C := fun hσC ↦
            Set.disjoint_left.mp (hdisj hC₀ hC hne.symm) hσ₀ hσC
          rw [ite_eq_right (fun h ↦ hnot h.1)]
        · intro hnot; exact absurd hC₀ hnot
      · have hnot_mem : ¬(σ ∈ ⋃ C ∈ ℱ, C ∧ σ' ∈ ⋃ C ∈ ℱ, C ∧ hammingDist σ σ' = 1) := by
          intro h
          rcases Set.mem_iUnion₂.mp h.1 with ⟨C₀, hC₀, hσ₀⟩
          rcases Set.mem_iUnion₂.mp h.2.1 with ⟨C₁, hC₁, hσ'₁⟩
          exact hmem ⟨⟨C₀, hC₀, hσ₀⟩, ⟨C₁, hC₁, hσ'₁⟩⟩
        rw [ite_eq_right hnot_mem]
        refine (Finset.sum_eq_zero fun C hC ↦ ?_).symm
        rw [ite_eq_right (fun h ↦ hmem ⟨⟨C, hC, h.1⟩, ⟨C, hC, h.2.1⟩⟩)]
    · rw [ite_eq_right (fun h ↦ hdist h.2.2)]
      refine (Finset.sum_eq_zero fun C _ ↦ ?_).symm
      rw [ite_eq_right (fun h ↦ hdist h.2.2)]
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hM0 fun x ↦ ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg hM0 (norm_nonneg x))
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  let finC : Set (SpinConfig N) → Finset (SpinConfig N) := fun C ↦
    Finset.univ.filter fun σ ↦ σ ∈ C
  have hfin_disj : (ℱ : Set (Set (SpinConfig N))).PairwiseDisjoint finC := by
    intro C₁ hC₁ C₂ hC₂ hne
    change Disjoint (finC C₁) (finC C₂)
    rw [Finset.disjoint_left]
    intro σ h1 h2
    exact Set.disjoint_left.mp (hdisj hC₁ hC₂ hne)
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hlhs : ∑ σ : SpinConfig N,
      ‖(op (restrictedTransverseField N (⋃ C ∈ ℱ, C)) x).ofLp σ‖ ^ 2 =
      ∑ C ∈ ℱ, ∑ σ ∈ finC C, ‖(op (restrictedTransverseField N C) x).ofLp σ‖ ^ 2 := by
    have hzero_out : ∀ σ : SpinConfig N, σ ∉ ℱ.biUnion finC →
        ‖(op (restrictedTransverseField N (⋃ C ∈ ℱ, C)) x).ofLp σ‖ ^ 2 = 0 := by
      intro σ hnot
      have hnot_mem : σ ∉ ⋃ C ∈ ℱ, C := by
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, finC] at hnot
        simpa only [Set.mem_iUnion, exists_prop] using hnot
      have hrow : (op (restrictedTransverseField N (⋃ C ∈ ℱ, C)) x).ofLp σ = 0 := by
        change ∑ σ' : SpinConfig N,
          restrictedTransverseField N (⋃ C ∈ ℱ, C) σ σ' * x.ofLp σ' = 0
        refine Finset.sum_eq_zero fun σ' _ ↦ ?_
        rw [restrictedTransverseField_apply, ite_eq_right (fun h ↦ hnot_mem h.1), zero_mul]
      rw [hrow, norm_zero, sq, zero_mul]
    rw [← Finset.sum_subset (Finset.subset_univ _) (fun σ _ hnot ↦ hzero_out σ hnot),
      Finset.sum_biUnion hfin_disj]
    refine Finset.sum_congr rfl fun C hC ↦ Finset.sum_congr rfl fun σ hσ ↦ ?_
    have hσC : σ ∈ C := (Finset.mem_filter.mp hσ).2
    have hrow : (op (restrictedTransverseField N (⋃ C ∈ ℱ, C)) x).ofLp σ =
        (op (restrictedTransverseField N C) x).ofLp σ := by
      change ∑ σ', restrictedTransverseField N (⋃ C ∈ ℱ, C) σ σ' * x.ofLp σ' =
        ∑ σ', restrictedTransverseField N C σ σ' * x.ofLp σ'
      rw [hsplit]
      refine Finset.sum_congr rfl fun σ' _ ↦ ?_
      rw [Matrix.sum_apply, Finset.sum_eq_single C]
      · intro D hD hne
        have hnot : σ ∉ D := fun hσD ↦
          Set.disjoint_left.mp (hdisj hC hD hne.symm) hσC hσD
        rw [restrictedTransverseField_apply, ite_eq_right (fun h ↦ hnot h.1)]
      · intro hnot; exact absurd hC hnot
    rw [hrow]
  rw [hlhs]
  have hcluster : ∀ C ∈ ℱ,
      ∑ σ ∈ finC C, ‖(op (restrictedTransverseField N C) x).ofLp σ‖ ^ 2 ≤
        M ^ 2 * ∑ σ ∈ finC C, ‖x.ofLp σ‖ ^ 2 := by
    intro C hC
    let xC : EuclideanSpace ℂ (SpinConfig N) :=
      WithLp.toLp 2 fun σ ↦ if σ ∈ C then x.ofLp σ else 0
    have hsame : ∀ σ ∈ finC C,
        (op (restrictedTransverseField N C) x).ofLp σ =
          (op (restrictedTransverseField N C) xC).ofLp σ := by
      intro σ _
      change ∑ σ', restrictedTransverseField N C σ σ' * x.ofLp σ' =
        ∑ σ', restrictedTransverseField N C σ σ' * xC.ofLp σ'
      refine Finset.sum_congr rfl fun σ' _ ↦ ?_
      simp only [xC, restrictedTransverseField_apply]
      split_ifs <;> simp_all
    have hxC_sq : ‖xC‖ ^ 2 = ∑ σ ∈ finC C, ‖x.ofLp σ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [xC, finC, Finset.sum_filter]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      split_ifs <;> simp
    calc ∑ σ ∈ finC C, ‖(op (restrictedTransverseField N C) x).ofLp σ‖ ^ 2
        = ∑ σ ∈ finC C, ‖(op (restrictedTransverseField N C) xC).ofLp σ‖ ^ 2 :=
          Finset.sum_congr rfl fun σ hσ ↦ by rw [hsame σ hσ]
      _ ≤ ∑ σ : SpinConfig N, ‖(op (restrictedTransverseField N C) xC).ofLp σ‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      _ = ‖op (restrictedTransverseField N C) xC‖ ^ 2 :=
          (EuclideanSpace.norm_sq_eq _).symm
      _ ≤ (‖restrictedTransverseField N C‖ * ‖xC‖) ^ 2 := by
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          rw [← Matrix.l2_opNorm_toEuclideanCLM]
          exact (op (restrictedTransverseField N C)).le_opNorm xC
      _ ≤ (M * ‖xC‖) ^ 2 := by
          refine pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_ 2
          exact mul_le_mul_of_nonneg_right (hM C hC) (norm_nonneg xC)
      _ = M ^ 2 * ∑ σ ∈ finC C, ‖x.ofLp σ‖ ^ 2 := by rw [mul_pow, hxC_sq]
  calc ∑ C ∈ ℱ, ∑ σ ∈ finC C, ‖(op (restrictedTransverseField N C) x).ofLp σ‖ ^ 2
      ≤ ∑ C ∈ ℱ, M ^ 2 * ∑ σ ∈ finC C, ‖x.ofLp σ‖ ^ 2 := Finset.sum_le_sum hcluster
    _ = M ^ 2 * ∑ σ ∈ ℱ.biUnion finC, ‖x.ofLp σ‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_biUnion hfin_disj]
    _ ≤ M ^ 2 * ∑ σ : SpinConfig N, ‖x.ofLp σ‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg M)

private def xorShiftEquiv {N : ℕ} (σ₀ : SpinConfig N) : SpinConfig N ≃ SpinConfig N where
  toFun σ j := bne (σ₀ j) (σ j)
  invFun σ j := bne (σ₀ j) (σ j)
  left_inv σ := funext fun j ↦ by
    dsimp only
    cases σ₀ j <;> cases σ j <;> rfl
  right_inv σ := funext fun j ↦ by
    dsimp only
    cases σ₀ j <;> cases σ j <;> rfl

private lemma hammingDist_xorShiftEquiv {N : ℕ} (σ₀ σ σ' : SpinConfig N) :
    hammingDist (xorShiftEquiv σ₀ σ) (xorShiftEquiv σ₀ σ') = hammingDist σ σ' := by
  simp only [hammingDist]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases h0 : σ₀ j <;> cases h1 : σ j <;> cases h2 : σ' j <;> simp [xorShiftEquiv, h0, h1, h2]

private lemma xorShiftEquiv_self {N : ℕ} (σ₀ : SpinConfig N) :
    xorShiftEquiv σ₀ σ₀ = fun _ ↦ false := by
  ext j
  simp [xorShiftEquiv]

private lemma l2_opNorm_submatrix_equiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (e : ι ≃ ι) :
    ‖A.submatrix e e‖ = ‖A‖ := by
  let op (M : Matrix ι ι ℂ) := toEuclideanCLM (n := ι) (𝕜 := ℂ) M
  have hle : ∀ (B : Matrix ι ι ℂ) (φ : ι ≃ ι), ‖B.submatrix φ φ‖ ≤ ‖B‖ := by
    intro B φ
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun x ↦ ?_
    let x' : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i ↦ x.ofLp (φ.symm i)
    have hx' : ‖x'‖ = ‖x‖ := by
      refine le_antisymm ?_ ?_ <;>
      · refine le_of_sq_le_sq ?_ (norm_nonneg _)
        simp only [EuclideanSpace.norm_sq_eq, x']
        rw [Fintype.sum_equiv φ.symm _ (fun i ↦ ‖x.ofLp i‖ ^ 2) (fun _ ↦ rfl)]
    have hvec : ‖op (B.submatrix φ φ) x‖ = ‖op B x'‖ := by
      have hterm : ∀ i : ι,
          ‖(op (B.submatrix φ φ) x).ofLp i‖ ^ 2 = ‖(op B x').ofLp (φ i)‖ ^ 2 := fun i ↦ by
        congr 2
        change ∑ j, B (φ i) (φ j) * x.ofLp j = ∑ k, B (φ i) k * x.ofLp (φ.symm k)
        exact Fintype.sum_equiv φ _ (fun k ↦ B (φ i) k * x.ofLp (φ.symm k))
          (fun j ↦ by simp)
      refine le_antisymm ?_ ?_
      · refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp_rw [hterm]
        exact (Fintype.sum_equiv φ _ (fun j ↦ ‖(op B x').ofLp j‖ ^ 2) (fun _ ↦ rfl)).le
      · refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp_rw [hterm]
        exact (Fintype.sum_equiv φ _ (fun j ↦ ‖(op B x').ofLp j‖ ^ 2) (fun _ ↦ rfl)).ge
    calc ‖op (B.submatrix φ φ) x‖
        = ‖op B x'‖ := hvec
      _ ≤ ‖op B‖ * ‖x'‖ := (op B).le_opNorm x'
      _ = ‖B‖ * ‖x‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM, hx']
  refine le_antisymm (hle A e) ?_
  have hback : (A.submatrix e e).submatrix e.symm e.symm = A := by
    ext i j; simp
  conv_lhs => rw [← hback]
  exact hle (A.submatrix e e) e.symm

private lemma hammingDist_zero_eq_card_true {N : ℕ} (σ : SpinConfig N) :
    hammingDist σ (fun _ ↦ false) = (Finset.univ.filter fun j : Fin N ↦ σ j = true).card := by
  simp only [hammingDist]
  congr 1
  ext j
  cases σ j <;> simp

private lemma sum_spinFlip_true_sq_le {N : ℕ} (S : Finset (SpinConfig N))
    (F : SpinConfig N → Finset (Fin N)) (x : EuclideanSpace ℂ (SpinConfig N)) :
    ∑ τ ∈ S, ∑ j ∈ F τ, ‖x.ofLp (spinFlip j τ)‖ ^ 2 ≤
      (N : ℝ) * ∑ σ : SpinConfig N, ‖x.ofLp σ‖ ^ 2 := by
  classical
  have hswap : ∑ τ ∈ S, ∑ j ∈ F τ, ‖x.ofLp (spinFlip j τ)‖ ^ 2 =
      ∑ j : Fin N, ∑ τ ∈ S.filter (fun τ ↦ j ∈ F τ), ‖x.ofLp (spinFlip j τ)‖ ^ 2 := by
    have h1 : ∀ τ ∈ S, ∑ j ∈ F τ, ‖x.ofLp (spinFlip j τ)‖ ^ 2 =
        ∑ j : Fin N, if j ∈ F τ then ‖x.ofLp (spinFlip j τ)‖ ^ 2 else 0 := fun τ _ ↦ by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have h2 : ∀ j : Fin N,
        ∑ τ ∈ S.filter (fun τ ↦ j ∈ F τ), ‖x.ofLp (spinFlip j τ)‖ ^ 2 =
          ∑ τ ∈ S, if j ∈ F τ then ‖x.ofLp (spinFlip j τ)‖ ^ 2 else 0 := fun j ↦
      Finset.sum_filter _ _
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ (h2 j).symm
  rw [hswap]
  have hper_j : ∀ j : Fin N,
      ∑ τ ∈ S.filter (fun τ ↦ j ∈ F τ), ‖x.ofLp (spinFlip j τ)‖ ^ 2 ≤
        ∑ σ : SpinConfig N, ‖x.ofLp σ‖ ^ 2 := by
    intro j
    calc ∑ τ ∈ S.filter (fun τ ↦ j ∈ F τ), ‖x.ofLp (spinFlip j τ)‖ ^ 2
        ≤ ∑ τ : SpinConfig N, ‖x.ofLp (spinFlip j τ)‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      _ = ∑ σ : SpinConfig N, ‖x.ofLp σ‖ ^ 2 :=
          Fintype.sum_bijective (spinFlip j)
            (Function.Involutive.bijective (spinFlip_involutive j)) _ _ fun _ ↦ rfl
  calc ∑ j : Fin N, ∑ τ ∈ S.filter (fun τ ↦ j ∈ F τ), ‖x.ofLp (spinFlip j τ)‖ ^ 2
      ≤ ∑ _j : Fin N, ∑ σ : SpinConfig N, ‖x.ofLp σ‖ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ hper_j j
    _ = (N : ℝ) * ∑ σ : SpinConfig N, ‖x.ofLp σ‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma sum_spinFlip_false_sq_le {N : ℕ} {R : ℝ} (hR0 : 0 ≤ R)
    (finB : Finset (SpinConfig N)) (F_false : SpinConfig N → Finset (Fin N))
    (hF_fwd : ∀ τ ∈ finB, ∀ j ∈ F_false τ, spinFlip j τ ∈ finB ∧ τ j = false)
    (hF_bwd : ∀ σ ∈ finB, ∀ j : Fin N, σ j = true →
      spinFlip j σ ∈ finB ∧ j ∈ F_false (spinFlip j σ))
    (hB : ∀ σ ∈ finB, ((Finset.univ.filter fun j : Fin N ↦ σ j = true).card : ℝ) ≤ R)
    (x : EuclideanSpace ℂ (SpinConfig N)) :
    ∑ τ ∈ finB, ∑ j ∈ F_false τ, ‖x.ofLp (spinFlip j τ)‖ ^ 2 ≤
      R * ∑ σ : SpinConfig N, ‖x.ofLp σ‖ ^ 2 := by
  classical
  let P1 : Finset (SpinConfig N × Fin N) :=
    (finB ×ˢ Finset.univ).filter fun p ↦ p.2 ∈ F_false p.1
  let P2 : Finset (SpinConfig N × Fin N) :=
    (finB ×ˢ Finset.univ).filter fun p ↦ p.1 p.2 = true
  have hP1 : ∑ τ ∈ finB, ∑ j ∈ F_false τ, ‖x.ofLp (spinFlip j τ)‖ ^ 2 =
      ∑ p ∈ P1, ‖x.ofLp (spinFlip p.2 p.1)‖ ^ 2 := by
    have h1 : ∀ τ ∈ finB, ∑ j ∈ F_false τ, ‖x.ofLp (spinFlip j τ)‖ ^ 2 =
        ∑ j : Fin N, if j ∈ F_false τ then ‖x.ofLp (spinFlip j τ)‖ ^ 2 else 0 := fun τ _ ↦ by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_product']
    symm
    exact Finset.sum_filter _ _
  have hP2 : ∑ p ∈ P2, ‖x.ofLp p.1‖ ^ 2 =
      ∑ σ ∈ finB, ((Finset.univ.filter fun j : Fin N ↦ σ j = true).card : ℝ) *
        ‖x.ofLp σ‖ ^ 2 := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    dsimp only
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hbij : ∑ p ∈ P1, ‖x.ofLp (spinFlip p.2 p.1)‖ ^ 2 = ∑ p ∈ P2, ‖x.ofLp p.1‖ ^ 2 := by
    refine Finset.sum_bij (fun p _ ↦ (spinFlip p.2 p.1, p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_prod, hj⟩
      have hpB : p.1 ∈ finB := (Finset.mem_product.mp hp_prod).1
      obtain ⟨hflipB, hp_false⟩ := hF_fwd p.1 hpB p.2 hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hflipB, Finset.mem_univ _⟩, ?_⟩
      dsimp only
      rw [spinFlip_apply_self, hp_false]
      rfl
    · intro p₁ _ p₂ _ heq
      rw [Prod.mk.injEq] at heq
      obtain ⟨h1, hj⟩ := heq
      rw [hj] at h1
      have hτ : p₁.1 = p₂.1 := by
        simpa only [spinFlip_involutive] using congrArg (spinFlip p₂.2) h1
      exact Prod.ext hτ hj
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hq_prod, hq_true⟩
      have hqB : q.1 ∈ finB := (Finset.mem_product.mp hq_prod).1
      obtain ⟨hflipB, hjF⟩ := hF_bwd q.1 hqB q.2 hq_true
      refine ⟨(spinFlip q.2 q.1, q.2), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hflipB, Finset.mem_univ _⟩, hjF⟩, ?_⟩
      exact Prod.ext (spinFlip_involutive q.2 q.1) rfl
    · intro _ _; rfl
  calc ∑ τ ∈ finB, ∑ j ∈ F_false τ, ‖x.ofLp (spinFlip j τ)‖ ^ 2
      = ∑ p ∈ P1, ‖x.ofLp (spinFlip p.2 p.1)‖ ^ 2 := hP1
    _ = ∑ p ∈ P2, ‖x.ofLp p.1‖ ^ 2 := hbij
    _ = ∑ σ ∈ finB, ((Finset.univ.filter fun j : Fin N ↦ σ j = true).card : ℝ) *
          ‖x.ofLp σ‖ ^ 2 := hP2
    _ ≤ ∑ σ ∈ finB, R * ‖x.ofLp σ‖ ^ 2 :=
        Finset.sum_le_sum fun σ hσ ↦ mul_le_mul_of_nonneg_right (hB σ hσ) (sq_nonneg _)
    _ = R * ∑ σ ∈ finB, ‖x.ofLp σ‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ R * ∑ σ : SpinConfig N, ‖x.ofLp σ‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _) hR0

/-- Operator-norm bound on a closed Hamming ball of radius $R \le N/2$:
$$\|T_{\overline{B}_R(\sigma_0)}\| \le 2\sqrt{NR}.$$ -/
theorem opNorm_restrictedTransverseField_closedBall_le {N : ℕ} (hN : 0 < N) (σ₀ : SpinConfig N)
    {R : ℝ} (hR0 : 0 ≤ R) (hR2 : R ≤ (N : ℝ) / 2) :
    ‖restrictedTransverseField N {σ | (hammingDist σ σ₀ : ℝ) ≤ R}‖ ≤
      2 * Real.sqrt ((N : ℝ) * R) := by
  classical
  have _ := hN
  have _ := hR2
  let op (M : Matrix (SpinConfig N) (SpinConfig N) ℂ) :=
    toEuclideanCLM (n := SpinConfig N) (𝕜 := ℂ) M
  let φ := xorShiftEquiv σ₀
  have hsub : restrictedTransverseField N {σ | (hammingDist σ σ₀ : ℝ) ≤ R} =
      (restrictedTransverseField N {τ | (hammingDist τ (fun _ ↦ false) : ℝ) ≤ R}).submatrix
        φ φ := by
    ext σ σ'
    have hd1 : hammingDist (φ σ) (fun _ ↦ false) = hammingDist σ σ₀ := by
      rw [← xorShiftEquiv_self σ₀]; exact hammingDist_xorShiftEquiv σ₀ σ σ₀
    have hd2 : hammingDist (φ σ') (fun _ ↦ false) = hammingDist σ' σ₀ := by
      rw [← xorShiftEquiv_self σ₀]; exact hammingDist_xorShiftEquiv σ₀ σ' σ₀
    have hd3 : hammingDist (φ σ) (φ σ') = hammingDist σ σ' := hammingDist_xorShiftEquiv σ₀ σ σ'
    simp only [submatrix_apply, restrictedTransverseField_apply, Set.mem_ofPred_eq, hd1, hd2, hd3]
  rw [hsub, l2_opNorm_submatrix_equiv]
  let B : Set (SpinConfig N) := {τ | (hammingDist τ (fun _ ↦ false) : ℝ) ≤ R}
  let finB : Finset (SpinConfig N) := Finset.univ.filter fun τ ↦ τ ∈ B
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    fun x ↦ ?_
  refine le_of_sq_le_sq ?_
    (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (norm_nonneg x))
  rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg N) hR0),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  let F_true : SpinConfig N → Finset (Fin N) := fun τ ↦
    Finset.univ.filter fun j ↦ spinFlip j τ ∈ B ∧ τ j = true
  let F_false : SpinConfig N → Finset (Fin N) := fun τ ↦
    Finset.univ.filter fun j ↦ spinFlip j τ ∈ B ∧ τ j = false
  have hrow_bound : ∀ τ : SpinConfig N,
      ‖(op (restrictedTransverseField N B) x).ofLp τ‖ ^ 2 ≤
        if τ ∈ B then
          2 * R * ∑ j ∈ F_true τ, ‖x.ofLp (spinFlip j τ)‖ ^ 2 +
            2 * (N : ℝ) * ∑ j ∈ F_false τ, ‖x.ofLp (spinFlip j τ)‖ ^ 2
        else 0 := by
    intro τ
    by_cases hτ : τ ∈ B
    · rw [ite_eq_left hτ]
      have hrow_sum : (op (restrictedTransverseField N B) x).ofLp τ =
          (∑ j ∈ F_true τ, x.ofLp (spinFlip j τ)) +
            (∑ j ∈ F_false τ, x.ofLp (spinFlip j τ)) := by
        have hdisj : Disjoint (F_true τ) (F_false τ) := by
          rw [Finset.disjoint_left]; intro j h1 h2
          have ht := (Finset.mem_filter.mp h1).2.2
          have hf := (Finset.mem_filter.mp h2).2.2
          rw [ht] at hf; cases hf
        rw [← Finset.sum_union hdisj]
        change ∑ τ' : SpinConfig N, restrictedTransverseField N B τ τ' * x.ofLp τ' = _
        simp only [restrictedTransverseField_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
        refine Finset.sum_bij (fun (j : Fin N) _ ↦ spinFlip j τ) ?_ ?_ ?_ ?_ |>.symm
        · intro j hj
          have hjB : spinFlip j τ ∈ B := by
            rcases Finset.mem_union.mp hj with h1 | h2
            · exact (Finset.mem_filter.mp h1).2.1
            · exact (Finset.mem_filter.mp h2).2.1
          have hdist : hammingDist τ (spinFlip j τ) = 1 := by
            rw [hammingDist_comm]; exact hammingDist_spinFlip_self j τ
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ, hjB, hdist⟩
        · intro i _ j _ hij
          exact spinFlip_injective τ hij
        · intro τ' hτ'
          have hmem := (Finset.mem_filter.mp hτ').2
          obtain ⟨j, rfl⟩ := (eq_spinFlip_iff_hammingDist_eq_one τ τ').mpr hmem.2.2
          refine ⟨j, Finset.mem_union.mpr ?_, rfl⟩
          cases hval : τ j
          · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.2.1, hval⟩
          · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.2.1, hval⟩
        · intro _ _; rfl
      have hcs1 : ‖∑ j ∈ F_true τ, x.ofLp (spinFlip j τ)‖ ^ 2 ≤
          R * ∑ j ∈ F_true τ, ‖x.ofLp (spinFlip j τ)‖ ^ 2 := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (F_true τ)
          (fun _ : Fin N ↦ (1 : ℝ)) (fun j ↦ ‖x.ofLp (spinFlip j τ)‖)
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
        have hle1 : ‖∑ j ∈ F_true τ, x.ofLp (spinFlip j τ)‖ ^ 2 ≤
            (∑ j ∈ F_true τ, ‖x.ofLp (spinFlip j τ)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        have hcardR : ((F_true τ).card : ℝ) ≤ R := by
          have hsub_card : (F_true τ).card ≤
              (Finset.univ.filter fun j : Fin N ↦ τ j = true).card :=
            Finset.card_le_card fun j hj ↦
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩
          rw [← hammingDist_zero_eq_card_true] at hsub_card
          exact (Nat.cast_le.mpr hsub_card).trans hτ
        exact (hle1.trans hcs).trans
          (mul_le_mul_of_nonneg_right hcardR (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      have hcs2 : ‖∑ j ∈ F_false τ, x.ofLp (spinFlip j τ)‖ ^ 2 ≤
          (N : ℝ) * ∑ j ∈ F_false τ, ‖x.ofLp (spinFlip j τ)‖ ^ 2 := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (F_false τ)
          (fun _ : Fin N ↦ (1 : ℝ)) (fun j ↦ ‖x.ofLp (spinFlip j τ)‖)
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
        have hle1 : ‖∑ j ∈ F_false τ, x.ofLp (spinFlip j τ)‖ ^ 2 ≤
            (∑ j ∈ F_false τ, ‖x.ofLp (spinFlip j τ)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        have hcardN : ((F_false τ).card : ℝ) ≤ (N : ℝ) :=
          Nat.cast_le.mpr (by simpa using Finset.card_le_univ (F_false τ))
        exact (hle1.trans hcs).trans
          (mul_le_mul_of_nonneg_right hcardN (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      have hamgm : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b ↦ by
        nlinarith [sq_nonneg (a - b)]
      calc ‖(op (restrictedTransverseField N B) x).ofLp τ‖ ^ 2
          = ‖(∑ j ∈ F_true τ, x.ofLp (spinFlip j τ)) +
              (∑ j ∈ F_false τ, x.ofLp (spinFlip j τ))‖ ^ 2 := by rw [hrow_sum]
        _ ≤ (‖∑ j ∈ F_true τ, x.ofLp (spinFlip j τ)‖ +
              ‖∑ j ∈ F_false τ, x.ofLp (spinFlip j τ)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
        _ ≤ 2 * ‖∑ j ∈ F_true τ, x.ofLp (spinFlip j τ)‖ ^ 2 +
              2 * ‖∑ j ∈ F_false τ, x.ofLp (spinFlip j τ)‖ ^ 2 := hamgm _ _
        _ ≤ 2 * (R * ∑ j ∈ F_true τ, ‖x.ofLp (spinFlip j τ)‖ ^ 2) +
              2 * ((N : ℝ) * ∑ j ∈ F_false τ, ‖x.ofLp (spinFlip j τ)‖ ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hcs1 (by norm_num))
              (mul_le_mul_of_nonneg_left hcs2 (by norm_num))
        _ = 2 * R * ∑ j ∈ F_true τ, ‖x.ofLp (spinFlip j τ)‖ ^ 2 +
              2 * (N : ℝ) * ∑ j ∈ F_false τ, ‖x.ofLp (spinFlip j τ)‖ ^ 2 := by ring
    · rw [ite_eq_right hτ]
      have hrow0 : (op (restrictedTransverseField N B) x).ofLp τ = 0 := by
        change ∑ τ' : SpinConfig N, restrictedTransverseField N B τ τ' * x.ofLp τ' = 0
        refine Finset.sum_eq_zero fun τ' _ ↦ ?_
        rw [restrictedTransverseField_apply, ite_eq_right (fun h ↦ hτ h.1), zero_mul]
      rw [hrow0, norm_zero, sq, zero_mul]
  have hsum1 := sum_spinFlip_true_sq_le finB F_true x
  have hsum2 := sum_spinFlip_false_sq_le hR0 finB F_false
    (fun τ _ j hj ↦ by
      rcases Finset.mem_filter.mp hj with ⟨_, hflipB, hfalse⟩
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hflipB⟩, hfalse⟩)
    (fun σ hσ j hj_true ↦ by
      have hσB : σ ∈ B := (Finset.mem_filter.mp hσ).2
      have hle_dist : hammingDist (spinFlip j σ) (fun _ ↦ false) ≤
          hammingDist σ (fun _ ↦ false) := by
        rw [hammingDist_zero_eq_card_true, hammingDist_zero_eq_card_true]
        refine Finset.card_le_card fun i hi ↦ ?_
        have hi' := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_cases hij : i = j
        · subst hij; exact hj_true
        · rwa [spinFlip_apply_of_ne hij] at hi'
      have hflipB : spinFlip j σ ∈ B := by
        change (hammingDist (spinFlip j σ) (fun _ ↦ false) : ℝ) ≤ R
        exact (Nat.cast_le.mpr hle_dist).trans hσB
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hflipB⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
      · rw [spinFlip_involutive]; exact hσB
      · rw [spinFlip_apply_self, hj_true]; rfl)
    (fun τ hτ ↦ by
      rw [← hammingDist_zero_eq_card_true]
      exact (Finset.mem_filter.mp hτ).2)
    x
  calc ∑ τ : SpinConfig N, ‖(op (restrictedTransverseField N B) x).ofLp τ‖ ^ 2
      ≤ ∑ τ : SpinConfig N,
          if τ ∈ B then
            2 * R * ∑ j ∈ F_true τ, ‖x.ofLp (spinFlip j τ)‖ ^ 2 +
              2 * (N : ℝ) * ∑ j ∈ F_false τ, ‖x.ofLp (spinFlip j τ)‖ ^ 2
          else 0 := Finset.sum_le_sum fun τ _ ↦ hrow_bound τ
    _ = 2 * R * (∑ τ ∈ finB, ∑ j ∈ F_true τ, ‖x.ofLp (spinFlip j τ)‖ ^ 2) +
          2 * (N : ℝ) * (∑ τ ∈ finB, ∑ j ∈ F_false τ, ‖x.ofLp (spinFlip j τ)‖ ^ 2) := by
        rw [← Finset.sum_filter, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * R * ((N : ℝ) * ∑ σ : SpinConfig N, ‖x.ofLp σ‖ ^ 2) +
          2 * (N : ℝ) * (R * ∑ σ : SpinConfig N, ‖x.ofLp σ‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hsum1 (mul_nonneg (by norm_num) hR0))
          (mul_le_mul_of_nonneg_left hsum2 (mul_nonneg (by norm_num) (Nat.cast_nonneg N)))
    _ = (2 : ℝ) ^ 2 * ((N : ℝ) * R) * ∑ σ : SpinConfig N, ‖x.ofLp σ‖ ^ 2 := by
        have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
        rw [h4]
        ring

/-- **Lemma 2.3 (`lem:opnormT`)**: if a finite family $\mathcal{F}$ of pairwise
$2$-separated clusters covers $\mathcal{L}_\varepsilon^+$ and every cluster $C \in \mathcal{F}$
has diameter $\le N r L$ with $0 < rL < 1/2$ and $N > (rL)^{-1}$, then
$$\|T_{\mathcal{L}_\varepsilon^+}\| \le 2 N \sqrt{rL}.$$ -/
theorem opNorm_restrictedTransverseField_le_of_diam {N : ℕ}
    {L_plus : Set (SpinConfig N)} {ℱ : Finset (Set (SpinConfig N))}
    (hcov : L_plus ⊆ ⋃ C ∈ ℱ, C)
    (hsep : (ℱ : Set (Set (SpinConfig N))).Pairwise fun C₁ C₂ ↦
      ∀ σ ∈ C₁, ∀ σ' ∈ C₂, 2 ≤ hammingDist σ σ')
    {r L : ℝ}
    (hdiam : ∀ C ∈ ℱ, ∀ σ ∈ C, ∀ σ' ∈ C, (hammingDist σ σ' : ℝ) ≤ (N : ℝ) * r * L)
    (hrL0 : 0 < r * L) (hrL2 : r * L < 1 / 2) (hN : (r * L)⁻¹ < (N : ℝ)) :
    ‖restrictedTransverseField N L_plus‖ ≤ 2 * (N : ℝ) * Real.sqrt (r * L) := by
  have hN_pos_real : (0 : ℝ) < (N : ℝ) := (inv_pos.mpr hrL0).trans hN
  have hN_pos : 0 < N := Nat.cast_pos.mp hN_pos_real
  have hM0 : 0 ≤ 2 * (N : ℝ) * Real.sqrt (r * L) :=
    mul_nonneg (mul_nonneg (by norm_num) hN_pos_real.le) (Real.sqrt_nonneg _)
  refine (opNorm_restrictedTransverseField_mono hcov).trans
    (opNorm_restrictedTransverseField_biUnion_le hsep hM0 fun C hC ↦ ?_)
  by_cases hC_ne : C.Nonempty
  · obtain ⟨σ₀, hσ₀⟩ := hC_ne
    have hsub_ball : C ⊆ {σ | (hammingDist σ σ₀ : ℝ) ≤ (N : ℝ) * (r * L)} := by
      intro σ hσ
      simpa only [Set.mem_ofPred_eq, mul_assoc] using hdiam C hC σ hσ σ₀ hσ₀
    have hR0 : 0 ≤ (N : ℝ) * (r * L) := mul_nonneg hN_pos_real.le hrL0.le
    have hR2 : (N : ℝ) * (r * L) ≤ (N : ℝ) / 2 := by
      calc (N : ℝ) * (r * L) ≤ (N : ℝ) * (1 / 2) :=
            mul_le_mul_of_nonneg_left hrL2.le hN_pos_real.le
        _ = (N : ℝ) / 2 := by ring
    calc ‖restrictedTransverseField N C‖
        ≤ ‖restrictedTransverseField N {σ | (hammingDist σ σ₀ : ℝ) ≤ (N : ℝ) * (r * L)}‖ :=
          opNorm_restrictedTransverseField_mono hsub_ball
      _ ≤ 2 * Real.sqrt ((N : ℝ) * ((N : ℝ) * (r * L))) :=
          opNorm_restrictedTransverseField_closedBall_le hN_pos σ₀ hR0 hR2
      _ = 2 * (N : ℝ) * Real.sqrt (r * L) := by
          have hsq : (N : ℝ) * ((N : ℝ) * (r * L)) = (N : ℝ) ^ 2 * (r * L) := by ring
          rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hN_pos_real.le]
          ring
  · rw [Set.not_nonempty_iff_eq_empty] at hC_ne
    subst hC_ne
    have hzero : restrictedTransverseField N ∅ = 0 := by
      ext σ σ'; simp [restrictedTransverseField_apply]
    rw [hzero, norm_zero]
    exact hM0

end OpNormBounds

end

end Papers.arxiv_2505_02458
