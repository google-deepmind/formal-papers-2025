module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihad Fahs, Ibrahim Abou Faycal, Ibrahim
   Issa, "The Generalized Chernoff-Stein Lemma, Applications and Examples", arXiv:2501.12066
   (v2), https://arxiv.org/abs/2501.12066. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.Statistics.TimeSeries.Autocovariance
public import Papers.arxiv_2501_12066.AsympEquivMatrices
public import Papers.arxiv_2501_12066.ToeplitzAsymptotics
public import TauCeti.Analysis.Matrix.Sqrt

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Toeplitz Covariance Spectra, Szegő Distribution, and Gaussian KL Asymptotics

Formalizes Szegő's eigenvalue distribution theorem (Appendix A-B: `le:avg`, `th:CovMatEV`) and
Appendix B (`appD`, `appDC`, `note:Eig`, and the whitened spectral-variance limit `B_n / √n`) of
Fahs, Abou Faycal, and Issa (`arXiv:2501.12066v2`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations
- `circulantEigenvalue`, `tendsto_circulantEigenvalue_avg`, `tendsto_toeplitzCov_eigenvalue_avg`,
  `tendsto_toeplitzCov_eigenvalue_avg_of_continuousOn_Ioi`, and
  `tendsto_toeplitzCov_eigenvalue_avg_of_pos_of_continuousOn_Ioi`.
- `tendsto_inv_mul_klDiv_toeplitz_white`, `tendsto_inv_mul_klDiv_toeplitz_white_equal_power`, and
  `equal_power_kl_limit_nonneg_and_pos_iff`.
- `whitenedCov`, `charpoly_inv_mul_eq_charpoly_conjSqrt`, `eigenvalues_whitenedCov_mem_Icc`,
  `tendsto_whitenedCov_eigenvalue_avg`, `tendsto_inv_mul_klDiv_toeplitz_toeplitz`, and
  `tendsto_sqrt_inv_mul_sum_sq_sub_one_whitened`.
- `tendsto_toeplitzCov_autocovariance_eigenvalue_avg` and
  `tendsto_inv_mul_klDiv_autocovariance_toeplitz`.

## Source correspondence
- `le:avg`, `th:CovMatEV` in Appendix A-B (`ISIT_arxiv.tex` L1639–1715).
- `appD` and `appDC` (`eq:CovMatProduct`, `eq:KLGeneral`) in Appendix B-A and Appendix B-B
  (`ISIT_arxiv.tex` L1717–1801).
- `eq:bnsim` in Section V-B (`ISIT_arxiv.tex` L1127–1131).
-/

public section
noncomputable section
open scoped Filter Topology Matrix
namespace Papers.arxiv_2501_12066

/-! ### 3. Circulant Eigenvalues, Lemma `le:avg`, and Szegő Theorem `th:CovMatEV` -/
section SzegoTheorem

/-- `r`-th Fourier eigenvalue `β_r^{[n]}` of symmetric circulant covariance matrix `ΛTilde_n`. -/
@[expose] noncomputable def circulantEigenvalue (K : ℤ → ℝ) (n : ℕ) (r : Fin n) : ℝ :=
  ∑ j : Fin n, K (min j.1 (n - j.1)) * Real.cos (2 * Real.pi * r * j / n)
/-- Definitional unfolding of `circulantEigenvalue`. -/
theorem circulantEigenvalue_def (K : ℤ → ℝ) (n : ℕ) (r : Fin n) :
    circulantEigenvalue K n r =
      ∑ j : Fin n, K (min j.1 (n - j.1)) * Real.cos (2 * Real.pi * r * j / n) := rfl

/-- Fourier eigenvalues of `circulantCov K n` agree with `approxSpectrum K n` at `r / n` when
`K` is even. -/
theorem circulantEigenvalue_eq_approxSpectrum {K : ℤ → ℝ} (hK_even : ∀ d : ℤ, K (-d) = K d)
    (n : ℕ) (r : Fin n) :
    circulantEigenvalue K n r = approxSpectrum K n ((r : ℝ) / n) := by
  have hn : 0 < n := r.pos; have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [circulantEigenvalue_def, approxSpectrum_def]
  let e : Fin n → ℤ := fun j ↦ if j.1 ≤ n / 2 then (j.1 : ℤ) else (j.1 : ℤ) - n
  refine Finset.sum_bij (fun j _ ↦ e j) (fun j _ ↦ ?_) (fun a _ b _ hab ↦ ?_)
    (fun m hm ↦ ?_) (fun j _ ↦ ?_)
  · rw [approxSpectrumIdx_def, Finset.mem_Icc]; dsimp only [e]
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · simp only [show Even (2 * k) from ⟨k, by ring⟩, ↓reduceIte]; split_ifs <;> omega
    · simp only [show ¬ Even (2 * k + 1) from Nat.not_even_iff_odd.mpr ⟨k, rfl⟩,
        ↓reduceIte]; split_ifs <;> omega
  · simp only [e] at hab; split_ifs at hab <;> exact Fin.ext (by omega)
  · rw [approxSpectrumIdx_def, Finset.mem_Icc] at hm
    have hm_lo : -((n / 2 : ℕ) : ℤ) ≤ m := by split_ifs at hm <;> omega
    by_cases hm0 : 0 ≤ m
    · refine ⟨⟨m.natAbs, by omega⟩, Finset.mem_univ _, ?_⟩
      simp only [e, show m.natAbs ≤ n / 2 by omega, ↓reduceIte]; omega
    · have hm_gt : n / 2 < (m + n).natAbs := by
        by_cases he : Even n <;> simp only [he, ↓reduceIte] at hm
        · omega
        · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp he; omega
      refine ⟨⟨(m + n).natAbs, by omega⟩, Finset.mem_univ _, ?_⟩
      simp only [e, show ¬ (m + n).natAbs ≤ n / 2 by omega, ↓reduceIte]; omega
  · dsimp only [e]; split_ifs with hle
    · rw [min_eq_left (by omega)]; congr 2; push_cast; ring
    · have hn_le : j.1 ≤ n := j.isLt.le; congr 1
      · rw [min_eq_right (by omega), show ((n : ℤ) - j.1) = ((n - j.1 : ℕ) : ℤ) by omega,
          show ((j.1 : ℤ) - n) = -((n - j.1 : ℕ) : ℤ) by omega, hK_even]
      · rw [show 2 * Real.pi * (r : ℝ) * (j : ℝ) / (n : ℝ) =
          2 * Real.pi * ((r : ℝ) / n) * (((j.1 : ℤ) - n : ℤ) : ℝ) + (r : ℤ) * (2 * Real.pi) by
          push_cast; field_simp [hn0]; ring, Real.cos_add_int_mul_two_pi]

/-- Unitary DFT diagonalization of the symmetric circulant covariance matrix `circulantCov K n`. -/
theorem ofReal_map_circulantCov_eq_dftMatrix_mul_diagonal (K : ℤ → ℝ) {n : ℕ} [NeZero n] :
    (circulantCov K n).map Complex.ofReal = Matrix.dftMatrix n *
      Matrix.diagonal (fun r ↦ (circulantEigenvalue K n r : ℂ)) * (Matrix.dftMatrix n)ᴴ := by
  rw [circulantCov_def, Matrix.rowCirculant_ofReal_map_eq_dftMatrix_mul_diagonal]
  congr 2; congr 1; ext r
  rw [Matrix.dftCirculantEigenvalue_eq_sum_cos_of_symm
    (fun j ↦ circulantCov_firstRow_symm K n j)]; rfl

private lemma roots_charpoly_dft_diagonal {n : ℕ} [NeZero n] (d : Fin n → ℝ) :
    (Matrix.dftMatrix n * Matrix.diagonal (fun r ↦ (d r : ℂ)) *
      (Matrix.dftMatrix n)ᴴ).charpoly.roots = Finset.univ.val.map fun r ↦ (d r : ℂ) := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    Matrix.dftMatrix_conjTranspose_mul_self, Matrix.one_mul, Matrix.charpoly_diagonal,
    Finset.prod_eq_multiset_prod, show (Finset.univ.val.map fun r : Fin n ↦
      Polynomial.X - Polynomial.C (d r : ℂ)) =
      (Finset.univ.val.map fun r : Fin n ↦ (d r : ℂ)).map
        fun z ↦ Polynomial.X - Polynomial.C z from by rw [Multiset.map_map]; rfl,
    Polynomial.roots_multiset_prod_X_sub_C]

/-- Roots of the characteristic polynomial of `(circulantCov K n).map Complex.ofReal` are the
Fourier eigenvalues `circulantEigenvalue K n r`. -/
theorem roots_charpoly_ofReal_map_circulantCov (K : ℤ → ℝ) {n : ℕ} (hn : 0 < n) :
    ((circulantCov K n).map Complex.ofReal).charpoly.roots =
      Finset.univ.val.map fun r ↦ (circulantEigenvalue K n r : ℂ) := by
  have : NeZero n := ⟨hn.ne'⟩; rw [ofReal_map_circulantCov_eq_dftMatrix_mul_diagonal]
  exact roots_charpoly_dft_diagonal (circulantEigenvalue K n)

/-- Eventual eigenvalue enclosure `circulantEigenvalue K n r ∈ [m / 2, M + m / 2]` when
`m ≤ spectralDensity K f ≤ M` and `0 < m`. -/
theorem eventually_circulantEigenvalue_mem_Icc {K : ℤ → ℝ}
    (hK_sum : Summable fun j : ℕ ↦ |K j|) (hK_even : ∀ d : ℤ, K (-d) = K d)
    {m M : ℝ} (hm : 0 < m) (hS : ∀ f : ℝ, m ≤ spectralDensity K f ∧ spectralDensity K f ≤ M) :
    ∀ᶠ n in Filter.atTop, ∀ r : Fin n,
      circulantEigenvalue K n r ∈ Set.Icc (m / 2) (M + m / 2) := by
  filter_upwards [Metric.tendstoUniformly_iff.mp (tendstoUniformly_approxSpectrum hK_sum hK_even)
    (m / 2) (by linarith)] with n hn r
  rw [circulantEigenvalue_eq_approxSpectrum hK_even n r]
  have hdist := hn ((r : ℝ) / n); rw [Real.dist_eq, abs_sub_lt_iff] at hdist
  have hSb := hS ((r : ℝ) / n); exact ⟨by linarith, by linarith⟩

private lemma circulantCov_isUnit_and_inv_map_diag {K : ℤ → ℝ} {n : ℕ} [NeZero n]
    (h : ∀ r : Fin n, circulantEigenvalue K n r ≠ 0) :
    IsUnit (circulantCov K n) ∧
      ((circulantCov K n)⁻¹).map Complex.ofReal =
        Matrix.dftMatrix n * Matrix.diagonal (fun r ↦ (circulantEigenvalue K n r : ℂ)⁻¹) *
          (Matrix.dftMatrix n)ᴴ := by
  have hunit : IsUnit (circulantCov K n) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : (((circulantCov K n).det : ℝ) : ℂ) =
        ((circulantCov K n).map Complex.ofReal).det :=
      RingHom.map_det Complex.ofRealHom (circulantCov K n)
    have hdetC : ((circulantCov K n).map Complex.ofReal).det ≠ 0 := by
      rw [ofReal_map_circulantCov_eq_dftMatrix_mul_diagonal, Matrix.det_mul, Matrix.det_mul,
        mul_right_comm, ← Matrix.det_mul, Matrix.dftMatrix_mul_conjTranspose_self,
        Matrix.det_one, one_mul, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ Complex.ofReal_ne_zero.mpr (h r)
    exact Ne.isUnit fun h0 ↦ hdetC (by rw [← hdet, h0, Complex.ofReal_zero])
  have hinv_map : ((circulantCov K n)⁻¹).map Complex.ofReal =
      ((circulantCov K n).map Complex.ofReal)⁻¹ := by
    refine (Matrix.inv_eq_left_inv ?_).symm
    change ((circulantCov K n)⁻¹).map Complex.ofRealHom *
      (circulantCov K n).map Complex.ofRealHom = 1
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)]
    exact Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)
  refine ⟨hunit, hinv_map.trans (Matrix.inv_eq_right_inv ?_)⟩
  rw [ofReal_map_circulantCov_eq_dftMatrix_mul_diagonal]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Matrix.dftMatrix n)ᴴ, Matrix.dftMatrix_conjTranspose_mul_self,
    Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal,
    show Matrix.diagonal (fun i ↦ (circulantEigenvalue K n i : ℂ) *
        (circulantEigenvalue K n i : ℂ)⁻¹) = 1 from by
      ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs <;> [exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (h _)); rfl],
    Matrix.one_mul, Matrix.dftMatrix_mul_conjTranspose_self]

/-- Eventual invertibility of `circulantCov K n` and uniform inverse `ℓ²` operator-norm bound
`‖(circulantCov K n)⁻¹‖₂ ≤ (m / 2)⁻¹` when `0 < m ≤ spectralDensity K f ≤ M`. -/
theorem eventually_isUnit_circulantCov_and_inv_bound {K : ℤ → ℝ}
    (hK_sum : Summable fun j : ℕ ↦ |K j|) (hK_even : ∀ d : ℤ, K (-d) = K d)
    {m M : ℝ} (hm : 0 < m) (hS : ∀ f : ℝ, m ≤ spectralDensity K f ∧ spectralDensity K f ≤ M) :
    (∀ᶠ n in Filter.atTop, IsUnit (circulantCov K n)) ∧
      (∀ᶠ n in Filter.atTop,
        matL2Norm (((circulantCov K n)⁻¹).map Complex.ofReal) ≤ (m / 2)⁻¹) := by
  have heig := eventually_circulantEigenvalue_mem_Icc hK_sum hK_even hm hS
  refine ⟨heig.mp (Filter.eventually_ge_atTop 1 |>.mono fun n hn1 hn ↦ ?_),
    heig.mp (Filter.eventually_ge_atTop 1 |>.mono fun n hn1 hn ↦ ?_)⟩
  · have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn1⟩
    exact (circulantCov_isUnit_and_inv_map_diag fun r ↦ by linarith [(hn r).1]).1
  · have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn1⟩
    have hdft : matL2Norm (Matrix.dftMatrix n) ≤ 1 := le_of_sq_le_sq (by
      open scoped Matrix.Norms.L2Operator in
      rw [sq, matL2Norm_def, ← Matrix.l2_opNorm_conjTranspose_mul_self,
        Matrix.dftMatrix_conjTranspose_mul_self, ← matL2Norm_def, one_pow]
      exact matL2Norm_one_le) zero_le_one
    rw [(circulantCov_isUnit_and_inv_map_diag fun r ↦ by linarith [(hn r).1]).2]
    refine (matL2Norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right ((matL2Norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hdft (matL2Norm_nonneg _))) (matL2Norm_nonneg _)).trans ?_)
    rw [one_mul, matL2Norm_conjTranspose]
    refine (mul_le_mul_of_nonneg_left hdft (matL2Norm_nonneg _)).trans ?_
    rw [mul_one, matL2Norm_diagonal, pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (by linarith))]
    intro r; rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hn r).1])]
    exact inv_anti₀ (by linarith) (hn r).1

/-- Riemann-sum convergence `n⁻¹ ∑_{k < n} h (k / n) → ∫₀¹ h` for `h` continuous on `[0, 1]`. -/
theorem tendsto_riemannSum_zero_one {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, h ((k : ℝ) / n))
      Filter.atTop (𝓝 (∫ f in (0 : ℝ)..1, h f)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hh) (ε / 2) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) / n
  have hadiff (k : ℕ) : a (k + 1) - a k = (n : ℝ)⁻¹ := by
    simp only [a]; push_cast; field_simp [hnpos.ne']; ring
  have ha_mem {k : ℕ} (hk : k ≤ n) : a k ∈ Set.Icc 0 1 :=
    ⟨div_nonneg (Nat.cast_nonneg k) hnpos.le, (div_le_one hnpos).mpr (Nat.cast_le.mpr hk)⟩
  have hint_sub : ∀ k < n, IntervalIntegrable h MeasureTheory.volume (a k) (a (k + 1)) :=
    fun k hk ↦ (hh.mono fun x hx ↦ by
      rw [Set.uIcc_of_le (div_le_div_of_nonneg_right (by push_cast; linarith) hnpos.le)] at hx
      exact ⟨(ha_mem hk.le).1.trans hx.1, hx.2.trans (ha_mem hk).2⟩).intervalIntegrable
  rw [Real.dist_eq, show ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, h (a k)) - ∫ f in (0 : ℝ)..1, h f =
      ∑ k ∈ Finset.range n, ∫ f in (a k)..(a (k + 1)), (h (a k) - h f) from by
      rw [show (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, h (a k) =
          ∑ k ∈ Finset.range n, ∫ _f in (a k)..(a (k + 1)), h (a k) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
            rw [intervalIntegral.integral_const, smul_eq_mul, hadiff, mul_comm],
        show ∫ f in (0 : ℝ)..1, h f = ∑ k ∈ Finset.range n, ∫ f in (a k)..(a (k + 1)), h f by
          rw [← show a 0 = 0 by simp [a], ← show a n = 1 by simp [a, div_self hnpos.ne']]
          exact (intervalIntegral.sum_integral_adjacent_intervals hint_sub).symm,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k hk ↦
        (intervalIntegral.integral_sub intervalIntegrable_const
          (hint_sub k (Finset.mem_range.mp hk))).symm]
  have hterm_le : ∀ k ∈ Finset.range n,
      ‖∫ f in (a k)..(a (k + 1)), (h (a k) - h f)‖ ≤ (n : ℝ)⁻¹ * (ε / 2) := fun k hk ↦ by
    have hk_lt : k < n := Finset.mem_range.mp hk
    have ha_le : a k ≤ a (k + 1) := div_le_div_of_nonneg_right (by push_cast; linarith) hnpos.le
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2) fun f hf ↦ ?_
      ).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr ha_le), hadiff, mul_comm])
    rw [Set.uIoc_of_le ha_le] at hf
    have hle_n : (n : ℝ)⁻¹ ≤ 1 / ((N : ℝ) + 1) :=
      one_div ((N : ℝ) + 1) ▸ inv_anti₀ (by positivity) (by exact_mod_cast hn)
    have hdist_f : dist (a k) f < δ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hf.1)]; linarith [hf.2, hadiff k]
    exact (hδ_unif (a k) (ha_mem hk_lt.le) f
      ⟨(ha_mem hk_lt.le).1.trans hf.1.le, hf.2.trans (ha_mem hk_lt).2⟩ hdist_f).le
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm_le)).trans_lt ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hnpos.ne', one_mul]; linarith

private lemma tendsto_comp_uniform_approx_zero {K : ℤ → ℝ}
    (hK_sum : Summable fun j : ℕ ↦ |K j|) (hK_even : ∀ d : ℤ, K (-d) = K d)
    {g : ℝ → ℝ} (hg : Continuous g) :
    Filter.Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (g (approxSpectrum K n ((k : ℝ) / n)) -
        g (spectralDensity K ((k : ℝ) / n)))) Filter.atTop (𝓝 0) := by
  let B := ∑' j : ℤ, |K j|; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := -B) (b := B)).uniformContinuousOn_of_continuous hg.continuousOn)
    (ε / 2) (by linarith)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (Metric.tendstoUniformly_iff.mp (tendstoUniformly_approxSpectrum hK_sum hK_even) δ hδ)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (le_of_max_le_right hn)
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (inv_nonneg.mpr hnpos.le)]
  have hsum_le : |∑ k ∈ Finset.range n, (g (approxSpectrum K n ((k : ℝ) / n)) -
      g (spectralDensity K ((k : ℝ) / n)))| ≤ (n : ℝ) * (ε / 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul (Finset.range n) _ (ε / 2) fun k _ ↦ by
      have hdist := hN n (le_of_max_le_left hn) ((k : ℝ) / n); rw [dist_comm] at hdist
      exact (hδ_unif _ (abs_le.mp (abs_approxSpectrum_le hK_sum hK_even n ((k : ℝ) / n))) _
        (abs_le.mp (abs_spectralDensity_le hK_sum hK_even ((k : ℝ) / n))) hdist).le
  exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hnpos.le)).trans_lt
    (by rw [← mul_assoc, inv_mul_cancel₀ hnpos.ne', one_mul]; linarith)

/-- Lemma `le:avg`: for any continuous `g : ℝ → ℝ`, the normalized average of
`g (circulantEigenvalue K n r)` converges to `∫ f in 0..1, g (spectralDensity K f)`. -/
theorem tendsto_circulantEigenvalue_avg {K : ℤ → ℝ}
    (hK_sum : Summable fun j : ℕ ↦ |K j|) (hK_even : ∀ d : ℤ, K (-d) = K d)
    {g : ℝ → ℝ} (hg : Continuous g) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ r : Fin n, g (circulantEigenvalue K n r))
      Filter.atTop (𝓝 (∫ f in (0 : ℝ)..1, g (spectralDensity K f))) := by
  have hsum := (tendsto_comp_uniform_approx_zero hK_sum hK_even hg).add
    (tendsto_riemannSum_zero_one
      (hg.comp (continuous_spectralDensity hK_sum hK_even)).continuousOn)
  rw [zero_add] at hsum; refine hsum.congr fun n ↦ ?_
  simp_rw [circulantEigenvalue_eq_approxSpectrum hK_even]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ g (approxSpectrum K n ((k : ℝ) / n))),
    ← mul_add, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by simp [Function.comp_apply])

private lemma exists_continuous_clamp_eq {a b : ℝ} (hab : a ≤ b) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Set.Icc a b)) :
    ∃ g : ℝ → ℝ, Continuous g ∧ ∀ x ∈ Set.Icc a b, g x = F x :=
  ⟨fun x ↦ F (max a (min b x)),
    hF.comp_continuous (by fun_prop) fun _ ↦ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩,
    fun _ hx ↦ by simp only [min_eq_right hx.2, max_eq_right hx.1]⟩

/-- Szegő's eigenvalue distribution theorem (`th:CovMatEV`): for any `F` continuous on `[m, M]`
where `m ≤ spectralDensity K f ≤ M`, the normalized eigenvalue average of `toeplitzCov K n`
converges to `∫ f in 0..1, F (spectralDensity K f)`. -/
theorem tendsto_toeplitzCov_eigenvalue_avg {K : ℤ → ℝ}
    (hK_sum : Summable fun j : ℕ ↦ |K j|) (hK_even : ∀ d : ℤ, K (-d) = K d) {m M : ℝ}
    (hS : ∀ f : ℝ, m ≤ spectralDensity K f ∧ spectralDensity K f ≤ M)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc m M)) :
    Filter.Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n, F ((isHermitian_toeplitzCov hK_even n).eigenvalues i))
      Filter.atTop (𝓝 (∫ f in (0 : ℝ)..1, F (spectralDensity K f))) := by
  obtain ⟨g, hg_cont, hg_eq⟩ := exists_continuous_clamp_eq ((hS 0).1.trans (hS 0).2) hF
  have heig_B : ∀ᶠ n in Filter.atTop,
      ∀ z ∈ ((circulantCov K n).map Complex.ofReal).charpoly.roots,
        z.im = 0 ∧ z.re ∈ Set.Icc (min m (m - 1)) (max M (M + 1)) := by
    filter_upwards [Metric.tendstoUniformly_iff.mp
      (tendstoUniformly_approxSpectrum hK_sum hK_even) 1 zero_lt_one,
      Filter.eventually_ge_atTop 1] with n hn hn1 z hz
    rw [roots_charpoly_ofReal_map_circulantCov K hn1, Multiset.mem_map] at hz
    obtain ⟨r, _, rfl⟩ := hz
    have hdist := hn ((r : ℝ) / n); have hSb := hS ((r : ℝ) / n)
    rw [← circulantEigenvalue_eq_approxSpectrum hK_even n r,
      Real.dist_eq, abs_sub_lt_iff] at hdist
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact ⟨(min_le_right _ _).trans
      (by linarith), (by linarith : circulantEigenvalue K n r ≤ M + 1).trans (le_max_right _ _)⟩⟩
  have hA_roots : ∀ᶠ n in Filter.atTop,
      ∀ z ∈ ((toeplitzCov K n).map Complex.ofReal).charpoly.roots,
        z.im = 0 ∧ z.re ∈ Set.Icc (min m (m - 1)) (max M (M + 1)) :=
    Filter.Eventually.of_forall fun n z hz ↦ by
      let hH := isHermitian_toeplitzCov hK_even n
      rw [roots_charpoly_ofReal_map_of_splits hH.splits_charpoly,
        hH.roots_charpoly_eq_eigenvalues, Multiset.map_map, Multiset.mem_map] at hz
      obtain ⟨i, _, rfl⟩ := hz
      have hi := eigenvalues_toeplitzCov_mem_Icc hK_sum hK_even hS n i
      exact ⟨Complex.ofReal_im _, ⟨(min_le_left _ _).trans hi.1, hi.2.trans (le_max_left _ _)⟩⟩
  have hsum := (tendsto_sub_eigenvalue_avg_zero_of_asympEquiv_eventually
    (asympEquivReal_toeplitzCov_circulantCov hK_sum hK_even) hA_roots heig_B
    hg_cont.continuousOn).add (tendsto_circulantEigenvalue_avg hK_sum hK_even hg_cont)
  rw [zero_add, show ∫ f in (0 : ℝ)..1, g (spectralDensity K f) =
      ∫ f in (0 : ℝ)..1, F (spectralDensity K f) from
      intervalIntegral.integral_congr fun f _ ↦ hg_eq _ (hS f)] at hsum
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
  rw [show (((toeplitzCov K n).map Complex.ofReal).charpoly.roots.map fun z ↦ g z.re).sum =
      ∑ i : Fin n, F ((isHermitian_toeplitzCov hK_even n).eigenvalues i) from by
      rw [roots_charpoly_ofReal_map_of_splits (isHermitian_toeplitzCov hK_even n).splits_charpoly,
        Multiset.map_map, (isHermitian_toeplitzCov hK_even n).roots_charpoly_eq_eigenvalues,
        Multiset.map_map]
      simp only [Function.comp_def, Complex.ofReal_re, RCLike.ofReal_real_eq_id, id_eq]
      exact Finset.sum_congr rfl fun i _ ↦
        hg_eq _ (eigenvalues_toeplitzCov_mem_Icc hK_sum hK_even hS n i),
    show (((circulantCov K n).map Complex.ofReal).charpoly.roots.map fun z ↦ g z.re).sum =
      ∑ r : Fin n, g (circulantEigenvalue K n r) from by
      rw [roots_charpoly_ofReal_map_circulantCov K hn1, Multiset.map_map]; rfl]; ring

/-- Szegő's eigenvalue distribution theorem on `(0, ∞)` when
`0 < m ≤ spectralDensity K f ≤ M`. -/
theorem tendsto_toeplitzCov_eigenvalue_avg_of_continuousOn_Ioi {K : ℤ → ℝ}
    (hK_sum : Summable fun j : ℕ ↦ |K j|) (hK_even : ∀ d : ℤ, K (-d) = K d) {m M : ℝ}
    (hm : 0 < m) (hS : ∀ f : ℝ, m ≤ spectralDensity K f ∧ spectralDensity K f ≤ M)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Ioi 0)) :
    Filter.Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n, F ((isHermitian_toeplitzCov hK_even n).eigenvalues i))
      Filter.atTop (𝓝 (∫ f in (0 : ℝ)..1, F (spectralDensity K f))) :=
  tendsto_toeplitzCov_eigenvalue_avg hK_sum hK_even hS (hF.mono fun _ hx ↦ hm.trans_le hx.1)

/-- Szegő's eigenvalue distribution theorem (`th:CovMatEV`) assuming only a strictly positive
spectrum `∀ f : ℝ, 0 < spectralDensity K f` and `ContinuousOn F (Set.Ioi 0)`. -/
theorem tendsto_toeplitzCov_eigenvalue_avg_of_pos_of_continuousOn_Ioi {K : ℤ → ℝ}
    (hK_sum : Summable fun j : ℕ ↦ |K j|) (hK_even : ∀ d : ℤ, K (-d) = K d)
    (hS_pos : ∀ f : ℝ, 0 < spectralDensity K f)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Ioi 0)) :
    Filter.Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n, F ((isHermitian_toeplitzCov hK_even n).eigenvalues i))
      Filter.atTop (𝓝 (∫ f in (0 : ℝ)..1, F (spectralDensity K f))) := by
  obtain ⟨m, M, hm, hS⟩ := spectralDensity_bounds_of_pos hK_sum hK_even hS_pos
  exact tendsto_toeplitzCov_eigenvalue_avg_of_continuousOn_Ioi hK_sum hK_even hm hS hF
end SzegoTheorem

/-! ### 4. Gaussian Relative Entropy Asymptotics (`appD`, `appDC`, `note:Eig`, `B_n / √n`) -/
section GaussianKLAsymptotics
open InformationTheory ProbabilityTheory
open scoped MatrixOrder

/-- Appendix B-A (`appD`): normalized KL divergence between `N(0, Λ_n)` and `N(0, I_n)`. -/
theorem tendsto_inv_mul_klDiv_toeplitz_white {K : ℤ → ℝ}
    (hK_sum : Summable fun j : ℕ ↦ |K j|) (hK_even : ∀ d : ℤ, K (-d) = K d) {m M : ℝ}
    (hm : 0 < m) (hS : ∀ f : ℝ, m ≤ spectralDensity K f ∧ spectralDensity K f ≤ M) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        (klDiv (multivariateGaussian 0 (toeplitzCov K n))
          (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ))).toReal)
      Filter.atTop (𝓝 (2⁻¹ * ∫ f in (0 : ℝ)..1,
        (spectralDensity K f - Real.log (spectralDensity K f) - 1))) := by
  let F : ℝ → ℝ := fun x ↦ x - Real.log x - 1
  have hF : ContinuousOn F (Set.Icc m M) := (continuousOn_id.sub (Real.continuousOn_log.mono
    fun x (hx : x ∈ Set.Icc m M) ↦ (hm.trans_le hx.1).ne')).sub continuousOn_const
  refine ((tendsto_toeplitzCov_eigenvalue_avg hK_sum hK_even hS hF).const_mul (2⁻¹ : ℝ)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n _
  have hpd := posDef_toeplitzCov hK_sum hK_even hm hS n
  have hH := isHermitian_toeplitzCov hK_even n
  rw [toReal_klDiv_multivariateGaussian_same_mean 0 hpd Matrix.PosDef.one, Matrix.det_one,
    inv_one, Matrix.one_mul, Fintype.card_fin, hH.det_eq_prod_eigenvalues,
    hH.trace_eq_sum_eigenvalues]; simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [one_div, Real.log_inv, Real.log_prod fun i _ ↦
    (hm.trans_le (eigenvalues_toeplitzCov_mem_Icc hK_sum hK_even hS n i).1).ne']
  simp only [F, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

/-- Equal-power specialization (`appD`): when `∫ f in 0..1, spectralDensity K f = 1`, the
normalized KL divergence limit simplifies to
`-2⁻¹ * ∫ f in 0..1, Real.log (spectralDensity K f)`. -/
theorem tendsto_inv_mul_klDiv_toeplitz_white_equal_power {K : ℤ → ℝ}
    (hK_sum : Summable fun j : ℕ ↦ |K j|) (hK_even : ∀ d : ℤ, K (-d) = K d) {m M : ℝ}
    (hm : 0 < m) (hS : ∀ f : ℝ, m ≤ spectralDensity K f ∧ spectralDensity K f ≤ M)
    (hpow : ∫ f in (0 : ℝ)..1, spectralDensity K f = 1) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        (klDiv (multivariateGaussian 0 (toeplitzCov K n))
          (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ))).toReal)
      Filter.atTop (𝓝 (-2⁻¹ * ∫ f in (0 : ℝ)..1, Real.log (spectralDensity K f))) := by
  have hSc := continuous_spectralDensity hK_sum hK_even
  have hlog : IntervalIntegrable (fun f ↦ Real.log (spectralDensity K f))
      MeasureTheory.volume 0 1 := (Real.continuousOn_log.comp hSc.continuousOn fun f _ ↦
    (hm.trans_le (hS f).1).ne').intervalIntegrable
  rw [show (-2⁻¹ : ℝ) * ∫ f in (0 : ℝ)..1, Real.log (spectralDensity K f) =
      2⁻¹ * ∫ f in (0 : ℝ)..1, (spectralDensity K f - Real.log (spectralDensity K f) - 1) from by
      rw [intervalIntegral.integral_sub ((hSc.intervalIntegrable 0 1).sub hlog)
        intervalIntegrable_const, intervalIntegral.integral_sub (hSc.intervalIntegrable 0 1) hlog,
        hpow, intervalIntegral.integral_const, sub_zero, one_smul]; ring]
  exact tendsto_inv_mul_klDiv_toeplitz_white hK_sum hK_even hm hS

private lemma spectralDensity_add_intCast_ts (K : ℤ → ℝ) (f : ℝ) (k : ℤ) :
    spectralDensity K (f + (k : ℝ)) = spectralDensity K f := by
  refine tsum_congr fun j ↦ ?_
  rw [show 2 * Real.pi * (f + (k : ℝ)) * (j : ℝ) =
    2 * Real.pi * f * (j : ℝ) + ((k * j : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    Real.cos_add_int_mul_two_pi]

/-- Jensen positivity and zero-characterization for the equal-power KL limit (`appD`,
`ISIT_arxiv.tex` L1745–1749): when `0 < m ≤ spectralDensity K f` and `∫₀¹ S(f) df = 1`,
the limit `-2⁻¹ * ∫₀¹ log S(f) df` is nonnegative, strictly positive iff `S ≠ 1` somewhere,
and equal to zero iff `S = 1` everywhere. -/
theorem equal_power_kl_limit_nonneg_and_pos_iff {K : ℤ → ℝ}
    (hK_sum : Summable fun j : ℕ ↦ |K j|) (hK_even : ∀ d : ℤ, K (-d) = K d) {m : ℝ}
    (hm : 0 < m) (hS : ∀ f : ℝ, m ≤ spectralDensity K f)
    (hpow : ∫ f in (0 : ℝ)..1, spectralDensity K f = 1) :
    0 ≤ -2⁻¹ * ∫ f in (0 : ℝ)..1, Real.log (spectralDensity K f) ∧
    (0 < -2⁻¹ * ∫ f in (0 : ℝ)..1, Real.log (spectralDensity K f) ↔
      ∃ f₀ : ℝ, spectralDensity K f₀ ≠ 1) ∧
    (-2⁻¹ * ∫ f in (0 : ℝ)..1, Real.log (spectralDensity K f) = 0 ↔
      ∀ f : ℝ, spectralDensity K f = 1) := by
  have hSc := continuous_spectralDensity hK_sum hK_even
  have hs_pos (f : ℝ) : 0 < spectralDensity K f := hm.trans_le (hS f)
  have hlog : IntervalIntegrable (fun f ↦ Real.log (spectralDensity K f))
      MeasureTheory.volume 0 1 :=
    (Real.continuousOn_log.comp hSc.continuousOn fun f _ ↦ (hs_pos f).ne').intervalIntegrable
  have hrew : -2⁻¹ * ∫ f in (0 : ℝ)..1, Real.log (spectralDensity K f) =
      2⁻¹ * ∫ f in (0 : ℝ)..1, (spectralDensity K f - Real.log (spectralDensity K f) - 1) := by
    rw [intervalIntegral.integral_sub ((hSc.intervalIntegrable 0 1).sub hlog)
      intervalIntegrable_const, intervalIntegral.integral_sub (hSc.intervalIntegrable 0 1) hlog,
      hpow, intervalIntegral.integral_const, sub_zero, one_smul]; ring
  have hnonneg : 0 ≤ -2⁻¹ * ∫ f in (0 : ℝ)..1, Real.log (spectralDensity K f) := by
    rw [hrew]
    refine mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg zero_le_one fun f _ ↦ ?_)
    linarith [Real.log_le_sub_one_of_pos (hs_pos f)]
  have hpos_iff : 0 < -2⁻¹ * ∫ f in (0 : ℝ)..1, Real.log (spectralDensity K f) ↔
      ∃ f₀ : ℝ, spectralDensity K f₀ ≠ 1 := by
    constructor
    · intro hpos
      by_contra hnone
      push Not at hnone
      have hz : ∫ f in (0 : ℝ)..1, Real.log (spectralDensity K f) = 0 := by
        rw [intervalIntegral.integral_congr fun f _ ↦ by rw [hnone f, Real.log_one],
          intervalIntegral.integral_zero]
      rw [hz, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    · rintro ⟨f₀, hf₀⟩
      let f₁ : ℝ := Int.fract f₀
      have hf₁_mem : f₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg f₀, (Int.fract_lt_one f₀).le⟩
      have hS_shift : spectralDensity K f₁ = spectralDensity K f₀ := by
        have h := spectralDensity_add_intCast_ts K f₁ ⌊f₀⌋
        rw [Int.fract_add_floor] at h
        exact h.symm
      have hcont : Continuous fun f : ℝ ↦
          spectralDensity K f - Real.log (spectralDensity K f) - 1 :=
        (hSc.sub (Real.continuousOn_log.comp_continuous hSc fun f ↦
          (hs_pos f).ne')).sub continuous_const
      rw [hrew]
      refine mul_pos (by norm_num) (intervalIntegral.integral_pos zero_lt_one hcont.continuousOn
        (fun f _ ↦ by linarith [Real.log_le_sub_one_of_pos (hs_pos f)])
        ⟨f₁, hf₁_mem, ?_⟩)
      linarith [Real.log_lt_sub_one_of_pos (hs_pos f₁) (hS_shift.symm ▸ hf₀)]
  have hzero_iff : -2⁻¹ * ∫ f in (0 : ℝ)..1, Real.log (spectralDensity K f) = 0 ↔
      ∀ f : ℝ, spectralDensity K f = 1 := by
    constructor
    · intro hz
      by_contra hnot
      push Not at hnot
      exact (hz ▸ hpos_iff.mpr hnot).false
    · intro hall
      rw [intervalIntegral.integral_congr fun f _ ↦ by rw [hall f, Real.log_one],
        intervalIntegral.integral_zero, mul_zero]
  exact ⟨hnonneg, hpos_iff, hzero_iff⟩

/-- Symmetric whitened matrix `Λ_q^{-1/2} Λ_p Λ_q^{-1/2}`. -/
@[expose] noncomputable def whitenedCov {n : ℕ} (Λp Λq : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := (CFC.sqrt Λq)⁻¹ * Λp * (CFC.sqrt Λq)⁻¹
/-- Definitional unfolding of `whitenedCov`. -/
theorem whitenedCov_def {n : ℕ} (Λp Λq : Matrix (Fin n) (Fin n) ℝ) :
    whitenedCov Λp Λq = (CFC.sqrt Λq)⁻¹ * Λp * (CFC.sqrt Λq)⁻¹ := rfl

/-- Note `note:Eig`: similarity preservation of characteristic polynomials across `Λ_q^{-1} Λ_p`,
`Λ_p Λ_q^{-1}`, `Λ_q^{-1/2} Λ_p Λ_q^{-1/2}`, and `Λ_p^{1/2} Λ_q^{-1} Λ_p^{1/2}`. -/
theorem charpoly_inv_mul_eq_charpoly_conjSqrt {n : ℕ} (Λp Λq : Matrix (Fin n) (Fin n) ℝ)
    (hΛq : Λq.PosDef) :
    (Λq⁻¹ * Λp).charpoly = (whitenedCov Λp Λq).charpoly ∧
      (Λq⁻¹ * Λp).charpoly = (Λp * Λq⁻¹).charpoly := by
  refine ⟨?_, Matrix.charpoly_mul_comm Λq⁻¹ Λp⟩
  rw [whitenedCov_def, Matrix.charpoly_mul_comm ((CFC.sqrt Λq)⁻¹ * Λp), ← Matrix.mul_assoc,
    show (CFC.sqrt Λq)⁻¹ * (CFC.sqrt Λq)⁻¹ = Λq⁻¹ from by
      conv_rhs => rw [← CFC.sqrt_mul_sqrt_self Λq hΛq.posSemidef.nonneg, Matrix.mul_inv_rev]]

/-- Left-whitened characteristic polynomial equality `(Λq⁻¹ * Λp).charpoly =`
`(CFC.sqrt Λp * Λq⁻¹ * CFC.sqrt Λp).charpoly` (`note:Eig`). -/
theorem charpoly_inv_mul_eq_charpoly_conjSqrt_left {n : ℕ} (Λp Λq : Matrix (Fin n) (Fin n) ℝ)
    (hΛp : Λp.PosDef) :
    (Λq⁻¹ * Λp).charpoly = (CFC.sqrt Λp * Λq⁻¹ * CFC.sqrt Λp).charpoly := by
  rw [Matrix.charpoly_mul_comm (CFC.sqrt Λp * Λq⁻¹), ← Matrix.mul_assoc,
    CFC.sqrt_mul_sqrt_self Λp hΛp.posSemidef.nonneg, Matrix.charpoly_mul_comm]

private lemma isSymm_cfcSqrt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : (CFC.sqrt A).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).isHermitian

/-- Symmetry of the whitened matrix `whitenedCov Λp Λq` when `Λp` is symmetric. -/
theorem isSymm_whitenedCov {n : ℕ} {Λp Λq : Matrix (Fin n) (Fin n) ℝ}
    (hΛp : Λp.IsSymm) : (whitenedCov Λp Λq).IsSymm := by
  rw [whitenedCov_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    (Matrix.IsSymm.inv (isSymm_cfcSqrt Λq)).eq, hΛp.eq, Matrix.mul_assoc]

/-- Positive definiteness of `whitenedCov Λp Λq` for positive-definite `Λp, Λq`. -/
theorem posDef_whitenedCov {n : ℕ} {Λp Λq : Matrix (Fin n) (Fin n) ℝ}
    (hΛp : Λp.PosDef) (hΛq : Λq.PosDef) : (whitenedCov Λp Λq).PosDef := by
  have hSSinv : CFC.sqrt Λq * (CFC.sqrt Λq)⁻¹ = 1 := Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (hΛq.isStrictlyPositive.isUnit_cfcSqrt Λq))
  have hinj : Function.Injective ((CFC.sqrt Λq)⁻¹ *ᵥ ·) := fun x y hxy ↦ by
    simpa only [Matrix.mulVec_mulVec, hSSinv, Matrix.one_mulVec] using
      congrArg (CFC.sqrt Λq *ᵥ ·) hxy
  rw [whitenedCov_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,
    (Matrix.IsSymm.inv (isSymm_cfcSqrt Λq)).eq] using
    hΛp.conjTranspose_mul_mul_same (B := (CFC.sqrt Λq)⁻¹) hinj

/-- Spectral enclosure: eigenvalues of `whitenedCov (toeplitzCov K_p n) (toeplitzCov K_q n)`
lie in `[m_p / M_q, M_p / m_q]`. -/
theorem eigenvalues_whitenedCov_mem_Icc {K_p K_q : ℤ → ℝ}
    (hKp_sum : Summable fun j : ℕ ↦ |K_p j|) (hKp_even : ∀ d : ℤ, K_p (-d) = K_p d)
    (hKq_sum : Summable fun j : ℕ ↦ |K_q j|) (hKq_even : ∀ d : ℤ, K_q (-d) = K_q d)
    {m_p M_p m_q M_q : ℝ} (hmp : 0 < m_p) (hmq : 0 < m_q)
    (hSp : ∀ f : ℝ, m_p ≤ spectralDensity K_p f ∧ spectralDensity K_p f ≤ M_p)
    (hSq : ∀ f : ℝ, m_q ≤ spectralDensity K_q f ∧ spectralDensity K_q f ≤ M_q)
    (n : ℕ) (i : Fin n) :
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_whitenedCov (isSymm_toeplitzCov hKp_even n)
      (Λq := toeplitzCov K_q n))).eigenvalues i ∈ Set.Icc (m_p / M_q) (M_p / m_q) := by
  let Λp := toeplitzCov K_p n; let Λq := toeplitzCov K_q n; let S := CFC.sqrt Λq
  have hΛq_pd := posDef_toeplitzCov hKq_sum hKq_even hmq hSq n
  have hW_herm := Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_whitenedCov (isSymm_toeplitzCov hKp_even n) (Λq := Λq))
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S
    ((Matrix.isUnit_iff_isUnit_det _).mp (hΛq_pd.isStrictlyPositive.isUnit_cfcSqrt Λq))
  let v : Fin n → ℝ := ⇑(hW_herm.eigenvectorBasis i); let y : Fin n → ℝ := S⁻¹ *ᵥ v
  have hv_norm : v ⬝ᵥ v = 1 := by
    have h := congrArg (· ^ 2) (hW_herm.eigenvectorBasis.orthonormal.1 i)
    rw [one_pow, EuclideanSpace.real_norm_sq_eq] at h; simpa [v, sq, dotProduct] using h
  have hSy : S *ᵥ y = v := by rw [Matrix.mulVec_mulVec, hSSinv, Matrix.one_mulVec]
  have hy_q : y ⬝ᵥ Λq *ᵥ y = 1 := by
    rw [← CFC.sqrt_mul_sqrt_self Λq hΛq_pd.posSemidef.nonneg]; change y ⬝ᵥ (S * S) *ᵥ y = 1
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (isSymm_cfcSqrt Λq).eq, hSy, hv_norm]
  have hy_p : y ⬝ᵥ Λp *ᵥ y = hW_herm.eigenvalues i := by
    have h1 : v ⬝ᵥ whitenedCov Λp Λq *ᵥ v = hW_herm.eigenvalues i := by
      rw [hW_herm.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hv_norm, mul_one]
    rw [← h1]; symm; rw [whitenedCov_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (Matrix.IsSymm.inv (isSymm_cfcSqrt Λq)).eq]
  have hp_b := hy_p ▸ dotProduct_toeplitzCov_bounds hKp_sum hKp_even hSp y
  have hq_b := hy_q ▸ dotProduct_toeplitzCov_bounds hKq_sum hKq_even hSq y
  have hMq_pos : 0 < M_q := hmq.trans_le ((hSq 0).1.trans (hSq 0).2)
  have hy_lo : M_q⁻¹ ≤ ∑ r : Fin n, y r ^ 2 := by
    rw [← one_div, div_le_iff₀ hMq_pos]; linarith [hq_b.2]
  have hy_hi : ∑ r : Fin n, y r ^ 2 ≤ m_q⁻¹ := by
    rw [← one_div, le_div_iff₀' hmq]; linarith [hq_b.1]
  exact ⟨(div_eq_mul_inv m_p M_q).symm ▸ (mul_le_mul_of_nonneg_left hy_lo hmp.le).trans hp_b.1,
    (div_eq_mul_inv M_p m_q).symm ▸ hp_b.2.trans (mul_le_mul_of_nonneg_left hy_hi
      (hmp.le.trans ((hSp 0).1.trans (hSp 0).2)))⟩

private lemma tendsto_comp_uniform_ratio_zero {K_p K_q : ℤ → ℝ}
    (hKp_sum : Summable fun j : ℕ ↦ |K_p j|) (hKp_even : ∀ d : ℤ, K_p (-d) = K_p d)
    (hKq_sum : Summable fun j : ℕ ↦ |K_q j|) (hKq_even : ∀ d : ℤ, K_q (-d) = K_q d)
    {m_q : ℝ} (hmq : 0 < m_q) (hSq_lo : ∀ f : ℝ, m_q ≤ spectralDensity K_q f)
    {g : ℝ → ℝ} (hg : Continuous g) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ r : Fin n,
      (g (circulantEigenvalue K_p n r / circulantEigenvalue K_q n r) -
        g (spectralDensity K_p ((r : ℝ) / n) / spectralDensity K_q ((r : ℝ) / n))))
      Filter.atTop (𝓝 0) := by
  let Bp := ∑' j : ℤ, |K_p j|; let Bq := ∑' j : ℤ, |K_q j|
  have hBp : 0 ≤ Bp := tsum_nonneg fun _ ↦ abs_nonneg _
  let L := 2 * Bp / m_q + 1; have hL : 2 * Bp / m_q ≤ L := by linarith
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := -L) (b := L)).uniformContinuousOn_of_continuous hg.continuousOn)
    (ε / 2) (by linarith)
  let δ' := min (m_q / 2) (δ * (m_q ^ 2 / 2) / (Bp + Bq + 1))
  have hδ' : 0 < δ' := lt_min (by linarith) (div_pos (mul_pos hδ (by positivity)) (by positivity))
  obtain ⟨Np, hNp⟩ := Filter.eventually_atTop.mp
    (Metric.tendstoUniformly_iff.mp (tendstoUniformly_approxSpectrum hKp_sum hKp_even) δ' hδ')
  obtain ⟨Nq, hNq⟩ := Filter.eventually_atTop.mp
    (Metric.tendstoUniformly_iff.mp (tendstoUniformly_approxSpectrum hKq_sum hKq_even) δ' hδ')
  refine ⟨max (max Np Nq) 1, fun n hn ↦ ?_⟩
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (le_of_max_le_right hn)
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (inv_nonneg.mpr hnpos.le)]
  have hsum_le : |∑ r : Fin n, (g (circulantEigenvalue K_p n r / circulantEigenvalue K_q n r) -
      g (spectralDensity K_p ((r : ℝ) / n) / spectralDensity K_q ((r : ℝ) / n)))| ≤
      (n : ℝ) * (ε / 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin n)) _ (ε / 2)
      fun r _ ↦ by
        let f := (r : ℝ) / n
        let cp := circulantEigenvalue K_p n r; let cq := circulantEigenvalue K_q n r
        let sp := spectralDensity K_p f; let sq := spectralDensity K_q f
        have hdp := hNp n ((le_max_left _ _).trans (le_of_max_le_left hn)) f
        have hdq := hNq n ((le_max_right _ _).trans (le_of_max_le_left hn)) f
        rw [← circulantEigenvalue_eq_approxSpectrum hKp_even n r,
          Real.dist_eq, abs_sub_comm] at hdp
        rw [← circulantEigenvalue_eq_approxSpectrum hKq_even n r,
          Real.dist_eq, abs_sub_comm] at hdq
        have hq_lo : m_q / 2 < cq := by
          have := (abs_lt.mp (hdq.trans_le (min_le_left _ _))).1; linarith [hSq_lo f]
        have hq_pos : 0 < cq := by linarith
        have hSq_pos : 0 < sq := hmq.trans_le (hSq_lo f)
        have hnum_b : |cp| ≤ Bp := by
          dsimp only [cp]; rw [circulantEigenvalue_eq_approxSpectrum hKp_even n r]
          exact abs_approxSpectrum_le hKp_sum hKp_even n f
        have hSp_b : |sp| ≤ Bp := abs_spectralDensity_le hKp_sum hKp_even f
        have hx_b : cp / cq ∈ Set.Icc (-L) L := by
          rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hq_pos]
          exact (div_le_div₀ hBp hnum_b (by positivity) hq_lo.le).trans
            (by rw [div_div_eq_mul_div, mul_comm Bp 2]; exact hL)
        have hy_b : sp / sq ∈ Set.Icc (-L) L := by
          rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hSq_pos]
          exact ((div_le_div₀ hBp hSp_b hmq (hSq_lo f)).trans
            (div_le_div_of_nonneg_right (by linarith) hmq.le)).trans hL
        have hdist : dist (cp / cq) (sp / sq) < δ := by
          rw [Real.dist_eq, show cp / cq - sp / sq =
              ((cp - sp) * sq + sp * (sq - cq)) / (cq * sq) by
              field_simp [hq_pos.ne', hSq_pos.ne']; ring,
            abs_div, abs_of_pos (mul_pos hq_pos hSq_pos)]
          have hden : m_q ^ 2 / 2 < cq * sq := by nlinarith [hSq_lo f]
          have hnum : |(cp - sp) * sq + sp * (sq - cq)| ≤ δ' * (Bp + Bq + 1) := by
            refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_sub_comm sq]
            nlinarith [hδ'.le, mul_le_mul hdp.le (abs_spectralDensity_le hKq_sum hKq_even f)
              (abs_nonneg _) hδ'.le, mul_le_mul hSp_b hdq.le (abs_nonneg _) hBp]
          exact ((div_le_div_of_nonneg_right hnum (by positivity)).trans_lt
            (div_lt_div_of_pos_left (by positivity) (by positivity) hden)).trans_le
            ((div_le_iff₀ (by positivity : 0 < m_q ^ 2 / 2)).mpr
              ((mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
                (div_mul_cancel₀ _ (by positivity))))
        exact (hδ_unif _ hx_b _ hy_b hdist).le
  exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hnpos.le)).trans_lt
    (by rw [← mul_assoc, inv_mul_cancel₀ hnpos.ne', one_mul]; linarith)

private lemma whitenedCov_charpoly_roots {K_p K_q : ℤ → ℝ}
    (hKp_even : ∀ d : ℤ, K_p (-d) = K_p d) {n : ℕ} (hΛq_pd : (toeplitzCov K_q n).PosDef) :
    (((toeplitzCov K_q n)⁻¹ * toeplitzCov K_p n).map Complex.ofReal).charpoly.roots =
      Finset.univ.val.map fun i : Fin n ↦ ((Matrix.isHermitian_iff_isSymm.mpr
        (isSymm_whitenedCov (isSymm_toeplitzCov hKp_even n)
          (Λq := toeplitzCov K_q n))).eigenvalues i : ℂ) := by
  have hW_herm := Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_whitenedCov (isSymm_toeplitzCov hKp_even n) (Λq := toeplitzCov K_q n))
  rw [show ((toeplitzCov K_q n)⁻¹ * toeplitzCov K_p n).map Complex.ofReal =
      ((toeplitzCov K_q n)⁻¹ * toeplitzCov K_p n).map (Complex.ofRealHom : ℝ →+* ℂ) from rfl,
    Matrix.charpoly_map, (charpoly_inv_mul_eq_charpoly_conjSqrt (toeplitzCov K_p n)
      (toeplitzCov K_q n) hΛq_pd).1, ← Matrix.charpoly_map,
    show (whitenedCov (toeplitzCov K_p n) (toeplitzCov K_q n)).map (Complex.ofRealHom : ℝ →+* ℂ) =
      (whitenedCov (toeplitzCov K_p n) (toeplitzCov K_q n)).map Complex.ofReal from rfl,
    roots_charpoly_ofReal_map_of_splits hW_herm.splits_charpoly,
    hW_herm.roots_charpoly_eq_eigenvalues, Multiset.map_map]; rfl

/-- Joint Szegő limit (`appDC`): for `F` continuous on `[m_p / M_q, M_p / m_q]`, the normalized
average of `F` on eigenvalues of `whitenedCov (toeplitzCov K_p n) (toeplitzCov K_q n)`
converges to `∫₀¹ F(S_p(f) / S_q(f)) df`. -/
theorem tendsto_whitenedCov_eigenvalue_avg {K_p K_q : ℤ → ℝ}
    (hKp_sum : Summable fun j : ℕ ↦ |K_p j|) (hKp_even : ∀ d : ℤ, K_p (-d) = K_p d)
    (hKq_sum : Summable fun j : ℕ ↦ |K_q j|) (hKq_even : ∀ d : ℤ, K_q (-d) = K_q d)
    {m_p M_p m_q M_q : ℝ} (hmp : 0 < m_p) (hmq : 0 < m_q)
    (hSp : ∀ f : ℝ, m_p ≤ spectralDensity K_p f ∧ spectralDensity K_p f ≤ M_p)
    (hSq : ∀ f : ℝ, m_q ≤ spectralDensity K_q f ∧ spectralDensity K_q f ≤ M_q)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc (m_p / M_q) (M_p / m_q))) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, F ((Matrix.isHermitian_iff_isSymm.mpr
        (isSymm_whitenedCov (isSymm_toeplitzCov hKp_even n)
          (Λq := toeplitzCov K_q n))).eigenvalues i))
      Filter.atTop
      (𝓝 (∫ f in (0 : ℝ)..1, F (spectralDensity K_p f / spectralDensity K_q f))) := by
  have hMp_nn : 0 ≤ M_p := hmp.le.trans ((hSp 0).1.trans (hSp 0).2)
  have hab : m_p / M_q ≤ M_p / m_q :=
    div_le_div₀ hMp_nn ((hSp 0).1.trans (hSp 0).2) hmq ((hSq 0).1.trans (hSq 0).2)
  obtain ⟨g, hg_cont, hg_eq⟩ := exists_continuous_clamp_eq hab hF
  have hcirc_lim : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ r : Fin n,
      g (circulantEigenvalue K_p n r / circulantEigenvalue K_q n r)) Filter.atTop
      (𝓝 (∫ f in (0 : ℝ)..1, g (spectralDensity K_p f / spectralDensity K_q f))) := by
    have hadd := (tendsto_comp_uniform_ratio_zero hKp_sum hKp_even hKq_sum hKq_even hmq
      (fun f ↦ (hSq f).1) hg_cont).add ((tendsto_riemannSum_zero_one (hg_cont.comp
        ((continuous_spectralDensity hKp_sum hKp_even).div
          (continuous_spectralDensity hKq_sum hKq_even)
          fun f ↦ (hmq.trans_le (hSq f).1).ne')).continuousOn).congr fun n ↦ by
        simp only [Function.comp_apply, Pi.div_apply]
        rw [← Fin.sum_univ_eq_sum_range (fun k ↦
          g (spectralDensity K_p ((k : ℝ) / n) / spectralDensity K_q ((k : ℝ) / n))) n])
    rw [zero_add] at hadd; refine hadd.congr fun n ↦ ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun r _ ↦ by ring)
  have hqt_bi := eventually_isUnit_circulantCov_and_inv_bound hKq_sum hKq_even hmq hSq
  have hequiv_prod : AsympEquivReal (fun n ↦ (toeplitzCov K_q n)⁻¹ * toeplitzCov K_p n)
      (fun n ↦ (circulantCov K_q n)⁻¹ * circulantCov K_p n) :=
    ((asympEquivReal_toeplitzCov_circulantCov hKq_sum hKq_even).inv_eventually
      (Filter.Eventually.of_forall fun n ↦ (posDef_toeplitzCov hKq_sum hKq_even hmq hSq n).isUnit)
      hqt_bi.1 ⟨m_q⁻¹, Filter.Eventually.of_forall fun n ↦
        l2_opNorm_inv_toeplitzCov_le hKq_sum hKq_even hmq hSq n⟩
      ⟨(m_q / 2)⁻¹, hqt_bi.2.mono fun n hn ↦ by rwa [matL2Norm_ofReal_map] at hn⟩).mul
      (asympEquivReal_toeplitzCov_circulantCov hKp_sum hKp_even)
  let lo := min (m_p / M_q) ((m_p / 2) / (M_q + m_q / 2))
  let hi := max (M_p / m_q) ((M_p + m_p / 2) / (m_q / 2))
  have hA_spec : ∀ᶠ n in Filter.atTop,
      ∀ z ∈ (((toeplitzCov K_q n)⁻¹ * toeplitzCov K_p n).map Complex.ofReal).charpoly.roots,
        z.im = 0 ∧ z.re ∈ Set.Icc lo hi := Filter.Eventually.of_forall fun n z hz ↦ by
    rw [whitenedCov_charpoly_roots hKp_even (posDef_toeplitzCov hKq_sum hKq_even hmq hSq n),
      Multiset.mem_map] at hz; obtain ⟨i, _, rfl⟩ := hz
    have hb := eigenvalues_whitenedCov_mem_Icc hKp_sum hKp_even hKq_sum hKq_even hmp hmq
      hSp hSq n i
    exact ⟨Complex.ofReal_im _, ⟨(min_le_left _ _).trans hb.1, hb.2.trans (le_max_left _ _)⟩⟩
  have heig_p := eventually_circulantEigenvalue_mem_Icc hKp_sum hKp_even hmp hSp
  have heig_q := eventually_circulantEigenvalue_mem_Icc hKq_sum hKq_even hmq hSq
  have hB_eq : ∀ᶠ n in Filter.atTop,
      (((circulantCov K_q n)⁻¹ * circulantCov K_p n).map Complex.ofReal).charpoly.roots =
        Finset.univ.val.map fun r ↦
          ((circulantEigenvalue K_p n r / circulantEigenvalue K_q n r : ℝ) : ℂ) := by
    filter_upwards [heig_p, heig_q, Filter.eventually_ge_atTop 1] with n _ hq hn1
    have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn1⟩
    rw [show ((circulantCov K_q n)⁻¹ * circulantCov K_p n).map Complex.ofReal =
        ((circulantCov K_q n)⁻¹).map Complex.ofReal * (circulantCov K_p n).map Complex.ofReal from
        Matrix.map_mul (f := Complex.ofRealHom),
      (circulantCov_isUnit_and_inv_map_diag fun r ↦ by linarith [(hq r).1]).2,
      ofReal_map_circulantCov_eq_dftMatrix_mul_diagonal]
    rw [show (Matrix.dftMatrix n * Matrix.diagonal (fun r ↦ (circulantEigenvalue K_q n r : ℂ)⁻¹) *
        (Matrix.dftMatrix n)ᴴ) * (Matrix.dftMatrix n * Matrix.diagonal (fun r ↦
          (circulantEigenvalue K_p n r : ℂ)) * (Matrix.dftMatrix n)ᴴ) =
        Matrix.dftMatrix n * Matrix.diagonal (fun r ↦
          ((circulantEigenvalue K_p n r / circulantEigenvalue K_q n r : ℝ) : ℂ)) *
          (Matrix.dftMatrix n)ᴴ from by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Matrix.dftMatrix n)ᴴ, Matrix.dftMatrix_conjTranspose_mul_self,
        Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
      congr 2; ext r; simp [div_eq_mul_inv, mul_comm]]
    exact roots_charpoly_dft_diagonal
      (fun r ↦ circulantEigenvalue K_p n r / circulantEigenvalue K_q n r)
  have hB_spec : ∀ᶠ n in Filter.atTop,
      ∀ z ∈ (((circulantCov K_q n)⁻¹ * circulantCov K_p n).map Complex.ofReal).charpoly.roots,
        z.im = 0 ∧ z.re ∈ Set.Icc lo hi := by
    filter_upwards [hB_eq, heig_p, heig_q] with n hBeq hp hq z hz
    rw [hBeq, Multiset.mem_map] at hz; obtain ⟨r, _, rfl⟩ := hz
    have hp_r := hp r; have hq_r := hq r
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact ⟨(min_le_right _ _).trans
      (div_le_div₀ (by linarith [hp_r.1]) hp_r.1 (by linarith [hq_r.1]) hq_r.2),
      (div_le_div₀ (by linarith [hp_r.1]) hp_r.2 (by linarith) hq_r.1).trans (le_max_right _ _)⟩⟩
  have htot := (tendsto_sub_eigenvalue_avg_zero_of_asympEquiv_eventually hequiv_prod
    hA_spec hB_spec hg_cont.continuousOn).add hcirc_lim
  rw [zero_add, show ∫ f in (0 : ℝ)..1, g (spectralDensity K_p f / spectralDensity K_q f) =
      ∫ f in (0 : ℝ)..1, F (spectralDensity K_p f / spectralDensity K_q f) from
      intervalIntegral.integral_congr fun f _ ↦ hg_eq _
        ⟨div_le_div₀ (hmp.le.trans (hSp f).1) (hSp f).1 (hmq.trans_le (hSq f).1) (hSq f).2,
          div_le_div₀ hMp_nn (hSp f).2 hmq (hSq f).1⟩] at htot
  refine htot.congr' ?_
  filter_upwards [hB_eq] with n hBeq
  rw [show ((((toeplitzCov K_q n)⁻¹ * toeplitzCov K_p n).map Complex.ofReal).charpoly.roots.map
      fun z ↦ g z.re).sum = ∑ i : Fin n, F ((Matrix.isHermitian_iff_isSymm.mpr (isSymm_whitenedCov
        (isSymm_toeplitzCov hKp_even n) (Λq := toeplitzCov K_q n))).eigenvalues i) from by
      rw [whitenedCov_charpoly_roots hKp_even (posDef_toeplitzCov hKq_sum hKq_even hmq hSq n),
        Multiset.map_map]; simp only [Function.comp_def, Complex.ofReal_re]
      exact Finset.sum_congr rfl fun i _ ↦ hg_eq _
        (eigenvalues_whitenedCov_mem_Icc hKp_sum hKp_even hKq_sum hKq_even hmp hmq hSp hSq n i),
    show ((((circulantCov K_q n)⁻¹ * circulantCov K_p n).map Complex.ofReal).charpoly.roots.map
      fun z ↦ g z.re).sum = ∑ r : Fin n,
        g (circulantEigenvalue K_p n r / circulantEigenvalue K_q n r) from by
      rw [hBeq, Multiset.map_map]; rfl]; ring

/-- Appendix B-B (`appDC`, `eq:KLGeneral`): normalized KL divergence between `N(0, Λ_{p,n})`
and `N(0, Λ_{q,n})`. -/
theorem tendsto_inv_mul_klDiv_toeplitz_toeplitz {K_p K_q : ℤ → ℝ}
    (hKp_sum : Summable fun j : ℕ ↦ |K_p j|) (hKp_even : ∀ d : ℤ, K_p (-d) = K_p d)
    (hKq_sum : Summable fun j : ℕ ↦ |K_q j|) (hKq_even : ∀ d : ℤ, K_q (-d) = K_q d)
    {m_p M_p m_q M_q : ℝ} (hmp : 0 < m_p) (hmq : 0 < m_q)
    (hSp : ∀ f : ℝ, m_p ≤ spectralDensity K_p f ∧ spectralDensity K_p f ≤ M_p)
    (hSq : ∀ f : ℝ, m_q ≤ spectralDensity K_q f ∧ spectralDensity K_q f ≤ M_q) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        (klDiv (multivariateGaussian 0 (toeplitzCov K_p n))
          (multivariateGaussian 0 (toeplitzCov K_q n))).toReal)
      Filter.atTop (𝓝 (2⁻¹ * ∫ f in (0 : ℝ)..1, (spectralDensity K_p f / spectralDensity K_q f -
        Real.log (spectralDensity K_p f / spectralDensity K_q f) - 1))) := by
  have htr := tendsto_whitenedCov_eigenvalue_avg hKp_sum hKp_even hKq_sum hKq_even hmp hmq
    hSp hSq continuousOn_id; simp only [id_eq] at htr
  have hlp := tendsto_toeplitzCov_eigenvalue_avg hKp_sum hKp_even hSp
    (Real.continuousOn_log.mono fun x (hx : x ∈ Set.Icc m_p M_p) ↦ (hmp.trans_le hx.1).ne')
  have hlq := tendsto_toeplitzCov_eigenvalue_avg hKq_sum hKq_even hSq
    (Real.continuousOn_log.mono fun x (hx : x ∈ Set.Icc m_q M_q) ↦ (hmq.trans_le hx.1).ne')
  have hcomb :=
    (((hlq.sub hlp).sub (tendsto_const_nhds (x := (1 : ℝ)))).add htr).const_mul (2⁻¹ : ℝ)
  have hSpc := continuous_spectralDensity hKp_sum hKp_even
  have hSqc := continuous_spectralDensity hKq_sum hKq_even
  have hdivc : Continuous fun f ↦ spectralDensity K_p f / spectralDensity K_q f :=
    hSpc.div hSqc fun f ↦ (hmq.trans_le (hSq f).1).ne'
  have hint_log {H : ℝ → ℝ} (hHc : Continuous H) (hH0 : ∀ f, H f ≠ 0) :
      IntervalIntegrable (fun f ↦ Real.log (H f)) MeasureTheory.volume 0 1 :=
    (Real.continuousOn_log.comp hHc.continuousOn fun f _ ↦ hH0 f).intervalIntegrable
  have hint_lr := hint_log hdivc fun f ↦
    div_ne_zero (hmp.trans_le (hSp f).1).ne' (hmq.trans_le (hSq f).1).ne'
  rw [show 2⁻¹ * ((∫ f in (0 : ℝ)..1, Real.log (spectralDensity K_q f)) -
      (∫ f in (0 : ℝ)..1, Real.log (spectralDensity K_p f)) - 1 +
      (∫ f in (0 : ℝ)..1, spectralDensity K_p f / spectralDensity K_q f)) =
      2⁻¹ * ∫ f in (0 : ℝ)..1, (spectralDensity K_p f / spectralDensity K_q f -
        Real.log (spectralDensity K_p f / spectralDensity K_q f) - 1) from by
      congr 1; rw [intervalIntegral.integral_sub
        ((hdivc.intervalIntegrable 0 1).sub hint_lr) intervalIntegrable_const,
        intervalIntegral.integral_sub (hdivc.intervalIntegrable 0 1) hint_lr,
        intervalIntegral.integral_const, sub_zero, one_smul,
        show ∫ f in (0 : ℝ)..1, Real.log (spectralDensity K_p f / spectralDensity K_q f) =
          ∫ f in (0 : ℝ)..1, (Real.log (spectralDensity K_p f) -
            Real.log (spectralDensity K_q f)) from intervalIntegral.integral_congr fun f _ ↦
            Real.log_div (hmp.trans_le (hSp f).1).ne' (hmq.trans_le (hSq f).1).ne',
        intervalIntegral.integral_sub (hint_log hSpc fun f ↦ (hmp.trans_le (hSp f).1).ne')
          (hint_log hSqc fun f ↦ (hmq.trans_le (hSq f).1).ne')]; ring] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
  have hΛp_pd := posDef_toeplitzCov hKp_sum hKp_even hmp hSp n
  have hΛq_pd := posDef_toeplitzCov hKq_sum hKq_even hmq hSq n
  have hHp := isHermitian_toeplitzCov hKp_even n; have hHq := isHermitian_toeplitzCov hKq_even n
  have hW_herm := Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_whitenedCov (isSymm_toeplitzCov hKp_even n) (Λq := toeplitzCov K_q n))
  have htr_eq : ((toeplitzCov K_q n)⁻¹ * toeplitzCov K_p n).trace =
      ∑ i : Fin n, hW_herm.eigenvalues i := by
    have htr_w := hW_herm.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at htr_w
    rw [← htr_w, whitenedCov_def, Matrix.trace_mul_comm ((CFC.sqrt _)⁻¹ * _), ← Matrix.mul_assoc,
      show (CFC.sqrt (toeplitzCov K_q n))⁻¹ * (CFC.sqrt (toeplitzCov K_q n))⁻¹ =
        (toeplitzCov K_q n)⁻¹ from by
        conv_rhs => rw [← CFC.sqrt_mul_sqrt_self _ hΛq_pd.posSemidef.nonneg, Matrix.mul_inv_rev]]
  have hlog_eq : Real.log ((toeplitzCov K_q n).det / (toeplitzCov K_p n).det) =
      (∑ i : Fin n, Real.log (hHq.eigenvalues i)) -
        ∑ i : Fin n, Real.log (hHp.eigenvalues i) := by
    rw [Real.log_div hΛq_pd.det_pos.ne' hΛp_pd.det_pos.ne', hHq.det_eq_prod_eigenvalues,
      hHp.det_eq_prod_eigenvalues]; simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [Real.log_prod fun i _ ↦ (hmq.trans_le
        (eigenvalues_toeplitzCov_mem_Icc hKq_sum hKq_even hSq n i).1).ne',
      Real.log_prod fun i _ ↦ (hmp.trans_le
        (eigenvalues_toeplitzCov_mem_Icc hKp_sum hKp_even hSp n i).1).ne']
  rw [toReal_klDiv_multivariateGaussian_same_mean 0 hΛp_pd hΛq_pd, Fintype.card_fin, htr_eq,
    hlog_eq]; have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hn0]

/-- Spectral variance limit `B_n² / n → ∫₀¹ (S_p(f) / S_q(f) - 1)² df` (`eq:bnsim`). -/
theorem tendsto_inv_mul_sum_sq_sub_one_whitened {K_p K_q : ℤ → ℝ}
    (hKp_sum : Summable fun j : ℕ ↦ |K_p j|) (hKp_even : ∀ d : ℤ, K_p (-d) = K_p d)
    (hKq_sum : Summable fun j : ℕ ↦ |K_q j|) (hKq_even : ∀ d : ℤ, K_q (-d) = K_q d)
    {m_p M_p m_q M_q : ℝ} (hmp : 0 < m_p) (hmq : 0 < m_q)
    (hSp : ∀ f : ℝ, m_p ≤ spectralDensity K_p f ∧ spectralDensity K_p f ≤ M_p)
    (hSq : ∀ f : ℝ, m_q ≤ spectralDensity K_q f ∧ spectralDensity K_q f ≤ M_q) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        ((Matrix.isHermitian_iff_isSymm.mpr (isSymm_whitenedCov (isSymm_toeplitzCov hKp_even n)
          (Λq := toeplitzCov K_q n))).eigenvalues i - 1) ^ 2)
      Filter.atTop (𝓝 (∫ f in (0 : ℝ)..1,
        (spectralDensity K_p f / spectralDensity K_q f - 1) ^ 2)) :=
  tendsto_whitenedCov_eigenvalue_avg hKp_sum hKp_even hKq_sum hKq_even hmp hmq hSp hSq
    ((continuous_id.sub continuous_const).pow 2).continuousOn

/-- Asymptotic spectral standard deviation limit `B_n / √n → √(∫₀¹ (S_p(f) / S_q(f) - 1)² df)`
(`eq:bnsim`). -/
theorem tendsto_sqrt_inv_mul_sum_sq_sub_one_whitened {K_p K_q : ℤ → ℝ}
    (hKp_sum : Summable fun j : ℕ ↦ |K_p j|) (hKp_even : ∀ d : ℤ, K_p (-d) = K_p d)
    (hKq_sum : Summable fun j : ℕ ↦ |K_q j|) (hKq_even : ∀ d : ℤ, K_q (-d) = K_q d)
    {m_p M_p m_q M_q : ℝ} (hmp : 0 < m_p) (hmq : 0 < m_q)
    (hSp : ∀ f : ℝ, m_p ≤ spectralDensity K_p f ∧ spectralDensity K_p f ≤ M_p)
    (hSq : ∀ f : ℝ, m_q ≤ spectralDensity K_q f ∧ spectralDensity K_q f ≤ M_q) :
    Filter.Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n,
        ((Matrix.isHermitian_iff_isSymm.mpr (isSymm_whitenedCov (isSymm_toeplitzCov hKp_even n)
          (Λq := toeplitzCov K_q n))).eigenvalues i - 1) ^ 2))
      Filter.atTop (𝓝 (Real.sqrt (∫ f in (0 : ℝ)..1,
        (spectralDensity K_p f / spectralDensity K_q f - 1) ^ 2))) :=
  (tendsto_inv_mul_sum_sq_sub_one_whitened hKp_sum hKp_even hKq_sum hKq_even hmp hmq hSp hSq).sqrt

section StationaryBridge
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : MeasureTheory.Measure Ω}

/-- Stationary-process Szegő limit: eigenvalue averages for `toeplitzCov (autocovariance X μ) n`
converge to `∫₀¹ F(S_X(f)) df`. -/
theorem tendsto_toeplitzCov_autocovariance_eigenvalue_avg {X : ℤ → Ω → ℝ}
    (hX : IsWeaklyStationary X μ) (hsum : Summable fun j : ℕ ↦ |autocovariance X μ j|)
    {m M : ℝ} (hS : ∀ f : ℝ, m ≤ spectralDensity (autocovariance X μ) f ∧
      spectralDensity (autocovariance X μ) f ≤ M)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc m M)) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        F ((isHermitian_toeplitzCov hX.autocovariance_neg n).eigenvalues i))
      Filter.atTop (𝓝 (∫ f in (0 : ℝ)..1, F (spectralDensity (autocovariance X μ) f))) :=
  tendsto_toeplitzCov_eigenvalue_avg hsum hX.autocovariance_neg hS hF

/-- Stationary-process normalized Gaussian KL divergence limit for two weakly stationary
processes `X_p, X_q` with bounded positive spectra. -/
theorem tendsto_inv_mul_klDiv_autocovariance_toeplitz {X_p X_q : ℤ → Ω → ℝ}
    (hXp : IsWeaklyStationary X_p μ) (hXq : IsWeaklyStationary X_q μ)
    (hsum_p : Summable fun j : ℕ ↦ |autocovariance X_p μ j|)
    (hsum_q : Summable fun j : ℕ ↦ |autocovariance X_q μ j|)
    {m_p M_p m_q M_q : ℝ} (hmp : 0 < m_p) (hmq : 0 < m_q)
    (hSp : ∀ f : ℝ, m_p ≤ spectralDensity (autocovariance X_p μ) f ∧
      spectralDensity (autocovariance X_p μ) f ≤ M_p)
    (hSq : ∀ f : ℝ, m_q ≤ spectralDensity (autocovariance X_q μ) f ∧
      spectralDensity (autocovariance X_q μ) f ≤ M_q) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        (klDiv (multivariateGaussian 0 (toeplitzCov (autocovariance X_p μ) n))
          (multivariateGaussian 0 (toeplitzCov (autocovariance X_q μ) n))).toReal)
      Filter.atTop (𝓝 (2⁻¹ * ∫ f in (0 : ℝ)..1,
        (spectralDensity (autocovariance X_p μ) f / spectralDensity (autocovariance X_q μ) f -
          Real.log (spectralDensity (autocovariance X_p μ) f /
            spectralDensity (autocovariance X_q μ) f) - 1))) :=
  tendsto_inv_mul_klDiv_toeplitz_toeplitz hsum_p hXp.autocovariance_neg hsum_q
    hXq.autocovariance_neg hmp hmq hSp hSq
end StationaryBridge
end GaussianKLAsymptotics
end Papers.arxiv_2501_12066
end
