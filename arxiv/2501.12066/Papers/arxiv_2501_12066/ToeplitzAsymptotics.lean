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

public import PaperLib.Analysis.Toeplitz.Basic
public import PaperLib.LinearAlgebra.Matrix.CirculantDFT
public import Papers.arxiv_2501_12066.AsympEquivMatrices

import PaperLib.Analysis.Matrix.OperatorNormSchur
import PaperLib.Probability.BorelCantelli.Conditional
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Toeplitz Covariance Asymptotics (`Λ_n ~ ΛHat_n ~ ΛTilde_n`)

Formalizes Appendix A-B (`appCovM`) of Fahs, Abou Faycal, and Issa (`arXiv:2501.12066v2`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
- `spectralDensity`, `spectralDensity_bounds_of_pos`, `approxSpectrumIdx`, `approxSpectrum`, and
  uniform convergence `tendstoUniformly_approxSpectrum`.
- `toeplitzCov`, `truncToeplitzCov`, and `circulantCov` with symmetry and Hermitian properties.
- `parseval_trigPoly`, `dotProduct_toeplitzCov_eq_integral_spectralDensity`, `posDef_toeplitzCov`,
  and `eigenvalues_toeplitzCov_mem_Icc`.
- `l2_opNorm_toeplitzCov_le`, `l2_opNorm_inv_toeplitzCov_le`, `matL2Norm_*_le`, and
  `asympEquivReal_toeplitzCov_circulantCov`.

## Source correspondence
- `appCovM` in Appendix A-B (`ISIT_arxiv.tex` L1506–1663).
-/

public section
noncomputable section
open scoped Filter Topology Matrix
namespace Papers.arxiv_2501_12066

/-! ### 1. Spectral Density, Covariance Matrices, and Rayleigh–Parseval Identity -/
section CovarianceAndRayleigh

/-- Discrete-time Fourier spectral density `S(f) = ∑' j : ℤ, K(j) cos(2πfj)` of a symmetric
absolutely summable autocovariance sequence `K : ℤ → ℝ`. -/
@[expose] noncomputable def spectralDensity (K : ℤ → ℝ) (f : ℝ) : ℝ :=
  ∑' j : ℤ, K j * Real.cos (2 * Real.pi * f * j)
/-- Definitional unfolding of `spectralDensity`. -/
theorem spectralDensity_def (K : ℤ → ℝ) (f : ℝ) :
    spectralDensity K f = ∑' j : ℤ, K j * Real.cos (2 * Real.pi * f * j) := rfl

/-- Two-sided `ℤ`-summability of `|K j|` for an even `ℕ`-summable sequence `K`. -/
lemma summable_int_abs_of_symm {K : ℤ → ℝ} (hK_sum : Summable fun j : ℕ ↦ |K j|)
    (hK_even : ∀ d : ℤ, K (-d) = K d) : Summable fun j : ℤ ↦ |K j| :=
  summable_int_iff_summable_nat_and_neg.mpr
    ⟨hK_sum, hK_sum.congr fun j ↦ by simp [hK_even (j : ℤ)]⟩

private lemma abs_mul_cos_le (a b : ℝ) : |a * Real.cos b| ≤ |a| := by
  rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

private lemma summable_spectralDensity_term {K : ℤ → ℝ}
    (hK_sum : Summable fun j : ℕ ↦ |K j|) (hK_even : ∀ d : ℤ, K (-d) = K d) (f : ℝ) :
    Summable fun j : ℤ ↦ K j * Real.cos (2 * Real.pi * f * j) :=
  (summable_int_abs_of_symm hK_sum hK_even).of_norm_bounded fun j ↦ abs_mul_cos_le (K j) _

/-- Continuity of `spectralDensity K` under evenness and absolute summability of `K`. -/
theorem continuous_spectralDensity {K : ℤ → ℝ} (hK_sum : Summable fun j : ℕ ↦ |K j|)
    (hK_even : ∀ d : ℤ, K (-d) = K d) : Continuous (spectralDensity K) :=
  continuous_tsum (fun j ↦ continuous_const.mul (Real.continuous_cos.comp (by fun_prop)))
    (summable_int_abs_of_symm hK_sum hK_even) fun j _ ↦ abs_mul_cos_le (K j) _

/-- `1`-periodicity of `spectralDensity K`. -/
theorem periodic_spectralDensity (K : ℤ → ℝ) (f : ℝ) :
    spectralDensity K (f + 1) = spectralDensity K f := by
  refine tsum_congr fun j ↦ ?_
  rw [show 2 * Real.pi * (f + 1) * (j : ℝ) = 2 * Real.pi * f * j + (j : ℤ) * (2 * Real.pi) by
    ring, Real.cos_add_int_mul_two_pi]

/-- Symmetric truncation window for the finite-order spectrum `S^{[n]}(f)`. -/
@[expose] def approxSpectrumIdx (n : ℕ) : Finset ℤ :=
  Finset.Icc (if Even n then -((n / 2 : ℕ) : ℤ) + 1 else -((n / 2 : ℕ) : ℤ)) ((n / 2 : ℕ) : ℤ)
/-- Definitional unfolding of `approxSpectrumIdx`. -/
theorem approxSpectrumIdx_def (n : ℕ) : approxSpectrumIdx n =
    Finset.Icc (if Even n then -((n / 2 : ℕ) : ℤ) + 1 else -((n / 2 : ℕ) : ℤ))
      ((n / 2 : ℕ) : ℤ) := rfl

/-- Truncated spectral sum `S^{[n]}(f)` matching the circulant eigenvalues at `f = r / n`. -/
@[expose] noncomputable def approxSpectrum (K : ℤ → ℝ) (n : ℕ) (f : ℝ) : ℝ :=
  ∑ m ∈ approxSpectrumIdx n, K m * Real.cos (2 * Real.pi * f * m)
/-- Definitional unfolding of `approxSpectrum`. -/
theorem approxSpectrum_def (K : ℤ → ℝ) (n : ℕ) (f : ℝ) :
    approxSpectrum K n f = ∑ m ∈ approxSpectrumIdx n, K m * Real.cos (2 * Real.pi * f * m) := rfl

/-- Continuity of the truncated spectrum `approxSpectrum K n`. -/
theorem continuous_approxSpectrum (K : ℤ → ℝ) (n : ℕ) : Continuous (approxSpectrum K n) :=
  continuous_finsetSum _ fun _ _ ↦ continuous_const.mul (Real.continuous_cos.comp (by fun_prop))

/-- Uniform bound `|spectralDensity K f| ≤ ∑' j : ℤ, |K j|`. -/
theorem abs_spectralDensity_le {K : ℤ → ℝ} (hK_sum : Summable fun j : ℕ ↦ |K j|)
    (hK_even : ∀ d : ℤ, K (-d) = K d) (f : ℝ) :
    |spectralDensity K f| ≤ ∑' j : ℤ, |K j| :=
  (norm_tsum_le_tsum_norm (summable_spectralDensity_term hK_sum hK_even f).norm).trans
    (Summable.tsum_le_tsum (fun j ↦ abs_mul_cos_le (K j) _)
      (summable_spectralDensity_term hK_sum hK_even f).abs
      (summable_int_abs_of_symm hK_sum hK_even))

private lemma spectralDensity_add_intCast_aux (K : ℤ → ℝ) (f : ℝ) (k : ℤ) :
    spectralDensity K (f + (k : ℝ)) = spectralDensity K f := by
  refine tsum_congr fun j ↦ ?_
  rw [show 2 * Real.pi * (f + (k : ℝ)) * (j : ℝ) =
    2 * Real.pi * f * (j : ℝ) + ((k * j : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    Real.cos_add_int_mul_two_pi]

/-- Compactness and `1`-periodicity supply uniform positive lower and upper bounds
`0 < m ≤ spectralDensity K f ≤ M` whenever `spectralDensity K` is everywhere positive. -/
theorem spectralDensity_bounds_of_pos {K : ℤ → ℝ} (hK_sum : Summable fun j : ℕ ↦ |K j|)
    (hK_even : ∀ d : ℤ, K (-d) = K d) (hK_pos : ∀ f : ℝ, 0 < spectralDensity K f) :
    ∃ m M : ℝ, 0 < m ∧ ∀ f : ℝ, m ≤ spectralDensity K f ∧ spectralDensity K f ≤ M := by
  have hcont := continuous_spectralDensity hK_sum hK_even
  obtain ⟨f₀, _, hf₀_min⟩ := isCompact_Icc.exists_isMinOn
    (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : (Set.Icc (0 : ℝ) 1).Nonempty) hcont.continuousOn
  refine ⟨spectralDensity K f₀, ∑' j : ℤ, |K j|, hK_pos f₀, fun f ↦ ?_⟩
  have hshift : spectralDensity K (Int.fract f) = spectralDensity K f := by
    have := spectralDensity_add_intCast_aux K (Int.fract f) ⌊f⌋
    rw [Int.fract_add_floor] at this
    exact this.symm
  have hlo : spectralDensity K f₀ ≤ spectralDensity K f := by
    rw [← hshift]
    exact hf₀_min ⟨Int.fract_nonneg f, (Int.fract_lt_one f).le⟩
  exact ⟨hlo, (le_abs_self _).trans (abs_spectralDensity_le hK_sum hK_even f)⟩

/-- Uniform bound `|approxSpectrum K n f| ≤ ∑' j : ℤ, |K j|`. -/
theorem abs_approxSpectrum_le {K : ℤ → ℝ} (hK_sum : Summable fun j : ℕ ↦ |K j|)
    (hK_even : ∀ d : ℤ, K (-d) = K d) (n : ℕ) (f : ℝ) :
    |approxSpectrum K n f| ≤ ∑' j : ℤ, |K j| :=
  (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun m _ ↦ abs_mul_cos_le (K m) _).trans
      ((summable_int_abs_of_symm hK_sum hK_even).sum_le_tsum _ fun _ _ ↦ abs_nonneg _))

private lemma tsum_sub_sum_finset_eq {f : ℤ → ℝ} (hf : Summable f) (s : Finset ℤ) :
    (∑' j : ℤ, f j) - ∑ j ∈ s, f j = ∑' j : ℤ, if j ∈ s then 0 else f j := by
  have h1 : (∑ j ∈ s, f j) = ∑' j : ℤ, if j ∈ s then f j else 0 := by
    rw [tsum_eq_sum (f := fun j ↦ if j ∈ s then f j else 0)
      fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj]
    exact Finset.sum_congr rfl fun j hj ↦ (ite_eq_left_iff.mpr fun h ↦ absurd hj h).symm
  rw [h1, ← hf.tsum_sub (summable_of_ne_finset_zero fun j hj ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h hj)]
  exact tsum_congr fun j ↦ by by_cases hj : j ∈ s <;> simp [hj]

/-- Uniform convergence `approxSpectrum K n → spectralDensity K` (`eq:limitSpect`). -/
theorem tendstoUniformly_approxSpectrum {K : ℤ → ℝ} (hK_sum : Summable fun j : ℕ ↦ |K j|)
    (hK_even : ∀ d : ℤ, K (-d) = K d) :
    TendstoUniformly (approxSpectrum K) (spectralDensity K) Filter.atTop := by
  have hsumZ := summable_int_abs_of_symm hK_sum hK_even
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  obtain ⟨s₀, hs₀⟩ := Metric.tendsto_atTop.mp hsumZ.hasSum ε hε
  refine Filter.eventually_atTop.mpr ⟨2 * s₀.sup Int.natAbs + 2, fun n hn f ↦ ?_⟩
  have hsub : s₀ ⊆ approxSpectrumIdx n := fun m hm ↦ by
    have hle : m.natAbs ≤ s₀.sup Int.natAbs := Finset.le_sup hm
    simp only [approxSpectrumIdx, Finset.mem_Icc]; split_ifs <;> omega
  have htail : Summable fun j : ℤ ↦ if j ∈ approxSpectrumIdx n then (0 : ℝ) else |K j| :=
    hsumZ.of_nonneg_of_le (fun j ↦ by split_ifs <;> positivity)
      (fun j ↦ by split_ifs <;> simp [abs_nonneg])
  have hnorm_le (j : ℤ) :
      ‖if j ∈ approxSpectrumIdx n then 0 else K j * Real.cos (2 * Real.pi * f * j)‖ ≤
        if j ∈ approxSpectrumIdx n then 0 else |K j| := by
    split_ifs <;> [simp; exact abs_mul_cos_le (K j) _]
  have hbound : |spectralDensity K f - approxSpectrum K n f| ≤
      ∑' j : ℤ, if j ∈ approxSpectrumIdx n then (0 : ℝ) else |K j| := by
    rw [spectralDensity_def, approxSpectrum_def,
      tsum_sub_sum_finset_eq (summable_spectralDensity_term hK_sum hK_even f)]
    exact (norm_tsum_le_tsum_norm (htail.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le)).trans
      (Summable.tsum_le_tsum hnorm_le (htail.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le)
        htail)
  have hlt := hs₀ (approxSpectrumIdx n) hsub
  rw [Real.dist_eq, abs_sub_comm, tsum_sub_sum_finset_eq hsumZ (approxSpectrumIdx n)] at hlt
  rw [Real.dist_eq]; exact hbound.trans_lt ((le_abs_self _).trans_lt hlt)

/-- `n × n` Toeplitz autocovariance matrix `Λ_n(i, j) = K(i - j)`. -/
@[expose] def toeplitzCov (K : ℤ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.toeplitz n K
/-- Definitional unfolding of `toeplitzCov`. -/
theorem toeplitzCov_def (K : ℤ → ℝ) (n : ℕ) : toeplitzCov K n = Matrix.toeplitz n K := rfl
@[simp] theorem toeplitzCov_apply (K : ℤ → ℝ) (n : ℕ) (i j : Fin n) :
    toeplitzCov K n i j = K ((i : ℤ) - j) := rfl

/-- Banded truncated Toeplitz matrix `ΛHat_n(i, j) = K(i - j)` if `|i - j| ≤ ⌊n/2⌋` else `0`. -/
@[expose] def truncToeplitzCov (K : ℤ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.toeplitz n fun d ↦ if d.natAbs ≤ n / 2 then K d else 0
/-- Definitional unfolding of `truncToeplitzCov`. -/
theorem truncToeplitzCov_def (K : ℤ → ℝ) (n : ℕ) :
    truncToeplitzCov K n = Matrix.toeplitz n fun d ↦ if d.natAbs ≤ n / 2 then K d else 0 := rfl
@[simp] theorem truncToeplitzCov_apply (K : ℤ → ℝ) (n : ℕ) (i j : Fin n) :
    truncToeplitzCov K n i j =
      if ((i : ℤ) - j).natAbs ≤ n / 2 then K ((i : ℤ) - j) else 0 := rfl

/-- Symmetric circulant covariance approximation `ΛTilde_n`, first row `k ↦ K(min k (n - k))`. -/
@[expose] def circulantCov (K : ℤ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.rowCirculant fun k : Fin n ↦ K (min k.1 (n - k.1))
/-- Definitional unfolding of `circulantCov`. -/
theorem circulantCov_def (K : ℤ → ℝ) (n : ℕ) :
    circulantCov K n = Matrix.rowCirculant fun k : Fin n ↦ K (min k.1 (n - k.1)) := rfl
@[simp] theorem circulantCov_apply (K : ℤ → ℝ) (n : ℕ) (i j : Fin n) :
    circulantCov K n i j = K (min (j - i).1 (n - (j - i).1)) := rfl

/-- Symmetry of `toeplitzCov K n` when `K` is even. -/
theorem isSymm_toeplitzCov {K : ℤ → ℝ} (hK_even : ∀ d : ℤ, K (-d) = K d) (n : ℕ) :
    (toeplitzCov K n).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, toeplitzCov_apply, ← hK_even ((i : ℤ) - j), neg_sub]
/-- Hermitian property of `toeplitzCov K n` when `K` is even. -/
theorem isHermitian_toeplitzCov {K : ℤ → ℝ} (hK_even : ∀ d : ℤ, K (-d) = K d) (n : ℕ) :
    (toeplitzCov K n).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_toeplitzCov hK_even n)

/-- Symmetry of `truncToeplitzCov K n` when `K` is even. -/
theorem isSymm_truncToeplitzCov {K : ℤ → ℝ} (hK_even : ∀ d : ℤ, K (-d) = K d) (n : ℕ) :
    (truncToeplitzCov K n).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, truncToeplitzCov_apply]
  rw [show ((j : ℤ) - i).natAbs = ((i : ℤ) - j).natAbs by omega,
    ← hK_even ((i : ℤ) - j), neg_sub]
/-- Hermitian property of `truncToeplitzCov K n` when `K` is even. -/
theorem isHermitian_truncToeplitzCov {K : ℤ → ℝ} (hK_even : ∀ d : ℤ, K (-d) = K d) (n : ℕ) :
    (truncToeplitzCov K n).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_truncToeplitzCov hK_even n)

/-- Palindromic symmetry of the first row defining `circulantCov`. -/
lemma circulantCov_firstRow_symm (K : ℤ → ℝ) (n : ℕ) (j : Fin n) :
    K (min (-j : Fin n).1 (n - (-j : Fin n).1)) = K (min j.1 (n - j.1)) := by
  have : NeZero n := j.neZero
  by_cases hj : j.1 = 0
  · obtain rfl : j = 0 := Fin.ext hj; simp
  · rw [Fin.val_neg', Nat.mod_eq_of_lt (by have := Nat.pos_of_ne_zero hj; omega)]
    congr 1; omega
/-- Symmetry of `circulantCov K n`. -/
theorem isSymm_circulantCov (K : ℤ → ℝ) (n : ℕ) : (circulantCov K n).IsSymm := by
  ext i j; have : NeZero n := i.neZero
  simp only [Matrix.transpose_apply, circulantCov_apply, ← neg_sub j i]
  exact circulantCov_firstRow_symm K n (j - i)
/-- Hermitian property of `circulantCov K n`. -/
theorem isHermitian_circulantCov (K : ℤ → ℝ) (n : ℕ) : (circulantCov K n).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_circulantCov K n)

private lemma integral_exp_two_pi_I_int (k : ℤ) :
    ∫ f in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * f) =
      if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have hc : (2 * Real.pi * Complex.I * (k : ℂ)) ≠ 0 := mul_ne_zero (mul_ne_zero
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
      (Int.cast_ne_zero.mpr hk)
    rw [integral_exp_mul_complex hc, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero,
      Complex.exp_zero, show 2 * Real.pi * Complex.I * (k : ℂ) =
        (k : ℂ) * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, sub_self, zero_div]

private lemma norm_sq_trigPoly {n : ℕ} (x : Fin n → ℝ) (f : ℝ) :
    (‖∑ r : Fin n,
        (x r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * f)‖ ^ 2 : ℂ) =
      ∑ r : Fin n, ∑ s : Fin n, (x r * x s : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((r : ℤ) - (s : ℤ) : ℤ) * f) := by
  rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
    show starRingEnd ℂ (2 * Real.pi * Complex.I * (s : ℂ) * f) =
      -2 * Real.pi * Complex.I * (s : ℂ) * f by
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]; ring]
  calc ((x r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * f)) *
        ((x s : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * f))
      = (x r * x s : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * f) *
          Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * f)) := by ring
    _ = _ := by rw [← Complex.exp_add]; congr 2; push_cast; ring

/-- Parseval identity on `[0, 1]` for trigonometric polynomials with coefficients
`x : Fin n → ℝ`. -/
theorem parseval_trigPoly {n : ℕ} (x : Fin n → ℝ) :
    ∫ f in (0 : ℝ)..1,
        ‖∑ r : Fin n,
          (x r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * f)‖ ^ 2 =
      ∑ r : Fin n, x r ^ 2 := by
  rw [← Complex.ofReal_inj, ← intervalIntegral.integral_ofReal]
  simp_rw [Complex.ofReal_pow, norm_sq_trigPoly]
  rw [intervalIntegral.integral_finsetSum fun r _ ↦
      Continuous.intervalIntegrable (by fun_prop) 0 1,
    Finset.sum_congr rfl fun r _ ↦ intervalIntegral.integral_finsetSum fun s _ ↦
      Continuous.intervalIntegrable (by fun_prop) 0 1]
  simp_rw [intervalIntegral.integral_const_mul, integral_exp_two_pi_I_int]
  push_cast; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_eq_single r (fun s _ hs ↦ by simp [show (r : ℤ) - s ≠ 0 from
    fun h ↦ hs (Fin.ext (by omega))]) (fun h ↦ absurd (Finset.mem_univ r) h)]
  simp [sq]

/-- Quadratic-form spectral representation `x ⬝ᵥ toeplitzCov K n *ᵥ x = ∫₀¹ S(f) |X(f)|² df`. -/
theorem dotProduct_toeplitzCov_eq_integral_spectralDensity {K : ℤ → ℝ}
    (hK_sum : Summable fun j : ℕ ↦ |K j|) (hK_even : ∀ d : ℤ, K (-d) = K d)
    {n : ℕ} (x : Fin n → ℝ) :
    x ⬝ᵥ toeplitzCov K n *ᵥ x = ∫ f in (0 : ℝ)..1, spectralDensity K f *
      ‖∑ r : Fin n, (x r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * f)‖ ^ 2 := by
  let P (f : ℝ) : ℝ :=
    ‖∑ r : Fin n, (x r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * f)‖ ^ 2
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 1)
  have hF_int (j : ℤ) : MeasureTheory.Integrable
      (fun f : ℝ ↦ K j * Real.cos (2 * Real.pi * f * j) * P f) μ :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hP_le (f : ℝ) : P f ≤ (∑ r : Fin n, |x r|) ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun r _ ↦ ?_)) 2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show 2 * Real.pi * Complex.I * (r : ℂ) * f =
        ((2 * Real.pi * (r : ℝ) * f : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hF_sum : Summable fun j : ℤ ↦
      ∫ f, ‖K j * Real.cos (2 * Real.pi * f * j) * P f‖ ∂μ := by
    refine ((summable_int_abs_of_symm hK_sum hK_even).mul_right
      ((∑ r : Fin n, |x r|) ^ 2)).of_nonneg_of_le
      (fun _ ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _) fun j ↦ ?_
    have hpt (f : ℝ) : ‖K j * Real.cos (2 * Real.pi * f * j) * P f‖ ≤
        |K j| * (∑ r : Fin n, |x r|) ^ 2 := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _ : 0 ≤ P f)]
      exact mul_le_mul (abs_mul_cos_le (K j) _) (hP_le f) (sq_nonneg _) (abs_nonneg _)
    exact (MeasureTheory.integral_mono (hF_int j).norm (MeasureTheory.integrable_const _) hpt
      ).trans_eq (by simp [μ, MeasureTheory.integral_const])
  rw [intervalIntegral.integral_of_le zero_le_one,
    show (fun f : ℝ ↦ spectralDensity K f * P f) =
      fun f ↦ ∑' j : ℤ, K j * Real.cos (2 * Real.pi * f * j) * P f from
      funext fun f ↦ ((summable_spectralDensity_term hK_sum hK_even f).tsum_mul_right (P f)).symm,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hterm (j : ℤ) : (∫ f, K j * Real.cos (2 * Real.pi * f * j) * P f ∂μ) =
      K j * ∑ r : Fin n, ∑ s : Fin n, if j = (s : ℤ) - r then x r * x s else 0 := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      show (fun f ↦ K j * Real.cos (2 * Real.pi * f * j) * P f) =
        fun f ↦ K j * (Real.cos (2 * Real.pi * f * j) * P f) from funext fun _ ↦ mul_assoc _ _ _,
      intervalIntegral.integral_const_mul]
    congr 1
    have hre (f : ℝ) : Real.cos (2 * Real.pi * f * j) * P f =
        Complex.reCLM (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * f) * (P f : ℂ)) := by
      rw [Complex.reCLM_apply, show 2 * Real.pi * Complex.I * (j : ℂ) * f =
        ((2 * Real.pi * f * (j : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]
    simp_rw [hre]; rw [Complex.reCLM.intervalIntegral_comp_comm
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    change (∫ f in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * f) * (P f : ℂ)).re = _
    simp_rw [P, Complex.ofReal_pow, norm_sq_trigPoly, Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum fun r _ ↦
        Continuous.intervalIntegrable (by fun_prop) 0 1,
      Finset.sum_congr rfl fun r _ ↦ intervalIntegral.integral_finsetSum fun s _ ↦
        Continuous.intervalIntegrable (by fun_prop) 0 1, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by
      rw [Complex.re_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hexp (f : ℝ) :
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * f) * ((x r * x s : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((r : ℤ) - (s : ℤ) : ℤ) * f)) =
            (x r * x s : ℂ) * Complex.exp
              (2 * Real.pi * Complex.I * ((j + ((r : ℤ) - s) : ℤ) : ℂ) * f) := by
        rw [← mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
      simp_rw [hexp, intervalIntegral.integral_const_mul, integral_exp_two_pi_I_int]
      split_ifs with hj1 hj2 <;> simp_all; omega
  simp_rw [hterm, Finset.mul_sum, show ∀ (j : ℤ) (r s : Fin n),
    K j * (if j = (s : ℤ) - r then x r * x s else 0) =
      if j = (s : ℤ) - r then K j * (x r * x s) else 0 from fun _ _ _ ↦ by split_ifs <;> ring]
  have hsum_single (r s : Fin n) :
      Summable fun j : ℤ ↦ if j = (s : ℤ) - r then K j * (x r * x s) else 0 :=
    summable_of_ne_finset_zero (s := {(s : ℤ) - r})
      fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd (by simpa using h) hj
  rw [Summable.tsum_finsetSum fun r _ ↦ summable_sum fun s _ ↦ hsum_single r s]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, toeplitzCov_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Summable.tsum_finsetSum fun s _ ↦ hsum_single r s]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [tsum_ite_eq, ← hK_even ((r : ℤ) - s), neg_sub]; ring

/-- Rayleigh quotient bounds `m ‖x‖₂² ≤ x ⬝ᵥ toeplitzCov K n *ᵥ x ≤ M ‖x‖₂²`. -/
theorem dotProduct_toeplitzCov_bounds {K : ℤ → ℝ} (hK_sum : Summable fun j : ℕ ↦ |K j|)
    (hK_even : ∀ d : ℤ, K (-d) = K d) {m M : ℝ}
    (hS : ∀ f : ℝ, m ≤ spectralDensity K f ∧ spectralDensity K f ≤ M)
    {n : ℕ} (x : Fin n → ℝ) :
    m * ∑ r : Fin n, x r ^ 2 ≤ x ⬝ᵥ toeplitzCov K n *ᵥ x ∧
      x ⬝ᵥ toeplitzCov K n *ᵥ x ≤ M * ∑ r : Fin n, x r ^ 2 := by
  let P (f : ℝ) : ℝ :=
    ‖∑ r : Fin n, (x r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * f)‖ ^ 2
  have hSP : IntervalIntegrable (fun f ↦ spectralDensity K f * P f) MeasureTheory.volume 0 1 :=
    ((continuous_spectralDensity hK_sum hK_even).mul (by fun_prop)).intervalIntegrable 0 1
  have hlo := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) 0 1) hSP
    fun f _ ↦ mul_le_mul_of_nonneg_right (hS f).1 (sq_nonneg _)
  have hhi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    hSP (Continuous.intervalIntegrable (by fun_prop) 0 1)
    fun f _ ↦ mul_le_mul_of_nonneg_right (hS f).2 (sq_nonneg _)
  dsimp only [P] at hlo hhi
  rw [intervalIntegral.integral_const_mul, parseval_trigPoly,
    ← dotProduct_toeplitzCov_eq_integral_spectralDensity hK_sum hK_even] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- Positive definiteness of `toeplitzCov K n` when `0 < m ≤ spectralDensity K f ≤ M`. -/
theorem posDef_toeplitzCov {K : ℤ → ℝ} (hK_sum : Summable fun j : ℕ ↦ |K j|)
    (hK_even : ∀ d : ℤ, K (-d) = K d) {m M : ℝ} (hm : 0 < m)
    (hS : ∀ f : ℝ, m ≤ spectralDensity K f ∧ spectralDensity K f ≤ M) (n : ℕ) :
    (toeplitzCov K n).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_toeplitzCov hK_even n) fun x hx ↦ ?_
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hx
  rw [star_trivial]
  exact (mul_pos hm (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨r, Finset.mem_univ r, sq_pos_of_ne_zero hr⟩)).trans_le
    (dotProduct_toeplitzCov_bounds hK_sum hK_even hS x).1

/-- Spectral enclosure: every eigenvalue of `toeplitzCov K n` lies in `[m, M]`. -/
theorem eigenvalues_toeplitzCov_mem_Icc {K : ℤ → ℝ} (hK_sum : Summable fun j : ℕ ↦ |K j|)
    (hK_even : ∀ d : ℤ, K (-d) = K d) {m M : ℝ}
    (hS : ∀ f : ℝ, m ≤ spectralDensity K f ∧ spectralDensity K f ≤ M)
    (n : ℕ) (i : Fin n) :
    (isHermitian_toeplitzCov hK_even n).eigenvalues i ∈ Set.Icc m M := by
  let hT := isHermitian_toeplitzCov hK_even n; let v : Fin n → ℝ := ⇑(hT.eigenvectorBasis i)
  have hv_norm : ∑ r : Fin n, v r ^ 2 = 1 := by
    have h := congrArg (· ^ 2) (hT.eigenvectorBasis.orthonormal.1 i)
    rw [one_pow, EuclideanSpace.real_norm_sq_eq] at h; simpa [v] using h
  have hv_quad : v ⬝ᵥ toeplitzCov K n *ᵥ v = hT.eigenvalues i := by
    rw [hT.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul,
      show v ⬝ᵥ v = ∑ r : Fin n, v r ^ 2 from Finset.sum_congr rfl fun _ _ ↦ (sq _).symm,
      hv_norm, mul_one]
  have hb := dotProduct_toeplitzCov_bounds hK_sum hK_even hS v
  simp only [hv_norm, mul_one, hv_quad] at hb; exact hb

section L2OperatorBounds
open scoped Matrix.Norms.L2Operator

/-- `ℓ²` operator norm bound from eigenvalue enclosure in `[m, M]` for a real Hermitian matrix. -/
lemma l2_opNorm_le_of_isHermitian_eigenvalues_mem_Icc {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {m M : ℝ} (hm : 0 ≤ m) (hM : 0 ≤ M)
    (heig : ∀ i, hA.eigenvalues i ∈ Set.Icc m M) : ‖A‖ ≤ M := by
  rw [hA.l2_opNorm_eq_norm_eigenvalues, pi_norm_le_iff_of_nonneg hM]
  exact fun i ↦ by rw [Real.norm_of_nonneg (hm.trans (heig i).1)]; exact (heig i).2

/-- `ℓ²` operator norm bound `‖A⁻¹‖ ≤ m⁻¹` from positive eigenvalue enclosure in `[m, M]`. -/
lemma l2_opNorm_inv_le_of_isHermitian_eigenvalues_mem_Icc {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {m M : ℝ} (hm : 0 < m)
    (heig : ∀ i, hA.eigenvalues i ∈ Set.Icc m M) : ‖A⁻¹‖ ≤ m⁻¹ := by
  let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  have hU_inv : A⁻¹ = U * Matrix.diagonal (fun i ↦ (hA.eigenvalues i)⁻¹) * star U := by
    refine Matrix.inv_eq_right_inv ?_
    have hspec := hA.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hspec
    nth_rewrite 1 [hspec]
    have hdiag : Matrix.diagonal (fun i ↦ hA.eigenvalues i * (hA.eigenvalues i)⁻¹) = 1 := by
      ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs <;> [exact mul_inv_cancel₀ (hm.trans_le (heig _).1).ne'; rfl]
    calc (U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U) *
          (U * Matrix.diagonal (fun i ↦ (hA.eigenvalues i)⁻¹) * star U)
        = U * (Matrix.diagonal hA.eigenvalues * (star U * U) *
            Matrix.diagonal (fun i ↦ (hA.eigenvalues i)⁻¹)) * star U := by
          simp only [Matrix.mul_assoc, RCLike.ofReal_real_eq_id, Function.id_comp]
      _ = U * (Matrix.diagonal hA.eigenvalues *
            Matrix.diagonal (fun i ↦ (hA.eigenvalues i)⁻¹)) * star U := by
          rw [show star U * U = 1 from Unitary.coe_star_mul_self _, Matrix.mul_one]
      _ = 1 := by
          rw [Matrix.diagonal_mul_diagonal, hdiag, Matrix.mul_one,
            show U * star U = 1 from Unitary.coe_mul_star_self _]
  rw [hU_inv, show star U = (↑(star hA.eigenvectorUnitary) : Matrix (Fin n) (Fin n) ℝ) from rfl,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal,
    pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hm.le)]
  intro i; rw [Real.norm_of_nonneg (inv_nonneg.mpr (hm.trans_le (heig i).1).le)]
  exact inv_anti₀ hm (heig i).1

/-- Spectral upper bound on `‖toeplitzCov K n‖`. -/
theorem l2_opNorm_toeplitzCov_le {K : ℤ → ℝ} (hK_sum : Summable fun j : ℕ ↦ |K j|)
    (hK_even : ∀ d : ℤ, K (-d) = K d) {m M : ℝ} (hm : 0 ≤ m)
    (hS : ∀ f : ℝ, m ≤ spectralDensity K f ∧ spectralDensity K f ≤ M) (n : ℕ) :
    ‖toeplitzCov K n‖ ≤ M :=
  l2_opNorm_le_of_isHermitian_eigenvalues_mem_Icc (isHermitian_toeplitzCov hK_even n) hm
    (hm.trans ((hS 0).1.trans (hS 0).2)) (eigenvalues_toeplitzCov_mem_Icc hK_sum hK_even hS n)

/-- Spectral upper bound on `‖(toeplitzCov K n)⁻¹‖`. -/
theorem l2_opNorm_inv_toeplitzCov_le {K : ℤ → ℝ} (hK_sum : Summable fun j : ℕ ↦ |K j|)
    (hK_even : ∀ d : ℤ, K (-d) = K d) {m M : ℝ} (hm : 0 < m)
    (hS : ∀ f : ℝ, m ≤ spectralDensity K f ∧ spectralDensity K f ≤ M) (n : ℕ) :
    ‖(toeplitzCov K n)⁻¹‖ ≤ m⁻¹ :=
  l2_opNorm_inv_le_of_isHermitian_eigenvalues_mem_Icc (isHermitian_toeplitzCov hK_even n) hm
    (eigenvalues_toeplitzCov_mem_Icc hK_sum hK_even hS n)
end L2OperatorBounds
end CovarianceAndRayleigh

/-! ### 2. Asymptotic Equivalence `Λ_n ~ ΛHat_n ~ ΛTilde_n` (`appCovM`) -/
section CovAsympEquiv

private lemma sum_filter_abs_K_le {n : ℕ} {K : ℤ → ℝ} (hK_sum : Summable fun j : ℕ ↦ |K j|)
    (s : Finset (Fin n)) (g : Fin n → ℕ) (hg : Set.InjOn g s) :
    ∑ j ∈ s, |K (g j : ℤ)| ≤ ∑' d : ℕ, |K d| := by
  rw [← Finset.sum_image (f := fun d : ℕ ↦ |K d|) hg]
  exact hK_sum.sum_le_tsum _ fun _ _ ↦ abs_nonneg _

private lemma rowL1Norm_toeplitzCov_le {K : ℤ → ℝ} (hK_sum : Summable fun j : ℕ ↦ |K j|)
    (hK_even : ∀ d : ℤ, K (-d) = K d) (n : ℕ) (i : Fin n) :
    Matrix.rowL1Norm (toeplitzCov K n) i ≤ 2 * ∑' j : ℕ, |K j| := by
  rw [Matrix.rowL1Norm_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.1 ≤ i.1)]
  have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ i.1), ‖toeplitzCov K n i j‖ ≤
      ∑' d : ℕ, |K d| := by
    rw [Finset.sum_congr rfl fun j hj ↦ by
      rw [toeplitzCov_apply, show ((i : ℤ) - j) = ((i.1 - j.1 : ℕ) : ℤ) by
        have := (Finset.mem_filter.mp hj).2; omega, Real.norm_eq_abs]]
    exact sum_filter_abs_K_le hK_sum _ (fun j ↦ i.1 - j.1) fun a ha b hb hab ↦ Fin.ext <| by
      simp only [Finset.mem_coe, Finset.mem_filter] at ha hb; dsimp at hab; omega
  have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 ≤ i.1), ‖toeplitzCov K n i j‖ ≤
      ∑' d : ℕ, |K d| := by
    rw [Finset.sum_congr rfl fun j hj ↦ by
      rw [toeplitzCov_apply, show ((i : ℤ) - j) = -((j.1 - i.1 : ℕ) : ℤ) by
        have : i.1 < j.1 := by simpa using (Finset.mem_filter.mp hj).2
        omega, hK_even, Real.norm_eq_abs]]
    exact sum_filter_abs_K_le hK_sum _ (fun j ↦ j.1 - i.1) fun a ha b hb hab ↦ Fin.ext <| by
      simp only [Finset.mem_coe, Finset.mem_filter] at ha hb; dsimp at hab; omega
  linarith

private lemma rowL1Norm_truncToeplitzCov_le {K : ℤ → ℝ} (hK_sum : Summable fun j : ℕ ↦ |K j|)
    (hK_even : ∀ d : ℤ, K (-d) = K d) (n : ℕ) (i : Fin n) :
    Matrix.rowL1Norm (truncToeplitzCov K n) i ≤ 2 * ∑' j : ℕ, |K j| := by
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (rowL1Norm_toeplitzCov_le hK_sum hK_even n i)
  simp only [truncToeplitzCov_apply, toeplitzCov_apply, Real.norm_eq_abs]
  split_ifs <;> simp [abs_nonneg]

private lemma rowL1Norm_circulantCov_le {K : ℤ → ℝ} (hK_sum : Summable fun j : ℕ ↦ |K j|)
    (n : ℕ) (i : Fin n) : Matrix.rowL1Norm (circulantCov K n) i ≤ 2 * ∑' j : ℕ, |K j| := by
  have : NeZero n := i.neZero
  rw [Matrix.rowL1Norm_def, Fintype.sum_equiv (Equiv.subRight i) _
      (fun k : Fin n ↦ |K (min k.1 (n - k.1))|) fun j ↦ by simp [Real.norm_eq_abs],
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ k.1 ≤ n / 2)]
  have h1 : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 ≤ n / 2), |K (min k.1 (n - k.1))| ≤
      ∑' d : ℕ, |K d| := by
    rw [Finset.sum_congr rfl fun k hk ↦ by
      rw [min_eq_left (by have := (Finset.mem_filter.mp hk).2; omega)]]
    exact sum_filter_abs_K_le hK_sum _ Fin.val fun a _ b _ hab ↦ Fin.ext hab
  have h2 : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ k.1 ≤ n / 2),
      |K (min k.1 (n - k.1))| ≤ ∑' d : ℕ, |K d| := by
    rw [Finset.sum_congr rfl fun k hk ↦ by
      have : n / 2 < k.1 := by simpa using (Finset.mem_filter.mp hk).2
      rw [min_eq_right (by omega), show ((n : ℤ) - k.1) = ((n - k.1 : ℕ) : ℤ) by omega]]
    exact sum_filter_abs_K_le hK_sum _ (fun k ↦ n - k.1) fun a _ b _ hab ↦
      Fin.ext (by have := a.isLt; have := b.isLt; dsimp at hab; omega)
  linarith

section L2CovBounds
open scoped Matrix.Norms.L2Operator

private lemma matL2Norm_ofReal_le_of_isSymm_rowL1 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {C : ℝ} (hC : 0 ≤ C) (hrow : ∀ i, Matrix.rowL1Norm A i ≤ C) :
    matL2Norm (A.map Complex.ofReal) ≤ C := by
  rw [matL2Norm_ofReal_map]
  exact (Matrix.l2_opNorm_le_maxRowL1_of_isSymm hA).trans
    ((Matrix.maxRowL1Norm_le_iff _).mpr ⟨hC, hrow⟩)

/-- Uniform `ℓ²` operator-norm bound `‖toeplitzCov K n‖₂ ≤ 2 ∑' j : ℕ, |K j|`. -/
theorem matL2Norm_toeplitzCov_le {K : ℤ → ℝ} (hK_sum : Summable fun j : ℕ ↦ |K j|)
    (hK_even : ∀ d : ℤ, K (-d) = K d) (n : ℕ) :
    matL2Norm ((toeplitzCov K n).map Complex.ofReal) ≤ 2 * ∑' j : ℕ, |K j| :=
  matL2Norm_ofReal_le_of_isSymm_rowL1 (isSymm_toeplitzCov hK_even n) (by positivity)
    (rowL1Norm_toeplitzCov_le hK_sum hK_even n)

/-- Uniform `ℓ²` operator-norm bound `‖truncToeplitzCov K n‖₂ ≤ 2 ∑' j : ℕ, |K j|`. -/
theorem matL2Norm_truncToeplitzCov_le {K : ℤ → ℝ} (hK_sum : Summable fun j : ℕ ↦ |K j|)
    (hK_even : ∀ d : ℤ, K (-d) = K d) (n : ℕ) :
    matL2Norm ((truncToeplitzCov K n).map Complex.ofReal) ≤ 2 * ∑' j : ℕ, |K j| :=
  matL2Norm_ofReal_le_of_isSymm_rowL1 (isSymm_truncToeplitzCov hK_even n) (by positivity)
    (rowL1Norm_truncToeplitzCov_le hK_sum hK_even n)

/-- Uniform `ℓ²` operator-norm bound `‖circulantCov K n‖₂ ≤ 2 ∑' j : ℕ, |K j|`. -/
theorem matL2Norm_circulantCov_le {K : ℤ → ℝ} (hK_sum : Summable fun j : ℕ ↦ |K j|) (n : ℕ) :
    matL2Norm ((circulantCov K n).map Complex.ofReal) ≤ 2 * ∑' j : ℕ, |K j| :=
  matL2Norm_ofReal_le_of_isSymm_rowL1 (isSymm_circulantCov K n) (by positivity)
    (rowL1Norm_circulantCov_le hK_sum n)
end L2CovBounds

private lemma tendsto_inv_mul_sum_range_mul_sq_zero {K : ℤ → ℝ}
    (hK_sum : Summable fun j : ℕ ↦ |K j|) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ d ∈ Finset.range n, (d : ℝ) * K d ^ 2)
      Filter.atTop (𝓝 0) := by
  have hsq_sum : Summable fun k : ℕ ↦ K k ^ 2 := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (hK_sum.tendsto_atTop_zero.eventually (Iio_mem_nhds zero_lt_one))
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (hK_sum.add (summable_of_ne_finset_zero (s := Finset.range N)
        (f := fun k : ℕ ↦ if k < N then K k ^ 2 else 0) fun _ hk ↦ by simp_all))
    by_cases hk : k < N
    · simp only [hk, ↓reduceIte]; exact le_add_of_nonneg_left (abs_nonneg _)
    · have hlt : |K k| < 1 := hN k (not_lt.mp hk)
      exact (by rw [← sq_abs]; nlinarith [abs_nonneg (K k)] : K k ^ 2 ≤ |K k|).trans
        (le_add_of_nonneg_right (by positivity))
  let x : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) * K k ^ 2; let b : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hkron := (Real.tendsto_inv_mul_sum_range_zero_of_summable_div (b := b) (x := x)
    (by simp [b]) (fun i j hij ↦ by simp only [b]; gcongr)
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    (hsq_sum.congr fun k ↦ by
      simp [x, b, mul_div_cancel_left₀ _ (by positivity : (k : ℝ) + 1 ≠ 0)])).const_mul 2
  rw [mul_zero] at hkron
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_ hkron
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hinv : (n : ℝ)⁻¹ ≤ 2 * (b n)⁻¹ := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [b]; rw [inv_eq_one_div, inv_eq_one_div, mul_one_div,
      div_le_div_iff₀ (Nat.cast_pos.mpr hn) (by positivity)]; linarith
  calc (n : ℝ)⁻¹ * ∑ d ∈ Finset.range n, (d : ℝ) * K d ^ 2
      ≤ (n : ℝ)⁻¹ * ∑ d ∈ Finset.range n, x d := by
        gcongr with d _; simp only [x]; nlinarith [sq_nonneg (K d)]
    _ ≤ 2 * ((b n)⁻¹ * ∑ d ∈ Finset.range n, x d) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hinv
          (Finset.sum_nonneg fun _ _ ↦ by positivity)

private lemma sum_toeplitz_offdiag {n : ℕ} (g : ℕ → ℝ) (hg0 : g 0 = 0) :
    ∑ i : Fin n, ∑ j : Fin n, g ((i : ℤ) - j).natAbs =
      2 * ∑ d ∈ Finset.Ico 1 n, ((n - d : ℕ) : ℝ) * g d := by
  have hlt : ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.2.1 < p.1.1),
      g (p.1.1 - p.2.1) = ∑ d ∈ Finset.Ico 1 n, ((n - d : ℕ) : ℝ) * g d := by
    have hsig : ∑ x ∈ (Finset.Ico 1 n).sigma (fun d ↦ Finset.range (n - d)), g x.1 =
        ∑ d ∈ Finset.Ico 1 n, ((n - d : ℕ) : ℝ) * g d := by
      rw [Finset.sum_sigma]; simp [Finset.sum_const, nsmul_eq_mul]
    rw [← hsig]
    refine Finset.sum_bij (fun p _ ↦ ⟨p.1.1 - p.2.1, p.2.1⟩) (fun p hp ↦ ?_)
      (fun a ha b hb hab ↦ ?_) (fun ⟨d, j⟩ hdj ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range]; omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Prod.ext (Fin.ext (by
        have h1 : a.1.1 - a.2.1 = b.1.1 - b.2.1 := by simpa using congrArg Sigma.fst hab
        have h2 : a.2.1 = b.2.1 := by simpa using congrArg Sigma.snd hab
        omega)) (Fin.ext (by simpa using congrArg Sigma.snd hab))
    · simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hdj
      refine ⟨(⟨j + d, by omega⟩, ⟨j, by omega⟩), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : Fin n × Fin n ↦ p.2.1 < p.1.1)]
  have hdiag : ∑ p ∈ (Finset.univ.filter fun p : Fin n × Fin n ↦ ¬ p.2.1 < p.1.1).filter
      (fun p : Fin n × Fin n ↦ ¬ p.1.1 < p.2.1), g ((p.1 : ℤ) - p.2).natAbs = 0 :=
    Finset.sum_eq_zero fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [show ((p.1 : ℤ) - p.2).natAbs = 0 by omega, hg0]
  have hge : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ ¬ p.2.1 < p.1.1),
      g ((p.1 : ℤ) - p.2).natAbs =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2.1 < p.1.1), g (p.1.1 - p.2.1) := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun p : Fin n × Fin n ↦ p.1.1 < p.2.1),
      hdiag, add_zero, Finset.filter_filter]
    exact Finset.sum_bij (fun p _ ↦ p.swap)
      (fun p hp ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Prod.fst_swap, Prod.snd_swap] at hp ⊢; omega)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ ⟨p.swap, by simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Prod.fst_swap, Prod.snd_swap] at hp ⊢; omega, Prod.swap_swap p⟩)
      (fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [show ((p.1 : ℤ) - p.2).natAbs = p.2.1 - p.1.1 by omega]; rfl)
  rw [hge, Finset.sum_congr rfl (fun p hp ↦ by
      have h := (Finset.mem_filter.mp hp).2
      rw [show ((p.1 : ℤ) - p.2).natAbs = p.1.1 - p.2.1 by omega]), hlt, two_mul]

private lemma K_sub_eq_K_natAbs {K : ℤ → ℝ} (hK_even : ∀ d : ℤ, K (-d) = K d)
    {n : ℕ} (i j : Fin n) : K ((i : ℤ) - j) = K (((i : ℤ) - j).natAbs : ℤ) := by
  by_cases h0 : 0 ≤ (i : ℤ) - j <;> [congr 1; rw [← hK_even]] <;> [omega; (congr 1; omega)]

private lemma min_sub_fin_eq {n : ℕ} (i j : Fin n) :
    min ((j - i : Fin n).1 : ℤ) ((n : ℤ) - (j - i : Fin n).1) =
      ((min ((i : ℤ) - j).natAbs (n - ((i : ℤ) - j).natAbs) : ℕ) : ℤ) := by
  by_cases hij : i ≤ j
  · rw [Fin.coe_sub_iff_le.mpr hij]; omega
  · rw [Fin.coe_sub_iff_lt.mpr (lt_of_not_ge hij)]; omega

/-- Frobenius-squared bound on `toeplitzCov K n - truncToeplitzCov K n`. -/
theorem sum_sq_toeplitzCov_sub_truncToeplitzCov_le {K : ℤ → ℝ}
    (hK_even : ∀ d : ℤ, K (-d) = K d) (n : ℕ) :
    ∑ i : Fin n, ∑ j : Fin n, (toeplitzCov K n i j - truncToeplitzCov K n i j) ^ 2 ≤
      2 * ∑ d ∈ Finset.range n, (d : ℝ) * K d ^ 2 := by
  let g (d : ℕ) : ℝ := if n / 2 < d then K d ^ 2 else 0
  have heq : (∑ i : Fin n, ∑ j : Fin n, (toeplitzCov K n i j - truncToeplitzCov K n i j) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, g ((i : ℤ) - j).natAbs := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [toeplitzCov_apply, truncToeplitzCov_apply, g]
    by_cases hle : ((i : ℤ) - j).natAbs ≤ n / 2
    · simp [hle, not_lt.mpr hle]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle,
        ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_not_ge hle) h,
        sub_zero, K_sub_eq_K_natAbs hK_even i j]
  rw [heq, sum_toeplitz_offdiag g (by simp [g])]
  refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun d _ ↦ ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg
      (fun d hd ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hd).2)
      fun _ _ _ ↦ by positivity)) zero_le_two
  simp only [g]; split_ifs with hgt
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (sq_nonneg _)
  · rw [mul_zero]; positivity

/-- Frobenius-squared bound on `truncToeplitzCov K n - circulantCov K n`. -/
theorem sum_sq_truncToeplitzCov_sub_circulantCov_le {K : ℤ → ℝ}
    (hK_even : ∀ d : ℤ, K (-d) = K d) (n : ℕ) :
    ∑ i : Fin n, ∑ j : Fin n, (truncToeplitzCov K n i j - circulantCov K n i j) ^ 2 ≤
      2 * ∑ d ∈ Finset.range n, (d : ℝ) * K d ^ 2 := by
  let g (δ : ℕ) : ℝ := if n / 2 < δ then K (n - δ : ℕ) ^ 2 else 0
  have heq :
      (∑ i : Fin n, ∑ j : Fin n, (truncToeplitzCov K n i j - circulantCov K n i j) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, g ((i : ℤ) - j).natAbs := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [truncToeplitzCov_apply, circulantCov_apply, min_sub_fin_eq i j, g]
    by_cases hle : ((i : ℤ) - j).natAbs ≤ n / 2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, ite_eq_right_iff.mpr fun h ↦ absurd h
        (not_lt.mpr hle), K_sub_eq_K_natAbs hK_even i j, min_eq_left (by omega), sub_self,
        zero_pow two_ne_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle,
        ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_not_ge hle) h,
        zero_sub, neg_sq, min_eq_right (by omega)]
  rw [heq, sum_toeplitz_offdiag g (by simp [g])]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  have hfilt : ∑ δ ∈ Finset.Ico 1 n, ((n - δ : ℕ) : ℝ) * g δ =
      ∑ δ ∈ (Finset.Ico 1 n).filter (fun δ ↦ n / 2 < δ),
        ((n - δ : ℕ) : ℝ) * K (n - δ : ℕ) ^ 2 := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun δ _ ↦ by simp only [g]; split_ifs <;> simp
  rw [hfilt, ← Finset.sum_image (f := fun d : ℕ ↦ (d : ℝ) * K d ^ 2) (g := fun δ : ℕ ↦ n - δ)
    fun a ha b hb hab ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ha hb
      dsimp only at hab; omega]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun d hd ↦ by
    obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.mp hd
    simp only [Finset.mem_filter, Finset.mem_Ico] at hδ; exact Finset.mem_range.mpr (by omega))
    fun _ _ _ ↦ by positivity

private lemma asympEquivReal_of_cov_diff_sq_le {K : ℤ → ℝ}
    (hK_sum : Summable fun j : ℕ ↦ |K j|) {A B : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ n, matL2Norm ((A n).map Complex.ofReal) ≤ 2 * ∑' j : ℕ, |K j|)
    (hB : ∀ n, matL2Norm ((B n).map Complex.ofReal) ≤ 2 * ∑' j : ℕ, |K j|)
    (hdiff : ∀ n, ∑ i : Fin n, ∑ j : Fin n, (A n i j - B n i j) ^ 2 ≤
      2 * ∑ d ∈ Finset.range n, (d : ℝ) * K d ^ 2) : AsympEquivReal A B := by
  rw [AsympEquivReal_def, AsympEquiv_iff]
  refine ⟨⟨2 * ∑' j : ℕ, |K j|, hA⟩, ⟨2 * ∑' j : ℕ, |K j|, hB⟩,
    squeeze_zero (fun _ ↦ matWeakNorm_nonneg _) (fun n ↦ ?_)
      (by simpa only [mul_zero, Real.sqrt_zero] using
        ((tendsto_inv_mul_sum_range_mul_sq_zero hK_sum).const_mul 2).sqrt)⟩
  rw [show (A n).map Complex.ofReal - (B n).map Complex.ofReal =
      (A n - B n).map Complex.ofReal from by ext i j; simp, matWeakNorm_ofReal_map]
  exact Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left (hdiff n) (by positivity)).trans_eq
    (by ring))

/-- Asymptotic equivalence `Λ_n ~ ΛHat_n` (`appCovM`). -/
theorem asympEquivReal_toeplitzCov_truncToeplitzCov {K : ℤ → ℝ}
    (hK_sum : Summable fun j : ℕ ↦ |K j|) (hK_even : ∀ d : ℤ, K (-d) = K d) :
    AsympEquivReal (toeplitzCov K) (truncToeplitzCov K) :=
  asympEquivReal_of_cov_diff_sq_le hK_sum (matL2Norm_toeplitzCov_le hK_sum hK_even)
    (matL2Norm_truncToeplitzCov_le hK_sum hK_even)
    (sum_sq_toeplitzCov_sub_truncToeplitzCov_le hK_even)

/-- Asymptotic equivalence `ΛHat_n ~ ΛTilde_n` (`appCovM`). -/
theorem asympEquivReal_truncToeplitzCov_circulantCov {K : ℤ → ℝ}
    (hK_sum : Summable fun j : ℕ ↦ |K j|) (hK_even : ∀ d : ℤ, K (-d) = K d) :
    AsympEquivReal (truncToeplitzCov K) (circulantCov K) :=
  asympEquivReal_of_cov_diff_sq_le hK_sum (matL2Norm_truncToeplitzCov_le hK_sum hK_even)
    (matL2Norm_circulantCov_le hK_sum) (sum_sq_truncToeplitzCov_sub_circulantCov_le hK_even)

/-- Asymptotic equivalence `Λ_n ~ ΛTilde_n` (`appCovM`). -/
theorem asympEquivReal_toeplitzCov_circulantCov {K : ℤ → ℝ}
    (hK_sum : Summable fun j : ℕ ↦ |K j|) (hK_even : ∀ d : ℤ, K (-d) = K d) :
    AsympEquivReal (toeplitzCov K) (circulantCov K) :=
  (asympEquivReal_toeplitzCov_truncToeplitzCov hK_sum hK_even).trans
    (asympEquivReal_truncToeplitzCov_circulantCov hK_sum hK_even)
end CovAsympEquiv
end Papers.arxiv_2501_12066
end
