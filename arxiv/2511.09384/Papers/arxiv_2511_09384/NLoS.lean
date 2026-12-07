module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Bruno Clerckx, "Enabling
   Smart Radio Environments in the Frequency Domain With Movable Signals", arXiv:2511.09384
   (v2), https://arxiv.org/abs/2511.09384. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_09384.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.Trigonometric

/-!
# Frequency-Domain Smart Radio Environments in NLoS with Fixed Intelligent Surfaces

Formalization of Sections III-B and III-C of `arXiv:2511.09384v2`, covering the NLoS FIS-aided
received signal power upper bound, optimality of $\boldsymbol{\Theta} = -\mathbf{I}$ and the
co-phasing condition, optimal wavelength and frequency characterization, and limited-band coverage
analysis with cutoff angles and critical transmitter angle.

## Main declarations

- `Papers.arxiv_2511_09384.nlosOptimalPower`: NLoS power upper bound $4 P_T N^2$.
- `Papers.arxiv_2511_09384.nlosReceivedPower_le_of_l2OpNorm_le_one`: spectral-norm upper bound
  $P_R \le 4 P_T \|\mathbf{h}_R\|^2 \|\mathbf{h}_T\|^2$.
- `Papers.arxiv_2511_09384.nlosReceivedPower_neg_one_eq_optimal_iff`: co-phasing equivalence for
  $\boldsymbol{\Theta} = -\mathbf{I}$ when $N \ge 2$.
- `Papers.arxiv_2511_09384.nlosOptimalWavelength`,
  `Papers.arxiv_2511_09384.nlosOptimalFreq`: optimal wavelength and frequency maximizing NLoS
  power.
- `Papers.arxiv_2511_09384.nlosMinFreq`, `Papers.arxiv_2511_09384.nlosLowerAngle`,
  `Papers.arxiv_2511_09384.nlosUpperAngle`, `Papers.arxiv_2511_09384.nlosCritTxAngle`,
  `Papers.arxiv_2511_09384.nlosCoverageSet`, `Papers.arxiv_2511_09384.nlosCoverage`:
  limited-band NLoS coverage characterization, measure equality, symmetry, monotonicity in $W$,
  strict bound $C < \pi$, and limit $C \to \pi$ as $W \to \infty$.

## Source correspondence

- Source: `arXiv:2511.09384v2` (`main.tex`), Sections III-B and
  III-C (`\label{eq:ineq1}`, and
  unlabeled Equations (28) and (29)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_09384

open scoped Matrix

/-! ### Section III-B: NLoS Received Signal Power Upper Bound and Optimal Frequency -/

/-- Upper bound $P_R^\star = 4 P_T N^2$ on the NLoS FIS-aided received signal power. -/
noncomputable def nlosOptimalPower (P_T : ℝ) (N : ℕ) : ℝ :=
  4 * P_T * (N : ℝ) ^ 2

lemma nlosOptimalPower_def (P_T : ℝ) (N : ℕ) :
    nlosOptimalPower P_T N = 4 * P_T * (N : ℝ) ^ 2 := by
  rfl

/-- Triangle-inequality bound on NLoS received signal power:
$P_R \le P_T (\lvert\mathbf{h}_R \boldsymbol{\Theta} \mathbf{h}_T\rvert +
\lvert\mathbf{h}_R \mathbf{h}_T\rvert)^2$. -/
theorem nlosReceivedPower_le_add_sq {N : ℕ} {P_T : ℝ} (hPT : 0 ≤ P_T)
    (h_R h_T : EuclideanSpace ℂ (Fin N)) (Θ : Matrix (Fin N) (Fin N) ℂ) :
    nlosReceivedPower P_T h_R h_T Θ ≤
      P_T * (‖∑ i : Fin N, ∑ j : Fin N, h_R.ofLp i * Θ i j * h_T.ofLp j‖ +
        ‖rowColInner h_R h_T‖) ^ 2 := by
  rw [nlosReceivedPower_def, nlosChannel_def]
  refine mul_le_mul_of_nonneg_left ?_ hPT
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_sub_le _ _)

/-- Submultiplicative spectral-norm and Cauchy-Schwarz bound on the bilinear form:
$\lvert\mathbf{h}_R \boldsymbol{\Theta} \mathbf{h}_T\rvert \le
\|\mathbf{h}_R\| \|\boldsymbol{\Theta}\| \|\mathbf{h}_T\|$. -/
theorem norm_bilinear_le_l2OpNorm {N : ℕ} (h_R h_T : EuclideanSpace ℂ (Fin N))
    (Θ : Matrix (Fin N) (Fin N) ℂ) :
    ‖∑ i : Fin N, ∑ j : Fin N, h_R.ofLp i * Θ i j * h_T.ofLp j‖ ≤
      ‖h_R‖ * Matrix.l2OpNorm Θ * ‖h_T‖ := by
  have hsum :
      (∑ i : Fin N, ∑ j : Fin N, h_R.ofLp i * Θ i j * h_T.ofLp j) =
        rowColInner h_R (Matrix.toEuclideanRectCLM Θ h_T) := by
    rw [rowColInner_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hentry :
        (Matrix.toEuclideanRectCLM Θ h_T).ofLp i = ∑ j : Fin N, Θ i j * h_T.ofLp j := by
      change (Θ *ᵥ h_T.ofLp) i = ∑ j : Fin N, Θ i j * h_T.ofLp j
      simp [Matrix.mulVec, dotProduct]
    rw [hentry, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum]
  calc
    ‖rowColInner h_R (Matrix.toEuclideanRectCLM Θ h_T)‖
      ≤ ‖h_R‖ * ‖Matrix.toEuclideanRectCLM Θ h_T‖ := norm_rowColInner_le h_R _
    _ ≤ ‖h_R‖ * (‖Matrix.toEuclideanRectCLM Θ‖ * ‖h_T‖) :=
        mul_le_mul_of_nonneg_left ((Matrix.toEuclideanRectCLM Θ).le_opNorm h_T) (norm_nonneg _)
    _ = ‖h_R‖ * Matrix.l2OpNorm Θ * ‖h_T‖ := by
        rw [← Matrix.l2OpNorm_def, mul_assoc]

/-- Combined spectral-norm and Cauchy-Schwarz bound:
$P_R \le P_T (\|\mathbf{h}_R\| \|\boldsymbol{\Theta}\| \|\mathbf{h}_T\| +
\|\mathbf{h}_R\| \|\mathbf{h}_T\|)^2$. -/
theorem nlosReceivedPower_le_norm_mul_l2OpNorm {N : ℕ} {P_T : ℝ} (hPT : 0 ≤ P_T)
    (h_R h_T : EuclideanSpace ℂ (Fin N)) (Θ : Matrix (Fin N) (Fin N) ℂ) :
    nlosReceivedPower P_T h_R h_T Θ ≤
      P_T * (‖h_R‖ * Matrix.l2OpNorm Θ * ‖h_T‖ + ‖h_R‖ * ‖h_T‖) ^ 2 := by
  refine (nlosReceivedPower_le_add_sq hPT h_R h_T Θ).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hPT
  have h1 : 0 ≤ ‖∑ i : Fin N, ∑ j : Fin N, h_R.ofLp i * Θ i j * h_T.ofLp j‖ +
      ‖rowColInner h_R h_T‖ := by positivity
  have h2 : 0 ≤ ‖h_R‖ * Matrix.l2OpNorm Θ * ‖h_T‖ + ‖h_R‖ * ‖h_T‖ :=
    add_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (Matrix.l2OpNorm_nonneg Θ))
      (norm_nonneg _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  exact (sq_le_sq₀ h1 h2).mpr
    (add_le_add (norm_bilinear_le_l2OpNorm h_R h_T Θ) (norm_rowColInner_le h_R h_T))

/-- Power upper bound for any contractive matrix $\|\boldsymbol{\Theta}\| \le 1$:
$P_R \le 4 P_T \|\mathbf{h}_R\|^2 \|\mathbf{h}_T\|^2$. -/
theorem nlosReceivedPower_le_of_l2OpNorm_le_one {N : ℕ} {P_T : ℝ} (hPT : 0 ≤ P_T)
    (h_R h_T : EuclideanSpace ℂ (Fin N)) {Θ : Matrix (Fin N) (Fin N) ℂ}
    (hΘ : Matrix.l2OpNorm Θ ≤ 1) :
    nlosReceivedPower P_T h_R h_T Θ ≤ 4 * P_T * ‖h_R‖ ^ 2 * ‖h_T‖ ^ 2 := by
  refine (nlosReceivedPower_le_norm_mul_l2OpNorm hPT h_R h_T Θ).trans ?_
  have hbound :
      ‖h_R‖ * Matrix.l2OpNorm Θ * ‖h_T‖ + ‖h_R‖ * ‖h_T‖ ≤
        2 * ‖h_R‖ * ‖h_T‖ := by
    have hmul : ‖h_R‖ * Matrix.l2OpNorm Θ * ‖h_T‖ ≤ ‖h_R‖ * 1 * ‖h_T‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΘ (norm_nonneg _)) (norm_nonneg _)
    linarith
  have hnonneg : 0 ≤ ‖h_R‖ * Matrix.l2OpNorm Θ * ‖h_T‖ + ‖h_R‖ * ‖h_T‖ :=
    add_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (Matrix.l2OpNorm_nonneg Θ))
      (norm_nonneg _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hsq :
      (‖h_R‖ * Matrix.l2OpNorm Θ * ‖h_T‖ + ‖h_R‖ * ‖h_T‖) ^ 2 ≤
        4 * ‖h_R‖ ^ 2 * ‖h_T‖ ^ 2 := by
    calc
      (‖h_R‖ * Matrix.l2OpNorm Θ * ‖h_T‖ + ‖h_R‖ * ‖h_T‖) ^ 2
        ≤ (2 * ‖h_R‖ * ‖h_T‖) ^ 2 := (sq_le_sq₀ hnonneg (by positivity)).mpr hbound
      _ = 4 * ‖h_R‖ ^ 2 * ‖h_T‖ ^ 2 := by ring
  calc
    P_T * (‖h_R‖ * Matrix.l2OpNorm Θ * ‖h_T‖ + ‖h_R‖ * ‖h_T‖) ^ 2
      ≤ P_T * (4 * ‖h_R‖ ^ 2 * ‖h_T‖ ^ 2) := mul_le_mul_of_nonneg_left hsq hPT
    _ = 4 * P_T * ‖h_R‖ ^ 2 * ‖h_T‖ ^ 2 := by ring

/-- Unitary reflecting matrices satisfying $\boldsymbol{\Theta}^H \boldsymbol{\Theta} = \mathbf{I}$
obey $P_R \le 4 P_T \|\mathbf{h}_R\|^2 \|\mathbf{h}_T\|^2$. -/
theorem nlosReceivedPower_le_of_conjTranspose_mul_self {N : ℕ} {P_T : ℝ} (hPT : 0 ≤ P_T)
    (h_R h_T : EuclideanSpace ℂ (Fin N)) {Θ : Matrix (Fin N) (Fin N) ℂ}
    (hΘ : Θᴴ * Θ = 1) :
    nlosReceivedPower P_T h_R h_T Θ ≤ 4 * P_T * ‖h_R‖ ^ 2 * ‖h_T‖ ^ 2 :=
  nlosReceivedPower_le_of_l2OpNorm_le_one hPT h_R h_T
    (Matrix.l2OpNorm_le_one_of_conjTranspose_mul_self hΘ)

/-- Any diagonal phase-shift matrix satisfies
$P_R \le 4 P_T \|\mathbf{h}_R\|^2 \|\mathbf{h}_T\|^2$. -/
theorem nlosReceivedPower_fisPhaseMatrix_le {N : ℕ} {P_T : ℝ} (hPT : 0 ≤ P_T)
    (h_R h_T : EuclideanSpace ℂ (Fin N)) (ϕ : Fin N → ℝ) :
    nlosReceivedPower P_T h_R h_T (fisPhaseMatrix N ϕ) ≤ 4 * P_T * ‖h_R‖ ^ 2 * ‖h_T‖ ^ 2 :=
  nlosReceivedPower_le_of_l2OpNorm_le_one hPT h_R h_T (l2OpNorm_fisPhaseMatrix_le_one N ϕ)

/-- On far-field ULA NLoS channels, any contractive reflecting matrix achieves at most
$P_R^\star = 4 P_T N^2$. -/
theorem nlosReceivedPower_channelVec_le {N : ℕ} {P_T : ℝ} (hPT : 0 ≤ P_T)
    (d_A d_R d_T θ_R θ_T lam : ℝ) {Θ : Matrix (Fin N) (Fin N) ℂ}
    (hΘ : Matrix.l2OpNorm Θ ≤ 1) :
    nlosReceivedPower P_T (nlosRxChannelVec N d_A d_R θ_R lam)
        (nlosTxChannelVec N d_A d_T θ_T lam) Θ ≤ nlosOptimalPower P_T N := by
  have h := nlosReceivedPower_le_of_l2OpNorm_le_one hPT
    (nlosRxChannelVec N d_A d_R θ_R lam) (nlosTxChannelVec N d_A d_T θ_T lam) hΘ
  rw [nlosRxChannelVec_def, nlosTxChannelVec_def, norm_sq_losChannelVec,
    norm_sq_losChannelVec] at h
  rw [nlosOptimalPower_def]
  calc
    nlosReceivedPower P_T (nlosRxChannelVec N d_A d_R θ_R lam)
        (nlosTxChannelVec N d_A d_T θ_T lam) Θ
      ≤ 4 * P_T * (N : ℝ) * (N : ℝ) := by
          rw [nlosRxChannelVec_def, nlosTxChannelVec_def]; exact h
    _ = 4 * P_T * (N : ℝ) ^ 2 := by ring

/-- On far-field ULA NLoS channels, any diagonal phase-shift matrix achieves at most
$P_R^\star = 4 P_T N^2$. -/
theorem nlosReceivedPower_channelVec_fisPhaseMatrix_le {N : ℕ} {P_T : ℝ} (hPT : 0 ≤ P_T)
    (d_A d_R d_T θ_R θ_T lam : ℝ) (ϕ : Fin N → ℝ) :
    nlosReceivedPower P_T (nlosRxChannelVec N d_A d_R θ_R lam)
        (nlosTxChannelVec N d_A d_T θ_T lam) (fisPhaseMatrix N ϕ) ≤ nlosOptimalPower P_T N :=
  nlosReceivedPower_channelVec_le hPT d_A d_R d_T θ_R θ_T lam (l2OpNorm_fisPhaseMatrix_le_one N ϕ)

/-- Constant $\pi$ phase shifts yield the fixed FIS matrix $\boldsymbol{\Theta} = -\mathbf{I}$. -/
@[simp]
theorem fisPhaseMatrix_pi (N : ℕ) :
    fisPhaseMatrix N (fun _ ↦ Real.pi) = (-1 : Matrix (Fin N) (Fin N) ℂ) := by
  rw [fisPhaseMatrix_def]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
  · simp [hij]

/-- With fixed FIS $\boldsymbol{\Theta} = -\mathbf{I}$, the NLoS received signal power equals
$4 P_T \lvert \mathbf{h}_R \mathbf{h}_T \rvert^2$. -/
theorem nlosReceivedPower_neg_one {N : ℕ} (P_T : ℝ) (h_R h_T : EuclideanSpace ℂ (Fin N)) :
    nlosReceivedPower P_T h_R h_T (-1) = 4 * P_T * ‖rowColInner h_R h_T‖ ^ 2 := by
  rw [nlosReceivedPower_def, nlosChannel_neg_one, norm_mul]
  have htwo : ‖(-2 : ℂ)‖ = 2 := by norm_num
  rw [htwo]
  ring

/-- Expanded far-field NLoS received power with
$\boldsymbol{\Theta} = -\mathbf{I}$. -/
theorem nlosReceivedPower_neg_one_channelVec {N : ℕ} (P_T d_A d_R d_T θ_R θ_T lam : ℝ) :
    nlosReceivedPower P_T (nlosRxChannelVec N d_A d_R θ_R lam)
        (nlosTxChannelVec N d_A d_T θ_T lam) (-1) =
      4 * P_T * ‖∑ n : Fin N,
        Complex.exp (-Complex.I * (2 * Real.pi / lam *
          (d_R - ((n.1 + 1 : ℝ) - ((N : ℝ) + 1) / 2) * d_A * Real.sin θ_R))) *
        Complex.exp (-Complex.I * (2 * Real.pi / lam *
          (d_T - ((n.1 + 1 : ℝ) - ((N : ℝ) + 1) / 2) * d_A * Real.sin θ_T)))‖ ^ 2 := by
  rw [nlosReceivedPower_neg_one, rowColInner_def]
  simp only [nlosRxChannelVec_def, nlosTxChannelVec_def, losChannelVec_apply,
    losDistance_def, ulaElementPos_def]
  refine congrArg (fun S : ℂ ↦ 4 * P_T * ‖S‖ ^ 2) (Finset.sum_congr rfl fun n _ ↦ ?_)
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add,
    Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_ofNat]

private lemma eq_of_norm_sum_eq {N : ℕ} (u : Fin N → ℂ) (hu : ∀ n, ‖u n‖ = 1)
    (hsum : ‖∑ n, u n‖ = (N : ℝ)) (i j : Fin N) : u i = u j := by
  have hsq : ∑ a : Fin N, ∑ b : Fin N, ‖u a - u b‖ ^ 2 = 0 := by
    have hterm (a b : Fin N) :
        ‖u a - u b‖ ^ 2 = ‖u a‖ ^ 2 - 2 * inner ℝ (u a) (u b) + ‖u b‖ ^ 2 :=
      norm_sub_sq_real (u a) (u b)
    simp only [hterm, hu, one_pow]
    have hinner : (∑ a : Fin N, ∑ b : Fin N, inner ℝ (u a) (u b)) = (N : ℝ) ^ 2 := by
      have hs :
          inner ℝ (∑ a : Fin N, u a) (∑ b : Fin N, u b) =
            ∑ a : Fin N, ∑ b : Fin N, inner ℝ (u a) (u b) := by
        simp only [sum_inner, inner_sum]
        exact Finset.sum_comm
      rw [← hs, real_inner_self_eq_norm_sq, hsum]
    have hrew :
        (∑ a : Fin N, ∑ b : Fin N, (1 - 2 * inner ℝ (u a) (u b) + 1 : ℝ)) =
          (∑ _a : Fin N, ∑ _b : Fin N, (2 : ℝ)) -
            2 * ∑ a : Fin N, ∑ b : Fin N, inner ℝ (u a) (u b) := by
      have hsub : ∀ a b : Fin N, (1 - 2 * inner ℝ (u a) (u b) + 1 : ℝ) =
          2 - 2 * inner ℝ (u a) (u b) := fun a b ↦ by ring
      simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h2 : (∑ _a : Fin N, ∑ _b : Fin N, (2 : ℝ)) = 2 * (N : ℝ) ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hrew, h2, hinner]
    ring
  have hi := Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦
    Finset.sum_nonneg fun b _ ↦ sq_nonneg (‖u a - u b‖)) |>.mp hsq i (Finset.mem_univ i)
  have hij := Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦
    sq_nonneg (‖u i - u b‖)) |>.mp hi j (Finset.mem_univ j)
  rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hij
  exact hij

private lemma cophasing_phase_diff {N : ℕ} (d_A d_R d_T θ_R θ_T lam : ℝ) (n : Fin N) :
    -(2 * Real.pi / lam) *
        (losDistance N d_A d_R θ_R n + losDistance N d_A d_T θ_T n) =
      -(2 * Real.pi / lam) *
          (d_R + d_T + ((N : ℝ) + 1) / 2 * d_A * (Real.sin θ_R + Real.sin θ_T)) +
        (((n.1 + 1 : ℝ) / lam) * d_A * (Real.sin θ_R + Real.sin θ_T)) * (2 * Real.pi) := by
  simp only [losDistance_def, ulaElementPos_def]
  ring

private lemma rowColInner_nlos_entry (N : ℕ) (d_A d_R d_T θ_R θ_T lam : ℝ) (n : Fin N) :
    (nlosRxChannelVec N d_A d_R θ_R lam).ofLp n *
        (nlosTxChannelVec N d_A d_T θ_T lam).ofLp n =
      Complex.exp (Complex.I * ((-(2 * Real.pi / lam) *
        (losDistance N d_A d_R θ_R n + losDistance N d_A d_T θ_T n) : ℝ) : ℂ)) := by
  rw [nlosRxChannelVec_def, nlosTxChannelVec_def, losChannelVec_apply, losChannelVec_apply,
    ← Complex.exp_add]
  congr 1
  simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_add]
  ring

private lemma exp_I_mul_add_int_two_pi (β : ℝ) (k : ℤ) :
    Complex.exp (Complex.I * ((β + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (β : ℂ)) := by
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_ofNat]
  rw [mul_add, Complex.exp_add]
  have harg : Complex.I * ((k : ℂ) * (2 * (Real.pi : ℂ))) =
      (k : ℤ) * (2 * Real.pi * Complex.I) := by
    ring
  rw [harg, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma real_eq_add_int_two_pi_of_exp_eq {a b : ℝ}
    (h : Complex.exp (Complex.I * (a : ℂ)) = Complex.exp (Complex.I * (b : ℂ))) :
    ∃ k : ℤ, a = b + (k : ℝ) * (2 * Real.pi) := by
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  have him := congrArg Complex.im hk
  have hlhs : (Complex.I * (a : ℂ)).im = a := by simp
  have hrhs : (Complex.I * (b : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I)).im =
      b + (k : ℝ) * (2 * Real.pi) := by
    have hprod : (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
        (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      simp only [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_ofNat]
      ring
    rw [Complex.add_im, hprod]
    simp
  rw [hlhs, hrhs] at him
  exact him

/-- Co-phasing characterization: for $P_T > 0$,
$\boldsymbol{\Theta} = -\mathbf{I}$ achieves $P_R^\star = 4 P_T N^2$ if and only if all path
phases coincide modulo $2\pi$. -/
theorem nlosReceivedPower_neg_one_eq_optimal_iff_cophase {N : ℕ} {P_T : ℝ} (hPT : 0 < P_T)
    (d_A d_R d_T θ_R θ_T lam : ℝ) :
    nlosReceivedPower P_T (nlosRxChannelVec N d_A d_R θ_R lam)
        (nlosTxChannelVec N d_A d_T θ_T lam) (-1) = nlosOptimalPower P_T N ↔
      ∃ α ∈ Set.Ico 0 (2 * Real.pi), ∀ n : Fin N, ∃ K : ℤ,
        -(2 * Real.pi / lam) *
          (losDistance N d_A d_R θ_R n + losDistance N d_A d_T θ_T n) =
            α + (K : ℝ) * (2 * Real.pi) := by
  let u : Fin N → ℂ := fun n ↦
    (nlosRxChannelVec N d_A d_R θ_R lam).ofLp n *
      (nlosTxChannelVec N d_A d_T θ_T lam).ofLp n
  have hu_norm (n : Fin N) : ‖u n‖ = 1 := by
    simp only [u, norm_mul, nlosRxChannelVec_def, nlosTxChannelVec_def,
      norm_losChannelVec_apply, mul_one]
  have hpow :
      nlosReceivedPower P_T (nlosRxChannelVec N d_A d_R θ_R lam)
          (nlosTxChannelVec N d_A d_T θ_T lam) (-1) = nlosOptimalPower P_T N ↔
        ‖∑ n : Fin N, u n‖ = (N : ℝ) := by
    rw [nlosReceivedPower_neg_one, nlosOptimalPower_def, rowColInner_def]
    change 4 * P_T * ‖∑ n : Fin N, u n‖ ^ 2 = 4 * P_T * (N : ℝ) ^ 2 ↔ ‖∑ n : Fin N, u n‖ = N
    have h4PT : 4 * P_T ≠ 0 := by positivity
    rw [mul_right_inj' h4PT, sq_eq_sq_iff_abs_eq_abs, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (Nat.cast_nonneg N)]
  rw [hpow]
  constructor
  · intro hsum
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact ⟨0, ⟨le_rfl, by positivity⟩, fun n ↦ Fin.elim0 n⟩
    · let n₀ : Fin N := ⟨0, hN⟩
      let θ₀ : ℝ := -(2 * Real.pi / lam) *
        (losDistance N d_A d_R θ_R n₀ + losDistance N d_A d_T θ_T n₀)
      let m : ℤ := ⌊θ₀ / (2 * Real.pi)⌋
      let α : ℝ := θ₀ - (m : ℝ) * (2 * Real.pi)
      have h2pi : 0 < 2 * Real.pi := by positivity
      have hα_mem : α ∈ Set.Ico 0 (2 * Real.pi) := by
        have hlo : (m : ℝ) ≤ θ₀ / (2 * Real.pi) := Int.floor_le _
        have hhi : θ₀ / (2 * Real.pi) < (m : ℝ) + 1 := Int.lt_floor_add_one _
        refine ⟨?_, ?_⟩
        · nlinarith [(le_div_iff₀ h2pi).mp hlo]
        · nlinarith [(div_lt_iff₀ h2pi).mp hhi]
      refine ⟨α, hα_mem, fun n ↦ ?_⟩
      have heq : u n = u n₀ := eq_of_norm_sum_eq u hu_norm hsum n n₀
      simp only [u, rowColInner_nlos_entry] at heq
      obtain ⟨k, hk⟩ := real_eq_add_int_two_pi_of_exp_eq heq
      refine ⟨m + k, ?_⟩
      rw [hk]
      push_cast [α]
      ring
  · rintro ⟨α, _, hK⟩
    have hconst (n : Fin N) : u n = Complex.exp (Complex.I * (α : ℂ)) := by
      obtain ⟨K, hKn⟩ := hK n
      simp only [u, rowColInner_nlos_entry, hKn, exp_I_mul_add_int_two_pi]
    simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      norm_mul, Complex.norm_natCast]
    have hnorm1 : ‖Complex.exp (Complex.I * (α : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    rw [hnorm1, mul_one]

/-- Integer co-phasing condition: for $N \ge 2$, $P_T > 0$, and
$\lambda \ne 0$, fixing $\boldsymbol{\Theta} = -\mathbf{I}$ achieves $P_R^\star = 4 P_T N^2$ if
and only if $\frac{n}{\lambda} d_A (\sin\theta_R + \sin\theta_T) \in \mathbb{Z}$ for all
$n = 1, \dots, N$. -/
theorem nlosReceivedPower_neg_one_eq_optimal_iff {N : ℕ} (hN : 2 ≤ N) {P_T : ℝ} (hPT : 0 < P_T)
    (d_A d_R d_T θ_R θ_T : ℝ) {lam : ℝ} (_hlam : lam ≠ 0) :
    nlosReceivedPower P_T (nlosRxChannelVec N d_A d_R θ_R lam)
        (nlosTxChannelVec N d_A d_T θ_T lam) (-1) = nlosOptimalPower P_T N ↔
      ∀ n : Fin N, ∃ K : ℤ,
        ((n.1 + 1 : ℝ) / lam) * d_A * (Real.sin θ_R + Real.sin θ_T) = K := by
  let u : Fin N → ℂ := fun n ↦
    (nlosRxChannelVec N d_A d_R θ_R lam).ofLp n *
      (nlosTxChannelVec N d_A d_T θ_T lam).ofLp n
  have hu_norm (n : Fin N) : ‖u n‖ = 1 := by
    simp only [u, norm_mul, nlosRxChannelVec_def, nlosTxChannelVec_def,
      norm_losChannelVec_apply, mul_one]
  have hpow :
      nlosReceivedPower P_T (nlosRxChannelVec N d_A d_R θ_R lam)
          (nlosTxChannelVec N d_A d_T θ_T lam) (-1) = nlosOptimalPower P_T N ↔
        ‖∑ n : Fin N, u n‖ = (N : ℝ) := by
    rw [nlosReceivedPower_neg_one, nlosOptimalPower_def, rowColInner_def]
    change 4 * P_T * ‖∑ n : Fin N, u n‖ ^ 2 = 4 * P_T * (N : ℝ) ^ 2 ↔ ‖∑ n : Fin N, u n‖ = N
    have h4PT : 4 * P_T ≠ 0 := by positivity
    rw [mul_right_inj' h4PT, sq_eq_sq_iff_abs_eq_abs, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (Nat.cast_nonneg N)]
  rw [hpow]
  constructor
  · intro hsum n
    have heq : u ⟨1, by omega⟩ = u ⟨0, by omega⟩ :=
      eq_of_norm_sum_eq u hu_norm hsum ⟨1, by omega⟩ ⟨0, by omega⟩
    simp only [u, rowColInner_nlos_entry] at heq
    obtain ⟨k, hk⟩ := real_eq_add_int_two_pi_of_exp_eq heq
    have hdiff :
        -(2 * Real.pi / lam) *
            (losDistance N d_A d_R θ_R ⟨1, by omega⟩ +
              losDistance N d_A d_T θ_T ⟨1, by omega⟩) -
          -(2 * Real.pi / lam) *
            (losDistance N d_A d_R θ_R ⟨0, by omega⟩ +
              losDistance N d_A d_T θ_T ⟨0, by omega⟩) =
          (2 * Real.pi) * ((1 / lam) * d_A * (Real.sin θ_R + Real.sin θ_T)) := by
      simp only [losDistance_def, ulaElementPos_def]
      norm_num
      ring
    have h1 : (1 / lam) * d_A * (Real.sin θ_R + Real.sin θ_T) = (k : ℝ) := by
      have h2pi : (2 * Real.pi) ≠ 0 := by positivity
      apply mul_left_cancel₀ h2pi
      linarith
    refine ⟨(n.1 + 1 : ℤ) * k, ?_⟩
    push_cast
    calc
      ((n.1 + 1 : ℝ) / lam) * d_A * (Real.sin θ_R + Real.sin θ_T)
        = (n.1 + 1 : ℝ) * ((1 / lam) * d_A * (Real.sin θ_R + Real.sin θ_T)) := by ring
      _ = (n.1 + 1 : ℝ) * (k : ℝ) := by rw [h1]
  · intro hK
    let β : ℝ := -(2 * Real.pi / lam) *
      (d_R + d_T + ((N : ℝ) + 1) / 2 * d_A * (Real.sin θ_R + Real.sin θ_T))
    have hconst (n : Fin N) : u n = Complex.exp (Complex.I * (β : ℂ)) := by
      obtain ⟨K, hKn⟩ := hK n
      simp only [u, rowColInner_nlos_entry, cophasing_phase_diff, hKn]
      exact exp_I_mul_add_int_two_pi β K
    simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      norm_mul, Complex.norm_natCast]
    have hnorm1 : ‖Complex.exp (Complex.I * (β : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    rw [hnorm1, mul_one]

/-- Specular reflection ($\sin\theta_R + \sin\theta_T = 0$, in particular $\theta_R = -\theta_T$)
with $\boldsymbol{\Theta} = -\mathbf{I}$ achieves $P_R^\star = 4 P_T N^2$ for every wavelength
$\lambda$. -/
theorem nlosReceivedPower_neg_one_of_sin_add_sin_eq_zero {N : ℕ}
    (P_T d_A d_R d_T θ_R θ_T lam : ℝ) (hspec : Real.sin θ_R + Real.sin θ_T = 0) :
    nlosReceivedPower P_T (nlosRxChannelVec N d_A d_R θ_R lam)
        (nlosTxChannelVec N d_A d_T θ_T lam) (-1) = nlosOptimalPower P_T N := by
  rw [nlosReceivedPower_neg_one, nlosOptimalPower_def, rowColInner_def]
  let β : ℝ := -(2 * Real.pi / lam) * (d_R + d_T)
  have hentry (n : Fin N) :
      (nlosRxChannelVec N d_A d_R θ_R lam).ofLp n *
          (nlosTxChannelVec N d_A d_T θ_T lam).ofLp n =
        Complex.exp (Complex.I * (β : ℂ)) := by
    rw [rowColInner_nlos_entry]
    congr 2
    simp only [losDistance_def, ulaElementPos_def, β]
    have h1 :
        d_R - ((n.1 + 1 : ℝ) - ((N : ℝ) + 1) / 2) * d_A * Real.sin θ_R +
          (d_T - ((n.1 + 1 : ℝ) - ((N : ℝ) + 1) / 2) * d_A * Real.sin θ_T) =
          d_R + d_T - ((n.1 + 1 : ℝ) - ((N : ℝ) + 1) / 2) * d_A *
            (Real.sin θ_R + Real.sin θ_T) := by
      ring
    rw [h1, hspec, mul_zero, sub_zero]
  simp only [hentry, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    norm_mul, Complex.norm_natCast]
  have hnorm1 : ‖Complex.exp (Complex.I * (β : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [hnorm1, mul_one]

/-- For angles in $[-\pi/2, \pi/2]$, $\sin\theta_R + \sin\theta_T = 0$ is equivalent to the
specular reflection relation $\theta_R = -\theta_T$. -/
theorem sin_add_sin_eq_zero_iff {θ_R θ_T : ℝ}
    (hR : θ_R ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hT : θ_T ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    Real.sin θ_R + Real.sin θ_T = 0 ↔ θ_R = -θ_T := by
  have hnegT : -θ_T ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hT.2], by linarith [hT.1]⟩
  rw [add_eq_zero_iff_eq_neg, ← Real.sin_neg]
  exact Real.strictMonoOn_sin.injOn.eq_iff hR hnegT

/-- Optimal wavelength $\lambda^\star(\theta_R, \theta_T) = d_A \lvert \sin\theta_R +
\sin\theta_T \rvert$ for NLoS FIS-aided movable signals. -/
noncomputable def nlosOptimalWavelength (d_A θ_R θ_T : ℝ) : ℝ :=
  d_A * |Real.sin θ_R + Real.sin θ_T|

lemma nlosOptimalWavelength_def (d_A θ_R θ_T : ℝ) :
    nlosOptimalWavelength d_A θ_R θ_T = d_A * |Real.sin θ_R + Real.sin θ_T| := by
  rfl

/-- Optimal frequency $f^\star(\theta_R, \theta_T) = f_A / \lvert \sin\theta_R +
\sin\theta_T \rvert$ for NLoS FIS-aided movable signals. -/
noncomputable def nlosOptimalFreq (f_A θ_R θ_T : ℝ) : ℝ :=
  f_A / |Real.sin θ_R + Real.sin θ_T|

lemma nlosOptimalFreq_def (f_A θ_R θ_T : ℝ) :
    nlosOptimalFreq f_A θ_R θ_T = f_A / |Real.sin θ_R + Real.sin θ_T| := by
  rfl

/-- Relation $c / f^\star(\theta_R, \theta_T) = \lambda^\star(\theta_R, \theta_T)$ when
$f_A = c / d_A$ and $c \ne 0$. -/
theorem div_nlosOptimalFreq_eq_nlosOptimalWavelength {c d_A θ_R θ_T : ℝ} (hc : c ≠ 0) :
    c / nlosOptimalFreq (c / d_A) θ_R θ_T = nlosOptimalWavelength d_A θ_R θ_T := by
  rw [nlosOptimalFreq_def, nlosOptimalWavelength_def]
  by_cases h0 : |Real.sin θ_R + Real.sin θ_T| = 0
  · simp [h0]
  · field_simp [hc, h0]

/-- Setting $\lambda = \lambda^\star(\theta_R, \theta_T)$ with $\boldsymbol{\Theta} = -\mathbf{I}$
achieves the upper bound $P_R^\star = 4 P_T N^2$ whenever $d_A \ne 0$ and
$\sin\theta_R + \sin\theta_T \ne 0$. -/
theorem nlosReceivedPower_neg_one_nlosOptimalWavelength {N : ℕ} (P_T : ℝ) {d_A : ℝ}
    (hd : d_A ≠ 0) (d_R d_T θ_R θ_T : ℝ) (hsin : Real.sin θ_R + Real.sin θ_T ≠ 0) :
    nlosReceivedPower P_T
        (nlosRxChannelVec N d_A d_R θ_R (nlosOptimalWavelength d_A θ_R θ_T))
        (nlosTxChannelVec N d_A d_T θ_T (nlosOptimalWavelength d_A θ_R θ_T)) (-1) =
      nlosOptimalPower P_T N := by
  rw [nlosReceivedPower_neg_one, nlosOptimalPower_def, rowColInner_def]
  let s : ℝ := Real.sin θ_R + Real.sin θ_T
  let k : ℤ := if 0 < s then 1 else -1
  have hk_real : s / |s| = (k : ℝ) := by
    by_cases hs : 0 < s
    · simp [k, hs, abs_of_pos hs, div_self hs.ne']
    · have hsneg : s < 0 := lt_of_le_of_ne (not_lt.mp hs) hsin
      simp [k, hs, abs_of_neg hsneg, div_neg, div_self hsneg.ne]
  let β : ℝ := -(2 * Real.pi / nlosOptimalWavelength d_A θ_R θ_T) *
    (d_R + d_T + ((N : ℝ) + 1) / 2 * d_A * s)
  have hentry (n : Fin N) :
      (nlosRxChannelVec N d_A d_R θ_R (nlosOptimalWavelength d_A θ_R θ_T)).ofLp n *
          (nlosTxChannelVec N d_A d_T θ_T (nlosOptimalWavelength d_A θ_R θ_T)).ofLp n =
        Complex.exp (Complex.I * (β : ℂ)) := by
    rw [rowColInner_nlos_entry, cophasing_phase_diff]
    have hmul :
        ((n.1 + 1 : ℝ) / nlosOptimalWavelength d_A θ_R θ_T) * d_A *
            (Real.sin θ_R + Real.sin θ_T) =
          (((n.1 + 1 : ℤ) * k : ℤ) : ℝ) := by
      rw [nlosOptimalWavelength_def]
      push_cast
      calc
        (n.1 + 1 : ℝ) / (d_A * |s|) * d_A * s = (n.1 + 1 : ℝ) * (s / |s|) := by
          field_simp [hd, abs_ne_zero.mpr hsin]
        _ = (n.1 + 1 : ℝ) * (k : ℝ) := by rw [hk_real]
    rw [hmul]
    exact exp_I_mul_add_int_two_pi β ((n.1 + 1 : ℤ) * k)
  simp only [hentry, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    norm_mul, Complex.norm_natCast]
  have hnorm1 : ‖Complex.exp (Complex.I * (β : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [hnorm1, mul_one]

/-- Maximality of $\lambda^\star(\theta_R, \theta_T)$: for $N \ge 2$, $P_T > 0$, $d_A > 0$, and
$\sin\theta_R + \sin\theta_T \ne 0$, every positive wavelength achieving $P_R^\star = 4 P_T N^2$
satisfies $\lambda \le \lambda^\star(\theta_R, \theta_T)$. -/
theorem le_nlosOptimalWavelength_of_eq_optimal {N : ℕ} (hN : 2 ≤ N) {P_T : ℝ} (hPT : 0 < P_T)
    {d_A : ℝ} (hd : 0 < d_A) (d_R d_T θ_R θ_T : ℝ) (hsin : Real.sin θ_R + Real.sin θ_T ≠ 0)
    {lam : ℝ} (hlam : 0 < lam)
    (heq : nlosReceivedPower P_T (nlosRxChannelVec N d_A d_R θ_R lam)
      (nlosTxChannelVec N d_A d_T θ_T lam) (-1) = nlosOptimalPower P_T N) :
    lam ≤ nlosOptimalWavelength d_A θ_R θ_T := by
  have hK := (nlosReceivedPower_neg_one_eq_optimal_iff hN hPT d_A d_R d_T θ_R θ_T hlam.ne').mp heq
  obtain ⟨K, hK0⟩ := hK ⟨0, by omega⟩
  simp only [Nat.cast_zero, zero_add] at hK0
  have hK_ne : K ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hK0
    have hprod : (1 / lam) * d_A * (Real.sin θ_R + Real.sin θ_T) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (one_div_ne_zero hlam.ne') hd.ne') hsin
    exact hprod hK0
  have hK_abs : (1 : ℝ) ≤ |(K : ℝ)| := by
    exact_mod_cast Int.one_le_abs hK_ne
  rw [← hK0, abs_mul, abs_mul, abs_div, abs_one, abs_of_pos hlam, abs_of_pos hd] at hK_abs
  rw [one_div, mul_assoc, le_inv_mul_iff₀ hlam, mul_one] at hK_abs
  rw [nlosOptimalWavelength_def]
  exact hK_abs

/-- Minimality of $f^\star(\theta_R, \theta_T)$: for $N \ge 2$, $P_T > 0$, $d_A > 0$, $c > 0$,
and $\sin\theta_R + \sin\theta_T \ne 0$, every positive frequency $f$ whose wavelength
$\lambda = c / f$ achieves $P_R^\star = 4 P_T N^2$ satisfies
$f^\star(\theta_R, \theta_T) \le f$ with $f_A = c / d_A$. -/
theorem nlosOptimalFreq_le_of_eq_optimal {N : ℕ} (hN : 2 ≤ N) {P_T : ℝ} (hPT : 0 < P_T)
    {c d_A : ℝ} (hc : 0 < c) (hd : 0 < d_A) (d_R d_T θ_R θ_T : ℝ)
    (hsin : Real.sin θ_R + Real.sin θ_T ≠ 0) {f : ℝ} (hf : 0 < f)
    (heq : nlosReceivedPower P_T (nlosRxChannelVec N d_A d_R θ_R (c / f))
      (nlosTxChannelVec N d_A d_T θ_T (c / f)) (-1) = nlosOptimalPower P_T N) :
    nlosOptimalFreq (c / d_A) θ_R θ_T ≤ f := by
  have hlam : c / f ≤ nlosOptimalWavelength d_A θ_R θ_T :=
    le_nlosOptimalWavelength_of_eq_optimal hN hPT hd d_R d_T θ_R θ_T hsin (div_pos hc hf) heq
  rw [← div_nlosOptimalFreq_eq_nlosOptimalWavelength hc.ne'] at hlam
  have hpos : 0 < nlosOptimalFreq (c / d_A) θ_R θ_T := by
    rw [nlosOptimalFreq_def]
    exact div_pos (div_pos hc hd) (abs_pos.mpr hsin)
  exact le_of_mul_le_mul_left ((div_le_div_iff₀ hf hpos).mp hlam) hc

/-! ### Section III-C: NLoS Coverage Analysis -/

/-- Minimum optimal frequency $f_{\min}(\theta_T) = f_A / (1 - \sin\theta_T)$ for $\theta_T \le
0$. -/
noncomputable def nlosMinFreq (f_A θ_T : ℝ) : ℝ :=
  f_A / (1 - Real.sin θ_T)

lemma nlosMinFreq_def (f_A θ_T : ℝ) :
    nlosMinFreq f_A θ_T = f_A / (1 - Real.sin θ_T) := by
  rfl

/-- At $\theta_R = -\pi/2$ and $\theta_T \in [-\pi/2, 0]$, the optimal frequency equals
$f_{\min}(\theta_T)$. -/
theorem nlosOptimalFreq_neg_pi_div_two (f_A : ℝ) {θ_T : ℝ}
    (hT : θ_T ∈ Set.Icc (-(Real.pi / 2)) 0) :
    nlosOptimalFreq f_A (-(Real.pi / 2)) θ_T = nlosMinFreq f_A θ_T := by
  rw [nlosOptimalFreq_def, nlosMinFreq_def, Real.sin_neg, Real.sin_pi_div_two]
  have hsin_le : Real.sin θ_T ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hT.2
    (by linarith [hT.1, Real.pi_pos])
  have hneg : -1 + Real.sin θ_T ≤ 0 := by linarith
  rw [abs_of_nonpos hneg]
  ring_nf

/-- For $f_A > 0$ and $\theta_T \in [-\pi/2, 0]$, $f_{\min}(\theta_T)$ lower-bounds
$f^\star(\theta_R, \theta_T)$ for all $\theta_R \in \mathbb{R}$ with
$\sin\theta_R + \sin\theta_T \ne 0$. -/
theorem nlosMinFreq_le_nlosOptimalFreq {f_A θ_T : ℝ} (hfA : 0 < f_A) (θ_R : ℝ)
    (hT : θ_T ∈ Set.Icc (-(Real.pi / 2)) 0) (hsin : Real.sin θ_R + Real.sin θ_T ≠ 0) :
    nlosMinFreq f_A θ_T ≤ nlosOptimalFreq f_A θ_R θ_T := by
  rw [nlosMinFreq_def, nlosOptimalFreq_def]
  have hsinT : Real.sin θ_T ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hT.2
    (by linarith [hT.1, Real.pi_pos])
  have hsinR_lo : -1 ≤ Real.sin θ_R := Real.neg_one_le_sin θ_R
  have hsinR_hi : Real.sin θ_R ≤ 1 := Real.sin_le_one θ_R
  have habs : |Real.sin θ_R + Real.sin θ_T| ≤ 1 - Real.sin θ_T :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  exact div_le_div_of_nonneg_left hfA.le (abs_pos.mpr hsin) habs

/-- For $f_A > 0$ and $\theta_T \in [-\pi/2, 0]$, $f^\star(\theta_R, \theta_T)$ is strictly
increasing in $\theta_R$ on $[-\pi/2, -\theta_T)$. -/
theorem strictMonoOn_nlosOptimalFreq_left {f_A θ_T : ℝ} (hfA : 0 < f_A)
    (hT : θ_T ∈ Set.Icc (-(Real.pi / 2)) 0) :
    StrictMonoOn (fun θ_R ↦ nlosOptimalFreq f_A θ_R θ_T) (Set.Ico (-(Real.pi / 2)) (-θ_T)) := by
  intro x hx y hy hxy
  have hnegT : -θ_T ≤ Real.pi / 2 := by linarith [hT.1]
  have hxIcc : x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨hx.1, hx.2.le.trans hnegT⟩
  have hyIcc : y ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨hy.1, hy.2.le.trans hnegT⟩
  have hnegTIcc : -θ_T ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hT.2, Real.pi_pos], hnegT⟩
  have hsinxy : Real.sin x < Real.sin y := Real.strictMonoOn_sin hxIcc hyIcc hxy
  have hsinyT : Real.sin y < Real.sin (-θ_T) := Real.strictMonoOn_sin hyIcc hnegTIcc hy.2
  rw [Real.sin_neg] at hsinyT
  have hyneg : Real.sin y + Real.sin θ_T < 0 := by linarith
  have hxneg : Real.sin x + Real.sin θ_T < 0 := by linarith
  dsimp only
  rw [nlosOptimalFreq_def, nlosOptimalFreq_def, abs_of_neg hxneg, abs_of_neg hyneg]
  exact div_lt_div_of_pos_left hfA (by linarith) (by linarith)

/-- For $f_A > 0$ and $\theta_T \in [-\pi/2, 0]$, $f^\star(\theta_R, \theta_T)$ is strictly
decreasing in $\theta_R$ on $(-\theta_T, \pi/2]$. -/
theorem strictAntiOn_nlosOptimalFreq_right {f_A θ_T : ℝ} (hfA : 0 < f_A)
    (hT : θ_T ∈ Set.Icc (-(Real.pi / 2)) 0) :
    StrictAntiOn (fun θ_R ↦ nlosOptimalFreq f_A θ_R θ_T) (Set.Ioc (-θ_T) (Real.pi / 2)) := by
  intro x hx y hy hxy
  have hnegT : -(Real.pi / 2) ≤ -θ_T := by linarith [hT.2, Real.pi_pos]
  have hxIcc : x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨hnegT.trans hx.1.le, hx.2⟩
  have hyIcc : y ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨hnegT.trans hy.1.le, hy.2⟩
  have hnegTIcc : -θ_T ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨hnegT, by linarith [hT.1]⟩
  have hsinTx : Real.sin (-θ_T) < Real.sin x := Real.strictMonoOn_sin hnegTIcc hxIcc hx.1
  have hsinxy : Real.sin x < Real.sin y := Real.strictMonoOn_sin hxIcc hyIcc hxy
  rw [Real.sin_neg] at hsinTx
  have hxpos : 0 < Real.sin x + Real.sin θ_T := by linarith
  have hypos : 0 < Real.sin y + Real.sin θ_T := by linarith
  dsimp only
  rw [nlosOptimalFreq_def, nlosOptimalFreq_def, abs_of_pos hxpos, abs_of_pos hypos]
  exact div_lt_div_of_pos_left hfA hxpos (by linarith)

/-- Lower cutoff angle $\theta_R^- = -\arcsin\left(\frac{1 + (W - 1)\sin\theta_T}{W}\right)$. -/
noncomputable def nlosLowerAngle (W θ_T : ℝ) : ℝ :=
  -Real.arcsin ((1 + (W - 1) * Real.sin θ_T) / W)

lemma nlosLowerAngle_def (W θ_T : ℝ) :
    nlosLowerAngle W θ_T = -Real.arcsin ((1 + (W - 1) * Real.sin θ_T) / W) := by
  rfl

/-- Equivalence between `\label{eq:R-1-}` and `\label{eq:R-2-}` when
$f_{\max} = W f_{\min}(\theta_T)$. -/
theorem nlosLowerAngle_eq_neg_arcsin_add {f_A W θ_T : ℝ} (hfA : f_A ≠ 0) (hW : W ≠ 0) :
    nlosLowerAngle W θ_T = -Real.arcsin (f_A / (W * nlosMinFreq f_A θ_T) + Real.sin θ_T) := by
  rw [nlosLowerAngle_def, nlosMinFreq_def]
  congr 2
  by_cases h1 : Real.sin θ_T = 1
  · rw [h1]
    simp [hW]
  · have hsin_lt : 1 - Real.sin θ_T ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    field_simp [hfA, hW, hsin_lt]
    ring

private lemma lowerArg_mem_Ioo {W θ_T : ℝ} (hW : 1 < W)
    (hT : θ_T ∈ Set.Icc (-(Real.pi / 2)) 0) :
    (1 + (W - 1) * Real.sin θ_T) / W ∈ Set.Ioo (Real.sin θ_T) 1 := by
  have hWpos : 0 < W := by linarith
  have hsin_le : Real.sin θ_T ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hT.2
    (by linarith [hT.1, Real.pi_pos])
  refine ⟨(lt_div_iff₀ hWpos).mpr ?_, (div_lt_iff₀ hWpos).mpr ?_⟩
  · linarith
  · nlinarith

/-- For $W > 1$ and $\theta_T \in [-\pi/2, 0]$, $\theta_R^- \in (-\pi/2, -\theta_T)$. -/
theorem nlosLowerAngle_mem_Ioo {W θ_T : ℝ} (hW : 1 < W)
    (hT : θ_T ∈ Set.Icc (-(Real.pi / 2)) 0) :
    nlosLowerAngle W θ_T ∈ Set.Ioo (-(Real.pi / 2)) (-θ_T) := by
  have harg := lowerArg_mem_Ioo hW hT
  have hsin_lo : -1 ≤ Real.sin θ_T := Real.neg_one_le_sin θ_T
  have hlt1 : Real.arcsin (Real.sin θ_T) < Real.arcsin ((1 + (W - 1) * Real.sin θ_T) / W) :=
    Real.arcsin_lt_arcsin hsin_lo harg.1 harg.2.le
  have hlt2 : Real.arcsin ((1 + (W - 1) * Real.sin θ_T) / W) < Real.arcsin 1 :=
    Real.arcsin_lt_arcsin (hsin_lo.trans harg.1.le) harg.2 le_rfl
  rw [Real.arcsin_sin hT.1 (hT.2.trans (by positivity))] at hlt1
  rw [Real.arcsin_one] at hlt2
  rw [nlosLowerAngle_def]
  exact ⟨by linarith, by linarith⟩

/-- At $\theta_R = \theta_R^-$, $f^\star(\theta_R^-, \theta_T) = W f_{\min}(\theta_T)$. -/
theorem nlosOptimalFreq_nlosLowerAngle (f_A : ℝ) {W θ_T : ℝ} (hW : 1 < W)
    (hT : θ_T ∈ Set.Icc (-(Real.pi / 2)) 0) :
    nlosOptimalFreq f_A (nlosLowerAngle W θ_T) θ_T = W * nlosMinFreq f_A θ_T := by
  have harg := lowerArg_mem_Ioo hW hT
  have hIcc : (1 + (W - 1) * Real.sin θ_T) / W ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨(Real.neg_one_le_sin θ_T).trans harg.1.le, harg.2.le⟩
  rw [nlosOptimalFreq_def, nlosLowerAngle_def, nlosMinFreq_def, Real.sin_neg,
    Real.sin_arcsin hIcc.1 hIcc.2]
  have hW0 : W ≠ 0 := by linarith
  have hneg : -((1 + (W - 1) * Real.sin θ_T) / W) + Real.sin θ_T =
      -(1 - Real.sin θ_T) / W := by
    field_simp [hW0]
    ring
  have hsin_le : Real.sin θ_T ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hT.2
    (by linarith [hT.1, Real.pi_pos])
  have hnonpos : -(1 - Real.sin θ_T) / W ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [hneg, abs_of_nonpos hnonpos]
  field_simp [hW0]

/-- Upper cutoff angle $\theta_R^+ = \arcsin\left(\frac{1 - (W + 1)\sin\theta_T}{W}\right)$. -/
noncomputable def nlosUpperAngle (W θ_T : ℝ) : ℝ :=
  Real.arcsin ((1 - (W + 1) * Real.sin θ_T) / W)

lemma nlosUpperAngle_def (W θ_T : ℝ) :
    nlosUpperAngle W θ_T = Real.arcsin ((1 - (W + 1) * Real.sin θ_T) / W) := by
  rfl

/-- Equivalence between `\label{eq:R-1+}` and `\label{eq:R-2+}` when
$f_{\max} = W f_{\min}(\theta_T)$. -/
theorem nlosUpperAngle_eq_arcsin_sub {f_A W θ_T : ℝ} (hfA : f_A ≠ 0) (hW : W ≠ 0) :
    nlosUpperAngle W θ_T = Real.arcsin (f_A / (W * nlosMinFreq f_A θ_T) - Real.sin θ_T) := by
  rw [nlosUpperAngle_def, nlosMinFreq_def]
  congr 1
  by_cases h1 : Real.sin θ_T = 1
  · rw [h1]
    simp only [sub_self, div_zero, mul_zero]
    field_simp [hW]
    ring
  · have hsin_lt : 1 - Real.sin θ_T ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    field_simp [hfA, hW, hsin_lt]
    ring

/-- Critical transmitter angle $\theta_{\mathrm{crit}}(W) = \arcsin\left(\frac{1 - W}{1 + W}
\right)$ (Eq. 28). -/
noncomputable def nlosCritTxAngle (W : ℝ) : ℝ :=
  Real.arcsin ((1 - W) / (1 + W))

lemma nlosCritTxAngle_def (W : ℝ) :
    nlosCritTxAngle W = Real.arcsin ((1 - W) / (1 + W)) := by
  rfl

private lemma critArg_mem_Ioo {W : ℝ} (hW : 1 < W) :
    (1 - W) / (1 + W) ∈ Set.Ioo (-1 : ℝ) 0 := by
  have hpos : 0 < 1 + W := by linarith
  refine ⟨?_, div_neg_of_neg_of_pos (by linarith) hpos⟩
  rw [lt_div_iff₀ hpos]
  linarith

/-- For $W > 1$, the critical transmitter angle lies in $(-\pi/2, 0)$. -/
theorem nlosCritTxAngle_mem_Ioo {W : ℝ} (hW : 1 < W) :
    nlosCritTxAngle W ∈ Set.Ioo (-(Real.pi / 2)) 0 := by
  have harg := critArg_mem_Ioo hW
  have hlo : Real.arcsin (-1) < Real.arcsin ((1 - W) / (1 + W)) :=
    Real.arcsin_lt_arcsin le_rfl harg.1 (harg.2.le.trans zero_le_one)
  have hhi : Real.arcsin ((1 - W) / (1 + W)) < Real.arcsin 0 :=
    Real.arcsin_lt_arcsin harg.1.le harg.2 zero_le_one
  rw [Real.arcsin_neg_one] at hlo
  rw [Real.arcsin_zero] at hhi
  rw [nlosCritTxAngle_def]
  exact ⟨hlo, hhi⟩

/-- Equivalence of `\label{eq:cond-cov}` and Eq. (28): for $f_A > 0$, $W > 1$, and
$\theta_T \in (-\pi/2, 0]$, $f^\star(\pi/2, \theta_T) \le W f_{\min}(\theta_T)$ if and only if
$\theta_{\mathrm{crit}}(W) \le \theta_T$. -/
theorem nlosOptimalFreq_pi_div_two_le_iff {f_A W θ_T : ℝ} (hfA : 0 < f_A) (hW : 1 < W)
    (hT : θ_T ∈ Set.Ioc (-(Real.pi / 2)) 0) :
    nlosOptimalFreq f_A (Real.pi / 2) θ_T ≤ W * nlosMinFreq f_A θ_T ↔
      nlosCritTxAngle W ≤ θ_T := by
  have hsin_gt : -1 < Real.sin θ_T := by
    have h := Real.strictMonoOn_sin ⟨le_rfl, by linarith [Real.pi_pos]⟩
      ⟨hT.1.le, hT.2.trans (by positivity)⟩ hT.1
    simpa [Real.sin_neg, Real.sin_pi_div_two] using h
  have hsin_le : Real.sin θ_T ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hT.2
    (by linarith [hT.1, Real.pi_pos])
  have h1p : 0 < 1 + Real.sin θ_T := by linarith
  have h1m : 0 < 1 - Real.sin θ_T := by linarith
  rw [nlosOptimalFreq_def, nlosMinFreq_def, Real.sin_pi_div_two, abs_of_pos h1p]
  have hcrit : (1 - W) / (1 + W) ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨(critArg_mem_Ioo hW).1.le, (critArg_mem_Ioo hW).2.le.trans zero_le_one⟩
  have hTIcc : θ_T ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨hT.1.le, hT.2.trans (by positivity)⟩
  rw [nlosCritTxAngle_def, Real.arcsin_le_iff_le_sin hcrit hTIcc]
  have hdiv :
      f_A / (1 + Real.sin θ_T) ≤ W * (f_A / (1 - Real.sin θ_T)) ↔
        1 - Real.sin θ_T ≤ W * (1 + Real.sin θ_T) := by
    rw [mul_div_assoc', div_le_div_iff₀ h1p h1m]
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith
  rw [hdiv, div_le_iff₀ (by linarith : 0 < 1 + W)]
  constructor <;> intro h <;> linarith

private lemma upperArg_mem_Ioc {W θ_T : ℝ} (hW : 1 < W)
    (hT : θ_T ∈ Set.Icc (nlosCritTxAngle W) 0) :
    (1 - (W + 1) * Real.sin θ_T) / W ∈ Set.Ioc (-Real.sin θ_T) 1 := by
  have hcrit := nlosCritTxAngle_mem_Ioo hW
  have hTIcc : θ_T ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨hcrit.1.le.trans hT.1, hT.2.trans (by positivity)⟩
  have hcritIcc : (1 - W) / (1 + W) ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨(critArg_mem_Ioo hW).1.le, (critArg_mem_Ioo hW).2.le.trans zero_le_one⟩
  have hsin_ge : (1 - W) / (1 + W) ≤ Real.sin θ_T :=
    (Real.arcsin_le_iff_le_sin hcritIcc hTIcc).mp (by simpa [nlosCritTxAngle_def] using hT.1)
  have hWpos : 0 < W := by linarith
  have hsin_le : Real.sin θ_T ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hT.2
    (by linarith [hcrit.1, hT.1, Real.pi_pos])
  have h1m : 0 < 1 - Real.sin θ_T := by linarith
  rw [div_le_iff₀ (by linarith : 0 < 1 + W)] at hsin_ge
  refine ⟨(lt_div_iff₀ hWpos).mpr (by linarith), (div_le_iff₀ hWpos).mpr (by linarith)⟩

/-- For $W > 1$ and $\theta_{\mathrm{crit}}(W) \le \theta_T \le 0$,
$\theta_R^+ \in (-\theta_T, \pi/2]$. -/
theorem nlosUpperAngle_mem_Ioc {W θ_T : ℝ} (hW : 1 < W)
    (hT : θ_T ∈ Set.Icc (nlosCritTxAngle W) 0) :
    nlosUpperAngle W θ_T ∈ Set.Ioc (-θ_T) (Real.pi / 2) := by
  have hcrit := nlosCritTxAngle_mem_Ioo hW
  have harg := upperArg_mem_Ioc hW hT
  have hsin_le : Real.sin θ_T ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hT.2
    (by linarith [hcrit.1, hT.1, Real.pi_pos])
  have hneg_ge : -1 ≤ -Real.sin θ_T := by linarith
  have hlt : Real.arcsin (-Real.sin θ_T) < Real.arcsin ((1 - (W + 1) * Real.sin θ_T) / W) :=
    Real.arcsin_lt_arcsin hneg_ge harg.1 harg.2
  have hle : Real.arcsin ((1 - (W + 1) * Real.sin θ_T) / W) ≤ Real.arcsin 1 :=
    Real.arcsin_le_arcsin harg.2
  rw [← Real.sin_neg, Real.arcsin_sin (by linarith [hT.2, Real.pi_pos])
    (by linarith [hcrit.1, hT.1])] at hlt
  rw [Real.arcsin_one] at hle
  rw [nlosUpperAngle_def]
  exact ⟨hlt, hle⟩

/-- At $\theta_R = \theta_R^+$ with $\theta_{\mathrm{crit}}(W) \le \theta_T \le 0$,
$f^\star(\theta_R^+, \theta_T) = W f_{\min}(\theta_T)$. -/
theorem nlosOptimalFreq_nlosUpperAngle (f_A : ℝ) {W θ_T : ℝ} (hW : 1 < W)
    (hT : θ_T ∈ Set.Icc (nlosCritTxAngle W) 0) :
    nlosOptimalFreq f_A (nlosUpperAngle W θ_T) θ_T = W * nlosMinFreq f_A θ_T := by
  have hcrit := nlosCritTxAngle_mem_Ioo hW
  have harg := upperArg_mem_Ioc hW hT
  have hsin_le : Real.sin θ_T ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hT.2
    (by linarith [hcrit.1, hT.1, Real.pi_pos])
  have hIcc : (1 - (W + 1) * Real.sin θ_T) / W ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨(by linarith : (-1 : ℝ) ≤ -Real.sin θ_T).trans harg.1.le, harg.2⟩
  rw [nlosOptimalFreq_def, nlosUpperAngle_def, nlosMinFreq_def, Real.sin_arcsin hIcc.1 hIcc.2]
  have hW0 : W ≠ 0 := by linarith
  have hpos : (1 - (W + 1) * Real.sin θ_T) / W + Real.sin θ_T = (1 - Real.sin θ_T) / W := by
    field_simp [hW0]
    ring
  have hnonneg : 0 ≤ (1 - Real.sin θ_T) / W := div_nonneg (by linarith) (by linarith)
  rw [hpos, abs_of_nonneg hnonneg]
  field_simp [hW0]

/-- NLoS coverage set: the receiver directions $\theta_R \in [-\pi/2, \pi/2]$ at which
$f^\star(\theta_R, \theta_T) \in [f_{\min}(-|\theta_T|), W f_{\min}(-|\theta_T|)]$. -/
noncomputable def nlosCoverageSet (W θ_T : ℝ) : Set ℝ :=
  {θ_R ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) |
    nlosOptimalFreq 1 θ_R θ_T ∈
      Set.Icc (nlosMinFreq 1 (-|θ_T|)) (W * nlosMinFreq 1 (-|θ_T|))}

lemma mem_nlosCoverageSet_def {W θ_T θ_R : ℝ} :
    θ_R ∈ nlosCoverageSet W θ_T ↔
      θ_R ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
        nlosOptimalFreq 1 θ_R θ_T ∈
          Set.Icc (nlosMinFreq 1 (-|θ_T|)) (W * nlosMinFreq 1 (-|θ_T|)) := by
  rfl

/-- Scale-invariance of coverage membership for any reference frequency $f_A > 0$. -/
theorem mem_nlosCoverageSet_iff {f_A W θ_T θ_R : ℝ} (hfA : 0 < f_A) :
    θ_R ∈ nlosCoverageSet W θ_T ↔
      θ_R ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
        nlosOptimalFreq f_A θ_R θ_T ∈
          Set.Icc (nlosMinFreq f_A (-|θ_T|)) (W * nlosMinFreq f_A (-|θ_T|)) := by
  rw [mem_nlosCoverageSet_def]
  refine and_congr_right fun _ ↦ ?_
  have h1 : nlosOptimalFreq f_A θ_R θ_T = f_A * nlosOptimalFreq 1 θ_R θ_T := by
    simp only [nlosOptimalFreq_def]; ring
  have h2 : nlosMinFreq f_A (-|θ_T|) = f_A * nlosMinFreq 1 (-|θ_T|) := by
    simp only [nlosMinFreq_def]; ring
  rw [h1, h2, show W * (f_A * nlosMinFreq 1 (-|θ_T|)) = f_A * (W * nlosMinFreq 1 (-|θ_T|)) by
    ring]
  simp only [Set.mem_Icc, mul_le_mul_iff_right₀ hfA]

/-- Every receiver angle $\theta_R$ in `nlosCoverageSet W θ_T` achieves $P_R^\star = 4 P_T N^2$
at $f = f^\star(\theta_R, \theta_T) \in [f_{\min}, W f_{\min}]$. -/
theorem nlosReceivedPower_eq_optimal_of_mem_nlosCoverageSet {N : ℕ} (P_T : ℝ)
    {c d_A W θ_T θ_R : ℝ} (hc : 0 < c) (hd : 0 < d_A)
    (hT : θ_T ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) (d_R d_T : ℝ)
    (hmem : θ_R ∈ nlosCoverageSet W θ_T) :
    let f_A := c / d_A
    let f := nlosOptimalFreq f_A θ_R θ_T
    f ∈ Set.Icc (nlosMinFreq f_A (-|θ_T|)) (W * nlosMinFreq f_A (-|θ_T|)) ∧
      nlosReceivedPower P_T (nlosRxChannelVec N d_A d_R θ_R (c / f))
        (nlosTxChannelVec N d_A d_T θ_T (c / f)) (-1) = nlosOptimalPower P_T N := by
  have hfA : 0 < c / d_A := div_pos hc hd
  have hcov := (mem_nlosCoverageSet_iff hfA).mp hmem
  refine ⟨hcov.2, ?_⟩
  have hnegT_mem : -|θ_T| ∈ Set.Icc (-(Real.pi / 2)) 0 :=
    ⟨neg_le_neg (abs_le.mpr hT), neg_nonpos.mpr (abs_nonneg θ_T)⟩
  have hmin_pos : 0 < nlosMinFreq (c / d_A) (-|θ_T|) := by
    rw [nlosMinFreq_def]
    refine div_pos hfA ?_
    linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le hnegT_mem.2
      (by linarith [hnegT_mem.1, Real.pi_pos])]
  have hf_pos : 0 < nlosOptimalFreq (c / d_A) θ_R θ_T := hmin_pos.trans_le hcov.2.1
  have hsin : Real.sin θ_R + Real.sin θ_T ≠ 0 := by
    intro h0
    rw [nlosOptimalFreq_def, h0, abs_zero, div_zero] at hf_pos
    exact lt_irrefl 0 hf_pos
  change nlosReceivedPower P_T
      (nlosRxChannelVec N d_A d_R θ_R (c / nlosOptimalFreq (c / d_A) θ_R θ_T))
      (nlosTxChannelVec N d_A d_T θ_T (c / nlosOptimalFreq (c / d_A) θ_R θ_T)) (-1) =
    nlosOptimalPower P_T N
  rw [div_nlosOptimalFreq_eq_nlosOptimalWavelength hc.ne']
  exact nlosReceivedPower_neg_one_nlosOptimalWavelength P_T hd.ne' d_R d_T θ_R θ_T hsin

/-- Reflection symmetry of the NLoS coverage set:
$\theta_R \in C(\theta_T) \iff -\theta_R \in C(-\theta_T)$. -/
theorem mem_nlosCoverageSet_neg {W θ_T θ_R : ℝ} :
    θ_R ∈ nlosCoverageSet W (-θ_T) ↔ -θ_R ∈ nlosCoverageSet W θ_T := by
  simp only [mem_nlosCoverageSet_def, Set.mem_Icc, abs_neg]
  have hfreq : nlosOptimalFreq 1 θ_R (-θ_T) = nlosOptimalFreq 1 (-θ_R) θ_T := by
    rw [nlosOptimalFreq_def, nlosOptimalFreq_def, Real.sin_neg, Real.sin_neg]
    have habs : |Real.sin θ_R + -Real.sin θ_T| = |-Real.sin θ_R + Real.sin θ_T| := by
      rw [← abs_neg]
      ring_nf
    rw [habs]
  rw [hfreq]
  exact and_congr ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩ Iff.rfl

private lemma nlosMinFreq_one_pos {θ_T : ℝ} (hT : θ_T ∈ Set.Icc (-(Real.pi / 2)) 0) :
    0 < nlosMinFreq 1 θ_T := by
  rw [nlosMinFreq_def]
  have hsin_le : Real.sin θ_T ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hT.2
    (by linarith [hT.1, Real.pi_pos])
  exact div_pos one_pos (by linarith)

/-- Exact coverage interval when $-\pi/2 \le \theta_T < \theta_{\mathrm{crit}}(W)$:
the covered set is $[-\pi/2, \theta_R^-]$. -/
theorem nlosCoverageSet_eq_Icc_of_lt {W θ_T : ℝ} (hW : 1 < W)
    (hT : θ_T ∈ Set.Icc (-(Real.pi / 2)) 0) (hlt : θ_T < nlosCritTxAngle W) :
    nlosCoverageSet W θ_T = Set.Icc (-(Real.pi / 2)) (nlosLowerAngle W θ_T) := by
  have hlow := nlosLowerAngle_mem_Ioo hW hT
  have hmin_pos : 0 < nlosMinFreq 1 θ_T := nlosMinFreq_one_pos hT
  ext θ_R
  rw [mem_nlosCoverageSet_def, abs_of_nonpos hT.2, neg_neg, Set.mem_Icc]
  constructor
  · rintro ⟨hR, hf_lo, hf_hi⟩
    refine ⟨hR.1, ?_⟩
    rcases lt_trichotomy θ_R (-θ_T) with h1 | rfl | h1
    · have hmemR : θ_R ∈ Set.Ico (-(Real.pi / 2)) (-θ_T) := ⟨hR.1, h1⟩
      have hmemL : nlosLowerAngle W θ_T ∈ Set.Ico (-(Real.pi / 2)) (-θ_T) := ⟨hlow.1.le, hlow.2⟩
      rw [← nlosOptimalFreq_nlosLowerAngle 1 hW hT] at hf_hi
      by_contra hgt
      push Not at hgt
      have := (strictMonoOn_nlosOptimalFreq_left one_pos hT) hmemL hmemR hgt
      linarith
    · have hzero : nlosOptimalFreq 1 (-θ_T) θ_T = 0 := by
        rw [nlosOptimalFreq_def, Real.sin_neg, neg_add_cancel, abs_zero, div_zero]
      linarith
    · have hTgt : -(Real.pi / 2) < θ_T := by linarith [h1, hR.2]
      have hTIoc : θ_T ∈ Set.Ioc (-(Real.pi / 2)) 0 := ⟨hTgt, hT.2⟩
      have hnot : ¬ (nlosOptimalFreq 1 (Real.pi / 2) θ_T ≤ W * nlosMinFreq 1 θ_T) := by
        rw [nlosOptimalFreq_pi_div_two_le_iff one_pos hW hTIoc]
        exact not_le.mpr hlt
      have hle_R : nlosOptimalFreq 1 (Real.pi / 2) θ_T ≤ nlosOptimalFreq 1 θ_R θ_T := by
        rcases eq_or_lt_of_le hR.2 with rfl | hlt_pi
        · exact le_rfl
        · exact (strictAntiOn_nlosOptimalFreq_right one_pos hT
            ⟨h1, hlt_pi.le⟩ ⟨by linarith [h1, hR.2], le_rfl⟩ hlt_pi).le
      linarith
  · intro hR
    have hmemR : θ_R ∈ Set.Ico (-(Real.pi / 2)) (-θ_T) := ⟨hR.1, hR.2.trans_lt hlow.2⟩
    have hmemL : nlosLowerAngle W θ_T ∈ Set.Ico (-(Real.pi / 2)) (-θ_T) := ⟨hlow.1.le, hlow.2⟩
    have hRIcc : θ_R ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨hR.1, hR.2.trans (hlow.2.le.trans (by linarith [hT.1]))⟩
    have hsin_ne : Real.sin θ_R + Real.sin θ_T ≠ 0 := by
      have hlt_sin : Real.sin θ_R < Real.sin (-θ_T) :=
        Real.strictMonoOn_sin hRIcc ⟨by linarith [hT.2, Real.pi_pos], by linarith [hT.1]⟩
          (hR.2.trans_lt hlow.2)
      rw [Real.sin_neg] at hlt_sin
      linarith
    refine ⟨hRIcc, nlosMinFreq_le_nlosOptimalFreq one_pos θ_R hT hsin_ne, ?_⟩
    rw [← nlosOptimalFreq_nlosLowerAngle 1 hW hT]
    rcases eq_or_lt_of_le hR.2 with rfl | hltL
    · exact le_rfl
    · exact (strictMonoOn_nlosOptimalFreq_left one_pos hT hmemR hmemL hltL).le

/-- Exact coverage union when $\theta_{\mathrm{crit}}(W) \le \theta_T \le 0$:
the covered set is $[-\pi/2, \theta_R^-] \cup [\theta_R^+, \pi/2]$. -/
theorem nlosCoverageSet_eq_union_of_le {W θ_T : ℝ} (hW : 1 < W)
    (hT : θ_T ∈ Set.Icc (nlosCritTxAngle W) 0) :
    nlosCoverageSet W θ_T =
      Set.Icc (-(Real.pi / 2)) (nlosLowerAngle W θ_T) ∪
        Set.Icc (nlosUpperAngle W θ_T) (Real.pi / 2) := by
  have hcrit := nlosCritTxAngle_mem_Ioo hW
  have hTIcc : θ_T ∈ Set.Icc (-(Real.pi / 2)) 0 := ⟨hcrit.1.le.trans hT.1, hT.2⟩
  have hlow := nlosLowerAngle_mem_Ioo hW hTIcc
  have hupp := nlosUpperAngle_mem_Ioc hW hT
  have hmin_pos : 0 < nlosMinFreq 1 θ_T := nlosMinFreq_one_pos hTIcc
  ext θ_R
  rw [mem_nlosCoverageSet_def, abs_of_nonpos hT.2, neg_neg, Set.mem_union, Set.mem_Icc,
    Set.mem_Icc]
  constructor
  · rintro ⟨hR, hf_lo, hf_hi⟩
    rcases lt_trichotomy θ_R (-θ_T) with h1 | rfl | h1
    · left
      refine ⟨hR.1, ?_⟩
      rw [← nlosOptimalFreq_nlosLowerAngle 1 hW hTIcc] at hf_hi
      by_contra hgt
      push Not at hgt
      have := (strictMonoOn_nlosOptimalFreq_left one_pos hTIcc)
        ⟨hlow.1.le, hlow.2⟩ ⟨hR.1, h1⟩ hgt
      linarith
    · have hzero : nlosOptimalFreq 1 (-θ_T) θ_T = 0 := by
        rw [nlosOptimalFreq_def, Real.sin_neg, neg_add_cancel, abs_zero, div_zero]
      linarith
    · right
      refine ⟨?_, hR.2⟩
      rw [← nlosOptimalFreq_nlosUpperAngle 1 hW hT] at hf_hi
      by_contra hlt
      push Not at hlt
      have := (strictAntiOn_nlosOptimalFreq_right one_pos hTIcc)
        ⟨h1, hR.2⟩ ⟨hupp.1, hupp.2⟩ hlt
      linarith
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hRIcc : θ_R ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨h1, h2.trans (hlow.2.le.trans (by linarith [hTIcc.1]))⟩
      have hsin_ne : Real.sin θ_R + Real.sin θ_T ≠ 0 := by
        have hlt_sin : Real.sin θ_R < Real.sin (-θ_T) :=
          Real.strictMonoOn_sin hRIcc ⟨by linarith [hT.2, Real.pi_pos], by linarith [hTIcc.1]⟩
            (h2.trans_lt hlow.2)
        rw [Real.sin_neg] at hlt_sin
        linarith
      refine ⟨hRIcc, nlosMinFreq_le_nlosOptimalFreq one_pos θ_R hTIcc hsin_ne, ?_⟩
      rw [← nlosOptimalFreq_nlosLowerAngle 1 hW hTIcc]
      rcases eq_or_lt_of_le h2 with rfl | hltL
      · exact le_rfl
      · exact (strictMonoOn_nlosOptimalFreq_left one_pos hTIcc
          ⟨h1, h2.trans_lt hlow.2⟩ ⟨hlow.1.le, hlow.2⟩ hltL).le
    · have hRIcc : θ_R ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨(by linarith [hT.2, Real.pi_pos] : -(Real.pi / 2) ≤ -θ_T).trans (hupp.1.le.trans h1), h2⟩
      have hsin_ne : Real.sin θ_R + Real.sin θ_T ≠ 0 := by
        have hlt_sin : Real.sin (-θ_T) < Real.sin θ_R :=
          Real.strictMonoOn_sin ⟨by linarith [hT.2, Real.pi_pos], by linarith [hTIcc.1]⟩ hRIcc
            (hupp.1.trans_le h1)
        rw [Real.sin_neg] at hlt_sin
        linarith
      refine ⟨hRIcc, nlosMinFreq_le_nlosOptimalFreq one_pos θ_R hTIcc hsin_ne, ?_⟩
      rw [← nlosOptimalFreq_nlosUpperAngle 1 hW hT]
      rcases eq_or_lt_of_le h1 with rfl | hgtU
      · exact le_rfl
      · exact (strictAntiOn_nlosOptimalFreq_right one_pos hTIcc
          ⟨hupp.1, hupp.2⟩ ⟨hupp.1.trans hgtU, h2⟩ hgtU).le

/-- NLoS coverage $C(W, \theta_T)$ (Eq. 29), extended symmetrically via $-|\theta_T|$ to all
$\theta_T \in [-\pi/2, \pi/2]$. -/
noncomputable def nlosCoverage (W θ_T : ℝ) : ℝ :=
  let t := -|θ_T|
  if t < nlosCritTxAngle W then nlosLowerAngle W t + Real.pi / 2
  else Real.pi + nlosLowerAngle W t - nlosUpperAngle W t

lemma nlosCoverage_def (W θ_T : ℝ) :
    nlosCoverage W θ_T =
      let t := -|θ_T|
      if t < nlosCritTxAngle W then nlosLowerAngle W t + Real.pi / 2
      else Real.pi + nlosLowerAngle W t - nlosUpperAngle W t := by
  rfl

/-- Symmetry of the NLoS coverage in the transmitter angle: $C(W, -\theta_T) = C(W, \theta_T)$. -/
@[simp]
theorem nlosCoverage_neg (W θ_T : ℝ) : nlosCoverage W (-θ_T) = nlosCoverage W θ_T := by
  simp only [nlosCoverage_def, abs_neg]

/-- Piecewise Eq. (29) formula for `nlosCoverage W θ_T` when $\theta_T \le 0$. -/
theorem nlosCoverage_of_nonpos (W : ℝ) {θ_T : ℝ} (hT : θ_T ≤ 0) :
    nlosCoverage W θ_T =
      if θ_T < nlosCritTxAngle W then nlosLowerAngle W θ_T + Real.pi / 2
      else Real.pi + nlosLowerAngle W θ_T - nlosUpperAngle W θ_T := by
  rw [nlosCoverage_def, abs_of_nonpos hT, neg_neg]

private lemma preimage_neg_Icc (a b : ℝ) :
    (fun x : ℝ ↦ -x) ⁻¹' Set.Icc a b = Set.Icc (-b) (-a) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_Icc]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma volume_nlosCoverageSet_nonpos {W θ_T : ℝ} (hW : 1 < W)
    (hT : θ_T ∈ Set.Icc (-(Real.pi / 2)) 0) :
    (MeasureTheory.volume (nlosCoverageSet W θ_T)).toReal = nlosCoverage W θ_T := by
  rw [nlosCoverage_of_nonpos W hT.2]
  have hlow := nlosLowerAngle_mem_Ioo hW hT
  by_cases hlt : θ_T < nlosCritTxAngle W
  · simp only [hlt, ↓reduceIte]
    rw [nlosCoverageSet_eq_Icc_of_lt hW hT hlt, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith [hlow.1])]
    ring
  · simp only [hlt, ↓reduceIte]
    have hTge : θ_T ∈ Set.Icc (nlosCritTxAngle W) 0 := ⟨not_lt.mp hlt, hT.2⟩
    have hupp := nlosUpperAngle_mem_Ioc hW hTge
    rw [nlosCoverageSet_eq_union_of_le hW hTge]
    have hdisj : Disjoint (Set.Icc (-(Real.pi / 2)) (nlosLowerAngle W θ_T))
        (Set.Icc (nlosUpperAngle W θ_T) (Real.pi / 2)) := by
      rw [Set.disjoint_iff]
      intro x ⟨hx1, hx2⟩
      linarith [hx1.2, hx2.1, hlow.2, hupp.1]
    rw [MeasureTheory.measure_union hdisj measurableSet_Icc, Real.volume_Icc, Real.volume_Icc,
      ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by linarith [hlow.1]),
      ENNReal.toReal_ofReal (by linarith [hupp.2])]
    ring

/-- The analytical coverage formula `nlosCoverage W θ_T` equals the Lebesgue measure of
`nlosCoverageSet W θ_T` for all $W > 1$ and $\theta_T \in [-\pi/2, \pi/2]$. -/
theorem nlosCoverage_eq_volume_real {W θ_T : ℝ} (hW : 1 < W)
    (hT : θ_T ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    nlosCoverage W θ_T = (MeasureTheory.volume (nlosCoverageSet W θ_T)).toReal := by
  rcases le_total θ_T 0 with hnonpos | hnonneg
  · exact (volume_nlosCoverageSet_nonpos hW ⟨hT.1, hnonpos⟩).symm
  · have hnegT : -θ_T ∈ Set.Icc (-(Real.pi / 2)) 0 := ⟨by linarith [hT.2], by linarith⟩
    have hset : nlosCoverageSet W θ_T = (fun x : ℝ ↦ -x) ⁻¹' nlosCoverageSet W (-θ_T) := by
      ext x
      simp only [Set.mem_preimage, mem_nlosCoverageSet_neg, neg_neg]
    have hlow := nlosLowerAngle_mem_Ioo hW hnegT
    rw [← nlosCoverage_neg W θ_T, nlosCoverage_of_nonpos W hnegT.2, hset]
    by_cases hlt : -θ_T < nlosCritTxAngle W
    · simp only [hlt, ↓reduceIte]
      rw [nlosCoverageSet_eq_Icc_of_lt hW hnegT hlt, preimage_neg_Icc, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith [hlow.1])]
      ring
    · simp only [hlt, ↓reduceIte]
      have hTge : -θ_T ∈ Set.Icc (nlosCritTxAngle W) 0 := ⟨not_lt.mp hlt, hnegT.2⟩
      have hupp := nlosUpperAngle_mem_Ioc hW hTge
      rw [nlosCoverageSet_eq_union_of_le hW hTge, Set.preimage_union, preimage_neg_Icc,
        preimage_neg_Icc]
      have hdisj : Disjoint (Set.Icc (-nlosLowerAngle W (-θ_T)) (-(-(Real.pi / 2))))
          (Set.Icc (-(Real.pi / 2)) (-nlosUpperAngle W (-θ_T))) := by
        rw [Set.disjoint_iff]
        intro x ⟨hx1, hx2⟩
        linarith [hx1.1, hx2.2, hlow.2, hupp.1]
      rw [MeasureTheory.measure_union hdisj measurableSet_Icc, Real.volume_Icc, Real.volume_Icc,
        ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by linarith [hlow.1]),
        ENNReal.toReal_ofReal (by linarith [hupp.2])]
      ring

/-- For every finite frequency range width $W > 1$ and $\theta_T \in [-\pi/2, \pi/2]$, the NLoS
coverage is strictly less than $\pi$. -/
theorem nlosCoverage_lt_pi {W θ_T : ℝ} (hW : 1 < W)
    (hT : θ_T ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    nlosCoverage W θ_T < Real.pi := by
  let t : ℝ := -|θ_T|
  have ht : t ∈ Set.Icc (-(Real.pi / 2)) 0 :=
    ⟨neg_le_neg (abs_le.mpr hT), neg_nonpos.mpr (abs_nonneg θ_T)⟩
  have hlow := nlosLowerAngle_mem_Ioo hW ht
  rw [nlosCoverage_def]
  change (if t < nlosCritTxAngle W then nlosLowerAngle W t + Real.pi / 2
    else Real.pi + nlosLowerAngle W t - nlosUpperAngle W t) < Real.pi
  by_cases hlt : t < nlosCritTxAngle W
  · simp only [hlt, ↓reduceIte]
    have harg : -1 < (1 + (W - 1) * Real.sin t) / W := by
      rw [lt_div_iff₀ (by linarith : 0 < W)]
      nlinarith [Real.neg_one_le_sin t]
    have harg_le : (1 + (W - 1) * Real.sin t) / W ≤ 1 := (lowerArg_mem_Ioo hW ht).2.le
    have harcsin : -(Real.pi / 2) < Real.arcsin ((1 + (W - 1) * Real.sin t) / W) := by
      rw [← Real.arcsin_neg_one]
      exact Real.arcsin_lt_arcsin le_rfl harg harg_le
    rw [nlosLowerAngle_def]
    linarith
  · simp only [hlt, ↓reduceIte]
    have hupp := nlosUpperAngle_mem_Ioc hW ⟨not_lt.mp hlt, ht.2⟩
    linarith [hlow.2, hupp.1]

/-- For fixed $\theta_T \in [-\pi/2, \pi/2]$, the NLoS coverage $C(W, \theta_T)$ is strictly
increasing in the frequency range width $W > 1$. -/
theorem strictMonoOn_nlosCoverage {θ_T : ℝ}
    (hT : θ_T ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    StrictMonoOn (fun W ↦ nlosCoverage W θ_T) (Set.Ioi 1) := by
  intro W₁ hW₁ W₂ hW₂ hWlt
  let t : ℝ := -|θ_T|
  have ht : t ∈ Set.Icc (-(Real.pi / 2)) 0 :=
    ⟨neg_le_neg (abs_le.mpr hT), neg_nonpos.mpr (abs_nonneg θ_T)⟩
  have h1m : 0 < 1 - Real.sin t := by
    have hsin_le : Real.sin t ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le ht.2
      (by linarith [ht.1, Real.pi_pos])
    linarith
  have hW₁_pos : 0 < W₁ := by linarith [hW₁.out]
  have hW₂_pos : 0 < W₂ := by linarith [hW₂.out]
  have hlow_lt : nlosLowerAngle W₁ t < nlosLowerAngle W₂ t := by
    have harg₁ := lowerArg_mem_Ioo hW₁.out ht
    have harg₂ := lowerArg_mem_Ioo hW₂.out ht
    have hle₁ : -1 ≤ (1 + (W₂ - 1) * Real.sin t) / W₂ :=
      (Real.neg_one_le_sin t).trans harg₂.1.le
    have hlt_arg : (1 + (W₂ - 1) * Real.sin t) / W₂ < (1 + (W₁ - 1) * Real.sin t) / W₁ := by
      have heq₁ : (1 + (W₁ - 1) * Real.sin t) / W₁ = Real.sin t + (1 - Real.sin t) / W₁ := by
        field_simp [hW₁_pos.ne']
        ring
      have heq₂ : (1 + (W₂ - 1) * Real.sin t) / W₂ = Real.sin t + (1 - Real.sin t) / W₂ := by
        field_simp [hW₂_pos.ne']
        ring
      rw [heq₁, heq₂]
      linarith [div_lt_div_of_pos_left h1m hW₁_pos hWlt]
    rw [nlosLowerAngle_def, nlosLowerAngle_def]
    linarith [Real.arcsin_lt_arcsin hle₁ hlt_arg harg₁.2.le]
  have hcrit_lt : nlosCritTxAngle W₂ < nlosCritTxAngle W₁ := by
    have h1 := critArg_mem_Ioo hW₁.out
    have h2 := critArg_mem_Ioo hW₂.out
    have hlt_arg : (1 - W₂) / (1 + W₂) < (1 - W₁) / (1 + W₁) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    rw [nlosCritTxAngle_def, nlosCritTxAngle_def]
    exact Real.arcsin_lt_arcsin h2.1.le hlt_arg (h1.2.le.trans zero_le_one)
  dsimp only
  rw [nlosCoverage_def, nlosCoverage_def]
  change (if t < nlosCritTxAngle W₁ then nlosLowerAngle W₁ t + Real.pi / 2
      else Real.pi + nlosLowerAngle W₁ t - nlosUpperAngle W₁ t) <
    (if t < nlosCritTxAngle W₂ then nlosLowerAngle W₂ t + Real.pi / 2
      else Real.pi + nlosLowerAngle W₂ t - nlosUpperAngle W₂ t)
  by_cases h2 : t < nlosCritTxAngle W₂
  · have h1 : t < nlosCritTxAngle W₁ := h2.trans hcrit_lt
    simp only [h1, h2, ↓reduceIte]
    linarith
  · simp only [h2, ↓reduceIte]
    have hTge₂ : t ∈ Set.Icc (nlosCritTxAngle W₂) 0 := ⟨not_lt.mp h2, ht.2⟩
    have hupp₂ := nlosUpperAngle_mem_Ioc hW₂.out hTge₂
    by_cases h1 : t < nlosCritTxAngle W₁
    · simp only [h1, ↓reduceIte]
      linarith [hupp₂.2]
    · simp only [h1, ↓reduceIte]
      have hTge₁ : t ∈ Set.Icc (nlosCritTxAngle W₁) 0 := ⟨not_lt.mp h1, ht.2⟩
      have harg₁ := upperArg_mem_Ioc hW₁.out hTge₁
      have harg₂ := upperArg_mem_Ioc hW₂.out hTge₂
      have hle₂ : -1 ≤ (1 - (W₂ + 1) * Real.sin t) / W₂ :=
        (by linarith [Real.neg_one_le_sin t] : (-1 : ℝ) ≤ -Real.sin t).trans harg₂.1.le
      have hlt_arg : (1 - (W₂ + 1) * Real.sin t) / W₂ < (1 - (W₁ + 1) * Real.sin t) / W₁ := by
        have heq₁ : (1 - (W₁ + 1) * Real.sin t) / W₁ = -Real.sin t + (1 - Real.sin t) / W₁ := by
          field_simp [hW₁_pos.ne']
          ring
        have heq₂ : (1 - (W₂ + 1) * Real.sin t) / W₂ = -Real.sin t + (1 - Real.sin t) / W₂ := by
          field_simp [hW₂_pos.ne']
          ring
        rw [heq₁, heq₂]
        linarith [div_lt_div_of_pos_left h1m hW₁_pos hWlt]
      have hupp_lt : nlosUpperAngle W₂ t < nlosUpperAngle W₁ t := by
        rw [nlosUpperAngle_def, nlosUpperAngle_def]
        exact Real.arcsin_lt_arcsin hle₂ hlt_arg harg₁.2
      linarith

/-- As the frequency range width $W \to \infty$, the NLoS coverage $C(W, \theta_T)$ approaches
the full half-space $\pi$ for every $\theta_T \in [-\pi/2, \pi/2]$. -/
theorem tendsto_nlosCoverage_atTop {θ_T : ℝ}
    (hT : θ_T ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    Filter.Tendsto (fun W ↦ nlosCoverage W θ_T) Filter.atTop (nhds Real.pi) := by
  let t : ℝ := -|θ_T|
  have ht : t ∈ Set.Icc (-(Real.pi / 2)) 0 :=
    ⟨neg_le_neg (abs_le.mpr hT), neg_nonpos.mpr (abs_nonneg θ_T)⟩
  have hdiv : Filter.Tendsto (fun W : ℝ ↦ (1 - Real.sin t) / W) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have hlow_lim : Filter.Tendsto (fun W ↦ nlosLowerAngle W t) Filter.atTop (nhds (-t)) := by
    have hs1 : Filter.Tendsto (fun W ↦ (1 + (W - 1) * Real.sin t) / W)
        Filter.atTop (nhds (Real.sin t)) := by
      have hev : (fun W ↦ (1 + (W - 1) * Real.sin t) / W) =ᶠ[Filter.atTop]
          fun W ↦ Real.sin t + (1 - Real.sin t) / W := by
        filter_upwards [Filter.eventually_gt_atTop 0] with W hW
        field_simp [hW.ne']
        ring
      rw [Filter.tendsto_congr' hev]
      simpa using tendsto_const_nhds.add hdiv
    have harc := (Real.continuous_arcsin.tendsto (Real.sin t)).comp hs1
    rw [Real.arcsin_sin ht.1 (ht.2.trans (by positivity))] at harc
    simpa [nlosLowerAngle_def] using harc.neg
  rcases eq_or_lt_of_le ht.1 with ht_eq | ht_gt
  · have hev : (fun W ↦ nlosCoverage W θ_T) =ᶠ[Filter.atTop]
        fun W ↦ nlosLowerAngle W t + Real.pi / 2 := by
      filter_upwards [Filter.eventually_gt_atTop 1] with W hW
      have hcrit := nlosCritTxAngle_mem_Ioo hW
      rw [nlosCoverage_def]
      change (if t < nlosCritTxAngle W then nlosLowerAngle W t + Real.pi / 2
        else Real.pi + nlosLowerAngle W t - nlosUpperAngle W t) = _
      simp only [ht_eq ▸ hcrit.1, ↓reduceIte]
    rw [Filter.tendsto_congr' hev]
    have hlim := hlow_lim.add (tendsto_const_nhds (x := Real.pi / 2))
    rw [show -t + Real.pi / 2 = Real.pi by linarith] at hlim
    exact hlim
  · have hupp_lim : Filter.Tendsto (fun W ↦ nlosUpperAngle W t) Filter.atTop (nhds (-t)) := by
      have hs2 : Filter.Tendsto (fun W ↦ (1 - (W + 1) * Real.sin t) / W)
          Filter.atTop (nhds (-Real.sin t)) := by
        have hev : (fun W ↦ (1 - (W + 1) * Real.sin t) / W) =ᶠ[Filter.atTop]
            fun W ↦ -Real.sin t + (1 - Real.sin t) / W := by
          filter_upwards [Filter.eventually_gt_atTop 0] with W hW
          field_simp [hW.ne']
          ring
        rw [Filter.tendsto_congr' hev]
        simpa using tendsto_const_nhds.add hdiv
      have harc := (Real.continuous_arcsin.tendsto (-Real.sin t)).comp hs2
      rw [← Real.sin_neg, Real.arcsin_sin (by linarith [ht.2, Real.pi_pos])
        (by linarith [ht.1])] at harc
      dsimp only [Function.comp_def] at harc
      simpa only [nlosUpperAngle_def] using harc
    have hcrit_lim :
        Filter.Tendsto (fun W ↦ nlosCritTxAngle W) Filter.atTop (nhds (-(Real.pi / 2))) := by
      have hadd1 : Filter.Tendsto (fun W : ℝ ↦ 1 + W) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop.mpr fun b ↦
          Filter.eventually_atTop.mpr ⟨b - 1, fun W hW ↦ by linarith⟩
      have hdiv2 : Filter.Tendsto (fun W : ℝ ↦ 2 / (1 + W)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hadd1
      have harg : Filter.Tendsto (fun W : ℝ ↦ (1 - W) / (1 + W)) Filter.atTop (nhds (-1)) := by
        have hev : (fun W : ℝ ↦ (1 - W) / (1 + W)) =ᶠ[Filter.atTop]
            fun W ↦ 2 / (1 + W) - 1 := by
          filter_upwards [Filter.eventually_gt_atTop 0] with W hW
          have h1W : 1 + W ≠ 0 := by linarith
          field_simp [h1W]
          ring
        rw [Filter.tendsto_congr' hev]
        simpa using hdiv2.sub tendsto_const_nhds
      have harc := (Real.continuous_arcsin.tendsto (-1)).comp harg
      rw [Real.arcsin_neg_one] at harc
      dsimp only [Function.comp_def] at harc
      simpa only [nlosCritTxAngle_def] using harc
    have hev_crit : ∀ᶠ W in Filter.atTop, nlosCritTxAngle W ≤ t :=
      hcrit_lim.eventually (ge_mem_nhds ht_gt)
    have hev : (fun W ↦ nlosCoverage W θ_T) =ᶠ[Filter.atTop]
        fun W ↦ Real.pi + nlosLowerAngle W t - nlosUpperAngle W t := by
      filter_upwards [hev_crit] with W hW
      rw [nlosCoverage_def]
      change (if t < nlosCritTxAngle W then nlosLowerAngle W t + Real.pi / 2
        else Real.pi + nlosLowerAngle W t - nlosUpperAngle W t) = _
      simp only [not_lt.mpr hW, ↓reduceIte]
    rw [Filter.tendsto_congr' hev]
    have hlim := ((tendsto_const_nhds (x := Real.pi)).add hlow_lim).sub hupp_lim
    simpa using hlim

end Papers.arxiv_2511_09384
