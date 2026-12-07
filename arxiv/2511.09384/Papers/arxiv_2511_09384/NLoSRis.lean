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

public import Papers.arxiv_2511_09384.NLoS
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import TauCeti.Probability.Distributions.Chi.Moments
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
public import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Comparison of Frequency-Domain FIS and Reconfigurable Intelligent Surfaces

Formalization of Section III-D of `arXiv:2511.09384v2`, covering continuous RIS phase-shift
optimization, exact mean received power for unit-modulus channel models, the circularly symmetric
complex Gaussian $\mathcal{CN}(0, N)$ scaling law, and the $4\times$ asymptotic FIS/RIS power
ratio.

## Main declarations

- `Papers.arxiv_2511_09384.risOptimalPhase`,
  `Papers.arxiv_2511_09384.risOptimalMatrix`: globally optimal RIS phase shifts
  $\boldsymbol{\Theta}^\star$.
- `Papers.arxiv_2511_09384.nlosReceivedPower_fisPhaseMatrix_le_risOptimalMatrix`: global
  optimality of $\boldsymbol{\Theta}^\star$ among all diagonal phase-shift matrices.
- `Papers.arxiv_2511_09384.nlosReceivedPower_risOptimalMatrix_of_norm_eq_one`,
  `Papers.arxiv_2511_09384.nlosReceivedPower_risOptimalMatrix_le_nlosOptimalPower`: exact
  unit-modulus RIS maximum received power $P_T (N + \lvert \mathbf{h}_R \mathbf{h}_T \rvert)^2$
  and comparison bound against $4 P_T N^2$.
- `Papers.arxiv_2511_09384.risExpectedPower_eq`,
  `Papers.arxiv_2511_09384.risExpectedPower_uniform_eq`: expected optimal RIS power under any
  unit-modulus probability law and for i.i.d. $\mathcal{U}[-\pi/2, \pi/2]$ angles.
- `Papers.arxiv_2511_09384.integral_norm_properComplexGaussianMeasure`,
  `Papers.arxiv_2511_09384.integral_norm_sq_properComplexGaussianMeasure`,
  `Papers.arxiv_2511_09384.risGaussianApproxMean`: exact $\mathcal{CN}(0, N)$ Rayleigh/chi
  moments and mean RIS power $P_T (N^2 + \sqrt{\pi N} N + N)$.
- `Papers.arxiv_2511_09384.tendsto_nlosOptimalPower_div_risGaussianApproxMean`: asymptotic
  $4\times$ power gain of FIS over RIS as $N \to \infty$.

## Source correspondence

- Source: `arXiv:2511.09384v2` (`main.tex`), Section III-D
  (`\label{sec:ris}`, Footnote 2, and
  unlabeled Equation (35)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_09384

open scoped ComplexOrder

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Matrix

/-! ### Section III-D: Optimal RIS Phase Shifts and Power Comparison -/

/-- Globally optimal RIS phase shift
$\theta_n^\star = -\arg([\mathbf{h}_R]_n [\mathbf{h}_T]_n) + \arg(-\mathbf{h}_R\mathbf{h}_T)$. -/
noncomputable def risOptimalPhase {N : ℕ} (h_R h_T : EuclideanSpace ℂ (Fin N)) (n : Fin N) : ℝ :=
  -Complex.arg (h_R.ofLp n * h_T.ofLp n) + Complex.arg (-rowColInner h_R h_T)

lemma risOptimalPhase_def {N : ℕ} (h_R h_T : EuclideanSpace ℂ (Fin N)) (n : Fin N) :
    risOptimalPhase h_R h_T n =
      -Complex.arg (h_R.ofLp n * h_T.ofLp n) + Complex.arg (-rowColInner h_R h_T) := by
  rfl

/-- Globally optimal RIS diagonal phase-shift matrix $\boldsymbol{\Theta}^\star$. -/
noncomputable def risOptimalMatrix {N : ℕ} (h_R h_T : EuclideanSpace ℂ (Fin N)) :
    Matrix (Fin N) (Fin N) ℂ :=
  fisPhaseMatrix N (risOptimalPhase h_R h_T)

lemma risOptimalMatrix_def {N : ℕ} (h_R h_T : EuclideanSpace ℂ (Fin N)) :
    risOptimalMatrix h_R h_T = fisPhaseMatrix N (risOptimalPhase h_R h_T) := by
  rfl

/-- Upper bound on NLoS received signal power for any diagonal phase-shift matrix
$\boldsymbol{\Theta} = \mathrm{diag}(e^{j\phi_1}, \dots, e^{j\phi_N})$. -/
theorem nlosReceivedPower_fisPhaseMatrix_le_sum {N : ℕ} {P_T : ℝ} (hPT : 0 ≤ P_T)
    (h_R h_T : EuclideanSpace ℂ (Fin N)) (ϕ : Fin N → ℝ) :
    nlosReceivedPower P_T h_R h_T (fisPhaseMatrix N ϕ) ≤
      P_T * (∑ n : Fin N, ‖h_R.ofLp n * h_T.ofLp n‖ + ‖rowColInner h_R h_T‖) ^ 2 := by
  rw [nlosReceivedPower_def, nlosChannel_fisPhaseMatrix]
  refine mul_le_mul_of_nonneg_left ?_ hPT
  have hnorm :
      ‖(∑ n : Fin N, h_R.ofLp n * Complex.exp (Complex.I * (ϕ n : ℂ)) * h_T.ofLp n) -
          rowColInner h_R h_T‖ ≤
        ∑ n : Fin N, ‖h_R.ofLp n * h_T.ofLp n‖ + ‖rowColInner h_R h_T‖ := by
    have hsum :
        ‖∑ n : Fin N, h_R.ofLp n * Complex.exp (Complex.I * (ϕ n : ℂ)) * h_T.ofLp n‖ ≤
          ∑ n : Fin N, ‖h_R.ofLp n * h_T.ofLp n‖ := by
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ ↦ ?_)
      rw [norm_mul, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, norm_mul]
    exact (norm_sub_le _ _).trans (add_le_add_left hsum _)
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm

private lemma mul_exp_neg_arg_eq_norm (x : ℂ) :
    x * Complex.exp (Complex.I * ((-Complex.arg x : ℝ) : ℂ)) = (‖x‖ : ℂ) := by
  nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I x]
  rw [mul_assoc, ← Complex.exp_add]
  have hzero : (Complex.arg x : ℂ) * Complex.I + Complex.I * ((-Complex.arg x : ℝ) : ℂ) = 0 := by
    push_cast
    ring
  rw [hzero, Complex.exp_zero, mul_one]

/-- Exact NLoS channel achieved by $\boldsymbol{\Theta}^\star$: all reflected terms align with
the specular term $-\mathbf{h}_R \mathbf{h}_T$. -/
theorem nlosChannel_risOptimalMatrix {N : ℕ} (h_R h_T : EuclideanSpace ℂ (Fin N)) :
    nlosChannel h_R h_T (risOptimalMatrix h_R h_T) =
      (((∑ n : Fin N, ‖h_R.ofLp n * h_T.ofLp n‖) + ‖rowColInner h_R h_T‖ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Complex.arg (-rowColInner h_R h_T) : ℂ)) := by
  rw [risOptimalMatrix_def, nlosChannel_fisPhaseMatrix]
  have hsum :
      (∑ n : Fin N, h_R.ofLp n *
          Complex.exp (Complex.I * (risOptimalPhase h_R h_T n : ℂ)) * h_T.ofLp n) =
        (((∑ n : Fin N, ‖h_R.ofLp n * h_T.ofLp n‖ : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (Complex.arg (-rowColInner h_R h_T) : ℂ)) := by
    have hentry (n : Fin N) :
        h_R.ofLp n * Complex.exp (Complex.I * (risOptimalPhase h_R h_T n : ℂ)) * h_T.ofLp n =
          (‖h_R.ofLp n * h_T.ofLp n‖ : ℂ) *
            Complex.exp (Complex.I * (Complex.arg (-rowColInner h_R h_T) : ℂ)) := by
      rw [risOptimalPhase_def, Complex.ofReal_add, mul_add, Complex.exp_add]
      calc
        h_R.ofLp n * (Complex.exp (Complex.I *
            ((-Complex.arg (h_R.ofLp n * h_T.ofLp n) : ℝ) : ℂ))
            * Complex.exp (Complex.I * (Complex.arg (-rowColInner h_R h_T) : ℂ))) * h_T.ofLp n
          = (h_R.ofLp n * h_T.ofLp n *
              Complex.exp (Complex.I * ((-Complex.arg (h_R.ofLp n * h_T.ofLp n) : ℝ) : ℂ))) *
              Complex.exp (Complex.I * (Complex.arg (-rowColInner h_R h_T) : ℂ)) := by ring
        _ = (‖h_R.ofLp n * h_T.ofLp n‖ : ℂ) *
              Complex.exp (Complex.I * (Complex.arg (-rowColInner h_R h_T) : ℂ)) := by
            rw [mul_exp_neg_arg_eq_norm]
    simp_rw [hentry, ← Finset.sum_mul, Complex.ofReal_sum]
  have hspec :
      -rowColInner h_R h_T =
        (‖rowColInner h_R h_T‖ : ℂ) *
          Complex.exp (Complex.I * (Complex.arg (-rowColInner h_R h_T) : ℂ)) := by
    nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I (-rowColInner h_R h_T)]
    rw [norm_neg, mul_comm Complex.I _]
  calc
    (∑ n : Fin N, h_R.ofLp n *
        Complex.exp (Complex.I * (risOptimalPhase h_R h_T n : ℂ)) * h_T.ofLp n) -
      rowColInner h_R h_T
      = (((∑ n : Fin N, ‖h_R.ofLp n * h_T.ofLp n‖ : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (Complex.arg (-rowColInner h_R h_T) : ℂ)) +
        (-rowColInner h_R h_T) := by
          rw [sub_eq_add_neg, hsum]
    _ = (((∑ n : Fin N, ‖h_R.ofLp n * h_T.ofLp n‖ : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (Complex.arg (-rowColInner h_R h_T) : ℂ)) +
        ((‖rowColInner h_R h_T‖ : ℂ) *
          Complex.exp (Complex.I * (Complex.arg (-rowColInner h_R h_T) : ℂ))) :=
          congrArg (_ + ·) hspec
    _ = (((∑ n : Fin N, ‖h_R.ofLp n * h_T.ofLp n‖) + ‖rowColInner h_R h_T‖ : ℝ) : ℂ) *
          Complex.exp (Complex.I * (Complex.arg (-rowColInner h_R h_T) : ℂ)) := by
          push_cast
          ring

/-- Received signal power achieved by $\boldsymbol{\Theta}^\star$. -/
theorem nlosReceivedPower_risOptimalMatrix {N : ℕ} (P_T : ℝ)
    (h_R h_T : EuclideanSpace ℂ (Fin N)) :
    nlosReceivedPower P_T h_R h_T (risOptimalMatrix h_R h_T) =
      P_T * (∑ n : Fin N, ‖h_R.ofLp n * h_T.ofLp n‖ + ‖rowColInner h_R h_T‖) ^ 2 := by
  rw [nlosReceivedPower_def, nlosChannel_risOptimalMatrix, norm_mul,
    Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]

/-- Global optimality of $\boldsymbol{\Theta}^\star$ (`\label{eq:prob-obj-ris1}`–
`\label{eq:Theta-star}`): for $P_T \ge 0$ and every diagonal phase-shift matrix
$\boldsymbol{\Theta} = \mathrm{diag}(e^{j\phi_1}, \dots, e^{j\phi_N})$,
$P_R(\boldsymbol{\Theta}) \le P_R(\boldsymbol{\Theta}^\star)$. -/
theorem nlosReceivedPower_fisPhaseMatrix_le_risOptimalMatrix {N : ℕ} {P_T : ℝ} (hPT : 0 ≤ P_T)
    (h_R h_T : EuclideanSpace ℂ (Fin N)) (ϕ : Fin N → ℝ) :
    nlosReceivedPower P_T h_R h_T (fisPhaseMatrix N ϕ) ≤
      nlosReceivedPower P_T h_R h_T (risOptimalMatrix h_R h_T) := by
  rw [nlosReceivedPower_risOptimalMatrix]
  exact nlosReceivedPower_fisPhaseMatrix_le_sum hPT h_R h_T ϕ

/-- Maximum RIS received signal power for unit-modulus channel vectors:
$P_R^\star = P_T (N + \lvert \mathbf{h}_R \mathbf{h}_T \rvert)^2$. -/
theorem nlosReceivedPower_risOptimalMatrix_of_norm_eq_one {N : ℕ} (P_T : ℝ)
    {h_R h_T : EuclideanSpace ℂ (Fin N)} (hR : ∀ n, ‖h_R.ofLp n‖ = 1)
    (hT : ∀ n, ‖h_T.ofLp n‖ = 1) :
    nlosReceivedPower P_T h_R h_T (risOptimalMatrix h_R h_T) =
      P_T * ((N : ℝ) + ‖rowColInner h_R h_T‖) ^ 2 := by
  rw [nlosReceivedPower_risOptimalMatrix]
  have hsum : ∑ n : Fin N, ‖h_R.ofLp n * h_T.ofLp n‖ = (N : ℝ) := by
    simp only [norm_mul, hR, hT, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hsum]

/-- Far-field ULA specialization of `\label{eq:pr-ris}`. -/
theorem nlosReceivedPower_risOptimalMatrix_channelVec {N : ℕ}
    (P_T d_A d_R d_T θ_R θ_T lam : ℝ) :
    let h_R := nlosRxChannelVec N d_A d_R θ_R lam
    let h_T := nlosTxChannelVec N d_A d_T θ_T lam
    nlosReceivedPower P_T h_R h_T (risOptimalMatrix h_R h_T) =
      P_T * ((N : ℝ) + ‖rowColInner h_R h_T‖) ^ 2 := by
  dsimp only
  refine nlosReceivedPower_risOptimalMatrix_of_norm_eq_one P_T (fun n ↦ ?_) (fun n ↦ ?_)
  · rw [nlosRxChannelVec_def, norm_losChannelVec_apply]
  · rw [nlosTxChannelVec_def, norm_losChannelVec_apply]

private lemma norm_rowColInner_le_nat_of_norm_eq_one {N : ℕ}
    {h_R h_T : EuclideanSpace ℂ (Fin N)} (hR : ∀ n, ‖h_R.ofLp n‖ = 1)
    (hT : ∀ n, ‖h_T.ofLp n‖ = 1) :
    ‖rowColInner h_R h_T‖ ≤ (N : ℝ) := by
  have hnormR : ‖h_R‖ = Real.sqrt N := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), EuclideanSpace.norm_sq_eq,
      Real.sq_sqrt (Nat.cast_nonneg N)]
    simp only [hR, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
  have hnormT : ‖h_T‖ = Real.sqrt N := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), EuclideanSpace.norm_sq_eq,
      Real.sq_sqrt (Nat.cast_nonneg N)]
    simp only [hT, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
  calc
    ‖rowColInner h_R h_T‖ ≤ ‖h_R‖ * ‖h_T‖ := norm_rowColInner_le h_R h_T
    _ = Real.sqrt N * Real.sqrt N := by rw [hnormR, hnormT]
    _ = (N : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg N)

/-- Comparison bound (Footnote 2 of Section III-D): for unit-modulus channels and $P_T \ge 0$,
the RIS optimum satisfies $P_T (N + \lvert \mathbf{h}_R \mathbf{h}_T \rvert)^2 \le 4 P_T N^2$. -/
theorem nlosReceivedPower_risOptimalMatrix_le_nlosOptimalPower {N : ℕ} {P_T : ℝ} (hPT : 0 ≤ P_T)
    {h_R h_T : EuclideanSpace ℂ (Fin N)} (hR : ∀ n, ‖h_R.ofLp n‖ = 1)
    (hT : ∀ n, ‖h_T.ofLp n‖ = 1) :
    nlosReceivedPower P_T h_R h_T (risOptimalMatrix h_R h_T) ≤ nlosOptimalPower P_T N := by
  rw [nlosReceivedPower_risOptimalMatrix_of_norm_eq_one P_T hR hT, nlosOptimalPower_def]
  have hcs := norm_rowColInner_le_nat_of_norm_eq_one hR hT
  have hsq : ((N : ℝ) + ‖rowColInner h_R h_T‖) ^ 2 ≤ 4 * (N : ℝ) ^ 2 := by
    calc
      ((N : ℝ) + ‖rowColInner h_R h_T‖) ^ 2
        ≤ (2 * (N : ℝ)) ^ 2 :=
            (sq_le_sq₀ (by positivity) (by positivity)).mpr (by linarith)
      _ = 4 * (N : ℝ) ^ 2 := by ring
  calc
    P_T * ((N : ℝ) + ‖rowColInner h_R h_T‖) ^ 2
      ≤ P_T * (4 * (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hsq hPT
    _ = 4 * P_T * (N : ℝ) ^ 2 := by ring

/-! ### Section III-D: Mean RIS Power and Gaussian Scaling Law -/

private lemma measurable_rowColInner {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {h_R h_T : Ω → EuclideanSpace ℂ (Fin N)} (hmR : Measurable h_R) (hmT : Measurable h_T) :
    Measurable (fun ω ↦ rowColInner (h_R ω) (h_T ω)) := by
  have hcoord (n : Fin N) : Measurable (fun v : EuclideanSpace ℂ (Fin N) ↦ v.ofLp n) :=
    ((continuous_apply n).comp (PiLp.continuous_ofLp (p := 2) (β := fun _ : Fin N ↦ ℂ))).measurable
  simp_rw [rowColInner_def]
  exact Finset.measurable_sum Finset.univ fun n _ ↦
    ((hcoord n).comp hmR).mul ((hcoord n).comp hmT)

/-- Expectation identity for optimal RIS power over any probability
measure with measurable unit-modulus channels:
$\mathbb{E}[P_R^\star] = P_T(N^2 + 2N\mathbb{E}[\lvert\mathbf{h}_R\mathbf{h}_T\rvert] +
\mathbb{E}[\lvert\mathbf{h}_R\mathbf{h}_T\rvert^2])$. -/
theorem risExpectedPower_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {N : ℕ} (P_T : ℝ)
    {h_R h_T : Ω → EuclideanSpace ℂ (Fin N)} (hmR : Measurable h_R) (hmT : Measurable h_T)
    (hR : ∀ ω n, ‖(h_R ω).ofLp n‖ = 1) (hT : ∀ ω n, ‖(h_T ω).ofLp n‖ = 1) :
    ∫ ω, nlosReceivedPower P_T (h_R ω) (h_T ω) (risOptimalMatrix (h_R ω) (h_T ω)) ∂μ =
      P_T * ((N : ℝ) ^ 2 +
        2 * (N : ℝ) * (∫ ω, ‖rowColInner (h_R ω) (h_T ω)‖ ∂μ) +
        ∫ ω, ‖rowColInner (h_R ω) (h_T ω)‖ ^ 2 ∂μ) := by
  have hmeas : Measurable (fun ω ↦ ‖rowColInner (h_R ω) (h_T ω)‖) :=
    (measurable_rowColInner hmR hmT).norm
  have hbound (ω : Ω) : ‖rowColInner (h_R ω) (h_T ω)‖ ≤ (N : ℝ) :=
    norm_rowColInner_le_nat_of_norm_eq_one (hR ω) (hT ω)
  have hint1 : Integrable (fun ω ↦ ‖rowColInner (h_R ω) (h_T ω)‖) μ :=
    Integrable.of_bound hmeas.aestronglyMeasurable (N : ℝ) (ae_of_all μ fun ω ↦ by
      simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hbound ω)
  have hint2 : Integrable (fun ω ↦ ‖rowColInner (h_R ω) (h_T ω)‖ ^ 2) μ := by
    refine Integrable.of_bound (hmeas.pow_const 2).aestronglyMeasurable ((N : ℝ) ^ 2)
      (ae_of_all μ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg N)).mpr (hbound ω)
  have hint_const : Integrable (fun _ : Ω ↦ (N : ℝ) ^ 2) μ := integrable_const _
  have hint_lin : Integrable (fun ω ↦ 2 * (N : ℝ) * ‖rowColInner (h_R ω) (h_T ω)‖) μ :=
    hint1.const_mul _
  have hint12 : Integrable (fun ω ↦ (N : ℝ) ^ 2 + 2 * (N : ℝ) * ‖rowColInner (h_R ω) (h_T ω)‖) μ :=
    hint_const.add hint_lin
  have hrew (ω : Ω) :
      nlosReceivedPower P_T (h_R ω) (h_T ω) (risOptimalMatrix (h_R ω) (h_T ω)) =
        P_T * ((N : ℝ) ^ 2 + 2 * (N : ℝ) * ‖rowColInner (h_R ω) (h_T ω)‖ +
          ‖rowColInner (h_R ω) (h_T ω)‖ ^ 2) := by
    rw [nlosReceivedPower_risOptimalMatrix_of_norm_eq_one P_T (hR ω) (hT ω)]
    ring
  simp_rw [hrew]
  rw [integral_const_mul, integral_add hint12 hint2,
    integral_add hint_const hint_lin, integral_const, smul_eq_mul, probReal_univ,
    one_mul, integral_const_mul]

/-- Specialization of `\label{eq:gain-ris-mean1}` to independent uniform angles
$\theta_R, \theta_T \sim \mathcal{U}[-\pi/2, \pi/2]$. -/
theorem risExpectedPower_uniform_eq {N : ℕ} (P_T d_A d_R d_T lam : ℝ) :
    let uMeas := uniformMeasure (-(Real.pi / 2)) (Real.pi / 2)
    let h_R : ℝ × ℝ → EuclideanSpace ℂ (Fin N) := fun θ ↦ nlosRxChannelVec N d_A d_R θ.1 lam
    let h_T : ℝ × ℝ → EuclideanSpace ℂ (Fin N) := fun θ ↦ nlosTxChannelVec N d_A d_T θ.2 lam
    ∫ θ, nlosReceivedPower P_T (h_R θ) (h_T θ) (risOptimalMatrix (h_R θ) (h_T θ))
        ∂(uMeas.prod uMeas) =
      P_T * ((N : ℝ) ^ 2 +
        2 * (N : ℝ) * (∫ θ, ‖rowColInner (h_R θ) (h_T θ)‖ ∂(uMeas.prod uMeas)) +
        ∫ θ, ‖rowColInner (h_R θ) (h_T θ)‖ ^ 2 ∂(uMeas.prod uMeas)) := by
  have hlt : -(Real.pi / 2) < Real.pi / 2 := by linarith [Real.pi_pos]
  let _ : IsProbabilityMeasure (uniformMeasure (-(Real.pi / 2)) (Real.pi / 2)) :=
    isProbabilityMeasure_uniformMeasure hlt
  have hcont_los (d : ℝ) : Continuous (fun t : ℝ ↦ losChannelVec N d_A d t lam) := by
    have heq :
        (fun t : ℝ ↦ losChannelVec N d_A d t lam) =
          WithLp.toLp 2 ∘ fun t : ℝ ↦ fun n : Fin N ↦
            Complex.exp (-Complex.I * (2 * Real.pi / lam * losDistance N d_A d t n)) := by
      funext t
      apply WithLp.ofLp_injective
      funext n
      exact losChannelVec_apply N d_A d t lam n
    rw [heq]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℂ)).comp
      (f := fun t : ℝ ↦ fun n : Fin N ↦
        Complex.exp (-Complex.I * (2 * Real.pi / lam * losDistance N d_A d t n)))
      (continuous_pi fun n ↦ ?_)
    refine Complex.continuous_exp.comp (continuous_const.mul ?_)
    refine continuous_const.mul (Complex.continuous_ofReal.comp ?_)
    simp only [losDistance_def]
    fun_prop
  have hmR : Measurable (fun θ : ℝ × ℝ ↦ nlosRxChannelVec N d_A d_R θ.1 lam) := by
    have heq :
        (fun θ : ℝ × ℝ ↦ nlosRxChannelVec N d_A d_R θ.1 lam) =
          (fun t : ℝ ↦ losChannelVec N d_A d_R t lam) ∘ Prod.fst := by
      funext θ
      exact nlosRxChannelVec_def N d_A d_R θ.1 lam
    rw [heq]
    exact ((hcont_los d_R).comp continuous_fst).measurable
  have hmT : Measurable (fun θ : ℝ × ℝ ↦ nlosTxChannelVec N d_A d_T θ.2 lam) := by
    have heq :
        (fun θ : ℝ × ℝ ↦ nlosTxChannelVec N d_A d_T θ.2 lam) =
          (fun t : ℝ ↦ losChannelVec N d_A d_T t lam) ∘ Prod.snd := by
      funext θ
      exact nlosTxChannelVec_def N d_A d_T θ.2 lam
    rw [heq]
    exact ((hcont_los d_T).comp continuous_snd).measurable
  exact risExpectedPower_eq _ P_T hmR hmT
    (fun θ n ↦ by rw [nlosRxChannelVec_def, norm_losChannelVec_apply])
    (fun θ n ↦ by rw [nlosTxChannelVec_def, norm_losChannelVec_apply])

/-- Positive semidefiniteness of the $1 \times 1$ scalar variance matrix $N$ for the complex
Gaussian approximation $\mathbf{h}_R \mathbf{h}_T \sim \mathcal{CN}(0, N)$. -/
theorem posSemidef_risGaussianCov (N : ℕ) :
    (Matrix.of fun _ _ : Unit ↦ (N : ℂ)).PosSemidef := by
  have heq :
      (Matrix.of fun _ _ : Unit ↦ (N : ℂ)) = Matrix.diagonal fun _ : Unit ↦ (N : ℂ) := by
    ext ⟨⟩ ⟨⟩
    simp
  rw [heq]
  exact Matrix.PosSemidef.diagonal fun _ : Unit ↦ Nat.cast_nonneg N

/-- First moment $\mathbb{E}[\lvert Z \rvert] = \sqrt{\frac{\pi}{4} N}$ for
$Z \sim \mathcal{CN}(0, N)$ (`N > 0`). -/
theorem integral_norm_properComplexGaussianMeasure {N : ℕ} (hN : 0 < N) :
    ∫ z, ‖z ()‖ ∂properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.of fun _ _ ↦ (N : ℂ)) =
      Real.sqrt (Real.pi / 4 * N) := by
  let C : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ (N : ℂ)
  have hC : C.PosSemidef := posSemidef_risGaussianCov N
  have hdiag : 0 < (C () ()).re := by
    have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    simpa [C] using hpos
  have hmap := map_norm_sub_eval_properComplexGaussianMeasure (0 : Unit → ℂ) hC () hdiag
  have hC_re : (C () ()).re = (N : ℝ) := by simp [C]
  rw [hC_re] at hmap
  have hae : AEMeasurable (fun z : Unit → ℂ ↦ ‖z () - (0 : Unit → ℂ) ()‖)
      (properComplexGaussianMeasure (0 : Unit → ℂ) C) :=
    (by fun_prop : Continuous fun z : Unit → ℂ ↦ ‖z () - (0 : Unit → ℂ) ()‖).aemeasurable
  have hint_eq :
      ∫ z, ‖z ()‖ ∂properComplexGaussianMeasure (0 : Unit → ℂ) C =
        ∫ x, x ∂chiMeasure 2 (Real.sqrt ((N : ℝ) / 2)) := by
    rw [← hmap, integral_map hae (by fun_prop)]
    simp
  rw [hint_eq, integral_id_chiMeasure (by norm_num) (Real.sqrt_pos.mpr (by positivity))]
  have hgam3 : Real.Gamma ((2 + 1 : ℝ) / 2) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [show (2 + 1 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have hgam2 : Real.Gamma ((2 : ℝ) / 2) = 1 := by
    rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one]
  have hsqrtN : Real.sqrt ((N : ℝ) / 2) * Real.sqrt 2 = Real.sqrt N := by
    rw [← Real.sqrt_mul (by positivity), show ((N : ℝ) / 2) * 2 = N by ring]
  have hsqrt_rhs : Real.sqrt (Real.pi / 4 * N) = (1 / 2 : ℝ) * Real.sqrt Real.pi * Real.sqrt N := by
    rw [show Real.pi / 4 * N = ((1 / 2 : ℝ) ^ 2 * Real.pi) * N by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
  rw [hgam3, hgam2, div_one, ← mul_assoc, hsqrtN, hsqrt_rhs]
  ring

/-- Second moment $\mathbb{E}[\lvert Z \rvert^2] = N$ for $Z \sim \mathcal{CN}(0, N)$. -/
theorem integral_norm_sq_properComplexGaussianMeasure (N : ℕ) :
    ∫ z, ‖z ()‖ ^ 2 ∂properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.of fun _ _ ↦ (N : ℂ)) =
      (N : ℝ) := by
  let C : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ (N : ℂ)
  simpa [C] using integral_norm_sq_sub_eval_properComplexGaussianMeasure
    (0 : Unit → ℂ) (posSemidef_risGaussianCov N) ()

/-- Mean RIS received power under the circularly symmetric complex Gaussian approximation
$\mathbf{h}_R \mathbf{h}_T \sim \mathcal{CN}(0, N)$ (Eq. 35, `N > 0`):
$\mathbb{E}[P_R^\star] = P_T (N^2 + \sqrt{\pi N} N + N)$. -/
theorem risGaussianApproxMean (P_T : ℝ) {N : ℕ} (hN : 0 < N) :
    ∫ z, P_T * ((N : ℝ) + ‖z ()‖) ^ 2 ∂properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.of fun _ _ ↦ (N : ℂ)) =
      P_T * ((N : ℝ) ^ 2 + Real.sqrt (Real.pi * N) * N + N) := by
  let μ := properComplexGaussianMeasure (0 : Unit → ℂ) (Matrix.of fun _ _ ↦ (N : ℂ))
  have hint1 : Integrable (fun z : Unit → ℂ ↦ ‖z ()‖) μ :=
    ((memLp_apply_properComplexGaussianMeasure (0 : Unit → ℂ)
      (Matrix.of fun _ _ ↦ (N : ℂ)) () 1 (by simp)).integrable le_rfl).norm
  have hint2 : Integrable (fun z : Unit → ℂ ↦ ‖z ()‖ ^ 2) μ := by
    simpa using integrable_norm_sq_sub_eval_properComplexGaussianMeasure
      (0 : Unit → ℂ) (Matrix.of fun _ _ ↦ (N : ℂ)) ()
  have hint_const : Integrable (fun _ : Unit → ℂ ↦ (N : ℝ) ^ 2) μ := integrable_const _
  have hint_lin : Integrable (fun z : Unit → ℂ ↦ 2 * (N : ℝ) * ‖z ()‖) μ := hint1.const_mul _
  have hint12 : Integrable (fun z : Unit → ℂ ↦ (N : ℝ) ^ 2 + 2 * (N : ℝ) * ‖z ()‖) μ :=
    hint_const.add hint_lin
  have hrew (z : Unit → ℂ) :
      P_T * ((N : ℝ) + ‖z ()‖) ^ 2 = P_T * ((N : ℝ) ^ 2 + 2 * (N : ℝ) * ‖z ()‖ + ‖z ()‖ ^ 2) := by
    ring
  simp_rw [hrew]
  rw [integral_const_mul, integral_add hint12 hint2,
    integral_add hint_const hint_lin, integral_const, smul_eq_mul, probReal_univ,
    one_mul, integral_const_mul]
  change P_T * ((N : ℝ) ^ 2 + 2 * (N : ℝ) *
      (∫ z, ‖z ()‖ ∂μ) + (∫ z, ‖z ()‖ ^ 2 ∂μ)) = _
  rw [integral_norm_properComplexGaussianMeasure hN,
    integral_norm_sq_properComplexGaussianMeasure N]
  have hterm : 2 * (N : ℝ) * Real.sqrt (Real.pi / 4 * N) = Real.sqrt (Real.pi * N) * N := by
    rw [show Real.pi / 4 * N = (1 / 2 : ℝ) ^ 2 * (Real.pi * N) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    ring
  rw [hterm]

/-- Asymptotic $4\times$ power gain of FIS over RIS (Section III-D): for $P_T > 0$, as
$N \to \infty$, the ratio of FIS maximum power $4 P_T N^2$ to the Gaussian-approximated mean RIS
power $P_T (N^2 + \sqrt{\pi N} N + N)$ converges to $4$. -/
theorem tendsto_nlosOptimalPower_div_risGaussianApproxMean {P_T : ℝ} (hPT : 0 < P_T) :
    Filter.Tendsto
      (fun N : ℕ ↦
        nlosOptimalPower P_T N / (P_T * ((N : ℝ) ^ 2 + Real.sqrt (Real.pi * N) * N + N)))
      Filter.atTop (nhds 4) := by
  have hev :
      (fun N : ℕ ↦
        nlosOptimalPower P_T N /
          (P_T * ((N : ℝ) ^ 2 + Real.sqrt (Real.pi * N) * N + N))) =ᶠ[Filter.atTop]
        fun N : ℕ ↦ 4 / (1 + Real.sqrt (Real.pi / N) + 1 / (N : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hsqrt : Real.sqrt (Real.pi * N) * N = (N : ℝ) ^ 2 * Real.sqrt (Real.pi / N) := by
      have hpiN : Real.pi * (N : ℝ) = (N : ℝ) ^ 2 * (Real.pi / (N : ℝ)) := by
        field_simp [hNpos.ne']
      rw [hpiN, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hNpos.le]
      ring
    rw [nlosOptimalPower_def, hsqrt]
    have hdenom :
        P_T * ((N : ℝ) ^ 2 + (N : ℝ) ^ 2 * Real.sqrt (Real.pi / N) + N) =
          (P_T * (N : ℝ) ^ 2) * (1 + Real.sqrt (Real.pi / N) + 1 / (N : ℝ)) := by
      field_simp [hNpos.ne']
    rw [hdenom, show 4 * P_T * (N : ℝ) ^ 2 = (P_T * (N : ℝ) ^ 2) * 4 by ring]
    exact mul_div_mul_left 4 (1 + Real.sqrt (Real.pi / N) + 1 / (N : ℝ)) (by positivity)
  rw [Filter.tendsto_congr' hev]
  have hnat : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hdiv1 : Filter.Tendsto (fun N : ℕ ↦ 1 / (N : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hnat
  have hdivpi : Filter.Tendsto (fun N : ℕ ↦ Real.pi / (N : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hnat
  have hsqrt_lim :
      Filter.Tendsto (fun N : ℕ ↦ Real.sqrt (Real.pi / N)) Filter.atTop (nhds 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hdivpi
    simpa only [Function.comp_def, Real.sqrt_zero] using h
  have hden_lim :
      Filter.Tendsto (fun N : ℕ ↦ 1 + Real.sqrt (Real.pi / N) + 1 / (N : ℝ))
        Filter.atTop (nhds 1) := by
    simpa only [add_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).add hsqrt_lim).add hdiv1
  have hlim : Filter.Tendsto (fun N : ℕ ↦ (4 : ℝ) /
      (1 + Real.sqrt (Real.pi / N) + 1 / (N : ℝ))) Filter.atTop (nhds ((4 : ℝ) / 1)) :=
    Filter.Tendsto.div (f := fun _ : ℕ ↦ (4 : ℝ))
      (g := fun N : ℕ ↦ 1 + Real.sqrt (Real.pi / N) + 1 / (N : ℝ))
      tendsto_const_nhds hden_lim one_ne_zero
  simpa only [div_one] using hlim

/-- Asymptotic $4\times$ power ratio expressed directly against the $\mathcal{CN}(0, N)$
expectation integral. -/
theorem tendsto_nlosOptimalPower_div_risGaussianIntegral {P_T : ℝ} (hPT : 0 < P_T) :
    Filter.Tendsto
      (fun N : ℕ ↦ nlosOptimalPower P_T N /
        ∫ z, P_T * ((N : ℝ) + ‖z ()‖) ^ 2 ∂properComplexGaussianMeasure (0 : Unit → ℂ)
          (Matrix.of fun _ _ ↦ (N : ℂ)))
      Filter.atTop (nhds 4) := by
  have hev :
      (fun N : ℕ ↦ nlosOptimalPower P_T N /
        ∫ z, P_T * ((N : ℝ) + ‖z ()‖) ^ 2 ∂properComplexGaussianMeasure (0 : Unit → ℂ)
          (Matrix.of fun _ _ ↦ (N : ℂ))) =ᶠ[Filter.atTop]
        fun N : ℕ ↦ nlosOptimalPower P_T N /
          (P_T * ((N : ℝ) ^ 2 + Real.sqrt (Real.pi * N) * N + N)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    rw [risGaussianApproxMean P_T hN]
  rw [Filter.tendsto_congr' hev]
  exact tendsto_nlosOptimalPower_div_risGaussianApproxMean hPT

end Papers.arxiv_2511_09384
