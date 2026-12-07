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

public import PaperLib.Optimization.SparseSphere.Basic
public import Papers.arxiv_2511_09384.Defs

import Mathlib.Data.Finset.Max

/-!
# Practical Subchannel Selection Protocol and Path-Loss Performance Evaluation

Formalization of the Section IV three-stage subchannel selection protocol, frequency-dependent
free-space path loss models, 1-bit equal-gain transmission (EGT) precoding, and 1-bit
reconfigurable intelligent surface (RIS) optimization, including exact spike optimality and
joint frequency-and-array/surface dominance theorems.

## Main declarations

- `Papers.arxiv_2511_09384.subchannelStep`, `Papers.arxiv_2511_09384.subchannelFreq`,
  `Papers.arxiv_2511_09384.optimalSubchannelIdx`,
  `Papers.arxiv_2511_09384.protocolSelectedFreq`,
  `Papers.arxiv_2511_09384.protocolAchievedPower`:
  uniform subchannel grid and three-stage pilot selection protocol.
- `Papers.arxiv_2511_09384.freeSpacePathGain`,
  `Papers.arxiv_2511_09384.losPathLossChannelVec`,
  `Papers.arxiv_2511_09384.oneBitEgtPrecoder`,
  `Papers.arxiv_2511_09384.oneBitBinaryEgtPrecoder`,
  `Papers.arxiv_2511_09384.oneBitChoicePrecoder`,
  `Papers.arxiv_2511_09384.losExactEgtPower`,
  `Papers.arxiv_2511_09384.losMsPower`, `Papers.arxiv_2511_09384.losEgtPower`,
  `Papers.arxiv_2511_09384.losMsEgtPower`,
  `Papers.arxiv_2511_09384.losMsExactEgtPower`:
  LoS path-loss channel, 1-bit EGT precoders, 5-spike exact optimality, and joint dominance.
- `Papers.arxiv_2511_09384.nlosPathLossRxVec`, `Papers.arxiv_2511_09384.nlosPathLossTxVec`,
  `Papers.arxiv_2511_09384.oneBitRisSignEntry`,
  `Papers.arxiv_2511_09384.oneBitRisSignMatrix`,
  `Papers.arxiv_2511_09384.oneBitRisPhase`, `Papers.arxiv_2511_09384.oneBitRisMatrix`,
  `Papers.arxiv_2511_09384.oneBitRisChoiceMatrix`,
  `Papers.arxiv_2511_09384.nlosExactRisPower`,
  `Papers.arxiv_2511_09384.nlosMsFisPower`, `Papers.arxiv_2511_09384.nlosRisPower`,
  `Papers.arxiv_2511_09384.nlosMsRisPower`,
  `Papers.arxiv_2511_09384.nlosMsExactRisPower`:
  NLoS cascaded path-loss model, 1-bit RIS closed-form matrix, spike optimality, and dominance.

## Source correspondence

- Source: `arXiv:2511.09384v2` (`main.tex`), Notation (`\sign`)
  and Sections IV-A, IV-B, and IV-C.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_09384

open scoped Matrix

/-! ### Private Helpers -/

private lemma real_sign_mul_self (a : ℝ) : Real.sign a * a = |a| := by
  obtain hn | rfl | hp := lt_trichotomy a 0
  · rw [Real.sign_of_neg hn, abs_of_neg hn]; ring
  · simp
  · rw [Real.sign_of_pos hp, abs_of_pos hp, one_mul]

private lemma abs_real_sign_le_one (a : ℝ) : |Real.sign a| ≤ 1 := by
  rcases Real.sign_apply_eq a with h | h | h <;> rw [h] <;> norm_num

private lemma real_signOne_eq_sign_of_ne_zero {a : ℝ} (ha : a ≠ 0) :
    Real.signOne a = Real.sign a := by
  rcases ha.lt_or_gt with h | h
  · rw [Real.signOne_of_neg h, Real.sign_of_neg h]
  · rw [Real.signOne_of_nonneg h.le, Real.sign_of_pos h]

private lemma real_sign_mul_neg_nat {N : ℕ} (hN : 0 < N) {a : ℝ} (ha : a ≠ 0) :
    Real.sign a * Real.sign (-(N : ℝ) * a) = -1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rcases ha.lt_or_gt with h | h
  · rw [Real.sign_of_neg h, Real.sign_of_pos (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hNpos) h)]
    ring
  · rw [Real.sign_of_pos h, Real.sign_of_neg (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hNpos) h)]
    ring

private lemma cexp_nat_mul_pi_mul_I (n : ℕ) :
    Complex.exp ((n : ℂ) * (Real.pi * Complex.I)) = (-1 : ℂ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, Complex.exp_add, ih, Complex.exp_pi_mul_I, pow_succ]

private lemma los_real_precoder_ge {P_T : ℝ} (hPT : 0 ≤ P_T) {N : ℕ}
    (h w : EuclideanSpace ℂ (Fin N))
    (hre : ∀ n : Fin N, (h.ofLp n * w.ofLp n).re = |(h.ofLp n).re| / Real.sqrt N) :
    (P_T / (N : ℝ)) * (∑ n : Fin N, |(h.ofLp n).re|) ^ 2 ≤ losReceivedPower P_T h w := by
  rw [losReceivedPower_def]
  have hsum : (rowColInner h w).re = (∑ n : Fin N, |(h.ofLp n).re|) / Real.sqrt N := by
    rw [rowColInner_def, Complex.re_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun n _ ↦ hre n
  have hm := mul_self_le_mul_self (abs_nonneg _) (Complex.abs_re_le_norm (rowColInner h w))
  rw [hsum, ← sq, ← sq, sq_abs, div_pow, Real.sq_sqrt (Nat.cast_nonneg N)] at hm
  calc (P_T / (N : ℝ)) * (∑ n : Fin N, |(h.ofLp n).re|) ^ 2
      = P_T * ((∑ n : Fin N, |(h.ofLp n).re|) ^ 2 / (N : ℝ)) := by ring
    _ ≤ P_T * ‖rowColInner h w‖ ^ 2 := mul_le_mul_of_nonneg_left hm hPT

private lemma nlosChannel_norm_le {N : ℕ} (h_R h_T : EuclideanSpace ℂ (Fin N))
    {Θ : Matrix (Fin N) (Fin N) ℂ} (hΘ : Matrix.l2OpNorm Θ ≤ 1) :
    ‖nlosChannel h_R h_T Θ‖ ≤ 2 * ‖h_R‖ * ‖h_T‖ := by
  rw [nlosChannel_def]
  have hbilin :
      (∑ i : Fin N, ∑ j : Fin N, h_R.ofLp i * Θ i j * h_T.ofLp j) =
        rowColInner h_R (Matrix.toEuclideanRectCLM Θ h_T) := by
    rw [rowColInner_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [mul_assoc]; rw [← Finset.mul_sum]
    change h_R.ofLp i * (Θ *ᵥ h_T.ofLp) i =
      h_R.ofLp i * (Matrix.toEuclideanRectCLM Θ h_T).ofLp i
    rfl
  have hb1 : ‖rowColInner h_R (Matrix.toEuclideanRectCLM Θ h_T)‖ ≤ ‖h_R‖ * ‖h_T‖ := by
    refine (norm_rowColInner_le _ _).trans ?_
    have hop : ‖Matrix.toEuclideanRectCLM Θ h_T‖ ≤ 1 * ‖h_T‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (by simpa [Matrix.l2OpNorm_def] using hΘ) (norm_nonneg _))
    linarith [mul_le_mul_of_nonneg_left hop (norm_nonneg h_R)]
  rw [hbilin]
  exact (norm_sub_le _ _).trans (by linarith [norm_rowColInner_le h_R h_T])

private lemma l2OpNorm_diagonal_le_one {N : ℕ} {d : Fin N → ℂ} (hd : ∀ n, ‖d n‖ ≤ 1) :
    Matrix.l2OpNorm (Matrix.diagonal d) ≤ 1 := by
  rw [Matrix.l2OpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi : (Matrix.toEuclideanRectCLM (Matrix.diagonal d) x).ofLp i = d i * x.ofLp i := by
    change (Matrix.diagonal d *ᵥ x.ofLp) i = d i * x.ofLp i
    simp [Matrix.mulVec_diagonal]
  rw [hi, norm_mul]
  have h1 : ‖d i‖ * ‖x.ofLp i‖ ≤ 1 * ‖x.ofLp i‖ :=
    mul_le_mul_of_nonneg_right (hd i) (norm_nonneg _)
  simpa [sq, mul_pow] using mul_self_le_mul_self (by positivity) h1

/-! ### Section IV-A: Three-Stage Subchannel Selection Protocol -/

/-- Uniform subchannel bandwidth `B = (f_max - f_min) / (S - 1)` for `S` subchannels. -/
noncomputable def subchannelStep (f_min f_max : ℝ) (S : ℕ) : ℝ :=
  (f_max - f_min) / ((S : ℝ) - 1)

lemma subchannelStep_def (f_min f_max : ℝ) (S : ℕ) :
    subchannelStep f_min f_max S = (f_max - f_min) / ((S : ℝ) - 1) := by rfl

private lemma subchannelStep_nonneg {f_min f_max : ℝ} (hf : f_min ≤ f_max) {S : ℕ}
    (hS : 2 ≤ S) : 0 ≤ subchannelStep f_min f_max S := by
  rw [subchannelStep_def]
  have h2 : (2 : ℝ) ≤ S := by exact_mod_cast hS
  exact div_nonneg (sub_nonneg.mpr hf) (by linarith)

/-- Center frequency `f_s = f_min + s * B` of the `s`-th subchannel (`s : Fin S`). -/
noncomputable def subchannelFreq (f_min f_max : ℝ) (S : ℕ) (s : Fin S) : ℝ :=
  f_min + (s.1 : ℝ) * subchannelStep f_min f_max S

lemma subchannelFreq_def (f_min f_max : ℝ) (S : ℕ) (s : Fin S) :
    subchannelFreq f_min f_max S s = f_min + (s.1 : ℝ) * subchannelStep f_min f_max S := by rfl

/-- The first subchannel center frequency equals `f_min`. -/
theorem subchannelFreq_zero (f_min f_max : ℝ) {S : ℕ} (hS : 0 < S) :
    subchannelFreq f_min f_max S ⟨0, hS⟩ = f_min := by
  rw [subchannelFreq_def]; simp

/-- The last subchannel center frequency equals `f_max` when `2 ≤ S`. -/
theorem subchannelFreq_last (f_min f_max : ℝ) {S : ℕ} (hS : 2 ≤ S) :
    subchannelFreq f_min f_max S ⟨S - 1, by omega⟩ = f_max := by
  rw [subchannelFreq_def, subchannelStep_def]
  have h2 : (2 : ℝ) ≤ S := by exact_mod_cast hS
  rw [Nat.cast_sub (by omega), Nat.cast_one, mul_div_cancel₀ _ (by linarith)]; ring

/-- Every subchannel center frequency lies in `[f_min, f_max]` when `2 ≤ S` and
`f_min ≤ f_max`. -/
theorem subchannelFreq_mem_Icc {f_min f_max : ℝ} (hf : f_min ≤ f_max) {S : ℕ} (hS : 2 ≤ S)
    (s : Fin S) : subchannelFreq f_min f_max S s ∈ Set.Icc f_min f_max := by
  have hstep := subchannelStep_nonneg hf hS
  have hs_le : (s.1 : ℝ) ≤ (S : ℝ) - 1 := by
    have h1 : (s.1 : ℝ) ≤ ((S - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_pred_of_lt s.isLt)
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at h1
  rw [Set.mem_Icc, subchannelFreq_def]
  refine ⟨by linarith [mul_nonneg (Nat.cast_nonneg s.1) hstep], ?_⟩
  calc f_min + (s.1 : ℝ) * subchannelStep f_min f_max S
      ≤ f_min + ((S : ℝ) - 1) * subchannelStep f_min f_max S := by
        linarith [mul_le_mul_of_nonneg_right hs_le hstep]
    _ = subchannelFreq f_min f_max S ⟨S - 1, by omega⟩ := by
        rw [subchannelFreq_def, Nat.cast_sub (by omega), Nat.cast_one]
    _ = f_max := subchannelFreq_last f_min f_max hS

/-- Subchannel center frequencies are strictly increasing in `s` when `2 ≤ S` and
`f_min < f_max`. -/
theorem strictMono_subchannelFreq {f_min f_max : ℝ} (hf : f_min < f_max) {S : ℕ}
    (hS : 2 ≤ S) : StrictMono (subchannelFreq f_min f_max S) := by
  intro i j hij
  rw [subchannelFreq_def, subchannelFreq_def, subchannelStep_def]
  have h2 : (2 : ℝ) ≤ S := by exact_mod_cast hS
  have hstep : 0 < (f_max - f_min) / ((S : ℝ) - 1) := div_pos (sub_pos.mpr hf) (by linarith)
  linarith [mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hstep]

/-- Stage 2 pilot selection: chooses `s⋆ : Fin S` maximizing `P` over the `S` subchannels. -/
noncomputable def optimalSubchannelIdx (S : ℕ) (hS : 0 < S) (P : ℝ → ℝ)
    (f_min f_max : ℝ) : Fin S :=
  Classical.choose
    (Finset.exists_max_image Finset.univ (fun s : Fin S ↦ P (subchannelFreq f_min f_max S s))
      ⟨⟨0, hS⟩, Finset.mem_univ _⟩)

/-- Every subchannel's pilot power is bounded above by the power at `optimalSubchannelIdx`. -/
theorem optimalSubchannelIdx_spec (S : ℕ) (hS : 0 < S) (P : ℝ → ℝ) (f_min f_max : ℝ)
    (s : Fin S) :
    P (subchannelFreq f_min f_max S s) ≤
      P (subchannelFreq f_min f_max S (optimalSubchannelIdx S hS P f_min f_max)) :=
  (Classical.choose_spec
    (Finset.exists_max_image Finset.univ (fun t : Fin S ↦ P (subchannelFreq f_min f_max S t))
      ⟨⟨0, hS⟩, Finset.mem_univ _⟩)).2 s (Finset.mem_univ s)

/-- Stage 3 operating center frequency `f_{s⋆}` selected by the three-stage protocol. -/
noncomputable def protocolSelectedFreq (S : ℕ) (hS : 0 < S) (P : ℝ → ℝ)
    (f_min f_max : ℝ) : ℝ :=
  subchannelFreq f_min f_max S (optimalSubchannelIdx S hS P f_min f_max)

lemma protocolSelectedFreq_def (S : ℕ) (hS : 0 < S) (P : ℝ → ℝ) (f_min f_max : ℝ) :
    protocolSelectedFreq S hS P f_min f_max =
      subchannelFreq f_min f_max S (optimalSubchannelIdx S hS P f_min f_max) := by rfl

/-- The protocol-selected frequency lies in `[f_min, f_max]`. -/
theorem protocolSelectedFreq_mem_Icc (S : ℕ) (hS : 2 ≤ S) (P : ℝ → ℝ) {f_min f_max : ℝ}
    (hf : f_min ≤ f_max) :
    protocolSelectedFreq S (by omega) P f_min f_max ∈ Set.Icc f_min f_max :=
  subchannelFreq_mem_Icc hf hS _

/-- Received power achieved in Stage 3 of the three-stage subchannel selection protocol. -/
noncomputable def protocolAchievedPower (S : ℕ) (hS : 0 < S) (P : ℝ → ℝ)
    (f_min f_max : ℝ) : ℝ :=
  P (protocolSelectedFreq S hS P f_min f_max)

lemma protocolAchievedPower_def (S : ℕ) (hS : 0 < S) (P : ℝ → ℝ) (f_min f_max : ℝ) :
    protocolAchievedPower S hS P f_min f_max = P (protocolSelectedFreq S hS P f_min f_max) := by
  rfl

/-- The protocol-achieved power dominates the power on every subchannel `s : Fin S`. -/
theorem le_protocolAchievedPower (S : ℕ) (hS : 0 < S) (P : ℝ → ℝ) (f_min f_max : ℝ)
    (s : Fin S) :
    P (subchannelFreq f_min f_max S s) ≤ protocolAchievedPower S hS P f_min f_max := by
  rw [protocolAchievedPower_def, protocolSelectedFreq_def]
  exact optimalSubchannelIdx_spec S hS P f_min f_max s

/-- The protocol-achieved power equals the finite supremum over the `S` subchannels. -/
theorem protocolAchievedPower_eq_sup' (S : ℕ) (hS : 0 < S) (P : ℝ → ℝ) (f_min f_max : ℝ) :
    protocolAchievedPower S hS P f_min f_max =
      Finset.univ.sup' ⟨⟨0, hS⟩, Finset.mem_univ _⟩
        (fun s : Fin S ↦ P (subchannelFreq f_min f_max S s)) :=
  le_antisymm
    (by rw [protocolAchievedPower_def, protocolSelectedFreq_def]
        exact Finset.le_sup' (fun s : Fin S ↦ P (subchannelFreq f_min f_max S s))
          (Finset.mem_univ _))
    (Finset.sup'_le ⟨⟨0, hS⟩, Finset.mem_univ _⟩ _
      (fun s _ ↦ le_protocolAchievedPower S hS P _ _ s))

/-- The protocol-achieved power is at least the power at `f_min`. -/
theorem protocolAchievedPower_ge_first (S : ℕ) (hS : 0 < S) (P : ℝ → ℝ) (f_min f_max : ℝ) :
    P f_min ≤ protocolAchievedPower S hS P f_min f_max := by
  simpa only [subchannelFreq_zero f_min f_max hS] using
    le_protocolAchievedPower S hS P f_min f_max ⟨0, hS⟩

/-- Monotonicity of protocol-achieved power under pointwise dominance on `[f_min, f_max]`. -/
theorem protocolAchievedPower_mono_power (S : ℕ) (hS : 2 ≤ S) {P₁ P₂ : ℝ → ℝ}
    {f_min f_max : ℝ} (hf : f_min ≤ f_max)
    (hP : ∀ f ∈ Set.Icc f_min f_max, P₁ f ≤ P₂ f) :
    protocolAchievedPower S (by omega) P₁ f_min f_max ≤
      protocolAchievedPower S (by omega) P₂ f_min f_max := by
  rw [protocolAchievedPower_def, protocolSelectedFreq_def]
  exact (hP _ (subchannelFreq_mem_Icc hf hS _)).trans
    (le_protocolAchievedPower S (by omega) P₂ f_min f_max _)

/-- Subchannel grid refinement monotonicity: subdividing each step into `k ≥ 1` sub-steps
(`S' = k * (S - 1) + 1`) yields at least as high achieved power. -/
theorem protocolAchievedPower_refinement {S k : ℕ} (hS : 2 ≤ S) (hk : 1 ≤ k) (P : ℝ → ℝ)
    (f_min f_max : ℝ) :
    protocolAchievedPower S (by omega) P f_min f_max ≤
      protocolAchievedPower (k * (S - 1) + 1) (Nat.succ_pos _) P f_min f_max := by
  let S' : ℕ := k * (S - 1) + 1
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS0 : (S : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ S := by exact_mod_cast hS
    linarith
  let s0 := optimalSubchannelIdx S (by omega) P f_min f_max
  have hs0_lt : k * s0.1 < S' := by
    have hmul : k * s0.1 ≤ k * (S - 1) := Nat.mul_le_mul_left k (Nat.le_pred_of_lt s0.isLt)
    omega
  have hfreq :
      subchannelFreq f_min f_max S s0 = subchannelFreq f_min f_max S' ⟨k * s0.1, hs0_lt⟩ := by
    rw [subchannelFreq_def, subchannelFreq_def, subchannelStep_def, subchannelStep_def]
    have hS'_cast : (S' : ℝ) - 1 = (k : ℝ) * ((S : ℝ) - 1) := by
      dsimp [S']; push_cast; rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    rw [hS'_cast, Nat.cast_mul]; field_simp [hk0, hS0]
  rw [protocolAchievedPower_def, protocolSelectedFreq_def, hfreq]
  exact le_protocolAchievedPower S' (Nat.succ_pos _) P f_min f_max ⟨k * s0.1, hs0_lt⟩

/-! ### Section IV-B: LoS Path-Loss Channel and 1-Bit EGT -/

/-- Free-space path gain `ρ = (4π d / λ)⁻²` at distance `d` and wavelength `λ`. -/
noncomputable def freeSpacePathGain (d lam : ℝ) : ℝ := ((4 * Real.pi * d / lam) ^ 2)⁻¹

lemma freeSpacePathGain_def (d lam : ℝ) :
    freeSpacePathGain d lam = ((4 * Real.pi * d / lam) ^ 2)⁻¹ := by rfl

/-- Free-space path gain is always nonnegative. -/
theorem freeSpacePathGain_nonneg (d lam : ℝ) : 0 ≤ freeSpacePathGain d lam := by
  rw [freeSpacePathGain_def]; positivity

/-- Free-space path gain is strictly positive for positive distance and wavelength. -/
theorem freeSpacePathGain_pos {d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam) :
    0 < freeSpacePathGain d lam := by
  rw [freeSpacePathGain_def]; positivity

/-- Frequency-domain formula `ρ(f) = (c / (4π d f))²` for `λ = c / f`. -/
theorem freeSpacePathGain_of_freq {d c f : ℝ} (hd : d ≠ 0) (hc : c ≠ 0) (hf : f ≠ 0) :
    freeSpacePathGain d (c / f) = (c / (4 * Real.pi * d * f)) ^ 2 := by
  rw [freeSpacePathGain_def]; field_simp [hd, hc, hf, Real.pi_ne_zero]

/-- Free-space path gain is strictly decreasing in `f > 0` when `0 < d` and `0 < c`. -/
theorem strictAntiOn_freeSpacePathGain_freq {d c : ℝ} (hd : 0 < d) (hc : 0 < c) :
    StrictAntiOn (fun f : ℝ ↦ freeSpacePathGain d (c / f)) (Set.Ioi 0) := by
  intro f₁ hf₁ f₂ hf₂ hlt
  have hf₁pos : 0 < f₁ := hf₁; have hf₂pos : 0 < f₂ := hf₂
  dsimp only
  rw [freeSpacePathGain_of_freq hd.ne' hc.ne' hf₁pos.ne',
    freeSpacePathGain_of_freq hd.ne' hc.ne' hf₂pos.ne']
  have hden₁ : 0 < 4 * Real.pi * d * f₁ := by positivity
  have hq : c / (4 * Real.pi * d * f₂) < c / (4 * Real.pi * d * f₁) :=
    div_lt_div_of_pos_left hc hden₁ (mul_lt_mul_of_pos_left hlt (by positivity))
  have hq_nonneg : 0 ≤ c / (4 * Real.pi * d * f₂) := by positivity
  nlinarith

/-- On `[f_min, ∞)` with `0 < f_min`, the free-space path gain is maximized at `f_min`. -/
theorem freeSpacePathGain_freq_le_max {d c f_min f : ℝ} (hd : 0 < d) (hc : 0 < c)
    (hfmin : 0 < f_min) (hf : f_min ≤ f) :
    freeSpacePathGain d (c / f) ≤ freeSpacePathGain d (c / f_min) := by
  rcases eq_or_lt_of_le hf with rfl | hlt
  · exact le_rfl
  · exact (strictAntiOn_freeSpacePathGain_freq hd hc hfmin (lt_trans hfmin hlt) hlt).le

/-- Far-field LoS channel vector including free-space path loss `h = √ρ * h_tilde`. -/
noncomputable def losPathLossChannelVec (N : ℕ) (d_A d θ c f : ℝ) :
    EuclideanSpace ℂ (Fin N) :=
  Real.sqrt (freeSpacePathGain d (c / f)) • losChannelVecOfFreq N d_A d θ c f

lemma losPathLossChannelVec_def (N : ℕ) (d_A d θ c f : ℝ) :
    losPathLossChannelVec N d_A d θ c f =
      Real.sqrt (freeSpacePathGain d (c / f)) • losChannelVecOfFreq N d_A d θ c f := by rfl

@[simp]
lemma losPathLossChannelVec_apply (N : ℕ) (d_A d θ c f : ℝ) (n : Fin N) :
    (losPathLossChannelVec N d_A d θ c f).ofLp n =
      (Real.sqrt (freeSpacePathGain d (c / f)) : ℂ) *
        (losChannelVecOfFreq N d_A d θ c f).ofLp n := by
  rw [losPathLossChannelVec_def, PiLp.smul_apply, Complex.real_smul]

/-- Squared norm of the path-loss LoS channel vector equals `ρ * N`. -/
theorem norm_sq_losPathLossChannelVec (N : ℕ) (d_A d θ c f : ℝ) :
    ‖losPathLossChannelVec N d_A d θ c f‖ ^ 2 = freeSpacePathGain d (c / f) * (N : ℝ) := by
  rw [losPathLossChannelVec_def, norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (freeSpacePathGain_nonneg _ _), losChannelVecOfFreq_def, norm_sq_losChannelVec]

/-- Path loss scales the LoS received power by `ρ(f)`. -/
theorem losReceivedPower_losPathLossChannelVec (P_T : ℝ) (N : ℕ) (d_A d θ c f : ℝ)
    (w : EuclideanSpace ℂ (Fin N)) :
    losReceivedPower P_T (losPathLossChannelVec N d_A d θ c f) w =
      freeSpacePathGain d (c / f) *
        losReceivedPower P_T (losChannelVecOfFreq N d_A d θ c f) w := by
  rw [losReceivedPower_def, losReceivedPower_def, rowColInner_def, rowColInner_def]
  have hsum :
      (∑ n : Fin N, (losPathLossChannelVec N d_A d θ c f).ofLp n * w.ofLp n) =
        (Real.sqrt (freeSpacePathGain d (c / f)) : ℂ) *
          ∑ n : Fin N, (losChannelVecOfFreq N d_A d θ c f).ofLp n * w.ofLp n := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [losPathLossChannelVec_apply, mul_assoc]
  rw [hsum, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (freeSpacePathGain_nonneg _ _)]
  ring

/-- Global LoS path-loss upper bound: `P_R ≤ ρ_max * P_T * N` for `f ≥ f_min > 0` and
`‖w‖² = 1`. -/
theorem losReceivedPower_losPathLossChannelVec_le {P_T : ℝ} (hPT : 0 ≤ P_T) (N : ℕ)
    {d_A d θ c f_min f : ℝ} (hd : 0 < d) (hc : 0 < c) (hfmin : 0 < f_min)
    (hf : f_min ≤ f) {w : EuclideanSpace ℂ (Fin N)} (hw : ‖w‖ ^ 2 = 1) :
    losReceivedPower P_T (losPathLossChannelVec N d_A d θ c f) w ≤
      freeSpacePathGain d (c / f_min) * P_T * (N : ℝ) := by
  rw [losReceivedPower_def]
  have hcs := mul_self_le_mul_self (norm_nonneg _)
    (norm_rowColInner_le (losPathLossChannelVec N d_A d θ c f) w)
  rw [← sq, ← sq, mul_pow, norm_sq_losPathLossChannelVec, hw, mul_one] at hcs
  have hrho := freeSpacePathGain_freq_le_max hd hc hfmin hf
  calc P_T * ‖rowColInner (losPathLossChannelVec N d_A d θ c f) w‖ ^ 2
      ≤ P_T * (freeSpacePathGain d (c / f) * (N : ℝ)) := mul_le_mul_of_nonneg_left hcs hPT
    _ ≤ P_T * (freeSpacePathGain d (c / f_min) * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrho (Nat.cast_nonneg N)) hPT
    _ = freeSpacePathGain d (c / f_min) * P_T * (N : ℝ) := by ring

/-- Closed-form 1-bit EGT precoder `[w]_n = sign(Re([h]_n)) / √N` using `Real.sign`. -/
noncomputable def oneBitEgtPrecoder {N : ℕ} (h : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun n : Fin N ↦ (Real.sign (h.ofLp n).re : ℂ) / (Real.sqrt N : ℂ)

lemma oneBitEgtPrecoder_def {N : ℕ} (h : EuclideanSpace ℂ (Fin N)) :
    oneBitEgtPrecoder h =
      WithLp.toLp 2 fun n : Fin N ↦ (Real.sign (h.ofLp n).re : ℂ) / (Real.sqrt N : ℂ) := by rfl

@[simp]
lemma oneBitEgtPrecoder_apply {N : ℕ} (h : EuclideanSpace ℂ (Fin N)) (n : Fin N) :
    (oneBitEgtPrecoder h).ofLp n = (Real.sign (h.ofLp n).re : ℂ) / (Real.sqrt N : ℂ) := by rfl

/-- The `Real.sign` 1-bit EGT precoder has squared norm at most `1`. -/
theorem norm_sq_oneBitEgtPrecoder_le {N : ℕ} (hN : 0 < N) (h : EuclideanSpace ℂ (Fin N)) :
    ‖oneBitEgtPrecoder h‖ ^ 2 ≤ 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hentry (n : Fin N) : ‖(oneBitEgtPrecoder h).ofLp n‖ ^ 2 ≤ ((N : ℝ))⁻¹ := by
    rw [oneBitEgtPrecoder_apply, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
      Real.sq_sqrt (Nat.cast_nonneg N), ← one_div]
    have habs := abs_real_sign_le_one (h.ofLp n).re
    exact div_le_div_of_nonneg_right
      (by nlinarith [abs_nonneg (Real.sign (h.ofLp n).re)]) (Nat.cast_nonneg N)
  calc ∑ n : Fin N, ‖(oneBitEgtPrecoder h).ofLp n‖ ^ 2
      ≤ ∑ _ : Fin N, ((N : ℝ))⁻¹ := Finset.sum_le_sum fun n _ ↦ hentry n
    _ = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')

/-- Binary `{±1 / √N}`-valued 1-bit EGT precoder using `Real.signOne`. -/
noncomputable def oneBitBinaryEgtPrecoder {N : ℕ} (h : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun n : Fin N ↦ (Real.signOne (h.ofLp n).re : ℂ) / (Real.sqrt N : ℂ)

lemma oneBitBinaryEgtPrecoder_def {N : ℕ} (h : EuclideanSpace ℂ (Fin N)) :
    oneBitBinaryEgtPrecoder h =
      WithLp.toLp 2 fun n : Fin N ↦ (Real.signOne (h.ofLp n).re : ℂ) / (Real.sqrt N : ℂ) := by
  rfl

@[simp]
lemma oneBitBinaryEgtPrecoder_apply {N : ℕ} (h : EuclideanSpace ℂ (Fin N)) (n : Fin N) :
    (oneBitBinaryEgtPrecoder h).ofLp n =
      (Real.signOne (h.ofLp n).re : ℂ) / (Real.sqrt N : ℂ) := by rfl

/-- Binary `±1 / √N` precoder parameterized by `b : Fin N → Bool` (`2^N` search space). -/
noncomputable def oneBitChoicePrecoder {N : ℕ} (b : Fin N → Bool) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun n : Fin N ↦ (if b n then (1 : ℂ) else -1) / (Real.sqrt N : ℂ)

lemma oneBitChoicePrecoder_def {N : ℕ} (b : Fin N → Bool) :
    oneBitChoicePrecoder b =
      WithLp.toLp 2 fun n : Fin N ↦ (if b n then (1 : ℂ) else -1) / (Real.sqrt N : ℂ) := by rfl

@[simp]
lemma oneBitChoicePrecoder_apply {N : ℕ} (b : Fin N → Bool) (n : Fin N) :
    (oneBitChoicePrecoder b).ofLp n = (if b n then (1 : ℂ) else -1) / (Real.sqrt N : ℂ) := by rfl

/-- `oneBitChoicePrecoder (fun _ ↦ true)` equals `uniformPrecoder N`. -/
theorem oneBitChoicePrecoder_true_eq_uniformPrecoder (N : ℕ) :
    oneBitChoicePrecoder (fun _ : Fin N ↦ true) = uniformPrecoder N := by
  ext n; simp [oneBitChoicePrecoder_apply, uniformPrecoder_apply]

/-- Every `oneBitChoicePrecoder` has unit squared norm when `0 < N`. -/
theorem norm_sq_oneBitChoicePrecoder {N : ℕ} (hN : 0 < N) (b : Fin N → Bool) :
    ‖oneBitChoicePrecoder b‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hentry (n : Fin N) : ‖(oneBitChoicePrecoder b).ofLp n‖ ^ 2 = ((N : ℝ))⁻¹ := by
    rw [oneBitChoicePrecoder_apply, norm_div]
    have hnum : ‖if b n then (1 : ℂ) else -1‖ = 1 := by cases b n <;> simp
    rw [hnum, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), one_div, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg N)]
  simp only [hentry, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')

/-- Every entry of `oneBitBinaryEgtPrecoder` lies in `{1/√N, -1/√N}`. -/
theorem oneBitBinaryEgtPrecoder_mem {N : ℕ} (h : EuclideanSpace ℂ (Fin N)) (n : Fin N) :
    (oneBitBinaryEgtPrecoder h).ofLp n = (1 : ℂ) / (Real.sqrt N : ℂ) ∨
      (oneBitBinaryEgtPrecoder h).ofLp n = -((1 : ℂ) / (Real.sqrt N : ℂ)) := by
  rw [oneBitBinaryEgtPrecoder_apply]
  rcases lt_or_ge (h.ofLp n).re 0 with hlt | hge
  · right; rw [Real.signOne_of_neg hlt]; push_cast; ring
  · left; rw [Real.signOne_of_nonneg hge]; push_cast; ring

/-- `oneBitBinaryEgtPrecoder` has unit squared norm whenever `0 < N`. -/
theorem norm_sq_oneBitBinaryEgtPrecoder {N : ℕ} (hN : 0 < N)
    (h : EuclideanSpace ℂ (Fin N)) : ‖oneBitBinaryEgtPrecoder h‖ ^ 2 = 1 := by
  have heq :
      oneBitBinaryEgtPrecoder h = oneBitChoicePrecoder fun n ↦ decide (0 ≤ (h.ofLp n).re) := by
    ext n; simp only [oneBitBinaryEgtPrecoder_apply, oneBitChoicePrecoder_apply]
    rcases lt_or_ge (h.ofLp n).re 0 with hlt | hge
    · simp [Real.signOne_of_neg hlt, hlt.not_ge]
    · simp [Real.signOne_of_nonneg hge, hge]
  rw [heq]; exact norm_sq_oneBitChoicePrecoder hN _

/-- `oneBitBinaryEgtPrecoder` agrees with `oneBitEgtPrecoder` when real parts are nonzero. -/
theorem oneBitBinaryEgtPrecoder_eq_oneBitEgtPrecoder {N : ℕ} (h : EuclideanSpace ℂ (Fin N))
    (hne : ∀ n : Fin N, (h.ofLp n).re ≠ 0) :
    oneBitBinaryEgtPrecoder h = oneBitEgtPrecoder h := by
  ext n
  rw [oneBitBinaryEgtPrecoder_apply, oneBitEgtPrecoder_apply,
    real_signOne_eq_sign_of_ne_zero (hne n)]

/-- Co-phasing real-part identity for `oneBitEgtPrecoder`. -/
theorem re_mul_oneBitEgtPrecoder {N : ℕ} (h : EuclideanSpace ℂ (Fin N)) (n : Fin N) :
    (h.ofLp n * (oneBitEgtPrecoder h).ofLp n).re = |(h.ofLp n).re| / Real.sqrt N := by
  rw [oneBitEgtPrecoder_apply, ← Complex.ofReal_div, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  calc (h.ofLp n).re * (Real.sign (h.ofLp n).re / Real.sqrt N)
      = (Real.sign (h.ofLp n).re * (h.ofLp n).re) / Real.sqrt N := by ring
    _ = |(h.ofLp n).re| / Real.sqrt N := by rw [real_sign_mul_self]

/-- Lower bound on received power under `oneBitEgtPrecoder`. -/
theorem losReceivedPower_oneBitEgtPrecoder_ge {P_T : ℝ} (hPT : 0 ≤ P_T) {N : ℕ}
    (h : EuclideanSpace ℂ (Fin N)) :
    (P_T / (N : ℝ)) * (∑ n : Fin N, |(h.ofLp n).re|) ^ 2 ≤
      losReceivedPower P_T h (oneBitEgtPrecoder h) :=
  los_real_precoder_ge hPT h _ (re_mul_oneBitEgtPrecoder h)

/-- Lower bound on received power under `oneBitBinaryEgtPrecoder`. -/
theorem losReceivedPower_oneBitBinaryEgtPrecoder_ge {P_T : ℝ} (hPT : 0 ≤ P_T) {N : ℕ}
    (h : EuclideanSpace ℂ (Fin N)) :
    (P_T / (N : ℝ)) * (∑ n : Fin N, |(h.ofLp n).re|) ^ 2 ≤
      losReceivedPower P_T h (oneBitBinaryEgtPrecoder h) := by
  refine los_real_precoder_ge hPT h _ fun n ↦ ?_
  rw [oneBitBinaryEgtPrecoder_apply, ← Complex.ofReal_div, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  calc (h.ofLp n).re * (Real.signOne (h.ofLp n).re / Real.sqrt N)
      = (Real.signOne (h.ofLp n).re * (h.ofLp n).re) / Real.sqrt N := by ring
    _ = |(h.ofLp n).re| / Real.sqrt N := by rw [Real.signOne_mul_self_eq_abs]

/-- Global optimal power of the `2^N`-search 1-bit EGT problem. -/
noncomputable def losExactEgtPower {N : ℕ} (P_T : ℝ) (h : EuclideanSpace ℂ (Fin N)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun b : Fin N → Bool ↦ losReceivedPower P_T h (oneBitChoicePrecoder b))

lemma losExactEgtPower_def {N : ℕ} (P_T : ℝ) (h : EuclideanSpace ℂ (Fin N)) :
    losExactEgtPower P_T h =
      Finset.univ.sup' Finset.univ_nonempty
        (fun b : Fin N → Bool ↦ losReceivedPower P_T h (oneBitChoicePrecoder b)) := by rfl

/-- `losExactEgtPower` dominates every `oneBitChoicePrecoder b`. -/
theorem losReceivedPower_le_losExactEgtPower {N : ℕ} (P_T : ℝ)
    (h : EuclideanSpace ℂ (Fin N)) (b : Fin N → Bool) :
    losReceivedPower P_T h (oneBitChoicePrecoder b) ≤ losExactEgtPower P_T h :=
  Finset.le_sup' (fun b' : Fin N → Bool ↦ losReceivedPower P_T h (oneBitChoicePrecoder b'))
    (Finset.mem_univ b)

/-- Collinear `±1`-aligned channels with nonzero real part achieve `P_T * N * ‖h₀‖²`
under `oneBitEgtPrecoder`. -/
theorem losReceivedPower_oneBitEgtPrecoder_of_collinear {N : ℕ} (hN : 0 < N) (P_T : ℝ)
    (h : EuclideanSpace ℂ (Fin N)) (ε : Fin N → ℝ) (hε : ∀ n, ε n = 1 ∨ ε n = -1)
    (h₀ : ℂ) (hh : ∀ n : Fin N, h.ofLp n = (ε n : ℂ) * h₀) (hre : h₀.re ≠ 0) :
    losReceivedPower P_T h (oneBitEgtPrecoder h) = P_T * (N : ℝ) * ‖h₀‖ ^ 2 := by
  rw [losReceivedPower_def, rowColInner_def]
  have hentry (n : Fin N) :
      h.ofLp n * (oneBitEgtPrecoder h).ofLp n =
        (Real.sign h₀.re : ℂ) * h₀ / (Real.sqrt N : ℂ) := by
    have hre_n : (h.ofLp n).re = ε n * h₀.re := by
      rw [hh n, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hsign_n : Real.sign (h.ofLp n).re = ε n * Real.sign h₀.re := by
      rw [hre_n]; rcases hε n with h1 | h1 <;> rw [h1] <;> simp [Real.sign_neg]
    have hsq : (ε n : ℂ) * (ε n : ℂ) = 1 := by rcases hε n with h1 | h1 <;> rw [h1] <;> norm_num
    rw [oneBitEgtPrecoder_apply, hsign_n, hh n]; push_cast
    calc (ε n : ℂ) * h₀ * ((ε n : ℂ) * (Real.sign h₀.re : ℂ) / (Real.sqrt N : ℂ))
        = ((ε n : ℂ) * (ε n : ℂ)) * ((Real.sign h₀.re : ℂ) * h₀ / (Real.sqrt N : ℂ)) := by ring
      _ = (Real.sign h₀.re : ℂ) * h₀ / (Real.sqrt N : ℂ) := by rw [hsq, one_mul]
  simp only [hentry, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hs_norm : ‖(Real.sign h₀.re : ℂ)‖ = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    rcases Real.sign_apply_eq_of_ne_zero h₀.re hre with hs | hs <;> rw [hs] <;> norm_num
  rw [mul_div_assoc', norm_div, norm_mul, norm_mul, hs_norm, one_mul, Complex.norm_natCast,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg N), sq]
  field_simp [hNne]

private lemma losChannelVec_five_spike_collinear (N : ℕ) (hN : 0 < N) {d_A d θ : ℝ}
    (hdA : d_A ≠ 0)
    (hθ : θ = -(Real.pi / 2) ∨ θ = -(Real.pi / 6) ∨ θ = 0 ∨
      θ = Real.pi / 6 ∨ θ = Real.pi / 2) :
    ∃ ε : Fin N → ℝ, (∀ n, ε n = 1 ∨ ε n = -1) ∧
      ∀ n : Fin N,
        (losChannelVec N d_A d θ d_A).ofLp n =
          (ε n : ℂ) * (losChannelVec N d_A d θ d_A).ofLp ⟨0, hN⟩ := by
  have hexp (n : Fin N) :
      (losChannelVec N d_A d θ d_A).ofLp n =
        Complex.exp (Complex.I * (2 * Real.pi * (n.1 : ℝ) * Real.sin θ)) *
          (losChannelVec N d_A d θ d_A).ofLp ⟨0, hN⟩ := by
    rw [losChannelVec_apply, losChannelVec_apply, ← Complex.exp_add]
    congr 1
    have hdiff : -(2 * Real.pi / d_A * losDistance N d_A d θ n) =
        2 * Real.pi * (n.1 : ℝ) * Real.sin θ +
          -(2 * Real.pi / d_A * losDistance N d_A d θ ⟨0, hN⟩) := by
      rw [losDistance_def, losDistance_def, ulaElementPos_def, ulaElementPos_def]
      simp only [Nat.cast_zero, zero_add]; field_simp [hdA]; ring
    have hc := congrArg (fun r : ℝ ↦ Complex.I * (r : ℂ)) hdiff
    push_cast at hc; simpa [mul_add, mul_assoc, mul_left_comm, mul_comm, neg_mul] using hc
  rcases hθ with rfl | rfl | rfl | rfl | rfl
  · refine ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, fun n ↦ ?_⟩
    rw [hexp n, Real.sin_neg, Real.sin_pi_div_two]
    have harg : Complex.I * (2 * Real.pi * (n.1 : ℝ) * (-1 : ℝ)) =
        ((-n.1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]; simp
  · refine ⟨fun n ↦ (-1 : ℝ) ^ n.1,
      fun n ↦ (Nat.even_or_odd n.1).imp Even.neg_one_pow Odd.neg_one_pow, fun n ↦ ?_⟩
    rw [hexp n, Real.sin_neg, Real.sin_pi_div_six]
    have harg : Complex.I * (2 * Real.pi * (n.1 : ℝ) * ((-(1 / 2 : ℝ) : ℝ) : ℂ)) =
        -((n.1 : ℂ) * (Real.pi * Complex.I)) := by push_cast; ring
    rw [harg, Complex.exp_neg, cexp_nat_mul_pi_mul_I]
    have hinv : ((-1 : ℂ) ^ n.1)⁻¹ = (-1 : ℂ) ^ n.1 :=
      inv_eq_of_mul_eq_one_right (by rw [← mul_pow]; norm_num)
    rw [hinv]; dsimp only; push_cast; rfl
  · refine ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, fun n ↦ ?_⟩
    rw [hexp n, Real.sin_zero]; simp
  · refine ⟨fun n ↦ (-1 : ℝ) ^ n.1,
      fun n ↦ (Nat.even_or_odd n.1).imp Even.neg_one_pow Odd.neg_one_pow, fun n ↦ ?_⟩
    rw [hexp n, Real.sin_pi_div_six]
    have harg : Complex.I * (2 * Real.pi * (n.1 : ℝ) * (1 / 2 : ℝ)) =
        (n.1 : ℂ) * (Real.pi * Complex.I) := by push_cast; ring
    rw [harg, cexp_nat_mul_pi_mul_I]; push_cast; rfl
  · refine ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, fun n ↦ ?_⟩
    rw [hexp n, Real.sin_pi_div_two]
    have harg : Complex.I * (2 * Real.pi * (n.1 : ℝ) * (1 : ℝ)) =
        ((n.1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]; simp

/-- Observation 1 (LoS 1-bit EGT five spikes): at `f_min = c / d_A`, whenever the reference
channel entry has nonzero real part, `oneBitEgtPrecoder` achieves `ρ_max * P_T * N` at
`θ ∈ {-π/2, -π/6, 0, π/6, π/2}`. -/
theorem losReceivedPower_oneBitEgtPrecoder_five_spikes {N : ℕ} (hN : 0 < N) (P_T : ℝ)
    {d_A d θ c : ℝ} (hd : 0 < d) (hc : 0 < c) (hdA : 0 < d_A)
    (hθ : θ = -(Real.pi / 2) ∨ θ = -(Real.pi / 6) ∨ θ = 0 ∨
      θ = Real.pi / 6 ∨ θ = Real.pi / 2)
    (hre : ((losChannelVec N d_A d θ d_A).ofLp ⟨0, hN⟩).re ≠ 0) :
    losReceivedPower P_T (losPathLossChannelVec N d_A d θ c (c / d_A))
        (oneBitEgtPrecoder (losPathLossChannelVec N d_A d θ c (c / d_A))) =
      freeSpacePathGain d (c / (c / d_A)) * P_T * (N : ℝ) := by
  obtain ⟨ε, hε, hcol⟩ := losChannelVec_five_spike_collinear N hN hdA.ne' hθ
  have hfreq : c / (c / d_A) = d_A := div_div_cancel₀ hc.ne'
  let h := losPathLossChannelVec N d_A d θ c (c / d_A)
  have hcol_pl : ∀ n : Fin N, h.ofLp n = (ε n : ℂ) * h.ofLp ⟨0, hN⟩ := fun n ↦ by
    simp only [h, losPathLossChannelVec_apply, losChannelVecOfFreq_def, hfreq]; rw [hcol n]; ring
  have h0norm : ‖h.ofLp ⟨0, hN⟩‖ ^ 2 = freeSpacePathGain d (c / (c / d_A)) := by
    simp only [h, losPathLossChannelVec_apply, losChannelVecOfFreq_def, hfreq, norm_mul,
      norm_losChannelVec_apply, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (freeSpacePathGain_nonneg _ _)]
  have hrho_pos : 0 < freeSpacePathGain d d_A := freeSpacePathGain_pos hd hdA
  have hre_pl : (h.ofLp ⟨0, hN⟩).re ≠ 0 := by
    simp only [h, losPathLossChannelVec_apply, losChannelVecOfFreq_def, hfreq, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_ne_zero (Real.sqrt_pos.mpr hrho_pos).ne' hre
  have hres :=
    losReceivedPower_oneBitEgtPrecoder_of_collinear hN P_T h ε hε (h.ofLp ⟨0, hN⟩) hcol_pl hre_pl
  rw [h0norm] at hres; linarith [hres]

/-- Unconditional 5-spike optimality for the exact `2^N`-search 1-bit EGT problem at
`f_min = c / d_A`. -/
theorem losExactEgtPower_five_spikes {N : ℕ} (hN : 0 < N) {P_T : ℝ} (hPT : 0 ≤ P_T)
    {d_A d θ c : ℝ} (hd : 0 < d) (hc : 0 < c) (hdA : 0 < d_A)
    (hθ : θ = -(Real.pi / 2) ∨ θ = -(Real.pi / 6) ∨ θ = 0 ∨
      θ = Real.pi / 6 ∨ θ = Real.pi / 2) :
    losExactEgtPower P_T (losPathLossChannelVec N d_A d θ c (c / d_A)) =
      freeSpacePathGain d (c / (c / d_A)) * P_T * (N : ℝ) := by
  obtain ⟨ε, hε, hcol⟩ := losChannelVec_five_spike_collinear N hN hdA.ne' hθ
  have hfreq : c / (c / d_A) = d_A := div_div_cancel₀ hc.ne'
  let h := losPathLossChannelVec N d_A d θ c (c / d_A)
  let b : Fin N → Bool := fun n ↦ decide (ε n = 1)
  have hup : losExactEgtPower P_T h ≤ freeSpacePathGain d (c / (c / d_A)) * P_T * (N : ℝ) := by
    rw [losExactEgtPower_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun b' _ ↦ ?_
    exact losReceivedPower_losPathLossChannelVec_le hPT N hd hc (div_pos hc hdA) le_rfl
      (norm_sq_oneBitChoicePrecoder hN b')
  have hlo : freeSpacePathGain d (c / (c / d_A)) * P_T * (N : ℝ) ≤
      losReceivedPower P_T h (oneBitChoicePrecoder b) := by
    rw [losReceivedPower_def, rowColInner_def]
    have hentry (n : Fin N) :
        h.ofLp n * (oneBitChoicePrecoder b).ofLp n = h.ofLp ⟨0, hN⟩ / (Real.sqrt N : ℂ) := by
      simp only [h, losPathLossChannelVec_apply, losChannelVecOfFreq_def, hfreq,
        oneBitChoicePrecoder_apply]
      rw [hcol n]
      rcases hε n with h1 | h1 <;> [simp [b, h1]; simp [b, h1]]
      · ring
      · norm_num; ring
    simp only [hentry, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have h0norm : ‖h.ofLp ⟨0, hN⟩‖ ^ 2 = freeSpacePathGain d (c / (c / d_A)) := by
      simp only [h, losPathLossChannelVec_apply, losChannelVecOfFreq_def, hfreq, norm_mul,
        norm_losChannelVec_apply, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (freeSpacePathGain_nonneg _ _)]
    rw [mul_div_assoc', norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg N), sq, mul_div_assoc', h0norm]
    field_simp [hNne]
    ring_nf; exact le_rfl
  exact le_antisymm hup (hlo.trans (losReceivedPower_le_losExactEgtPower P_T h b))

/-- Movable Signals baseline received power in LoS (`w = 1/√N`, subchannel protocol). -/
noncomputable def losMsPower (P_T : ℝ) (N : ℕ) (d_A d θ c f_min f_max : ℝ) (S : ℕ)
    (hS : 0 < S) : ℝ :=
  protocolAchievedPower S hS
    (fun f ↦ losReceivedPower P_T (losPathLossChannelVec N d_A d θ c f) (uniformPrecoder N))
    f_min f_max

lemma losMsPower_def (P_T : ℝ) (N : ℕ) (d_A d θ c f_min f_max : ℝ) (S : ℕ) (hS : 0 < S) :
    losMsPower P_T N d_A d θ c f_min f_max S hS =
      protocolAchievedPower S hS
        (fun f ↦ losReceivedPower P_T (losPathLossChannelVec N d_A d θ c f) (uniformPrecoder N))
        f_min f_max := by rfl

/-- Fixed-`f_min` closed-form 1-bit EGT baseline received power in LoS. -/
noncomputable def losEgtPower (P_T : ℝ) (N : ℕ) (d_A d θ c f_min : ℝ) : ℝ :=
  losReceivedPower P_T (losPathLossChannelVec N d_A d θ c f_min)
    (oneBitEgtPrecoder (losPathLossChannelVec N d_A d θ c f_min))

lemma losEgtPower_def (P_T : ℝ) (N : ℕ) (d_A d θ c f_min : ℝ) :
    losEgtPower P_T N d_A d θ c f_min =
      losReceivedPower P_T (losPathLossChannelVec N d_A d θ c f_min)
        (oneBitEgtPrecoder (losPathLossChannelVec N d_A d θ c f_min)) := by rfl

/-- Joint Movable Signals + closed-form 1-bit EGT baseline received power in LoS. -/
noncomputable def losMsEgtPower (P_T : ℝ) (N : ℕ) (d_A d θ c f_min f_max : ℝ) (S : ℕ)
    (hS : 0 < S) : ℝ :=
  protocolAchievedPower S hS
    (fun f ↦ losReceivedPower P_T (losPathLossChannelVec N d_A d θ c f)
      (oneBitEgtPrecoder (losPathLossChannelVec N d_A d θ c f))) f_min f_max

lemma losMsEgtPower_def (P_T : ℝ) (N : ℕ) (d_A d θ c f_min f_max : ℝ) (S : ℕ) (hS : 0 < S) :
    losMsEgtPower P_T N d_A d θ c f_min f_max S hS =
      protocolAchievedPower S hS
        (fun f ↦ losReceivedPower P_T (losPathLossChannelVec N d_A d θ c f)
          (oneBitEgtPrecoder (losPathLossChannelVec N d_A d θ c f))) f_min f_max := by rfl

/-- Joint Movable Signals + exact `2^N`-search 1-bit EGT received power in LoS. -/
noncomputable def losMsExactEgtPower (P_T : ℝ) (N : ℕ) (d_A d θ c f_min f_max : ℝ) (S : ℕ)
    (hS : 0 < S) : ℝ :=
  protocolAchievedPower S hS
    (fun f ↦ losExactEgtPower P_T (losPathLossChannelVec N d_A d θ c f)) f_min f_max

lemma losMsExactEgtPower_def (P_T : ℝ) (N : ℕ) (d_A d θ c f_min f_max : ℝ) (S : ℕ)
    (hS : 0 < S) :
    losMsExactEgtPower P_T N d_A d θ c f_min f_max S hS =
      protocolAchievedPower S hS
        (fun f ↦ losExactEgtPower P_T (losPathLossChannelVec N d_A d θ c f)) f_min f_max := by rfl

/-- Joint Movable Signals + closed-form 1-bit EGT dominates fixed-`f_min` 1-bit EGT. -/
theorem losEgtPower_le_losMsEgtPower (P_T : ℝ) (N : ℕ) (d_A d θ c f_min f_max : ℝ) (S : ℕ)
    (hS : 0 < S) :
    losEgtPower P_T N d_A d θ c f_min ≤ losMsEgtPower P_T N d_A d θ c f_min f_max S hS := by
  rw [losEgtPower_def, losMsEgtPower_def]
  exact protocolAchievedPower_ge_first S hS
    (fun f ↦ losReceivedPower P_T (losPathLossChannelVec N d_A d θ c f)
      (oneBitEgtPrecoder (losPathLossChannelVec N d_A d θ c f))) f_min f_max

/-- Joint Movable Signals + exact 1-bit EGT dominates Movable Signals alone (`w = 1/√N`). -/
theorem losMsPower_le_losMsExactEgtPower (P_T : ℝ) (N : ℕ) (d_A d θ c f_min f_max : ℝ)
    (S : ℕ) (hS : 2 ≤ S) (hf : f_min ≤ f_max) :
    losMsPower P_T N d_A d θ c f_min f_max S (by omega) ≤
      losMsExactEgtPower P_T N d_A d θ c f_min f_max S (by omega) := by
  refine protocolAchievedPower_mono_power S hS hf fun f _ ↦ ?_
  rw [← oneBitChoicePrecoder_true_eq_uniformPrecoder N]
  exact losReceivedPower_le_losExactEgtPower P_T _ (fun _ ↦ true)

/-- Joint Movable Signals + exact 1-bit EGT dominates fixed-`f_min` exact 1-bit EGT. -/
theorem losExactEgtPower_le_losMsExactEgtPower (P_T : ℝ) (N : ℕ) (d_A d θ c f_min f_max : ℝ)
    (S : ℕ) (hS : 0 < S) :
    losExactEgtPower P_T (losPathLossChannelVec N d_A d θ c f_min) ≤
      losMsExactEgtPower P_T N d_A d θ c f_min f_max S hS := by
  rw [losMsExactEgtPower_def]
  exact protocolAchievedPower_ge_first S hS
    (fun f ↦ losExactEgtPower P_T (losPathLossChannelVec N d_A d θ c f)) f_min f_max

/-! ### Section IV-C: NLoS Cascaded Path-Loss Channel and 1-Bit RIS -/

/-- Far-field NLoS FIS-to-receiver channel vector including path loss
`h_R = √ρ_R * h_{R,tilde}`. -/
noncomputable def nlosPathLossRxVec (N : ℕ) (d_A d_R θ_R c f : ℝ) : EuclideanSpace ℂ (Fin N) :=
  Real.sqrt (freeSpacePathGain d_R (c / f)) • nlosRxChannelVec N d_A d_R θ_R (c / f)

lemma nlosPathLossRxVec_def (N : ℕ) (d_A d_R θ_R c f : ℝ) :
    nlosPathLossRxVec N d_A d_R θ_R c f =
      Real.sqrt (freeSpacePathGain d_R (c / f)) • nlosRxChannelVec N d_A d_R θ_R (c / f) := by
  rfl

@[simp]
lemma nlosPathLossRxVec_apply (N : ℕ) (d_A d_R θ_R c f : ℝ) (n : Fin N) :
    (nlosPathLossRxVec N d_A d_R θ_R c f).ofLp n =
      (Real.sqrt (freeSpacePathGain d_R (c / f)) : ℂ) *
        (nlosRxChannelVec N d_A d_R θ_R (c / f)).ofLp n := by
  rw [nlosPathLossRxVec_def, PiLp.smul_apply, Complex.real_smul]

/-- Far-field NLoS transmitter-to-FIS channel vector including path loss
`h_T = √ρ_T * h_{T,tilde}`. -/
noncomputable def nlosPathLossTxVec (N : ℕ) (d_A d_T θ_T c f : ℝ) : EuclideanSpace ℂ (Fin N) :=
  Real.sqrt (freeSpacePathGain d_T (c / f)) • nlosTxChannelVec N d_A d_T θ_T (c / f)

lemma nlosPathLossTxVec_def (N : ℕ) (d_A d_T θ_T c f : ℝ) :
    nlosPathLossTxVec N d_A d_T θ_T c f =
      Real.sqrt (freeSpacePathGain d_T (c / f)) • nlosTxChannelVec N d_A d_T θ_T (c / f) := by
  rfl

@[simp]
lemma nlosPathLossTxVec_apply (N : ℕ) (d_A d_T θ_T c f : ℝ) (n : Fin N) :
    (nlosPathLossTxVec N d_A d_T θ_T c f).ofLp n =
      (Real.sqrt (freeSpacePathGain d_T (c / f)) : ℂ) *
        (nlosTxChannelVec N d_A d_T θ_T (c / f)).ofLp n := by
  rw [nlosPathLossTxVec_def, PiLp.smul_apply, Complex.real_smul]

/-- Squared Euclidean norm of `nlosPathLossRxVec` equals `ρ_R * N`. -/
theorem norm_sq_nlosPathLossRxVec (N : ℕ) (d_A d_R θ_R c f : ℝ) :
    ‖nlosPathLossRxVec N d_A d_R θ_R c f‖ ^ 2 = freeSpacePathGain d_R (c / f) * (N : ℝ) := by
  rw [nlosPathLossRxVec_def, nlosRxChannelVec_def, norm_smul, mul_pow,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (freeSpacePathGain_nonneg _ _),
    norm_sq_losChannelVec]

/-- Squared Euclidean norm of `nlosPathLossTxVec` equals `ρ_T * N`. -/
theorem norm_sq_nlosPathLossTxVec (N : ℕ) (d_A d_T θ_T c f : ℝ) :
    ‖nlosPathLossTxVec N d_A d_T θ_T c f‖ ^ 2 = freeSpacePathGain d_T (c / f) * (N : ℝ) := by
  rw [nlosPathLossTxVec_def, nlosTxChannelVec_def, norm_smul, mul_pow,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (freeSpacePathGain_nonneg _ _),
    norm_sq_losChannelVec]

/-- Path loss scales the cascaded NLoS received power by `ρ_R(f) * ρ_T(f)`. -/
theorem nlosReceivedPower_nlosPathLoss (P_T : ℝ) (N : ℕ) (d_A d_R d_T θ_R θ_T c f : ℝ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) :
    nlosReceivedPower P_T (nlosPathLossRxVec N d_A d_R θ_R c f)
        (nlosPathLossTxVec N d_A d_T θ_T c f) Θ =
      freeSpacePathGain d_R (c / f) * freeSpacePathGain d_T (c / f) *
        nlosReceivedPower P_T (nlosRxChannelVec N d_A d_R θ_R (c / f))
          (nlosTxChannelVec N d_A d_T θ_T (c / f)) Θ := by
  rw [nlosReceivedPower_def, nlosReceivedPower_def, nlosChannel_def, nlosChannel_def,
    rowColInner_def, rowColInner_def]
  set sR : ℂ := (Real.sqrt (freeSpacePathGain d_R (c / f)) : ℂ)
  set sT : ℂ := (Real.sqrt (freeSpacePathGain d_T (c / f)) : ℂ)
  have hchan :
      ((∑ i : Fin N, ∑ j : Fin N,
          (nlosPathLossRxVec N d_A d_R θ_R c f).ofLp i * Θ i j *
            (nlosPathLossTxVec N d_A d_T θ_T c f).ofLp j) -
          ∑ n : Fin N, (nlosPathLossRxVec N d_A d_R θ_R c f).ofLp n *
            (nlosPathLossTxVec N d_A d_T θ_T c f).ofLp n) =
        (sR * sT) * ((∑ i : Fin N, ∑ j : Fin N,
          (nlosRxChannelVec N d_A d_R θ_R (c / f)).ofLp i * Θ i j *
            (nlosTxChannelVec N d_A d_T θ_T (c / f)).ofLp j) -
          ∑ n : Fin N, (nlosRxChannelVec N d_A d_R θ_R (c / f)).ofLp n *
            (nlosTxChannelVec N d_A d_T θ_T (c / f)).ofLp n) := by
    simp only [nlosPathLossRxVec_apply, nlosPathLossTxVec_apply, Finset.mul_sum, mul_sub]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_
    · exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [sR, sT]; ring
    · dsimp [sR, sT]; ring
  rw [hchan, norm_mul, mul_pow, norm_mul, mul_pow]
  have hsR : ‖sR‖ ^ 2 = freeSpacePathGain d_R (c / f) := by
    simp [sR, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (freeSpacePathGain_nonneg _ _)]
  have hsT : ‖sT‖ ^ 2 = freeSpacePathGain d_T (c / f) := by
    simp [sT, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (freeSpacePathGain_nonneg _ _)]
  rw [hsR, hsT]; ring

/-- Global NLoS path-loss upper bound: `P_R ≤ 4 * ρ_{R,max} * ρ_{T,max} * P_T * N²`. -/
theorem nlosReceivedPower_nlosPathLoss_le {P_T : ℝ} (hPT : 0 ≤ P_T) (N : ℕ)
    {d_A d_R d_T θ_R θ_T c f_min f : ℝ} (hdR : 0 < d_R) (hdT : 0 < d_T) (hc : 0 < c)
    (hfmin : 0 < f_min) (hf : f_min ≤ f) {Θ : Matrix (Fin N) (Fin N) ℂ}
    (hΘ : Matrix.l2OpNorm Θ ≤ 1) :
    nlosReceivedPower P_T (nlosPathLossRxVec N d_A d_R θ_R c f)
        (nlosPathLossTxVec N d_A d_T θ_T c f) Θ ≤
      4 * freeSpacePathGain d_R (c / f_min) * freeSpacePathGain d_T (c / f_min) * P_T *
        (N : ℝ) ^ 2 := by
  rw [nlosReceivedPower_def]
  have hsq : ‖nlosChannel (nlosPathLossRxVec N d_A d_R θ_R c f)
      (nlosPathLossTxVec N d_A d_T θ_T c f) Θ‖ ^ 2 ≤
      4 * ‖nlosPathLossRxVec N d_A d_R θ_R c f‖ ^ 2 *
        ‖nlosPathLossTxVec N d_A d_T θ_T c f‖ ^ 2 := by
    have hm := mul_self_le_mul_self (norm_nonneg _)
      (nlosChannel_norm_le (nlosPathLossRxVec N d_A d_R θ_R c f)
        (nlosPathLossTxVec N d_A d_T θ_T c f) hΘ)
    nlinarith [sq (‖nlosChannel (nlosPathLossRxVec N d_A d_R θ_R c f)
      (nlosPathLossTxVec N d_A d_T θ_T c f) Θ‖)]
  rw [norm_sq_nlosPathLossRxVec, norm_sq_nlosPathLossTxVec] at hsq
  have hprod := mul_le_mul (freeSpacePathGain_freq_le_max hdR hc hfmin hf)
    (freeSpacePathGain_freq_le_max hdT hc hfmin hf)
    (freeSpacePathGain_nonneg _ _) (freeSpacePathGain_nonneg _ _)
  calc P_T * ‖nlosChannel (nlosPathLossRxVec N d_A d_R θ_R c f)
        (nlosPathLossTxVec N d_A d_T θ_T c f) Θ‖ ^ 2
      ≤ P_T * (4 * (freeSpacePathGain d_R (c / f) * (N : ℝ)) *
          (freeSpacePathGain d_T (c / f) * (N : ℝ))) := mul_le_mul_of_nonneg_left hsq hPT
    _ ≤ P_T * (4 * (freeSpacePathGain d_R (c / f_min) * (N : ℝ)) *
          (freeSpacePathGain d_T (c / f_min) * (N : ℝ))) := by
        have hNN : (0 : ℝ) ≤ 4 * (N : ℝ) * (N : ℝ) := by positivity
        exact mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_right hprod hNN]) hPT
    _ = 4 * freeSpacePathGain d_R (c / f_min) * freeSpacePathGain d_T (c / f_min) * P_T *
        (N : ℝ) ^ 2 := by ring

/-- Literal closed-form 1-bit RIS diagonal entry
`sign(Re([h_R]_n [h_T]_n)) * sign(Re(-h_R h_T))` using `Real.sign`. -/
noncomputable def oneBitRisSignEntry {N : ℕ} (h_R h_T : EuclideanSpace ℂ (Fin N))
    (n : Fin N) : ℂ :=
  ((Real.sign ((h_R.ofLp n * h_T.ofLp n).re) *
    Real.sign ((-rowColInner h_R h_T).re) : ℝ) : ℂ)

lemma oneBitRisSignEntry_def {N : ℕ} (h_R h_T : EuclideanSpace ℂ (Fin N)) (n : Fin N) :
    oneBitRisSignEntry h_R h_T n =
      ((Real.sign ((h_R.ofLp n * h_T.ofLp n).re) *
        Real.sign ((-rowColInner h_R h_T).re) : ℝ) : ℂ) := by rfl

/-- Literal closed-form 1-bit RIS diagonal matrix using `Real.sign`. -/
noncomputable def oneBitRisSignMatrix {N : ℕ} (h_R h_T : EuclideanSpace ℂ (Fin N)) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (oneBitRisSignEntry h_R h_T)

lemma oneBitRisSignMatrix_def {N : ℕ} (h_R h_T : EuclideanSpace ℂ (Fin N)) :
    oneBitRisSignMatrix h_R h_T = Matrix.diagonal (oneBitRisSignEntry h_R h_T) := by rfl

@[simp]
lemma oneBitRisSignMatrix_apply_same {N : ℕ} (h_R h_T : EuclideanSpace ℂ (Fin N)) (n : Fin N) :
    oneBitRisSignMatrix h_R h_T n n = oneBitRisSignEntry h_R h_T n := by
  simp [oneBitRisSignMatrix_def]

/-- `oneBitRisSignMatrix` has spectral norm at most `1`. -/
theorem l2OpNorm_oneBitRisSignMatrix_le_one {N : ℕ} (h_R h_T : EuclideanSpace ℂ (Fin N)) :
    Matrix.l2OpNorm (oneBitRisSignMatrix h_R h_T) ≤ 1 := by
  rw [oneBitRisSignMatrix_def]
  refine l2OpNorm_diagonal_le_one fun n ↦ ?_
  rw [oneBitRisSignEntry_def, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  calc |Real.sign ((h_R.ofLp n * h_T.ofLp n).re)| * |Real.sign ((-rowColInner h_R h_T).re)|
      ≤ 1 * 1 := mul_le_mul (abs_real_sign_le_one _) (abs_real_sign_le_one _)
        (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Binary `{0, π}` phase shift of the 1-bit RIS using `Real.signOne`. -/
noncomputable def oneBitRisPhase {N : ℕ} (h_R h_T : EuclideanSpace ℂ (Fin N)) (n : Fin N) : ℝ :=
  if Real.signOne ((h_R.ofLp n * h_T.ofLp n).re) =
      Real.signOne ((-rowColInner h_R h_T).re) then 0 else Real.pi

lemma oneBitRisPhase_def {N : ℕ} (h_R h_T : EuclideanSpace ℂ (Fin N)) (n : Fin N) :
    oneBitRisPhase h_R h_T n =
      if Real.signOne ((h_R.ofLp n * h_T.ofLp n).re) =
          Real.signOne ((-rowColInner h_R h_T).re) then 0 else Real.pi := by rfl

/-- Every phase shift in `oneBitRisPhase` belongs to `{0, π}`. -/
theorem oneBitRisPhase_mem {N : ℕ} (h_R h_T : EuclideanSpace ℂ (Fin N)) (n : Fin N) :
    oneBitRisPhase h_R h_T n = 0 ∨ oneBitRisPhase h_R h_T n = Real.pi := by
  rw [oneBitRisPhase_def]; split_ifs <;> simp

/-- Unitary `{0, π}`-constrained 1-bit RIS phase-shift matrix
`fisPhaseMatrix N (oneBitRisPhase ...)`. -/
noncomputable def oneBitRisMatrix {N : ℕ} (h_R h_T : EuclideanSpace ℂ (Fin N)) :
    Matrix (Fin N) (Fin N) ℂ :=
  fisPhaseMatrix N (oneBitRisPhase h_R h_T)

lemma oneBitRisMatrix_def {N : ℕ} (h_R h_T : EuclideanSpace ℂ (Fin N)) :
    oneBitRisMatrix h_R h_T = fisPhaseMatrix N (oneBitRisPhase h_R h_T) := by rfl

/-- Diagonal entry formula for `oneBitRisMatrix` via `Real.signOne`. -/
theorem oneBitRisMatrix_apply_same {N : ℕ} (h_R h_T : EuclideanSpace ℂ (Fin N)) (n : Fin N) :
    oneBitRisMatrix h_R h_T n n =
      ((Real.signOne ((h_R.ofLp n * h_T.ofLp n).re) *
        Real.signOne ((-rowColInner h_R h_T).re) : ℝ) : ℂ) := by
  rw [oneBitRisMatrix_def, fisPhaseMatrix_apply_same, oneBitRisPhase_def]
  set a := (h_R.ofLp n * h_T.ofLp n).re; set b := (-rowColInner h_R h_T).re
  rcases lt_or_ge a 0 with ha | ha <;> rcases lt_or_ge b 0 with hb | hb
  · simp [Real.signOne_of_neg ha, Real.signOne_of_neg hb]
  · rw [Real.signOne_of_neg ha, Real.signOne_of_nonneg hb, ite_eq_right (by norm_num),
      mul_comm, Complex.exp_pi_mul_I]
    norm_num
  · rw [Real.signOne_of_nonneg ha, Real.signOne_of_neg hb, ite_eq_right (by norm_num),
      mul_comm, Complex.exp_pi_mul_I]
    norm_num
  · simp [Real.signOne_of_nonneg ha, Real.signOne_of_nonneg hb]

/-- `oneBitRisMatrix` equals `oneBitRisSignMatrix` whenever all real parts are nonzero. -/
theorem oneBitRisMatrix_eq_oneBitRisSignMatrix {N : ℕ} (h_R h_T : EuclideanSpace ℂ (Fin N))
    (hn : ∀ n : Fin N, (h_R.ofLp n * h_T.ofLp n).re ≠ 0)
    (htot : (-rowColInner h_R h_T).re ≠ 0) :
    oneBitRisMatrix h_R h_T = oneBitRisSignMatrix h_R h_T := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [oneBitRisMatrix_apply_same, oneBitRisSignMatrix_apply_same, oneBitRisSignEntry_def,
      real_signOne_eq_sign_of_ne_zero (hn i), real_signOne_eq_sign_of_ne_zero htot]
  · rw [oneBitRisMatrix_def, fisPhaseMatrix_apply_ne N _ hij,
      oneBitRisSignMatrix_def, Matrix.diagonal_apply_ne _ hij]

/-- Constructive real-part alignment under `oneBitRisSignMatrix`. -/
theorem re_mul_oneBitRisSignMatrix {N : ℕ} (h_R h_T : EuclideanSpace ℂ (Fin N)) (n : Fin N) :
    (h_R.ofLp n * oneBitRisSignEntry h_R h_T n * h_T.ofLp n).re =
      Real.sign ((-rowColInner h_R h_T).re) * |(h_R.ofLp n * h_T.ofLp n).re| := by
  rw [oneBitRisSignEntry_def]
  have hmul :
      h_R.ofLp n * ((Real.sign ((h_R.ofLp n * h_T.ofLp n).re) *
          Real.sign ((-rowColInner h_R h_T).re) : ℝ) : ℂ) * h_T.ofLp n =
        (h_R.ofLp n * h_T.ofLp n) *
          ((Real.sign ((h_R.ofLp n * h_T.ofLp n).re) *
            Real.sign ((-rowColInner h_R h_T).re) : ℝ) : ℂ) := by ring
  rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  calc (h_R.ofLp n * h_T.ofLp n).re *
        (Real.sign ((h_R.ofLp n * h_T.ofLp n).re) * Real.sign ((-rowColInner h_R h_T).re))
      = Real.sign ((-rowColInner h_R h_T).re) *
          (Real.sign ((h_R.ofLp n * h_T.ofLp n).re) * (h_R.ofLp n * h_T.ofLp n).re) := by ring
    _ = Real.sign ((-rowColInner h_R h_T).re) * |(h_R.ofLp n * h_T.ofLp n).re| := by
        rw [real_sign_mul_self]

/-- Real-part lower bound on received power under `oneBitRisSignMatrix` when
`Re(-h_R h_T) ≠ 0`. -/
theorem nlosReceivedPower_oneBitRisSignMatrix_ge {P_T : ℝ} (hPT : 0 ≤ P_T) {N : ℕ}
    (h_R h_T : EuclideanSpace ℂ (Fin N)) (htot : (-rowColInner h_R h_T).re ≠ 0) :
    P_T * (|(-rowColInner h_R h_T).re| + ∑ n : Fin N, |(h_R.ofLp n * h_T.ofLp n).re|) ^ 2 ≤
      nlosReceivedPower P_T h_R h_T (oneBitRisSignMatrix h_R h_T) := by
  rw [nlosReceivedPower_def, nlosChannel_def]
  have hsum :
      (∑ i : Fin N, ∑ j : Fin N, h_R.ofLp i * oneBitRisSignMatrix h_R h_T i j * h_T.ofLp j) -
          rowColInner h_R h_T =
        (∑ n : Fin N, h_R.ofLp n * oneBitRisSignEntry h_R h_T n * h_T.ofLp n) +
          (-rowColInner h_R h_T) := by
    rw [sub_eq_add_neg]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [oneBitRisSignMatrix_def, Matrix.diagonal_apply_ne _ hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hre :
      |((∑ n : Fin N, h_R.ofLp n * oneBitRisSignEntry h_R h_T n * h_T.ofLp n) +
          (-rowColInner h_R h_T)).re| =
        |(-rowColInner h_R h_T).re| + ∑ n : Fin N, |(h_R.ofLp n * h_T.ofLp n).re| := by
    rw [Complex.add_re, Complex.re_sum]
    simp only [re_mul_oneBitRisSignMatrix, ← Finset.mul_sum]
    set S := ∑ n : Fin N, |(h_R.ofLp n * h_T.ofLp n).re|
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    rcases htot.lt_or_gt with hb | hb
    · rw [Real.sign_of_neg hb, abs_of_neg hb, abs_of_nonpos (by linarith)]; ring
    · rw [Real.sign_of_pos hb, abs_of_pos hb, abs_of_nonneg (by linarith)]; ring
  rw [hsum]
  have hm := mul_self_le_mul_self (abs_nonneg _) (Complex.abs_re_le_norm
    ((∑ n : Fin N, h_R.ofLp n * oneBitRisSignEntry h_R h_T n * h_T.ofLp n) +
      (-rowColInner h_R h_T)))
  rw [← sq, ← sq, hre] at hm
  exact mul_le_mul_of_nonneg_left hm hPT

/-- Binary `{0, π}`-phase diagonal RIS matrix parameterized by `b : Fin N → Bool`. -/
noncomputable def oneBitRisChoiceMatrix {N : ℕ} (b : Fin N → Bool) :
    Matrix (Fin N) (Fin N) ℂ :=
  fisPhaseMatrix N (fun n : Fin N ↦ if b n then 0 else Real.pi)

lemma oneBitRisChoiceMatrix_def {N : ℕ} (b : Fin N → Bool) :
    oneBitRisChoiceMatrix b =
      fisPhaseMatrix N (fun n : Fin N ↦ if b n then 0 else Real.pi) := by rfl

/-- Choosing `false` everywhere gives the FIS matrix `-I`. -/
theorem oneBitRisChoiceMatrix_false_eq_neg_one (N : ℕ) :
    oneBitRisChoiceMatrix (fun _ : Fin N ↦ false) = (-1 : Matrix (Fin N) (Fin N) ℂ) := by
  ext i j
  rw [oneBitRisChoiceMatrix_def, fisPhaseMatrix_def, Matrix.neg_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp [Complex.exp_pi_mul_I, show Complex.I * Real.pi = Real.pi * Complex.I by ring]
  · simp [hij]

/-- Global optimal received power of the `2^N`-search 1-bit RIS problem. -/
noncomputable def nlosExactRisPower {N : ℕ} (P_T : ℝ)
    (h_R h_T : EuclideanSpace ℂ (Fin N)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun b : Fin N → Bool ↦ nlosReceivedPower P_T h_R h_T (oneBitRisChoiceMatrix b))

lemma nlosExactRisPower_def {N : ℕ} (P_T : ℝ) (h_R h_T : EuclideanSpace ℂ (Fin N)) :
    nlosExactRisPower P_T h_R h_T =
      Finset.univ.sup' Finset.univ_nonempty
        (fun b : Fin N → Bool ↦ nlosReceivedPower P_T h_R h_T (oneBitRisChoiceMatrix b)) := by rfl

/-- `nlosExactRisPower` dominates every `oneBitRisChoiceMatrix b`. -/
theorem nlosReceivedPower_le_nlosExactRisPower {N : ℕ} (P_T : ℝ)
    (h_R h_T : EuclideanSpace ℂ (Fin N)) (b : Fin N → Bool) :
    nlosReceivedPower P_T h_R h_T (oneBitRisChoiceMatrix b) ≤ nlosExactRisPower P_T h_R h_T :=
  Finset.le_sup'
    (fun b' : Fin N → Bool ↦ nlosReceivedPower P_T h_R h_T (oneBitRisChoiceMatrix b'))
    (Finset.mem_univ b)

/-- Whenever all products `[h_R]_n [h_T]_n` equal `z` with `Re(z) ≠ 0`, both
`oneBitRisSignMatrix` and `oneBitRisMatrix` equal `-I` and achieve `4 P_T N² ‖z‖²`. -/
theorem nlosReceivedPower_oneBitRis_of_prod_eq {N : ℕ} (hN : 0 < N) (P_T : ℝ)
    (h_R h_T : EuclideanSpace ℂ (Fin N)) (z : ℂ) (hz : ∀ n : Fin N, h_R.ofLp n * h_T.ofLp n = z)
    (hre : z.re ≠ 0) :
    oneBitRisSignMatrix h_R h_T = (-1 : Matrix (Fin N) (Fin N) ℂ) ∧
      oneBitRisMatrix h_R h_T = (-1 : Matrix (Fin N) (Fin N) ℂ) ∧
      nlosReceivedPower P_T h_R h_T (oneBitRisSignMatrix h_R h_T) =
        4 * P_T * (N : ℝ) ^ 2 * ‖z‖ ^ 2 := by
  have hrc : rowColInner h_R h_T = (N : ℂ) * z := by
    rw [rowColInner_def]
    simp only [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have htot_re : (-rowColInner h_R h_T).re = -(N : ℝ) * z.re := by
    rw [hrc, Complex.neg_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
      sub_zero]; ring
  have htot_ne : (-rowColInner h_R h_T).re ≠ 0 := by
    rw [htot_re]; exact mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hN.ne')) hre
  have hsignMat : oneBitRisSignMatrix h_R h_T = (-1 : Matrix (Fin N) (Fin N) ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [oneBitRisSignMatrix_apply_same, oneBitRisSignEntry_def, hz i, htot_re,
        real_sign_mul_neg_nat hN hre]; simp
    · simp [oneBitRisSignMatrix_def, hij]
  have hbinMat : oneBitRisMatrix h_R h_T = (-1 : Matrix (Fin N) (Fin N) ℂ) := by
    rw [oneBitRisMatrix_eq_oneBitRisSignMatrix h_R h_T (fun n ↦ by rw [hz n]; exact hre) htot_ne,
      hsignMat]
  refine ⟨hsignMat, hbinMat, ?_⟩
  rw [hsignMat, nlosReceivedPower_def, nlosChannel_neg_one, hrc, norm_mul, norm_mul,
    show ‖(-2 : ℂ)‖ = 2 by norm_num, Complex.norm_natCast]
  ring

private lemma nlosChannelVec_spike_prod_eq (N : ℕ) (hN : 0 < N) (d_R d_T θ_R θ_T c f_min : ℝ)
    (hc : 0 < c) (hfmin : 0 < f_min) (hθT : θ_T = 0 ∨ θ_T = -(Real.pi / 2))
    (hθR : θ_R = -(Real.pi / 2) ∨ θ_R = Real.pi / 2) :
    let d_A := c / (f_min * (1 - Real.sin θ_T))
    let lam := c / f_min
    ∀ n : Fin N,
      (nlosRxChannelVec N d_A d_R θ_R lam).ofLp n *
          (nlosTxChannelVec N d_A d_T θ_T lam).ofLp n =
        (nlosRxChannelVec N d_A d_R θ_R lam).ofLp ⟨0, hN⟩ *
          (nlosTxChannelVec N d_A d_T θ_T lam).ofLp ⟨0, hN⟩ := by
  intro d_A lam n
  have h1sin : 1 - Real.sin θ_T ≠ 0 := by
    rcases hθT with rfl | rfl <;> simp [Real.sin_pi_div_two]
  have hlam_ne : lam ≠ 0 := div_ne_zero hc.ne' hfmin.ne'
  obtain ⟨k, hk⟩ : ∃ k : ℤ, d_A * (Real.sin θ_R + Real.sin θ_T) / lam = (k : ℝ) := by
    have hq : d_A * (Real.sin θ_R + Real.sin θ_T) / lam =
        (Real.sin θ_R + Real.sin θ_T) / (1 - Real.sin θ_T) := by
      dsimp [d_A, lam]; field_simp [hc.ne', hfmin.ne', h1sin]
    rw [hq]
    rcases hθT with rfl | rfl <;> rcases hθR with rfl | rfl
    · exact ⟨-1, by simp [Real.sin_pi_div_two]⟩
    · exact ⟨1, by simp [Real.sin_pi_div_two]⟩
    · exact ⟨-1, by simp [Real.sin_pi_div_two]; norm_num⟩
    · exact ⟨0, by simp [Real.sin_pi_div_two]⟩
  rw [nlosRxChannelVec_def, nlosTxChannelVec_def, losChannelVec_apply, losChannelVec_apply,
    losChannelVec_apply, losChannelVec_apply, ← Complex.exp_add, ← Complex.exp_add]
  have hk' : d_A * (Real.sin θ_R + Real.sin θ_T) = (k : ℝ) * lam := (div_eq_iff hlam_ne).mp hk
  have hdiff :
      -(2 * Real.pi / lam * losDistance N d_A d_R θ_R n) +
          -(2 * Real.pi / lam * losDistance N d_A d_T θ_T n) =
        ((n.1 : ℤ) * k : ℤ) * (2 * Real.pi) +
          (-(2 * Real.pi / lam * losDistance N d_A d_R θ_R ⟨0, hN⟩) +
            -(2 * Real.pi / lam * losDistance N d_A d_T θ_T ⟨0, hN⟩)) := by
    rw [losDistance_def, losDistance_def, losDistance_def, losDistance_def, ulaElementPos_def,
      ulaElementPos_def]
    simp only [Nat.cast_zero, zero_add, Int.cast_mul, Int.cast_natCast]
    calc -(2 * Real.pi / lam * (d_R - ((n.1 + 1 : ℝ) - ((N : ℝ) + 1) / 2) * d_A * Real.sin θ_R)) +
          -(2 * Real.pi / lam * (d_T - ((n.1 + 1 : ℝ) - ((N : ℝ) + 1) / 2) * d_A * Real.sin θ_T))
        = (2 * Real.pi / lam) * ((n.1 : ℝ) * (d_A * (Real.sin θ_R + Real.sin θ_T))) +
            (-(2 * Real.pi / lam * (d_R - (1 - ((N : ℝ) + 1) / 2) * d_A * Real.sin θ_R)) +
              -(2 * Real.pi / lam * (d_T - (1 - ((N : ℝ) + 1) / 2) * d_A * Real.sin θ_T))) := by
          ring
      _ = ((n.1 : ℝ) * (k : ℝ)) * (2 * Real.pi) +
            (-(2 * Real.pi / lam * (d_R - (1 - ((N : ℝ) + 1) / 2) * d_A * Real.sin θ_R)) +
              -(2 * Real.pi / lam * (d_T - (1 - ((N : ℝ) + 1) / 2) * d_A * Real.sin θ_T))) := by
          rw [hk']; field_simp [hlam_ne]
  have harg :
      (-Complex.I * (2 * (Real.pi : ℂ) / (lam : ℂ) * (losDistance N d_A d_R θ_R n : ℂ)) +
          -Complex.I * (2 * (Real.pi : ℂ) / (lam : ℂ) * (losDistance N d_A d_T θ_T n : ℂ))) =
        (((n.1 : ℤ) * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
          (-Complex.I * (2 * (Real.pi : ℂ) / (lam : ℂ) *
              (losDistance N d_A d_R θ_R ⟨0, hN⟩ : ℂ)) +
            -Complex.I * (2 * (Real.pi : ℂ) / (lam : ℂ) *
              (losDistance N d_A d_T θ_T ⟨0, hN⟩ : ℂ))) := by
    have hc' := congrArg (fun r : ℝ ↦ Complex.I * (r : ℂ)) hdiff
    push_cast at hc'
    simpa [mul_add, add_mul, mul_assoc, mul_left_comm, mul_comm, neg_mul] using hc'
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- Observation 1 (NLoS 1-bit RIS spikes): for `θ_T ∈ {0, -π/2}` and `θ_R ∈ {-π/2, π/2}` with
`d_A = c / (f_min * (1 - sin θ_T))`, whenever the reference product entry has nonzero real part,
`oneBitRisSignMatrix` achieves `4 ρ_{R,max} ρ_{T,max} P_T N²`. -/
theorem nlosReceivedPower_oneBitRis_spikes {N : ℕ} (hN : 0 < N) (P_T : ℝ)
    {d_R d_T θ_R θ_T c f_min : ℝ} (hdR : 0 < d_R) (hdT : 0 < d_T) (hc : 0 < c)
    (hfmin : 0 < f_min) (hθT : θ_T = 0 ∨ θ_T = -(Real.pi / 2))
    (hθR : θ_R = -(Real.pi / 2) ∨ θ_R = Real.pi / 2)
    (hre : ((nlosRxChannelVec N (c / (f_min * (1 - Real.sin θ_T))) d_R θ_R (c / f_min)).ofLp
        ⟨0, hN⟩ *
      (nlosTxChannelVec N (c / (f_min * (1 - Real.sin θ_T))) d_T θ_T (c / f_min)).ofLp
        ⟨0, hN⟩).re ≠ 0) :
    let d_A := c / (f_min * (1 - Real.sin θ_T))
    let h_R := nlosPathLossRxVec N d_A d_R θ_R c f_min
    let h_T := nlosPathLossTxVec N d_A d_T θ_T c f_min
    nlosReceivedPower P_T h_R h_T (oneBitRisSignMatrix h_R h_T) =
      4 * freeSpacePathGain d_R (c / f_min) * freeSpacePathGain d_T (c / f_min) * P_T *
        (N : ℝ) ^ 2 := by
  intro d_A h_R h_T
  have hprod := nlosChannelVec_spike_prod_eq N hN d_R d_T θ_R θ_T c f_min hc hfmin hθT hθR
  let z₀ := (nlosRxChannelVec N d_A d_R θ_R (c / f_min)).ofLp ⟨0, hN⟩ *
    (nlosTxChannelVec N d_A d_T θ_T (c / f_min)).ofLp ⟨0, hN⟩
  let z := (Real.sqrt (freeSpacePathGain d_R (c / f_min)) : ℂ) *
    (Real.sqrt (freeSpacePathGain d_T (c / f_min)) : ℂ) * z₀
  have hz_eq : ∀ n : Fin N, h_R.ofLp n * h_T.ofLp n = z := fun n ↦ by
    dsimp [h_R, h_T, z, z₀]; rw [nlosPathLossRxVec_apply, nlosPathLossTxVec_apply]
    calc _ = (Real.sqrt (freeSpacePathGain d_R (c / f_min)) : ℂ) *
            (Real.sqrt (freeSpacePathGain d_T (c / f_min)) : ℂ) *
            ((nlosRxChannelVec N d_A d_R θ_R (c / f_min)).ofLp n *
              (nlosTxChannelVec N d_A d_T θ_T (c / f_min)).ofLp n) := by ring
      _ = _ := by rw [hprod n]
  have hz_re : z.re ≠ 0 := by
    have hre' : z.re = Real.sqrt (freeSpacePathGain d_R (c / f_min)) *
        Real.sqrt (freeSpacePathGain d_T (c / f_min)) * z₀.re := by
      dsimp [z]; rw [← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    rw [hre']
    exact mul_ne_zero (mul_ne_zero
      (Real.sqrt_pos.mpr (freeSpacePathGain_pos hdR (div_pos hc hfmin))).ne'
      (Real.sqrt_pos.mpr (freeSpacePathGain_pos hdT (div_pos hc hfmin))).ne') hre
  have hznorm :
      ‖z‖ ^ 2 = freeSpacePathGain d_R (c / f_min) * freeSpacePathGain d_T (c / f_min) := by
    have hz0 : ‖z₀‖ = 1 := by
      dsimp [z₀]; rw [norm_mul, nlosRxChannelVec_def, nlosTxChannelVec_def,
        norm_losChannelVec_apply, norm_losChannelVec_apply, mul_one]
    dsimp [z]
    rw [norm_mul, norm_mul, hz0, mul_one, mul_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (freeSpacePathGain_nonneg _ _), Real.sq_sqrt (freeSpacePathGain_nonneg _ _)]
  obtain ⟨_, _, hres⟩ := nlosReceivedPower_oneBitRis_of_prod_eq hN P_T h_R h_T z hz_eq hz_re
  rw [hres, hznorm]; ring

/-- Unconditional NLoS 1-bit RIS spike optimality for the exact `2^N`-search problem at
`θ_T ∈ {0, -π/2}` and `θ_R ∈ {-π/2, π/2}` (achieved by `Θ = -I`). -/
theorem nlosExactRisPower_spikes {N : ℕ} (hN : 0 < N) {P_T : ℝ} (hPT : 0 ≤ P_T)
    {d_R d_T θ_R θ_T c f_min : ℝ} (hdR : 0 < d_R) (hdT : 0 < d_T) (hc : 0 < c)
    (hfmin : 0 < f_min) (hθT : θ_T = 0 ∨ θ_T = -(Real.pi / 2))
    (hθR : θ_R = -(Real.pi / 2) ∨ θ_R = Real.pi / 2) :
    let d_A := c / (f_min * (1 - Real.sin θ_T))
    nlosExactRisPower P_T (nlosPathLossRxVec N d_A d_R θ_R c f_min)
        (nlosPathLossTxVec N d_A d_T θ_T c f_min) =
      4 * freeSpacePathGain d_R (c / f_min) * freeSpacePathGain d_T (c / f_min) * P_T *
        (N : ℝ) ^ 2 := by
  intro d_A
  let h_R := nlosPathLossRxVec N d_A d_R θ_R c f_min
  let h_T := nlosPathLossTxVec N d_A d_T θ_T c f_min
  have hup : nlosExactRisPower P_T h_R h_T ≤
      4 * freeSpacePathGain d_R (c / f_min) * freeSpacePathGain d_T (c / f_min) * P_T *
        (N : ℝ) ^ 2 := by
    rw [nlosExactRisPower_def]
    exact Finset.sup'_le Finset.univ_nonempty _ fun _ _ ↦
      nlosReceivedPower_nlosPathLoss_le hPT N hdR hdT hc hfmin le_rfl
        (l2OpNorm_fisPhaseMatrix_le_one N _)
  have hlo :
      4 * freeSpacePathGain d_R (c / f_min) * freeSpacePathGain d_T (c / f_min) * P_T *
          (N : ℝ) ^ 2 ≤
        nlosReceivedPower P_T h_R h_T (oneBitRisChoiceMatrix (fun _ : Fin N ↦ false)) := by
    have hprod := nlosChannelVec_spike_prod_eq N hN d_R d_T θ_R θ_T c f_min hc hfmin hθT hθR
    dsimp only at hprod
    rw [oneBitRisChoiceMatrix_false_eq_neg_one, nlosReceivedPower_nlosPathLoss,
      nlosReceivedPower_def, nlosChannel_neg_one, rowColInner_def]
    set z₀ := (nlosRxChannelVec N d_A d_R θ_R (c / f_min)).ofLp ⟨0, hN⟩ *
      (nlosTxChannelVec N d_A d_T θ_T (c / f_min)).ofLp ⟨0, hN⟩
    have hprod' (n : Fin N) :
        (nlosRxChannelVec N d_A d_R θ_R (c / f_min)).ofLp n *
          (nlosTxChannelVec N d_A d_T θ_T (c / f_min)).ofLp n = z₀ := hprod n
    have hsum : (∑ n : Fin N, (nlosRxChannelVec N d_A d_R θ_R (c / f_min)).ofLp n *
        (nlosTxChannelVec N d_A d_T θ_T (c / f_min)).ofLp n) = (N : ℂ) * z₀ := by
      simp_rw [hprod']
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hz0 : ‖z₀‖ = 1 := by
      dsimp [z₀]; rw [norm_mul, nlosRxChannelVec_def, nlosTxChannelVec_def,
        norm_losChannelVec_apply, norm_losChannelVec_apply, mul_one]
    rw [hsum, norm_mul, norm_mul, show ‖(-2 : ℂ)‖ = 2 by norm_num, Complex.norm_natCast, hz0]
    nlinarith [show P_T * (2 * (N : ℝ) * 1) ^ 2 = 4 * P_T * (N : ℝ) ^ 2 by ring]
  exact le_antisymm hup (hlo.trans (nlosReceivedPower_le_nlosExactRisPower P_T h_R h_T _))

/-- Movable Signals + FIS (`Θ = -I`) baseline received power in NLoS. -/
noncomputable def nlosMsFisPower (P_T : ℝ) (N : ℕ) (d_A d_R d_T θ_R θ_T c f_min f_max : ℝ)
    (S : ℕ) (hS : 0 < S) : ℝ :=
  protocolAchievedPower S hS
    (fun f ↦ nlosReceivedPower P_T (nlosPathLossRxVec N d_A d_R θ_R c f)
      (nlosPathLossTxVec N d_A d_T θ_T c f) (-1)) f_min f_max

lemma nlosMsFisPower_def (P_T : ℝ) (N : ℕ) (d_A d_R d_T θ_R θ_T c f_min f_max : ℝ)
    (S : ℕ) (hS : 0 < S) :
    nlosMsFisPower P_T N d_A d_R d_T θ_R θ_T c f_min f_max S hS =
      protocolAchievedPower S hS
        (fun f ↦ nlosReceivedPower P_T (nlosPathLossRxVec N d_A d_R θ_R c f)
          (nlosPathLossTxVec N d_A d_T θ_T c f) (-1)) f_min f_max := by rfl

/-- Fixed-`f_min` closed-form 1-bit RIS baseline received power in NLoS. -/
noncomputable def nlosRisPower (P_T : ℝ) (N : ℕ) (d_A d_R d_T θ_R θ_T c f_min : ℝ) : ℝ :=
  nlosReceivedPower P_T (nlosPathLossRxVec N d_A d_R θ_R c f_min)
    (nlosPathLossTxVec N d_A d_T θ_T c f_min)
    (oneBitRisSignMatrix (nlosPathLossRxVec N d_A d_R θ_R c f_min)
      (nlosPathLossTxVec N d_A d_T θ_T c f_min))

lemma nlosRisPower_def (P_T : ℝ) (N : ℕ) (d_A d_R d_T θ_R θ_T c f_min : ℝ) :
    nlosRisPower P_T N d_A d_R d_T θ_R θ_T c f_min =
      nlosReceivedPower P_T (nlosPathLossRxVec N d_A d_R θ_R c f_min)
        (nlosPathLossTxVec N d_A d_T θ_T c f_min)
        (oneBitRisSignMatrix (nlosPathLossRxVec N d_A d_R θ_R c f_min)
          (nlosPathLossTxVec N d_A d_T θ_T c f_min)) := by rfl

/-- Joint Movable Signals + closed-form 1-bit RIS baseline received power in NLoS. -/
noncomputable def nlosMsRisPower (P_T : ℝ) (N : ℕ) (d_A d_R d_T θ_R θ_T c f_min f_max : ℝ)
    (S : ℕ) (hS : 0 < S) : ℝ :=
  protocolAchievedPower S hS
    (fun f ↦ nlosReceivedPower P_T (nlosPathLossRxVec N d_A d_R θ_R c f)
      (nlosPathLossTxVec N d_A d_T θ_T c f)
      (oneBitRisSignMatrix (nlosPathLossRxVec N d_A d_R θ_R c f)
        (nlosPathLossTxVec N d_A d_T θ_T c f))) f_min f_max

lemma nlosMsRisPower_def (P_T : ℝ) (N : ℕ) (d_A d_R d_T θ_R θ_T c f_min f_max : ℝ)
    (S : ℕ) (hS : 0 < S) :
    nlosMsRisPower P_T N d_A d_R d_T θ_R θ_T c f_min f_max S hS =
      protocolAchievedPower S hS
        (fun f ↦ nlosReceivedPower P_T (nlosPathLossRxVec N d_A d_R θ_R c f)
          (nlosPathLossTxVec N d_A d_T θ_T c f)
          (oneBitRisSignMatrix (nlosPathLossRxVec N d_A d_R θ_R c f)
            (nlosPathLossTxVec N d_A d_T θ_T c f))) f_min f_max := by rfl

/-- Joint Movable Signals + exact `2^N`-search 1-bit RIS received power in NLoS. -/
noncomputable def nlosMsExactRisPower (P_T : ℝ) (N : ℕ)
    (d_A d_R d_T θ_R θ_T c f_min f_max : ℝ) (S : ℕ) (hS : 0 < S) : ℝ :=
  protocolAchievedPower S hS
    (fun f ↦ nlosExactRisPower P_T (nlosPathLossRxVec N d_A d_R θ_R c f)
      (nlosPathLossTxVec N d_A d_T θ_T c f)) f_min f_max

lemma nlosMsExactRisPower_def (P_T : ℝ) (N : ℕ) (d_A d_R d_T θ_R θ_T c f_min f_max : ℝ)
    (S : ℕ) (hS : 0 < S) :
    nlosMsExactRisPower P_T N d_A d_R d_T θ_R θ_T c f_min f_max S hS =
      protocolAchievedPower S hS
        (fun f ↦ nlosExactRisPower P_T (nlosPathLossRxVec N d_A d_R θ_R c f)
          (nlosPathLossTxVec N d_A d_T θ_T c f)) f_min f_max := by rfl

/-- Joint Movable Signals + closed-form 1-bit RIS dominates fixed-`f_min` 1-bit RIS. -/
theorem nlosRisPower_le_nlosMsRisPower (P_T : ℝ) (N : ℕ)
    (d_A d_R d_T θ_R θ_T c f_min f_max : ℝ) (S : ℕ) (hS : 0 < S) :
    nlosRisPower P_T N d_A d_R d_T θ_R θ_T c f_min ≤
      nlosMsRisPower P_T N d_A d_R d_T θ_R θ_T c f_min f_max S hS := by
  rw [nlosRisPower_def, nlosMsRisPower_def]
  exact protocolAchievedPower_ge_first S hS
    (fun f ↦ nlosReceivedPower P_T (nlosPathLossRxVec N d_A d_R θ_R c f)
      (nlosPathLossTxVec N d_A d_T θ_T c f)
      (oneBitRisSignMatrix (nlosPathLossRxVec N d_A d_R θ_R c f)
        (nlosPathLossTxVec N d_A d_T θ_T c f))) f_min f_max

/-- Joint Movable Signals + exact 1-bit RIS dominates Movable Signals + FIS (`Θ = -I`). -/
theorem nlosMsFisPower_le_nlosMsExactRisPower (P_T : ℝ) (N : ℕ)
    (d_A d_R d_T θ_R θ_T c f_min f_max : ℝ) (S : ℕ) (hS : 2 ≤ S) (hf : f_min ≤ f_max) :
    nlosMsFisPower P_T N d_A d_R d_T θ_R θ_T c f_min f_max S (by omega) ≤
      nlosMsExactRisPower P_T N d_A d_R d_T θ_R θ_T c f_min f_max S (by omega) := by
  refine protocolAchievedPower_mono_power S hS hf fun f _ ↦ ?_
  rw [← oneBitRisChoiceMatrix_false_eq_neg_one N]
  exact nlosReceivedPower_le_nlosExactRisPower P_T _ _ (fun _ ↦ false)

/-- Joint Movable Signals + exact 1-bit RIS dominates fixed-`f_min` exact 1-bit RIS. -/
theorem nlosExactRisPower_le_nlosMsExactRisPower (P_T : ℝ) (N : ℕ)
    (d_A d_R d_T θ_R θ_T c f_min f_max : ℝ) (S : ℕ) (hS : 0 < S) :
    nlosExactRisPower P_T (nlosPathLossRxVec N d_A d_R θ_R c f_min)
        (nlosPathLossTxVec N d_A d_T θ_T c f_min) ≤
      nlosMsExactRisPower P_T N d_A d_R d_T θ_R θ_T c f_min f_max S hS := by
  rw [nlosMsExactRisPower_def]
  exact protocolAchievedPower_ge_first S hS
    (fun f ↦ nlosExactRisPower P_T (nlosPathLossRxVec N d_A d_R θ_R c f)
      (nlosPathLossTxVec N d_A d_T θ_T c f)) f_min f_max

end Papers.arxiv_2511_09384
