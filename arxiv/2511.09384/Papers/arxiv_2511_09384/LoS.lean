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

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# LoS Frequency-Domain Smart Radio Environments: Power Bounds and Coverage

Formalization of Section II-B and Section II-C of *Enabling Smart Radio Environments in the
Frequency Domain With Movable Signals*:
- Cauchy-Schwarz received-power upper bound $P_R \le P_T N$ and continuous equal-gain
  transmission (EGT) optimality,
- closed-form received power under the fixed uniform precoder $\mathbf{1}/\sqrt{N}$, exact
  co-phasing optimality conditions, broadside invariance, optimal wavelength $\lambda^\star$,
  and minimum optimal carrier frequency $f^\star$,
- limited-bandwidth coverage analysis: minimum frequency $f_{\mathrm{min}} = f_A$, cutoff angle
  $\theta^+ = \arcsin(1 / W)$, coverage region and Lebesgue measure $C = \pi - 2\theta^+$,
  monotonicity, sub-half-space coverage $C < \pi$, asymptotic limit $\lim_{W\to\infty} C = \pi$,
  and grating-lobe radiation peaks.

## Main declarations

- `Papers.arxiv_2511_09384.losOptimalPower`: LoS upper bound $P_R^\star = P_T N$.
- `Papers.arxiv_2511_09384.losReceivedPower_le`: Cauchy-Schwarz power bound $P_R \le P_T N$.
- `Papers.arxiv_2511_09384.losReceivedPower_losEgtPrecoder`: continuous EGT achieves $P_T N$.
- `Papers.arxiv_2511_09384.losReceivedPower_uniformPrecoder_eq_optimal_iff`: exact integer
  co-phasing equivalence for $N \ge 2$.
- `Papers.arxiv_2511_09384.losOptimalWavelength`,
  `Papers.arxiv_2511_09384.losOptimalFreq`: largest optimal wavelength and lowest optimal
  frequency.
- `Papers.arxiv_2511_09384.losCutoffAngle`, `Papers.arxiv_2511_09384.losCoverageSet`,
  `Papers.arxiv_2511_09384.losCoverage`: coverage angle, angular region, and measure
  $C = \pi - 2\theta^+$.

## Source correspondence

- Source: `arXiv:2511.09384v2` (`main.tex`), Sections II-B and
  II-C.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_09384

open MeasureTheory Set Filter
open scoped Topology

/-! ### Upper Bound and Continuous EGT Optimality -/

/-- Optimal LoS MISO received signal power upper bound $P_R^\star = P_T N$. -/
noncomputable def losOptimalPower (P_T : ℝ) (N : ℕ) : ℝ := P_T * (N : ℝ)

lemma losOptimalPower_def (P_T : ℝ) (N : ℕ) :
    losOptimalPower P_T N = P_T * (N : ℝ) := by rfl

/-- Cauchy-Schwarz upper bound $P_R \le P_T \|\mathbf{h}\|^2 \|\mathbf{w}\|^2$ on LoS MISO
received power for nonnegative transmit power `P_T`. -/
theorem losReceivedPower_le_norm_sq {N : ℕ} {P_T : ℝ} (hPT : 0 ≤ P_T)
    (h w : EuclideanSpace ℂ (Fin N)) :
    losReceivedPower P_T h w ≤ P_T * ‖h‖ ^ 2 * ‖w‖ ^ 2 := by
  rw [losReceivedPower_def]
  have hcs : ‖rowColInner h w‖ ^ 2 ≤ ‖h‖ ^ 2 * ‖w‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_rowColInner_le h w) 2
  calc
    P_T * ‖rowColInner h w‖ ^ 2 ≤ P_T * (‖h‖ ^ 2 * ‖w‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hcs hPT
    _ = P_T * ‖h‖ ^ 2 * ‖w‖ ^ 2 := by ring

/-- Upper bound $P_R \le P_T N$ for any unit-norm precoder satisfying $\|\mathbf{w}\|^2 = 1$
and nonnegative transmit power `P_T`. -/
theorem losReceivedPower_le {N : ℕ} {P_T : ℝ} (hPT : 0 ≤ P_T) (d_A d θ lam : ℝ)
    {w : EuclideanSpace ℂ (Fin N)} (hw : ‖w‖ ^ 2 = 1) :
    losReceivedPower P_T (losChannelVec N d_A d θ lam) w ≤ losOptimalPower P_T N := by
  calc
    losReceivedPower P_T (losChannelVec N d_A d θ lam) w
      ≤ P_T * ‖losChannelVec N d_A d θ lam‖ ^ 2 * ‖w‖ ^ 2 :=
        losReceivedPower_le_norm_sq hPT _ w
    _ = losOptimalPower P_T N := by
        rw [norm_sq_losChannelVec, hw, mul_one, losOptimalPower_def]

/-- Continuous equal-gain transmission (EGT) achieves the optimal LoS received power
$P_R^\star = P_T N$ for every antenna spacing, distance, direction, and wavelength when
$N > 0$. -/
theorem losReceivedPower_losEgtPrecoder {N : ℕ} (hN : 0 < N) (P_T d_A d θ lam : ℝ) :
    losReceivedPower P_T (losChannelVec N d_A d θ lam)
      (losEgtPrecoder (losChannelVec N d_A d θ lam)) = losOptimalPower P_T N := by
  rw [losReceivedPower_def, rowColInner_def, losOptimalPower_def]
  have hentry (n : Fin N) :
      (losChannelVec N d_A d θ lam).ofLp n *
        (losEgtPrecoder (losChannelVec N d_A d θ lam)).ofLp n = (1 : ℂ) / (Real.sqrt N : ℂ) := by
    set z : ℂ := (losChannelVec N d_A d θ lam).ofLp n
    have hp := Complex.norm_mul_exp_arg_mul_I z
    rw [norm_losChannelVec_apply, Complex.ofReal_one, one_mul] at hp
    rw [losEgtPrecoder_apply, ← mul_div_assoc, ← hp, ← Complex.exp_add]
    have hz : (Complex.arg z : ℂ) * Complex.I + -Complex.I * (Complex.arg z : ℂ) = 0 := by ring
    rw [hz, Complex.exp_zero]
  simp only [hentry, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnorm : ‖(N : ℂ) * ((1 : ℂ) / (Real.sqrt N : ℂ))‖ ^ 2 = (N : ℝ) := by
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_one_div, div_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp
  rw [hnorm]

/-! ### Uniform Precoder Power and Co-Phasing Optimality -/

/-- Received signal power under the fixed uniform precoder $\mathbf{w} = \mathbf{1}/\sqrt{N}$. -/
theorem losReceivedPower_uniformPrecoder {N : ℕ} (hN : 0 < N) (P_T d_A d θ lam : ℝ) :
    losReceivedPower P_T (losChannelVec N d_A d θ lam) (uniformPrecoder N) =
      (P_T / (N : ℝ)) * ‖∑ n : Fin N,
        Complex.exp (-Complex.I * (2 * Real.pi / lam * losDistance N d_A d θ n))‖ ^ 2 := by
  rw [losReceivedPower_def, rowColInner_def]
  have hsum :
      (∑ n : Fin N, (losChannelVec N d_A d θ lam).ofLp n * (uniformPrecoder N).ofLp n) =
        (∑ n : Fin N, Complex.exp (-Complex.I * (2 * Real.pi / lam * losDistance N d_A d θ n))) *
          ((1 : ℂ) / (Real.sqrt N : ℂ)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [losChannelVec_apply, uniformPrecoder_apply]
  have hsqrt : ‖(1 : ℂ) / (Real.sqrt N : ℂ)‖ ^ 2 = (N : ℝ)⁻¹ := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [hsum, norm_mul, mul_pow, hsqrt]
  field_simp

/-- A sum of unit-modulus complex numbers achieves modulus `N` if and only if all terms are
equal. -/
theorem norm_sum_eq_card_iff_const {N : ℕ} {u : Fin N → ℂ} (hu : ∀ n : Fin N, ‖u n‖ = 1) :
    ‖∑ n : Fin N, u n‖ = (N : ℝ) ↔ ∀ m n : Fin N, u m = u n := by
  have hnormsq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hterm (m n : Fin N) :
      ‖u m - u n‖ ^ 2 = 2 - 2 * ((u m).re * (u n).re + (u m).im * (u n).im) := by
    have hm := hnormsq (u m); have hn := hnormsq (u n)
    rw [hu m, one_pow] at hm; rw [hu n, one_pow] at hn
    rw [hnormsq (u m - u n), Complex.sub_re, Complex.sub_im]; linarith
  have hdiff : ∑ m : Fin N, ∑ n : Fin N, ‖u m - u n‖ ^ 2 =
      2 * (N : ℝ) ^ 2 - 2 * ‖∑ n : Fin N, u n‖ ^ 2 := by
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul_sum, ← sq,
      hnormsq (∑ n : Fin N, u n), Complex.re_sum, Complex.im_sum]
    ring
  rw [← sq_eq_sq₀ (norm_nonneg _) (Nat.cast_nonneg N)]
  refine ⟨fun hsq m n ↦ ?_, fun hconst ↦ ?_⟩
  · have hsum0 : ∑ m : Fin N, ∑ n : Fin N, ‖u m - u n‖ ^ 2 = 0 := by linarith
    have hm0 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
      Finset.sum_nonneg fun n _ ↦ sq_nonneg _).mp hsum0 m (Finset.mem_univ m)
    have hn0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hm0 n
      (Finset.mem_univ n)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn0))
  · have hsum0 : ∑ m : Fin N, ∑ n : Fin N, ‖u m - u n‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun n _ ↦ by
        rw [hconst m n, sub_self, norm_zero, zero_pow two_ne_zero]
    linarith

/-- Reference phase $\alpha = -\frac{2\pi}{\lambda}(d + \frac{N+1}{2} d_A \sin\theta)$
from the co-phasing reduction. -/
noncomputable def losRefPhase (N : ℕ) (d_A d θ lam : ℝ) : ℝ :=
  -(2 * Real.pi / lam) * (d + ((N : ℝ) + 1) / 2 * d_A * Real.sin θ)

lemma losRefPhase_def (N : ℕ) (d_A d θ lam : ℝ) :
    losRefPhase N d_A d θ lam =
      -(2 * Real.pi / lam) * (d + ((N : ℝ) + 1) / 2 * d_A * Real.sin θ) := by rfl

private lemma losChannel_phase_eq (N : ℕ) (d_A d θ lam : ℝ) (n : Fin N) :
    -(2 * Real.pi / lam) * losDistance N d_A d θ n =
      losRefPhase N d_A d θ lam + ((n.1 + 1 : ℝ) / lam) * d_A * Real.sin θ * (2 * Real.pi) := by
  rw [losDistance_def, ulaElementPos_def, losRefPhase_def]; ring

private lemma losChannel_sum_norm_eq (N : ℕ) (d_A d θ lam : ℝ) :
    ‖∑ n : Fin N,
      Complex.exp (-Complex.I * (2 * Real.pi / lam * losDistance N d_A d θ n))‖ = (N : ℝ) ↔
      ∀ m n : Fin N,
        Complex.exp (-Complex.I * (2 * Real.pi / lam * losDistance N d_A d θ m)) =
          Complex.exp (-Complex.I * (2 * Real.pi / lam * losDistance N d_A d θ n)) := by
  refine norm_sum_eq_card_iff_const fun n ↦ ?_
  have harg : -Complex.I * (2 * Real.pi / lam * losDistance N d_A d θ n) =
      ↑(-(2 * Real.pi / lam * losDistance N d_A d θ n)) * Complex.I := by push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma exp_I_mul_real_eq_iff (a b : ℝ) :
    Complex.exp (Complex.I * (a : ℂ)) = Complex.exp (Complex.I * (b : ℂ)) ↔
      ∃ k : ℤ, a = b + (k : ℝ) * (2 * Real.pi) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun k ↦ ⟨fun hk ↦ ?_, fun hk ↦ by rw [hk]; push_cast; ring⟩
  exact Complex.ofReal_inj.mp
    (mul_left_cancel₀ Complex.I_ne_zero (by push_cast; linear_combination hk))

/-- General co-phasing optimality characterization for the uniform precoder: $P_R = P_T N$ if
and only if all channel phases align modulo $2\pi$ to a common phase $\alpha \in [0, 2\pi)$. -/
theorem losReceivedPower_uniformPrecoder_eq_optimal_iff_cophase {N : ℕ} {P_T d_A d θ lam : ℝ}
    (hPT : 0 < P_T) (hN : 0 < N) :
    losReceivedPower P_T (losChannelVec N d_A d θ lam) (uniformPrecoder N) =
      losOptimalPower P_T N ↔
      ∃ α ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ∃ K : Fin N → ℤ,
        ∀ n : Fin N,
          -(2 * Real.pi / lam) * losDistance N d_A d θ n = α + (K n : ℝ) * (2 * Real.pi) := by
  rw [losReceivedPower_uniformPrecoder hN, losOptimalPower_def]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have heq :
      (P_T / (N : ℝ)) * ‖∑ n : Fin N,
        Complex.exp (-Complex.I * (2 * Real.pi / lam * losDistance N d_A d θ n))‖ ^ 2 =
        P_T * (N : ℝ) ↔ ‖∑ n : Fin N,
          Complex.exp (-Complex.I * (2 * Real.pi / lam * losDistance N d_A d θ n))‖ =
          (N : ℝ) := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (Nat.cast_nonneg N)]
    refine ⟨fun h ↦ mul_left_cancel₀ (div_ne_zero hPT.ne' hN') ?_, fun h ↦ by rw [h]; field_simp⟩
    calc
      P_T / (N : ℝ) * ‖∑ n : Fin N,
          Complex.exp (-Complex.I * (2 * Real.pi / lam * losDistance N d_A d θ n))‖ ^ 2
        = P_T * (N : ℝ) := h
      _ = P_T / (N : ℝ) * (N : ℝ) ^ 2 := by field_simp
  rw [heq, losChannel_sum_norm_eq]
  constructor
  · intro hconst
    let n₀ : Fin N := ⟨0, hN⟩
    let φ₀ : ℝ := -(2 * Real.pi / lam) * losDistance N d_A d θ n₀
    let k₀ : ℤ := ⌊φ₀ / (2 * Real.pi)⌋
    let α : ℝ := φ₀ - (k₀ : ℝ) * (2 * Real.pi)
    have hα : α ∈ Set.Ico (0 : ℝ) (2 * Real.pi) :=
      ⟨Int.sub_floor_div_mul_nonneg φ₀ Real.two_pi_pos,
        Int.sub_floor_div_mul_lt φ₀ Real.two_pi_pos⟩
    have hshift (n : Fin N) : ∃ k : ℤ,
        -(2 * Real.pi / lam) * losDistance N d_A d θ n = α + (k : ℝ) * (2 * Real.pi) := by
      have hexp :
          Complex.exp (Complex.I * ((-(2 * Real.pi / lam) * losDistance N d_A d θ n : ℝ) : ℂ)) =
            Complex.exp (Complex.I * (φ₀ : ℂ)) := by
        simpa [φ₀, neg_mul, mul_neg] using hconst n n₀
      obtain ⟨m, hm⟩ := (exp_I_mul_real_eq_iff _ _).mp hexp
      exact ⟨m + k₀, by dsimp [α]; rw [hm]; push_cast; ring⟩
    exact ⟨α, hα, fun n ↦ Classical.choose (hshift n), fun n ↦ Classical.choose_spec (hshift n)⟩
  · rintro ⟨α, _, K, hK⟩ m n
    have hpair (j : Fin N) :
        Complex.exp (-Complex.I * (2 * Real.pi / lam * losDistance N d_A d θ j)) =
          Complex.exp (Complex.I * (α : ℂ)) := by
      have hj : -Complex.I * (2 * Real.pi / lam * losDistance N d_A d θ j) =
          Complex.I * ((α + (K j : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
        rw [← hK j]; push_cast; ring
      rw [hj]; exact (exp_I_mul_real_eq_iff _ α).mpr ⟨K j, rfl⟩
    rw [hpair m, hpair n]

/-- Sufficient integer co-phasing condition for the uniform precoder: if $\frac{n}{\lambda}
d_A \sin\theta \in \mathbb{Z}$ for all 1-indexed antenna indices $n \in \{1, \dots, N\}$, then
$P_R = P_T N$ for any $N > 0$. -/
theorem losReceivedPower_uniformPrecoder_eq_optimal_of_int {N : ℕ} (hN : 0 < N)
    (P_T d_A d θ lam : ℝ)
    (hK : ∃ K : Fin N → ℤ, ∀ n : Fin N, ((n.1 + 1 : ℝ) / lam) * d_A * Real.sin θ = (K n : ℝ)) :
    losReceivedPower P_T (losChannelVec N d_A d θ lam) (uniformPrecoder N) =
      losOptimalPower P_T N := by
  rcases hK with ⟨K, hK⟩
  rw [losReceivedPower_uniformPrecoder hN, losOptimalPower_def]
  have hterm (n : Fin N) :
      Complex.exp (-Complex.I * (2 * Real.pi / lam * losDistance N d_A d θ n)) =
        Complex.exp (Complex.I * (losRefPhase N d_A d θ lam : ℂ)) := by
    have h1 : -(2 * Real.pi / lam) * losDistance N d_A d θ n =
        losRefPhase N d_A d θ lam + (K n : ℝ) * (2 * Real.pi) := by
      rw [losChannel_phase_eq, hK n]
    have hphase : -Complex.I * (2 * Real.pi / lam * losDistance N d_A d θ n) =
        Complex.I * ((losRefPhase N d_A d θ lam + (K n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
      calc
        -Complex.I * (2 * Real.pi / lam * losDistance N d_A d θ n)
          = Complex.I * ((-(2 * Real.pi / lam) * losDistance N d_A d θ n : ℝ) : ℂ) := by
            push_cast; ring
        _ = _ := by rw [h1]
    rw [hphase]; exact (exp_I_mul_real_eq_iff _ _).mpr ⟨K n, rfl⟩
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, norm_mul,
    Complex.norm_natCast]
  have harg : Complex.I * (losRefPhase N d_A d θ lam : ℂ) =
      (losRefPhase N d_A d θ lam : ℂ) * Complex.I := by ring
  rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp

/-- Exact co-phasing optimality equivalence for a multi-antenna transmitter ($N \ge 2$):
$P_R = P_T N$ if and only if $\frac{n}{\lambda} d_A \sin\theta \in \mathbb{Z}$ for all
$n \in \{1, \dots, N\}$. -/
theorem losReceivedPower_uniformPrecoder_eq_optimal_iff {N : ℕ} {P_T d_A d θ lam : ℝ}
    (hPT : 0 < P_T) (hN : 2 ≤ N) (hlam : lam ≠ 0) :
    losReceivedPower P_T (losChannelVec N d_A d θ lam) (uniformPrecoder N) =
      losOptimalPower P_T N ↔
      ∃ K : Fin N → ℤ, ∀ n : Fin N,
        ((n.1 + 1 : ℝ) / lam) * d_A * Real.sin θ = (K n : ℝ) := by
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num) hN
  refine ⟨fun heq ↦ ?_, losReceivedPower_uniformPrecoder_eq_optimal_of_int hNpos P_T d_A d θ lam⟩
  obtain ⟨_, _, K, hK⟩ :=
    (losReceivedPower_uniformPrecoder_eq_optimal_iff_cophase hPT hNpos).mp heq
  let i0 : Fin N := ⟨0, hNpos⟩; let i1 : Fin N := ⟨1, hN⟩
  have hdiff : d_A * Real.sin θ / lam = ((K i1 - K i0 : ℤ) : ℝ) := by
    have hs1 : -(2 * Real.pi / lam) * losDistance N d_A d θ i1 -
        -(2 * Real.pi / lam) * losDistance N d_A d θ i0 =
        (d_A * Real.sin θ / lam) * (2 * Real.pi) := by
      rw [losChannel_phase_eq, losChannel_phase_eq]; simp [i0, i1]; ring
    have hs2 : -(2 * Real.pi / lam) * losDistance N d_A d θ i1 -
        -(2 * Real.pi / lam) * losDistance N d_A d θ i0 =
        ((K i1 - K i0 : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [hK i1, hK i0]; push_cast; ring
    exact mul_right_cancel₀ Real.two_pi_pos.ne' (hs1.symm.trans hs2)
  refine ⟨fun n ↦ (n.1 + 1 : ℤ) * (K i1 - K i0), fun n ↦ ?_⟩
  have hcalc : ((n.1 + 1 : ℝ) / lam) * d_A * Real.sin θ =
      (n.1 + 1 : ℝ) * (d_A * Real.sin θ / lam) := by field_simp
  rw [hcalc, hdiff]; push_cast; ring

/-- Ratio characterization of co-phasing optimality for $N \ge 2$: $P_R = P_T N$ if and only if
$d_A \sin(\theta) / \lambda \in \mathbb{Z}$. -/
theorem losReceivedPower_uniformPrecoder_eq_optimal_iff_div_int {N : ℕ} {P_T d_A d θ lam : ℝ}
    (hPT : 0 < P_T) (hN : 2 ≤ N) (hlam : lam ≠ 0) :
    losReceivedPower P_T (losChannelVec N d_A d θ lam) (uniformPrecoder N) =
      losOptimalPower P_T N ↔
      d_A * Real.sin θ / lam ∈ Set.range (Int.cast : ℤ → ℝ) := by
  rw [losReceivedPower_uniformPrecoder_eq_optimal_iff hPT hN hlam]
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num) hN
  refine ⟨fun ⟨K, hK⟩ ↦ ⟨K ⟨0, hNpos⟩, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨fun n ↦ (n.1 + 1 : ℤ) * k, fun n ↦ ?_⟩⟩
  · simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using (hK ⟨0, hNpos⟩).symm
  · have hmul : ((n.1 + 1 : ℝ) / lam) * d_A * Real.sin θ =
        (n.1 + 1 : ℝ) * (d_A * Real.sin θ / lam) := by field_simp
    rw [hmul, ← hk]; push_cast; ring

/-- Broadside invariance: at $\theta = 0$, the uniform precoder $\mathbf{w} = \mathbf{1}/\sqrt{N}$
achieves the optimal received power $P_R^\star = P_T N$ at every wavelength $\lambda$. -/
theorem losReceivedPower_uniformPrecoder_zero {N : ℕ} (hN : 0 < N) (P_T d_A d lam : ℝ) :
    losReceivedPower P_T (losChannelVec N d_A d 0 lam) (uniformPrecoder N) =
      losOptimalPower P_T N := by
  refine losReceivedPower_uniformPrecoder_eq_optimal_of_int hN P_T d_A d 0 lam ⟨fun _ ↦ 0, ?_⟩
  intro n; simp [Real.sin_zero]

/-! ### Optimal Wavelength and Optimal Frequency -/

private lemma sin_div_abs_sin_eq {x : ℝ} (hx : x ≠ 0) :
    x / |x| = ((if 0 < x then (1 : ℤ) else -1 : ℤ) : ℝ) := by
  split_ifs with hpos
  · rw [abs_of_pos hpos, div_self hpos.ne']; norm_num
  · have hneg : x < 0 := lt_of_le_of_ne (not_lt.mp hpos) hx
    rw [abs_of_neg hneg, div_neg, div_self hneg.ne]; norm_num

/-- Reference frequency $f_A = c / d_A$ whose wavelength equals the array spacing `d_A`. -/
noncomputable def arraySpacingFreq (c d_A : ℝ) : ℝ := c / d_A

lemma arraySpacingFreq_def (c d_A : ℝ) : arraySpacingFreq c d_A = c / d_A := by rfl

/-- Largest optimal wavelength $\lambda^\star(\theta) = d_A |\sin(\theta)|$ maximizing LoS
received power under the fixed uniform precoder for $\sin(\theta) \neq 0$. -/
noncomputable def losOptimalWavelength (d_A θ : ℝ) : ℝ := d_A * |Real.sin θ|

lemma losOptimalWavelength_def (d_A θ : ℝ) :
    losOptimalWavelength d_A θ = d_A * |Real.sin θ| := by rfl

/-- Minimum optimal carrier frequency $f^\star(\theta) = f_A / |\sin(\theta)|$ achieving
$P_R^\star = P_T N$ under the fixed uniform precoder. -/
noncomputable def losOptimalFreq (f_A θ : ℝ) : ℝ := f_A / |Real.sin θ|

lemma losOptimalFreq_def (f_A θ : ℝ) :
    losOptimalFreq f_A θ = f_A / |Real.sin θ| := by rfl

/-- Positivity of $\lambda^\star(\theta) = d_A |\sin(\theta)|$ for $d_A > 0$,
$\sin(\theta) \neq 0$. -/
theorem losOptimalWavelength_pos {d_A θ : ℝ} (hdA : 0 < d_A) (hθ : Real.sin θ ≠ 0) :
    0 < losOptimalWavelength d_A θ := by
  rw [losOptimalWavelength_def]; exact mul_pos hdA (abs_pos.mpr hθ)

/-- Positivity of $f^\star(\theta) = f_A / |\sin(\theta)|$ for $f_A > 0$,
$\sin(\theta) \neq 0$. -/
theorem losOptimalFreq_pos {f_A θ : ℝ} (hfA : 0 < f_A) (hθ : Real.sin θ ≠ 0) :
    0 < losOptimalFreq f_A θ := by
  rw [losOptimalFreq_def]; exact div_pos hfA (abs_pos.mpr hθ)

/-- Wavelength-frequency duality $c / f^\star(\theta) = \lambda^\star(\theta)$ when
$f_A = c / d_A$. -/
theorem div_losOptimalFreq_eq_losOptimalWavelength {c d_A θ : ℝ} (hc : c ≠ 0) (hdA : d_A ≠ 0)
    (hθ : Real.sin θ ≠ 0) :
    c / losOptimalFreq (arraySpacingFreq c d_A) θ = losOptimalWavelength d_A θ := by
  rw [losOptimalFreq_def, arraySpacingFreq_def, losOptimalWavelength_def]
  have hsin : |Real.sin θ| ≠ 0 := abs_ne_zero.mpr hθ
  field_simp

/-- Setting $\lambda = \lambda^\star(\theta) = d_A |\sin(\theta)|$ achieves $P_T N$ under
the uniform precoder. -/
theorem losReceivedPower_uniformPrecoder_losOptimalWavelength {N : ℕ} (hN : 0 < N)
    (P_T : ℝ) {d_A θ : ℝ} (d : ℝ) (hdA : 0 < d_A) (hθ : Real.sin θ ≠ 0) :
    losReceivedPower P_T (losChannelVec N d_A d θ (losOptimalWavelength d_A θ))
      (uniformPrecoder N) = losOptimalPower P_T N := by
  refine losReceivedPower_uniformPrecoder_eq_optimal_of_int hN P_T d_A d θ _
    ⟨fun n ↦ (n.1 + 1 : ℤ) * (if 0 < Real.sin θ then 1 else -1), fun n ↦ ?_⟩
  rw [losOptimalWavelength_def]
  have hdA' : d_A ≠ 0 := hdA.ne'
  have hdiv : ((n.1 + 1 : ℝ) / (d_A * |Real.sin θ|)) * d_A * Real.sin θ =
      (n.1 + 1 : ℝ) * (Real.sin θ / |Real.sin θ|) := by field_simp
  rw [hdiv, sin_div_abs_sin_eq hθ]; push_cast; ring

/-- Setting $f = f^\star(\theta) = f_A / |\sin(\theta)|$ achieves $P_T N$ under the uniform
precoder. -/
theorem losReceivedPower_uniformPrecoder_losOptimalFreq {N : ℕ} (hN : 0 < N)
    (P_T : ℝ) {c d_A θ : ℝ} (d : ℝ) (hc : c ≠ 0) (hdA : 0 < d_A) (hθ : Real.sin θ ≠ 0) :
    losReceivedPower P_T
      (losChannelVecOfFreq N d_A d θ c (losOptimalFreq (arraySpacingFreq c d_A) θ))
      (uniformPrecoder N) = losOptimalPower P_T N := by
  rw [losChannelVecOfFreq_def, div_losOptimalFreq_eq_losOptimalWavelength hc hdA.ne' hθ]
  exact losReceivedPower_uniformPrecoder_losOptimalWavelength hN P_T d hdA hθ

/-- Maximality of $\lambda^\star(\theta)$: for $N \ge 2$, every positive wavelength achieving
$P_R = P_T N$ satisfies $\lambda \le \lambda^\star(\theta)$. -/
theorem le_losOptimalWavelength_of_losReceivedPower_eq_optimal {N : ℕ} {P_T d_A d θ lam : ℝ}
    (hPT : 0 < P_T) (hN : 2 ≤ N) (hdA : 0 < d_A) (hθ : Real.sin θ ≠ 0) (hlam : 0 < lam)
    (heq : losReceivedPower P_T (losChannelVec N d_A d θ lam) (uniformPrecoder N) =
      losOptimalPower P_T N) :
    lam ≤ losOptimalWavelength d_A θ := by
  obtain ⟨k, hk⟩ :=
    (losReceivedPower_uniformPrecoder_eq_optimal_iff_div_int hPT hN hlam.ne').mp heq
  have hratio : losOptimalWavelength d_A θ / lam = |(k : ℝ)| := by
    rw [losOptimalWavelength_def, ← abs_of_pos hdA, ← abs_of_pos hlam, ← abs_mul, ← abs_div, hk]
  have hpos_ratio : 0 < losOptimalWavelength d_A θ / lam :=
    div_pos (losOptimalWavelength_pos hdA hθ) hlam
  have hk0 : k ≠ 0 := by intro hz; rw [hz, Int.cast_zero, abs_zero] at hratio; linarith
  have hk_ge : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
  rw [← hratio] at hk_ge
  exact (one_le_div hlam).mp hk_ge

/-- Minimality of $f^\star(\theta)$: for $N \ge 2$, every positive carrier frequency achieving
$P_R = P_T N$ satisfies $f^\star(\theta) \le f$. -/
theorem losOptimalFreq_le_of_losReceivedPower_eq_optimal {N : ℕ} {P_T c d_A d θ f : ℝ}
    (hPT : 0 < P_T) (hN : 2 ≤ N) (hc : 0 < c) (hdA : 0 < d_A) (hθ : Real.sin θ ≠ 0)
    (hf : 0 < f)
    (heq : losReceivedPower P_T (losChannelVecOfFreq N d_A d θ c f) (uniformPrecoder N) =
      losOptimalPower P_T N) :
    losOptimalFreq (arraySpacingFreq c d_A) θ ≤ f := by
  rw [losChannelVecOfFreq_def] at heq
  have hlam : c / f ≤ losOptimalWavelength d_A θ :=
    le_losOptimalWavelength_of_losReceivedPower_eq_optimal hPT hN hdA hθ (div_pos hc hf) heq
  rw [← div_losOptimalFreq_eq_losOptimalWavelength hc.ne' hdA.ne' hθ] at hlam
  exact (div_le_div_iff_of_pos_left hc hf
    (losOptimalFreq_pos (div_pos hc hdA) hθ)).mp hlam

/-! ### Coverage Analysis -/

/-- Minimum optimal frequency at endfire $\theta = \pi / 2$ equals $f_A$. -/
theorem losOptimalFreq_pi_div_two (f_A : ℝ) : losOptimalFreq f_A (Real.pi / 2) = f_A := by
  rw [losOptimalFreq_def, Real.sin_pi_div_two, abs_one, div_one]

/-- Minimum optimal frequency at endfire $\theta = -\pi / 2$ equals $f_A$. -/
theorem losOptimalFreq_neg_pi_div_two (f_A : ℝ) :
    losOptimalFreq f_A (-(Real.pi / 2)) = f_A := by
  rw [losOptimalFreq_def, Real.sin_neg, Real.sin_pi_div_two, abs_neg, abs_one, div_one]

/-- Minimum-frequency property $f_A \le f^\star(\theta)$ for $f_A \ge 0$, $\sin\theta \neq 0$. -/
theorem le_losOptimalFreq {f_A θ : ℝ} (hfA : 0 ≤ f_A) (hθ : Real.sin θ ≠ 0) :
    f_A ≤ losOptimalFreq f_A θ := by
  rw [losOptimalFreq_def]; exact le_div_self hfA (abs_pos.mpr hθ) (Real.abs_sin_le_one θ)

/-- Symmetry of the optimal frequency $f^\star(-\theta) = f^\star(\theta)$. -/
theorem losOptimalFreq_neg (f_A θ : ℝ) : losOptimalFreq f_A (-θ) = losOptimalFreq f_A θ := by
  rw [losOptimalFreq_def, losOptimalFreq_def, Real.sin_neg, abs_neg]

/-- Optimal frequency $f^\star(\theta)$ is strictly increasing on $[-\pi/2, 0)$ for $f_A > 0$. -/
theorem strictMonoOn_losOptimalFreq_neg {f_A : ℝ} (hfA : 0 < f_A) :
    StrictMonoOn (losOptimalFreq f_A) (Set.Ico (-(Real.pi / 2)) 0) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  rw [losOptimalFreq_def, losOptimalFreq_def]
  have hpi := Real.pi_div_two_pos.le
  have hsin_lt : Real.sin θ₁ < Real.sin θ₂ :=
    Real.strictMonoOn_sin ⟨hθ₁.1, hθ₁.2.le.trans hpi⟩ ⟨hθ₂.1, hθ₂.2.le.trans hpi⟩ hlt
  have hsin₂_neg : Real.sin θ₂ < 0 := by
    rw [← Real.sin_zero]
    exact Real.strictMonoOn_sin ⟨hθ₂.1, hθ₂.2.le.trans hpi⟩ ⟨neg_nonpos.mpr hpi, hpi⟩ hθ₂.2
  have habs : |Real.sin θ₂| < |Real.sin θ₁| := by
    rw [abs_of_neg (hsin_lt.trans hsin₂_neg), abs_of_neg hsin₂_neg]; linarith
  exact div_lt_div_of_pos_left hfA (abs_pos.mpr hsin₂_neg.ne) habs

/-- Optimal frequency $f^\star(\theta)$ is strictly decreasing on $(0, \pi/2]$ for $f_A > 0$. -/
theorem strictAntiOn_losOptimalFreq_pos {f_A : ℝ} (hfA : 0 < f_A) :
    StrictAntiOn (losOptimalFreq f_A) (Set.Ioc 0 (Real.pi / 2)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  rw [losOptimalFreq_def, losOptimalFreq_def]
  have hpi := Real.pi_div_two_pos.le
  have hsin₁_pos : 0 < Real.sin θ₁ := by
    rw [← Real.sin_zero]
    exact Real.strictMonoOn_sin ⟨neg_nonpos.mpr hpi, hpi⟩
      ⟨(neg_nonpos.mpr hpi).trans hθ₁.1.le, hθ₁.2⟩ hθ₁.1
  have hsin_lt : Real.sin θ₁ < Real.sin θ₂ := Real.strictMonoOn_sin
    ⟨(neg_nonpos.mpr hpi).trans hθ₁.1.le, hθ₁.2⟩
    ⟨(neg_nonpos.mpr hpi).trans hθ₂.1.le, hθ₂.2⟩ hlt
  have habs : |Real.sin θ₁| < |Real.sin θ₂| := by
    rw [abs_of_pos hsin₁_pos, abs_of_pos (hsin₁_pos.trans hsin_lt)]; exact hsin_lt
  exact div_lt_div_of_pos_left hfA (abs_pos.mpr hsin₁_pos.ne') habs

/-- Broadside blow-up: $f^\star(\theta) \to +\infty$ as $\theta \to 0$ with $\theta \neq 0$ for
$f_A > 0$. -/
theorem tendsto_losOptimalFreq_zero {f_A : ℝ} (hfA : 0 < f_A) :
    Filter.Tendsto (losOptimalFreq f_A) (nhdsWithin 0 {0}ᶜ) Filter.atTop := by
  have hsin_lim : Filter.Tendsto (fun θ : ℝ ↦ |Real.sin θ|) (nhdsWithin 0 {0}ᶜ) (𝓝 0) := by
    have h0 := Real.continuous_sin.abs.tendsto 0
    rw [Real.sin_zero, abs_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hsin_pos : ∀ᶠ θ in nhdsWithin (0 : ℝ) {0}ᶜ, 0 < |Real.sin θ| := by
    have hIoo : Set.Ioo (-Real.pi) Real.pi ∈ 𝓝 (0 : ℝ) :=
      isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩
    have hev :
        ∀ᶠ θ in nhdsWithin (0 : ℝ) {0}ᶜ, θ ∈ ({0}ᶜ : Set ℝ) ∩ Set.Ioo (-Real.pi) Real.pi :=
      inter_mem_nhdsWithin {0}ᶜ hIoo
    refine hev.mono fun θ ⟨hθ0, hθ⟩ ↦ abs_pos.mpr ?_
    exact fun hs ↦ hθ0 ((Real.sin_eq_zero_iff_of_lt_of_lt hθ.1 hθ.2).mp hs)
  have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsin_lim hsin_pos)
  have hfun : losOptimalFreq f_A = fun θ ↦ f_A * (|Real.sin θ|)⁻¹ :=
    funext fun θ ↦ by rw [losOptimalFreq_def, div_eq_mul_inv]
  rw [hfun]; exact hinv.const_mul_atTop hfA

/-- Cutoff angle $\theta^+ = \arcsin(1 / W)$ characterizing the LoS coverage boundary for
frequency range width $W$. -/
noncomputable def losCutoffAngle (W : ℝ) : ℝ := Real.arcsin (1 / W)

lemma losCutoffAngle_def (W : ℝ) : losCutoffAngle W = Real.arcsin (1 / W) := by rfl

/-- Ratio form $\theta^+ = \arcsin(f_A / f_{\mathrm{max}})$ when $f_{\mathrm{max}} = W f_A$
and $f_A \neq 0$. -/
theorem losCutoffAngle_eq_arcsin_ratio {f_A f_max W : ℝ} (hfA : f_A ≠ 0)
    (hfmax : f_max = W * f_A) : Real.arcsin (f_A / f_max) = losCutoffAngle W := by
  rw [losCutoffAngle_def, hfmax]; congr 1; field_simp

/-- For $W > 1$, the cutoff angle satisfies $0 < \theta^+ < \pi / 2$. -/
theorem losCutoffAngle_mem_Ioo {W : ℝ} (hW : 1 < W) :
    0 < losCutoffAngle W ∧ losCutoffAngle W < Real.pi / 2 := by
  rw [losCutoffAngle_def]
  exact ⟨Real.arcsin_pos.mpr (one_div_pos.mpr (zero_lt_one.trans hW)),
    Real.arcsin_lt_pi_div_two.mpr ((div_lt_one (zero_lt_one.trans hW)).mpr hW)⟩

/-- At the positive cutoff angle $\theta^+$, the optimal frequency equals $W f_A$ for
$W \ge 1$. -/
theorem losOptimalFreq_losCutoffAngle (f_A : ℝ) {W : ℝ} (hW : 1 ≤ W) :
    losOptimalFreq f_A (losCutoffAngle W) = W * f_A := by
  have hWpos : 0 < W := zero_lt_one.trans_le hW
  rw [losOptimalFreq_def, losCutoffAngle_def,
    Real.sin_arcsin (by linarith [one_div_pos.mpr hWpos]) ((div_le_one hWpos).mpr hW),
    abs_of_pos (one_div_pos.mpr hWpos), one_div, div_inv_eq_mul, mul_comm]

/-- At the negative cutoff angle $-\theta^+$, the optimal frequency equals $W f_A$ for
$W \ge 1$. -/
theorem losOptimalFreq_neg_losCutoffAngle (f_A : ℝ) {W : ℝ} (hW : 1 ≤ W) :
    losOptimalFreq f_A (-losCutoffAngle W) = W * f_A := by
  rw [losOptimalFreq_neg, losOptimalFreq_losCutoffAngle f_A hW]

/-- Angular coverage set $[-\pi/2, -\theta^+] \cup [\theta^+, \pi/2]$ for frequency range width
$W$. -/
noncomputable def losCoverageSet (W : ℝ) : Set ℝ :=
  Set.Icc (-(Real.pi / 2)) (-losCutoffAngle W) ∪ Set.Icc (losCutoffAngle W) (Real.pi / 2)

lemma losCoverageSet_def (W : ℝ) :
    losCoverageSet W =
      Set.Icc (-(Real.pi / 2)) (-losCutoffAngle W) ∪
        Set.Icc (losCutoffAngle W) (Real.pi / 2) := by rfl

/-- Exact coverage characterization: for $f_A > 0$, $W > 1$, and $\theta \in [-\pi/2, \pi/2]$
with $\theta \neq 0$, we have $f^\star(\theta) \in [f_A, W f_A]$ if and only if
$\theta \in [-\pi/2, -\theta^+] \cup [\theta^+, \pi/2]$. -/
theorem losOptimalFreq_mem_Icc_iff_mem_losCoverageSet {f_A W θ : ℝ} (hfA : 0 < f_A) (hW : 1 < W)
    (hθ : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) (hθ0 : θ ≠ 0) :
    losOptimalFreq f_A θ ∈ Set.Icc f_A (W * f_A) ↔ θ ∈ losCoverageSet W := by
  have hWpos : 0 < W := zero_lt_one.trans hW
  have hsin_ne : Real.sin θ ≠ 0 := fun hs ↦ hθ0 ((Real.sin_eq_zero_iff_of_lt_of_lt
    (by linarith [hθ.1, Real.pi_pos]) (by linarith [hθ.2, Real.pi_pos])).mp hs)
  have hmin : f_A ≤ losOptimalFreq f_A θ := le_losOptimalFreq hfA.le hsin_ne
  have hmax_iff : losOptimalFreq f_A θ ≤ W * f_A ↔ 1 / W ≤ |Real.sin θ| := by
    rw [losOptimalFreq_def, div_le_iff₀ (abs_pos.mpr hsin_ne), one_div,
      inv_le_iff_one_le_mul₀' hWpos]
    have hmul : W * f_A * |Real.sin θ| = (W * |Real.sin θ|) * f_A := by ring
    have hiff : 1 * f_A ≤ (W * |Real.sin θ|) * f_A ↔ 1 ≤ W * |Real.sin θ| :=
      mul_le_mul_iff_left₀ hfA
    rw [one_mul, ← hmul] at hiff; exact hiff
  simp only [Set.mem_Icc, hmin, true_and, hmax_iff]
  rw [losCoverageSet_def, Set.mem_union]
  have h1W : 1 / W ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [one_div_pos.mpr hWpos], (div_le_one hWpos).mpr hW.le⟩
  have hcut := (losCutoffAngle_mem_Ioo hW).1
  rcases lt_or_ge θ 0 with hneg | hnonneg
  · have hsin_neg := Real.sin_neg_of_neg_of_neg_pi_lt hneg (by linarith [hθ.1, Real.pi_pos])
    rw [abs_of_neg hsin_neg, ← Real.sin_neg]
    have hneg_mem : -θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    rw [← Real.arcsin_le_iff_le_sin h1W hneg_mem, ← losCutoffAngle_def]
    exact ⟨fun hle ↦ Or.inl ⟨hθ.1, by linarith⟩, by rintro (⟨_, hle⟩ | ⟨hle, _⟩) <;> linarith⟩
  · have hsin_nonneg :=
      Real.sin_nonneg_of_nonneg_of_le_pi hnonneg (hθ.2.trans (by linarith [Real.pi_pos]))
    rw [abs_of_nonneg hsin_nonneg, ← Real.arcsin_le_iff_le_sin h1W hθ, ← losCutoffAngle_def]
    exact ⟨fun hle ↦ Or.inr ⟨hle, hθ.2⟩, by rintro (⟨_, hle⟩ | ⟨hle, _⟩) <;> linarith⟩

/-- Every direction $\theta$ in the coverage set $[-\pi/2, -\theta^+] \cup [\theta^+, \pi/2]$
is achieved at $P_R^\star = P_T N$ by some carrier frequency $f \in [f_A, W f_A]$. -/
theorem exists_freq_losReceivedPower_eq_optimal_of_mem_losCoverageSet {N : ℕ} (hN : 0 < N)
    (P_T d : ℝ) {c d_A W θ : ℝ} (hc : 0 < c) (hdA : 0 < d_A) (hW : 1 < W)
    (hθ : θ ∈ losCoverageSet W) :
    ∃ f ∈ Set.Icc (arraySpacingFreq c d_A) (W * arraySpacingFreq c d_A),
      losReceivedPower P_T (losChannelVecOfFreq N d_A d θ c f) (uniformPrecoder N) =
        losOptimalPower P_T N := by
  have hcut := losCutoffAngle_mem_Ioo hW
  have hθ_Icc : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    rcases hθ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, by linarith [hcut.1, Real.pi_div_two_pos]⟩
    · exact ⟨by linarith [hcut.1, Real.pi_div_two_pos], h2⟩
  have hθ0 : θ ≠ 0 := by rcases hθ with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith [hcut.1]
  have hsin_ne : Real.sin θ ≠ 0 := fun hs ↦ hθ0 ((Real.sin_eq_zero_iff_of_lt_of_lt
    (by linarith [hθ_Icc.1, Real.pi_pos]) (by linarith [hθ_Icc.2, Real.pi_pos])).mp hs)
  refine ⟨losOptimalFreq (arraySpacingFreq c d_A) θ,
    (losOptimalFreq_mem_Icc_iff_mem_losCoverageSet (div_pos hc hdA) hW hθ_Icc hθ0).mpr hθ,
    losReceivedPower_uniformPrecoder_losOptimalFreq hN P_T d hc.ne' hdA hsin_ne⟩

/-- LoS angular coverage measure $C = \pi - 2\theta^+$ as a function of width $W$. -/
noncomputable def losCoverage (W : ℝ) : ℝ := Real.pi - 2 * losCutoffAngle W

lemma losCoverage_def (W : ℝ) : losCoverage W = Real.pi - 2 * losCutoffAngle W := by rfl

/-- The Lebesgue measure of $[-\pi/2, -\theta^+] \cup [\theta^+, \pi/2]$ equals
$C = \pi - 2\theta^+$ for every $W \ge 1$. -/
theorem volume_losCoverageSet {W : ℝ} (hW : 1 ≤ W) :
    (MeasureTheory.volume (losCoverageSet W)).toReal = losCoverage W := by
  have hcut_pos : 0 < losCutoffAngle W :=
    Real.arcsin_pos.mpr (one_div_pos.mpr (zero_lt_one.trans_le hW))
  have hcut_le : losCutoffAngle W ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hdisj : Disjoint (Set.Icc (-(Real.pi / 2)) (-losCutoffAngle W))
      (Set.Icc (losCutoffAngle W) (Real.pi / 2)) := by
    rw [Set.disjoint_left]; intro x hx₁ hx₂; linarith [hx₁.2, hx₂.1, hcut_pos]
  rw [losCoverageSet_def, measure_union hdisj measurableSet_Icc, Real.volume_Icc,
    Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith),
    ENNReal.toReal_ofReal (by linarith), losCoverage_def]
  ring

/-- Coverage $C(W) = \pi - 2\theta^+$ is strictly increasing on $[1, \infty)$. -/
theorem strictMonoOn_losCoverage : StrictMonoOn losCoverage (Set.Ici 1) := by
  intro W₁ hW₁ W₂ hW₂ hlt
  rw [losCoverage_def, losCoverage_def, losCutoffAngle_def, losCutoffAngle_def]
  have h1 : -1 ≤ 1 / W₂ := by
    linarith [one_div_pos.mpr (zero_lt_one.trans_le (Set.mem_Ici.mp hW₂))]
  have h2 : 1 / W₁ ≤ 1 :=
    (div_le_one (zero_lt_one.trans_le (Set.mem_Ici.mp hW₁))).mpr (Set.mem_Ici.mp hW₁)
  have hinv : 1 / W₂ < 1 / W₁ :=
    one_div_lt_one_div_of_lt (zero_lt_one.trans_le (Set.mem_Ici.mp hW₁)) hlt
  linarith [Real.arcsin_lt_arcsin h1 hinv h2]

/-- At zero frequency-range width ($W = 1$), the LoS coverage vanishes: $C(1) = 0$. -/
theorem losCoverage_one : losCoverage 1 = 0 := by
  rw [losCoverage_def, losCutoffAngle_def, div_one, Real.arcsin_one]; ring

/-- For every $W > 1$, the LoS coverage is strictly positive: $0 < C(W)$. -/
theorem losCoverage_pos {W : ℝ} (hW : 1 < W) : 0 < losCoverage W := by
  rw [losCoverage_def]; linarith [(losCutoffAngle_mem_Ioo hW).2]

/-- For every finite $W > 1$, the LoS coverage satisfies $C(W) < \pi$. -/
theorem losCoverage_lt_pi {W : ℝ} (hW : 1 < W) : losCoverage W < Real.pi := by
  rw [losCoverage_def]; linarith [(losCutoffAngle_mem_Ioo hW).1]

/-- Half-space coverage $\pi$ is approached asymptotically as $W \to \infty$. -/
theorem tendsto_losCoverage_atTop :
    Filter.Tendsto losCoverage Filter.atTop (𝓝 Real.pi) := by
  have hinv : Filter.Tendsto (fun W : ℝ ↦ 1 / W) Filter.atTop (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero
  have harcsin : Filter.Tendsto losCutoffAngle Filter.atTop (𝓝 0) := by
    rw [show losCutoffAngle = fun W ↦ Real.arcsin (1 / W) from funext losCutoffAngle_def,
      ← Real.arcsin_zero]
    exact hinv.arcsin
  rw [show losCoverage = fun W ↦ Real.pi - 2 * losCutoffAngle W from funext losCoverage_def]
  simpa using tendsto_const_nhds.sub (harcsin.const_mul 2)

/-- Radiation pattern upper bound $R(\theta) \le 1$ under the uniform precoder when $N > 0$. -/
theorem losRadiationPattern_le_one {N : ℕ} (hN : 0 < N) (d_A θ lam : ℝ) :
    losRadiationPattern N d_A θ lam ≤ 1 := by
  rw [losRadiationPattern_def, rowColInner_def]
  have hentry (n : Fin N) :
      ‖(ulaSteeringVec N d_A θ lam).ofLp n * (uniformPrecoder N).ofLp n‖ = (N : ℝ)⁻¹ := by
    rw [ulaSteeringVec_apply, uniformPrecoder_apply, norm_mul, norm_div, norm_div, norm_one]
    have harg : Complex.I * (2 * Real.pi / lam * (n.1 : ℝ) * d_A * Real.sin θ) =
        ↑(2 * Real.pi / lam * (n.1 : ℝ) * d_A * Real.sin θ) * Complex.I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), one_div, ← mul_inv,
      Real.mul_self_sqrt (Nat.cast_nonneg N)]
  have hsum_le :
      ‖∑ n : Fin N, (ulaSteeringVec N d_A θ lam).ofLp n * (uniformPrecoder N).ofLp n‖ ≤ 1 := by
    refine (norm_sum_le Finset.univ _).trans ?_
    simp only [hentry, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')).le
  nlinarith [norm_nonneg (∑ n : Fin N,
    (ulaSteeringVec N d_A θ lam).ofLp n * (uniformPrecoder N).ofLp n)]

/-- At the optimal wavelength $\lambda^\star(\theta_0)$, the radiation pattern attains its peak
$R(\theta_0) = 1$ along the main grating lobe $\theta_0$. -/
theorem losRadiationPattern_grating_lobe {N : ℕ} (hN : 0 < N) {d_A θ₀ : ℝ}
    (hdA : 0 < d_A) (hθ₀ : Real.sin θ₀ ≠ 0) :
    losRadiationPattern N d_A θ₀ (losOptimalWavelength d_A θ₀) = 1 := by
  rw [losRadiationPattern_def, rowColInner_def]
  have hentry (n : Fin N) : (ulaSteeringVec N d_A θ₀ (losOptimalWavelength d_A θ₀)).ofLp n *
      (uniformPrecoder N).ofLp n = (1 : ℂ) / (N : ℂ) := by
    rw [ulaSteeringVec_apply, uniformPrecoder_apply, losOptimalWavelength_def]
    have hdA' : d_A ≠ 0 := hdA.ne'
    let s : ℤ := if 0 < Real.sin θ₀ then 1 else -1
    have hreal : 2 * Real.pi / (d_A * |Real.sin θ₀|) * (n.1 : ℝ) * d_A * Real.sin θ₀ =
        (((n.1 : ℤ) * s : ℤ) : ℝ) * (2 * Real.pi) := by
      have hdiv : 2 * Real.pi / (d_A * |Real.sin θ₀|) * (n.1 : ℝ) * d_A * Real.sin θ₀ =
          (n.1 : ℝ) * (Real.sin θ₀ / |Real.sin θ₀|) * (2 * Real.pi) := by field_simp
      rw [hdiv, sin_div_abs_sin_eq hθ₀]; dsimp only [s]; push_cast; ring
    have hcreal :
        2 * (Real.pi : ℂ) / ((d_A * |Real.sin θ₀| : ℝ) : ℂ) * ((n.1 : ℝ) : ℂ) * (d_A : ℂ) *
            (Real.sin θ₀ : ℂ) =
          (((((n.1 : ℤ) * s : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
      calc
        2 * (Real.pi : ℂ) / ((d_A * |Real.sin θ₀| : ℝ) : ℂ) * ((n.1 : ℝ) : ℂ) * (d_A : ℂ) *
            (Real.sin θ₀ : ℂ)
          = ((2 * Real.pi / (d_A * |Real.sin θ₀|) * (n.1 : ℝ) * d_A * Real.sin θ₀ : ℝ) : ℂ) := by
              simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
        _ = _ := by rw [hreal]
    have hexp :
        Complex.exp (Complex.I * (2 * (Real.pi : ℂ) / ((d_A * |Real.sin θ₀| : ℝ) : ℂ) *
          ((n.1 : ℝ) : ℂ) * (d_A : ℂ) * (Real.sin θ₀ : ℂ))) = 1 := by
      rw [hcreal]
      simpa using (exp_I_mul_real_eq_iff ((((n.1 : ℤ) * s : ℤ) : ℝ) * (2 * Real.pi)) 0).mpr
        ⟨(n.1 : ℤ) * s, by ring⟩
    have hsqrt : (Real.sqrt N : ℂ) * (Real.sqrt N : ℂ) = (N : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg N)
    rw [hexp, div_mul_div_comm, one_mul, hsqrt]
  simp only [hentry, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_one_div_cancel (Nat.cast_ne_zero.mpr hN.ne'), norm_one, one_pow]

/-- At the optimal wavelength $\lambda^\star(\theta_0)$, the radiation pattern also attains
$R(-\theta_0) = 1$ along the symmetric grating lobe $-\theta_0$. -/
theorem losRadiationPattern_grating_lobe_neg {N : ℕ} (hN : 0 < N) {d_A θ₀ : ℝ}
    (hdA : 0 < d_A) (hθ₀ : Real.sin θ₀ ≠ 0) :
    losRadiationPattern N d_A (-θ₀) (losOptimalWavelength d_A θ₀) = 1 := by
  have heq : losOptimalWavelength d_A (-θ₀) = losOptimalWavelength d_A θ₀ := by
    rw [losOptimalWavelength_def, losOptimalWavelength_def, Real.sin_neg, abs_neg]
  rw [← heq]
  exact losRadiationPattern_grating_lobe hN hdA (by simpa [Real.sin_neg] using hθ₀)

end Papers.arxiv_2511_09384
