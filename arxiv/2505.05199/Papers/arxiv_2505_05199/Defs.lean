module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Campos Venuti, Jovan Odavić,
   Alioscia Hamma, "Integrability and Chaos via fractal analysis of Spectral Form Factors:
   Gaussian approximations and exact results", arXiv:2505.05199 (v3),
   https://arxiv.org/abs/2505.05199v3, DOI: https://doi.org/10.1103/5xw1-x4kh. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Mul

/-!
# Spectral Form Factor Definitions and Spectral Resolution

Core definitions for the formalization of Campos Venuti, Odavić, and Hamma (`arXiv:2505.05199v3`),
*Integrability and Chaos via fractal analysis of Spectral Form Factors: Gaussian approximations and
exact results*.

## Main declarations

- `Papers.arxiv_2505_05199.sffAmplitude`: the spectral amplitude
  `χ(t) = ∑ j, d_j exp(-i t E_j)` (`eq:chit`).
- `Papers.arxiv_2505_05199.sff`: the spectral form factor `S(t) = ‖χ(t)‖ ^ 2` (`eq:start`).
- `Papers.arxiv_2505_05199.trace_mul_exp_spectralResolution`: proves that for a finite-dimensional
  Hamiltonian `H = ∑ j, E_j • Π_j` resolved into mutually orthogonal idempotent projectors summing
  to `1` and any operator `ρ` with `d_j = tr(ρ Π_j)`, `tr(ρ exp(-i t H)) = sffAmplitude d E t`.
- `Papers.arxiv_2505_05199.HasTimeAvg`, `Papers.arxiv_2505_05199.timeAvg`: infinite time average
  `lim_{T → ∞} T⁻¹ ∫_0^T f(t) dt`.
- `Papers.arxiv_2505_05199.walkPos`, `Papers.arxiv_2505_05199.walkScale`,
  `Papers.arxiv_2505_05199.rescaledWalk`, `Papers.arxiv_2505_05199.scaledWalk`: planar random
  walk `Z_n(t)`, scale `Δ Z_n`, rescaled walk `Y_n(t)`, and scaling-limit process `W_s^N(t)`
  (`eq:wiener_N`).
- `Papers.arxiv_2505_05199.lyapunovRatio`, `Papers.arxiv_2505_05199.lyapunovIncrementRatio`,
  `Papers.arxiv_2505_05199.integrableLyapunovRatio`: Lyapunov weight ratios `R_q^n`
  (`eq:generic_weights`), `R_q^N(h, s)` (`eq:RN_hs`), and `S_q^{L_B}` (`eq:generic_integrable`).
- `Papers.arxiv_2505_05199.IsNonDegenerateAtOrder`, `Papers.arxiv_2505_05199.occupationNumber`:
  `M`-order non-degeneracy (`eq:M-ND`) and Bosonic occupation numbers (`eq:occupation_mapping`).
- `Papers.arxiv_2505_05199.torusFlow`, `Papers.arxiv_2505_05199.torusWalk`,
  `Papers.arxiv_2505_05199.timeWindowMeasure`, `Papers.arxiv_2505_05199.torusLaw`,
  `Papers.arxiv_2505_05199.stdComplexGaussian`: torus representation and canonical probability
  measures.

## Source correspondence

- `SFF_v5.tex` §II (`eq:start`, `eq:chit`, `eq:density`, `eq:moments`, `eq:generic_weights`,
  `eq:wiener_N`, `eq:RN_hs`), §III (`eq:M-ND-1`), §IV (`eq:generic_integrable`),
  Appendix D (`eq:M-ND`, `eq:occupation_mapping`).

## Formalization Notes

None in this module; see `NonDegeneracyMoments.lean` and `README.md#formalization-notes` for the
Appendix D equivalence discrepancy.
-/

@[expose] public section

namespace Papers.arxiv_2505_05199

open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory Filter Topology

/-! ### Spectral amplitude, spectral form factor, and spectral resolution -/

/-- The spectral amplitude `χ(t) = ∑_{j=1}^{N_B} d_j e^{-i t E_j}` associated with real
eigenenergies `E` and spectral weights `d`. -/
noncomputable def sffAmplitude {N : ℕ} (d E : Fin N → ℝ) (t : ℝ) : ℂ :=
  ∑ j : Fin N, (d j : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (E j : ℂ)))

lemma sffAmplitude_def {N : ℕ} (d E : Fin N → ℝ) (t : ℝ) :
    sffAmplitude d E t =
      ∑ j : Fin N, (d j : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (E j : ℂ))) :=
  rfl

/-- The spectral form factor `S(t) = |χ(t)|²`. -/
noncomputable def sff {N : ℕ} (d E : Fin N → ℝ) (t : ℝ) : ℝ :=
  ‖sffAmplitude d E t‖ ^ 2

lemma sff_def {N : ℕ} (d E : Fin N → ℝ) (t : ℝ) :
    sff d E t = ‖sffAmplitude d E t‖ ^ 2 :=
  rfl

@[simp]
lemma sff_nonneg {N : ℕ} (d E : Fin N → ℝ) (t : ℝ) : 0 ≤ sff d E t :=
  sq_nonneg _

lemma continuous_sffAmplitude {N : ℕ} (d E : Fin N → ℝ) : Continuous (sffAmplitude d E) := by
  unfold sffAmplitude
  fun_prop

lemma continuous_sff {N : ℕ} (d E : Fin N → ℝ) : Continuous (sff d E) := by
  unfold sff
  exact (continuous_sffAmplitude d E).norm.pow 2

lemma norm_sffAmplitude_le {N : ℕ} (d E : Fin N → ℝ) (t : ℝ) :
    ‖sffAmplitude d E t‖ ≤ ∑ j : Fin N, |d j| := by
  rw [sffAmplitude_def]
  calc
    ‖∑ j : Fin N, (d j : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (E j : ℂ)))‖
        ≤ ∑ j : Fin N, ‖(d j : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (E j : ℂ)))‖ :=
      norm_sum_le _ _
    _ = ∑ j : Fin N, |d j| := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have harg : -(Complex.I * (t : ℂ) * (E j : ℂ)) = ((-(t * E j) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- A finite-dimensional Hamiltonian `H` resolved as `H = ∑ j, E_j Π_j` into mutually orthogonal
idempotent projectors summing to `1` satisfies `exp(-i t H) = ∑ j, e^{-i t E_j} Π_j`. -/
theorem exp_neg_I_mul_spectralResolution {D N : ℕ}
    (E : Fin N → ℝ) (P : Fin N → Matrix (Fin D) (Fin D) ℂ)
    (hidem : ∀ j, P j * P j = P j)
    (horth : ∀ j k, j ≠ k → P j * P k = 0)
    (hsum : ∑ j : Fin N, P j = 1)
    (t : ℝ) :
    NormedSpace.exp ((-(Complex.I * (t : ℂ))) • ∑ j : Fin N, (E j : ℂ) • P j) =
      ∑ j : Fin N, Complex.exp (-(Complex.I * (t : ℂ) * (E j : ℂ))) • P j := by
  set A : Matrix (Fin D) (Fin D) ℂ := ∑ j : Fin N, (-(Complex.I * (t : ℂ) * (E j : ℂ))) • P j
  have hA : (-(Complex.I * (t : ℂ))) • ∑ j : Fin N, (E j : ℂ) • P j = A := by
    simp only [A, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; ring
  rw [hA]
  have hpow : ∀ n : ℕ,
      A ^ n = ∑ j : Fin N, (-(Complex.I * (t : ℂ) * (E j : ℂ))) ^ n • P j := by
    intro n
    induction n with
    | zero => simp [hsum]
    | succ n ih =>
      rw [pow_succ, ih]
      simp only [A, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · rw [hidem j, pow_succ]
      · intro k _ hkj
        rw [horth k j hkj, smul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [NormedSpace.exp_eq_tsum ℂ]
  have hterm : ∀ n : ℕ,
      (n.factorial : ℂ)⁻¹ • A ^ n =
        ∑ j : Fin N, ((n.factorial : ℂ)⁻¹ * (-(Complex.I * (t : ℂ) * (E j : ℂ))) ^ n) • P j := by
    intro n
    rw [hpow n, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul]
  simp_rw [hterm]
  have hsumm : ∀ j : Fin N,
      Summable (fun n : ℕ ↦
        ((n.factorial : ℂ)⁻¹ * (-(Complex.I * (t : ℂ) * (E j : ℂ))) ^ n) • P j) := by
    intro j
    have hs := NormedSpace.expSeries_div_summable (-(Complex.I * (t : ℂ) * (E j : ℂ)))
    have hs' : Summable (fun n : ℕ ↦
        (n.factorial : ℂ)⁻¹ * (-(Complex.I * (t : ℂ) * (E j : ℂ))) ^ n) := by
      simpa [div_eq_inv_mul] using hs
    exact hs'.smul_const (P j)
  rw [Summable.tsum_finsetSum (fun j _ ↦ hsumm j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hs' : Summable (fun n : ℕ ↦
      (n.factorial : ℂ)⁻¹ * (-(Complex.I * (t : ℂ) * (E j : ℂ))) ^ n) := by
    simpa [div_eq_inv_mul] using
      NormedSpace.expSeries_div_summable (-(Complex.I * (t : ℂ) * (E j : ℂ)))
  rw [hs'.tsum_smul_const]
  congr 1
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  simp_rw [div_eq_inv_mul]

/-- Spectral resolution formula for the trace amplitude `χ(t) = tr(ρ e^{-i t H})`: if
`H = ∑ j, E_j P_j` is a spectral decomposition into mutually orthogonal idempotent projectors
summing to `1` and `tr(ρ P_j) = d_j`, then `tr(ρ exp(-i t H)) = sffAmplitude d E t`. -/
theorem trace_mul_exp_spectralResolution {D N : ℕ}
    (ρ : Matrix (Fin D) (Fin D) ℂ)
    (E d : Fin N → ℝ) (P : Fin N → Matrix (Fin D) (Fin D) ℂ)
    (hidem : ∀ j, P j * P j = P j)
    (horth : ∀ j k, j ≠ k → P j * P k = 0)
    (hsum : ∑ j : Fin N, P j = 1)
    (hd : ∀ j, (ρ * P j).trace = (d j : ℂ))
    (t : ℝ) :
    (ρ * NormedSpace.exp ((-(Complex.I * (t : ℂ))) • ∑ j : Fin N, (E j : ℂ) • P j)).trace =
      sffAmplitude d E t := by
  rw [exp_neg_I_mul_spectralResolution E P hidem horth hsum t,
    Matrix.mul_sum, Matrix.trace_sum]
  rw [sffAmplitude_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, hd j, smul_eq_mul, mul_comm]

/-! ### Infinite time averages -/

/-- `HasTimeAvg f L` asserts that the infinite time average `lim_{T → ∞} T⁻¹ ∫_0^T f(t) dt`
converges to `L`. -/
def HasTimeAvg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) (L : E) : Prop :=
  Tendsto (fun T : ℝ ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 L)

lemma hasTimeAvg_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) (L : E) :
    HasTimeAvg f L = Tendsto (fun T : ℝ ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 L) :=
  rfl

/-- The infinite time average `lim_{T → ∞} T⁻¹ ∫_0^T f(t) dt`, defined via `Filter.limUnder`.
Prefer `HasTimeAvg` to witness existence of the limit. -/
noncomputable def timeAvg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) : E :=
  limUnder atTop (fun T : ℝ ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, f t)

lemma timeAvg_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    timeAvg f = limUnder atTop (fun T : ℝ ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, f t) :=
  rfl

lemma HasTimeAvg.timeAvg_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {L : E} (h : HasTimeAvg f L) : timeAvg f = L :=
  h.limUnder_eq

lemma HasTimeAvg.unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {L₁ L₂ : E} (h₁ : HasTimeAvg f L₁) (h₂ : HasTimeAvg f L₂) : L₁ = L₂ :=
  tendsto_nhds_unique h₁ h₂

/-! ### Random walk positions, scaling, and Lyapunov ratios -/

/-- Position `Z_n(t) = ∑_{j < n} d_j e^{-i t E_j}` of the planar walk after `n` steps. -/
noncomputable def walkPos (d E : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ Finset.range n, (d j : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (E j : ℂ)))

lemma walkPos_def (d E : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    walkPos d E n t =
      ∑ j ∈ Finset.range n, (d j : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (E j : ℂ))) :=
  rfl

@[simp]
lemma walkPos_zero (d E : ℕ → ℝ) (t : ℝ) : walkPos d E 0 t = 0 := by
  simp [walkPos]

lemma walkPos_eq_sffAmplitude (d E : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    walkPos d E n t = sffAmplitude (fun j : Fin n ↦ d j) (fun j : Fin n ↦ E j) t := by
  rw [walkPos_def, sffAmplitude_def, ← Fin.sum_univ_eq_sum_range]

/-- Root-mean-square scale `Δ Z_n = √(∑_{j < n} d_j²)` of the `n`-step walk. -/
noncomputable def walkScale {N : ℕ} (d : Fin N → ℝ) : ℝ :=
  Real.sqrt (∑ j : Fin N, d j ^ 2)

lemma walkScale_def {N : ℕ} (d : Fin N → ℝ) :
    walkScale d = Real.sqrt (∑ j : Fin N, d j ^ 2) :=
  rfl

@[simp]
lemma walkScale_nonneg {N : ℕ} (d : Fin N → ℝ) : 0 ≤ walkScale d :=
  Real.sqrt_nonneg _

lemma walkScale_sq {N : ℕ} (d : Fin N → ℝ) :
    walkScale d ^ 2 = ∑ j : Fin N, d j ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Rescaled planar walk `Y_n(t) = (Δ Z_n)⁻¹ χ(t)` for a finite-block system of weights `d` and
energies `E`. -/
noncomputable def rescaledWalk {N : ℕ} (d E : Fin N → ℝ) (t : ℝ) : ℂ :=
  ((walkScale d)⁻¹ : ℂ) * sffAmplitude d E t

lemma rescaledWalk_def {N : ℕ} (d E : Fin N → ℝ) (t : ℝ) :
    rescaledWalk d E t = ((walkScale d)⁻¹ : ℂ) * sffAmplitude d E t :=
  rfl

/-- Scaling-limit random walk `W_s^N(t) = (Δ Z_N)⁻¹ ∑_{j < ⌊N s⌋₊} d_j e^{-i t E_j}`
(`eq:wiener_N`). -/
noncomputable def scaledWalk {N : ℕ} (d E : Fin N → ℝ) (s : ℝ) (t : ℝ) : ℂ :=
  ((walkScale d)⁻¹ : ℂ) *
    ∑ j : Fin N, if (j : ℕ) < ⌊(N : ℝ) * s⌋₊ then
      (d j : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (E j : ℂ))) else 0

lemma scaledWalk_def {N : ℕ} (d E : Fin N → ℝ) (s : ℝ) (t : ℝ) :
    scaledWalk d E s t =
      ((walkScale d)⁻¹ : ℂ) *
        ∑ j : Fin N, if (j : ℕ) < ⌊(N : ℝ) * s⌋₊ then
          (d j : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (E j : ℂ))) else 0 :=
  rfl

/-- Power-sum weight invariant `X_m = ∑_j d_j^{2 m}` appearing in the exact moment recursion. -/
def weightPowerSum {N : ℕ} (d : Fin N → ℝ) (m : ℕ) : ℝ :=
  ∑ j : Fin N, d j ^ (2 * m)

lemma weightPowerSum_def {N : ℕ} (d : Fin N → ℝ) (m : ℕ) :
    weightPowerSum d m = ∑ j : Fin N, d j ^ (2 * m) :=
  rfl

lemma weightPowerSum_one {N : ℕ} (d : Fin N → ℝ) :
    weightPowerSum d 1 = ∑ j : Fin N, d j ^ 2 := by
  simp [weightPowerSum]

lemma weightPowerSum_nonneg {N : ℕ} (d : Fin N → ℝ) (m : ℕ) : 0 ≤ weightPowerSum d m := by
  refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg _) m

/-- Lyapunov ratio `R_q^n = (∑_j |d_j|^{2q}) / (∑_j d_j^2)^q` (`eq:generic_weights`). -/
noncomputable def lyapunovRatio {N : ℕ} (d : Fin N → ℝ) (q : ℝ) : ℝ :=
  (∑ j : Fin N, (d j ^ 2) ^ q) / (∑ j : Fin N, d j ^ 2) ^ q

lemma lyapunovRatio_def {N : ℕ} (d : Fin N → ℝ) (q : ℝ) :
    lyapunovRatio d q = (∑ j : Fin N, (d j ^ 2) ^ q) / (∑ j : Fin N, d j ^ 2) ^ q :=
  rfl

lemma lyapunovRatio_nonneg {N : ℕ} (d : Fin N → ℝ) (q : ℝ) : 0 ≤ lyapunovRatio d q := by
  unfold lyapunovRatio
  exact div_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (sq_nonneg _) _)
    (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)

lemma lyapunovRatio_one {N : ℕ} (d : Fin N → ℝ) (hd : ∑ j : Fin N, d j ^ 2 ≠ 0) :
    lyapunovRatio d 1 = 1 := by
  simp [lyapunovRatio, hd]

lemma lyapunovRatio_nat {N : ℕ} (d : Fin N → ℝ) (m : ℕ) :
    lyapunovRatio d (m : ℝ) = weightPowerSum d m / (weightPowerSum d 1) ^ m := by
  simp only [lyapunovRatio, weightPowerSum, Real.rpow_natCast, pow_mul, mul_one]

/-- Time-dependent Lyapunov increment ratio
`R_q^N(h, s) = (∑_{⌊Ns⌋₊ ≤ k < ⌊N(s+h)⌋₊} (d_k^2)^q) / (∑_{k < N} d_k^2)^q` (`eq:RN_hs`). -/
noncomputable def lyapunovIncrementRatio {N : ℕ} (d : Fin N → ℝ) (q h s : ℝ) : ℝ :=
  (∑ k : Fin N, if ⌊(N : ℝ) * s⌋₊ ≤ (k : ℕ) ∧ (k : ℕ) < ⌊(N : ℝ) * (s + h)⌋₊ then
    (d k ^ 2) ^ q else 0) / (∑ k : Fin N, d k ^ 2) ^ q

lemma lyapunovIncrementRatio_def {N : ℕ} (d : Fin N → ℝ) (q h s : ℝ) :
    lyapunovIncrementRatio d q h s =
      (∑ k : Fin N, if ⌊(N : ℝ) * s⌋₊ ≤ (k : ℕ) ∧ (k : ℕ) < ⌊(N : ℝ) * (s + h)⌋₊ then
        (d k ^ 2) ^ q else 0) / (∑ k : Fin N, d k ^ 2) ^ q :=
  rfl

lemma lyapunovIncrementRatio_nonneg {N : ℕ} (d : Fin N → ℝ) (q h s : ℝ) :
    0 ≤ lyapunovIncrementRatio d q h s := by
  unfold lyapunovIncrementRatio
  refine div_nonneg (Finset.sum_nonneg fun k _ ↦ ?_)
    (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)
  split_ifs
  · exact Real.rpow_nonneg (sq_nonneg _) _
  · exact le_rfl

lemma lyapunovIncrementRatio_le_lyapunovRatio {N : ℕ} (d : Fin N → ℝ) (q h s : ℝ) :
    lyapunovIncrementRatio d q h s ≤ lyapunovRatio d q := by
  unfold lyapunovIncrementRatio lyapunovRatio
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ ↦ ?_)
    (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)
  split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (sq_nonneg _) _

/-- Free-fermion degeneracy Lyapunov ratio
`S_q^{L_B} = (∑_j g_j^q) / (∑_j g_j^2)^{q/2}` (`eq:generic_integrable`). -/
noncomputable def integrableLyapunovRatio {L_B : ℕ} (g : Fin L_B → ℕ) (q : ℝ) : ℝ :=
  (∑ j : Fin L_B, (g j : ℝ) ^ q) / (∑ j : Fin L_B, (g j : ℝ) ^ 2) ^ (q / 2)

lemma integrableLyapunovRatio_def {L_B : ℕ} (g : Fin L_B → ℕ) (q : ℝ) :
    integrableLyapunovRatio g q =
      (∑ j : Fin L_B, (g j : ℝ) ^ q) / (∑ j : Fin L_B, (g j : ℝ) ^ 2) ^ (q / 2) :=
  rfl

lemma integrableLyapunovRatio_eq_lyapunovRatio {L_B : ℕ} (g : Fin L_B → ℕ) (q : ℝ) :
    integrableLyapunovRatio g q = lyapunovRatio (fun j ↦ (g j : ℝ)) (q / 2) := by
  rw [integrableLyapunovRatio_def, lyapunovRatio_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Real.rpow_natCast (g j : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg (g j))]
  congr 1
  push_cast
  ring

/-! ### Non-degeneracy at order `M` and Bosonic occupation numbers -/

/-- Non-degeneracy at order `M` (`eq:M-ND`): two `M`-tuples of energy indices have the same energy
sum if and only if they differ by a permutation in `Equiv.Perm (Fin M)`. -/
def IsNonDegenerateAtOrder {D : ℕ} (E : Fin D → ℝ) (M : ℕ) : Prop :=
  ∀ α β : Fin M → Fin D,
    (∑ j : Fin M, E (α j) = ∑ j : Fin M, E (β j)) →
      ∃ π : Equiv.Perm (Fin M), ∀ i : Fin M, α i = β (π i)

lemma isNonDegenerateAtOrder_def {D : ℕ} (E : Fin D → ℝ) (M : ℕ) :
    IsNonDegenerateAtOrder E M =
      ∀ α β : Fin M → Fin D,
        (∑ j : Fin M, E (α j) = ∑ j : Fin M, E (β j)) →
          ∃ π : Equiv.Perm (Fin M), ∀ i : Fin M, α i = β (π i) :=
  rfl

/-- Bosonic occupation number `n_k^α = |{i : Fin M | α i = k}|` (`eq:occupation_mapping`). -/
def occupationNumber {D M : ℕ} (α : Fin M → Fin D) (k : Fin D) : ℕ :=
  (Finset.univ.filter fun i : Fin M ↦ α i = k).card

lemma occupationNumber_def {D M : ℕ} (α : Fin M → Fin D) (k : Fin D) :
    occupationNumber α k = (Finset.univ.filter fun i : Fin M ↦ α i = k).card :=
  rfl

lemma sum_occupationNumber {D M : ℕ} (α : Fin M → Fin D) :
    ∑ k : Fin D, occupationNumber α k = M := by
  classical
  simp only [occupationNumber]
  rw [← Finset.card_biUnion]
  · have huniv : Finset.univ.biUnion (fun k : Fin D ↦ Finset.univ.filter fun i : Fin M ↦ α i = k) =
        Finset.univ := by
      ext i; simp
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  · intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    exact hne (hi₁.symm.trans hi₂)

lemma sum_comp_eq_sum_occupationNumber {D M : ℕ} (E : Fin D → ℝ) (α : Fin M → Fin D) :
    ∑ j : Fin M, E (α j) = ∑ k : Fin D, (occupationNumber α k : ℝ) * E k := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := α) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcongr : ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ α j = k), E (α j) =
      ∑ _j ∈ Finset.univ.filter (fun j : Fin M ↦ α j = k), E k :=
    Finset.sum_congr rfl fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [hj]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, occupationNumber_def]

/-! ### Torus flow, finite-time window laws, and standard 2D Gaussian -/

/-- The linear flow `t ↦ (t E_j / (2π) mod 1)_{j < N}` on `UnitAddTorus (Fin N)`. -/
noncomputable def torusFlow {N : ℕ} (E : Fin N → ℝ) (t : ℝ) : UnitAddTorus (Fin N) :=
  fun j ↦ ((t * E j / (2 * Real.pi) : ℝ) : UnitAddCircle)

lemma torusFlow_def {N : ℕ} (E : Fin N → ℝ) (t : ℝ) :
    torusFlow E t = fun j ↦ ((t * E j / (2 * Real.pi) : ℝ) : UnitAddCircle) :=
  rfl

lemma continuous_torusFlow {N : ℕ} (E : Fin N → ℝ) : Continuous (torusFlow E) := by
  refine continuous_pi fun j ↦ ?_
  exact (QuotientAddGroup.continuous_mk).comp
    ((continuous_id.mul continuous_const).div_const (2 * Real.pi))

lemma fourier_neg_one_torusFlow {N : ℕ} (E : Fin N → ℝ) (t : ℝ) (j : Fin N) :
    fourier (-1 : ℤ) (torusFlow E t j) =
      Complex.exp (-(Complex.I * (t : ℂ) * (E j : ℂ))) := by
  rw [torusFlow_def, fourier_coe_apply]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

/-- The torus representation `θ ↦ ∑_j d_j e^{-2π i θ_j}` of the spectral amplitude `χ(t)`. -/
noncomputable def torusWalk {N : ℕ} (d : Fin N → ℝ) (θ : UnitAddTorus (Fin N)) : ℂ :=
  ∑ j : Fin N, (d j : ℂ) * fourier (-1 : ℤ) (θ j)

lemma torusWalk_def {N : ℕ} (d : Fin N → ℝ) (θ : UnitAddTorus (Fin N)) :
    torusWalk d θ = ∑ j : Fin N, (d j : ℂ) * fourier (-1 : ℤ) (θ j) :=
  rfl

lemma continuous_torusWalk {N : ℕ} (d : Fin N → ℝ) : Continuous (torusWalk d) := by
  unfold torusWalk
  fun_prop

lemma torusWalk_torusFlow {N : ℕ} (d E : Fin N → ℝ) (t : ℝ) :
    torusWalk d (torusFlow E t) = sffAmplitude d E t := by
  simp only [torusWalk_def, sffAmplitude_def, fourier_neg_one_torusFlow]

/-- The rescaled torus walk `θ ↦ (Δ Z_N)⁻¹ ∑_j d_j e^{-2π i θ_j}`. -/
noncomputable def torusRescaledWalk {N : ℕ} (d : Fin N → ℝ) (θ : UnitAddTorus (Fin N)) : ℂ :=
  ((walkScale d)⁻¹ : ℂ) * torusWalk d θ

lemma torusRescaledWalk_def {N : ℕ} (d : Fin N → ℝ) (θ : UnitAddTorus (Fin N)) :
    torusRescaledWalk d θ = ((walkScale d)⁻¹ : ℂ) * torusWalk d θ :=
  rfl

lemma continuous_torusRescaledWalk {N : ℕ} (d : Fin N → ℝ) :
    Continuous (torusRescaledWalk d) :=
  continuous_const.mul (continuous_torusWalk d)

lemma torusRescaledWalk_torusFlow {N : ℕ} (d E : Fin N → ℝ) (t : ℝ) :
    torusRescaledWalk d (torusFlow E t) = rescaledWalk d E t := by
  rw [torusRescaledWalk_def, rescaledWalk_def, torusWalk_torusFlow]

/-- The uniform probability measure on the time interval `(0, T]` for `T > 0`. -/
noncomputable def timeWindowMeasure (T : ℝ) : Measure ℝ :=
  TauCeti.Probability.uniformMeasure 0 T

lemma timeWindowMeasure_def (T : ℝ) :
    timeWindowMeasure T = TauCeti.Probability.uniformMeasure 0 T :=
  rfl

lemma isProbabilityMeasure_timeWindowMeasure {T : ℝ} (hT : 0 < T) :
    IsProbabilityMeasure (timeWindowMeasure T) :=
  TauCeti.Probability.isProbabilityMeasure_uniformMeasure hT

/-- The finite-time probability distribution of a measurable observable `f : ℝ → X` averaged
uniformly over `(0, T]` (`T > 0`). -/
noncomputable def timeWindowLaw {X : Type*} [MeasurableSpace X]
    (f : ℝ → X) (hf : Measurable f) {T : ℝ} (hT : 0 < T) : ProbabilityMeasure X :=
  have : IsProbabilityMeasure (timeWindowMeasure T) := isProbabilityMeasure_timeWindowMeasure hT
  ⟨(timeWindowMeasure T).map f, (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr this⟩

@[simp]
lemma coe_timeWindowLaw {X : Type*} [MeasurableSpace X]
    (f : ℝ → X) (hf : Measurable f) {T : ℝ} (hT : 0 < T) :
    (timeWindowLaw f hf hT : Measure X) = (timeWindowMeasure T).map f :=
  rfl

/-- Canonical Haar probability measure on `UnitAddTorus (Fin N)`, defined as the product of
normalized Haar probability measures `AddCircle.haarAddCircle` on each circle factor. -/
noncomputable def torusHaarMeasure (N : ℕ) : Measure (UnitAddTorus (Fin N)) :=
  Measure.pi fun _ : Fin N ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)

lemma torusHaarMeasure_def (N : ℕ) :
    torusHaarMeasure N =
      Measure.pi fun _ : Fin N ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle) :=
  rfl

lemma isProbabilityMeasure_torusHaarMeasure (N : ℕ) :
    IsProbabilityMeasure (torusHaarMeasure N) := by
  rw [torusHaarMeasure_def]
  infer_instance

/-- The limiting time-average probability distribution on `X` induced by pushforward of Haar
probability measure `torusHaarMeasure N` on `UnitAddTorus (Fin N)` under a measurable map `Φ`. -/
noncomputable def torusLaw {N : ℕ} {X : Type*} [MeasurableSpace X]
    (Φ : UnitAddTorus (Fin N) → X) (hΦ : Measurable Φ) : ProbabilityMeasure X :=
  have : IsProbabilityMeasure (torusHaarMeasure N) := isProbabilityMeasure_torusHaarMeasure N
  ⟨(torusHaarMeasure N).map Φ, (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).mpr this⟩

@[simp]
lemma coe_torusLaw {N : ℕ} {X : Type*} [MeasurableSpace X]
    (Φ : UnitAddTorus (Fin N) → X) (hΦ : Measurable Φ) :
    (torusLaw Φ hΦ : Measure X) = (torusHaarMeasure N).map Φ :=
  rfl

/-- Standard isotropic complex Gaussian measure `P(y) = π⁻¹ exp(-‖y‖²)` on `ℂ`, realized as the
product of two independent `gaussianReal 0 (1 / 2)` coordinates mapped into `ℂ`. -/
noncomputable def stdComplexGaussianMeasure : Measure ℂ :=
  ((gaussianReal 0 (1 / 2 : ℝ≥0)).prod (gaussianReal 0 (1 / 2 : ℝ≥0))).map
    Complex.equivRealProdCLM.symm

lemma stdComplexGaussianMeasure_def :
    stdComplexGaussianMeasure =
      ((gaussianReal 0 (1 / 2 : ℝ≥0)).prod (gaussianReal 0 (1 / 2 : ℝ≥0))).map
        Complex.equivRealProdCLM.symm :=
  rfl

lemma isProbabilityMeasure_stdComplexGaussianMeasure :
    IsProbabilityMeasure stdComplexGaussianMeasure := by
  rw [stdComplexGaussianMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    Complex.equivRealProdCLM.symm.continuous.measurable.aemeasurable).mpr inferInstance

/-- `stdComplexGaussianMeasure` packaged as a `ProbabilityMeasure ℂ`. -/
noncomputable def stdComplexGaussian : ProbabilityMeasure ℂ :=
  ⟨stdComplexGaussianMeasure, isProbabilityMeasure_stdComplexGaussianMeasure⟩

@[simp]
lemma coe_stdComplexGaussian :
    (stdComplexGaussian : Measure ℂ) = stdComplexGaussianMeasure :=
  rfl

end Papers.arxiv_2505_05199
