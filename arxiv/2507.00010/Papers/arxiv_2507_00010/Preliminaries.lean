module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia-Yin Peng, Bing-Zhao Li, "The 2p order
   Heisenberg-Pauli-Weyl uncertainty principles related to the offset linear canonical
   transform", arXiv:2507.00010 (v2), https://arxiv.org/abs/2507.00010. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.Uncertainty.HigherOrder
public import PaperLib.Analysis.Fourier.Uncertainty.HigherOrderInequalities
public import PaperLib.Analysis.LinearCanonicalTransform.OffsetMoments
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Preliminaries: OLCT, Differential/Integral Identities, and Moments

This module formalizes Section 2 and the moment/series machinery of Section 2.3
of Jia-Yin Peng and Bing-Zhao Li, *"The $2p$ order Heisenberg–Pauli–Weyl uncertainty principles
related to the offset linear canonical transform"*, `arXiv:2507.00010v2` (with the Fourier-domain
HPW/HW/SHW uncertainty theorems in `Papers.arxiv_2507_00010.FourierUncertainty`):

1. **Definition of the 1D OLCT and special cases** (`\eqref{1}`, Subsection 2.1):
   `olct`, `olct_def`, `olct_eq_integral_of_ne_zero`, `olct_eq_olct1D_of_ne_zero`,
   `olct_eq_chirp_of_eq_zero`, `olct_schwartz_eq_olct1DSchwartz`, LCT reductions
   (`olct_lct_reduction`, `olct_lct_reduction_of_eq_zero`, `olct_schwartz_lct_reduction`,
   `olct_lp_lct_reduction`), FrFT reductions (`olct_frft_of_sin_ne_zero`,
   `olct_frft_of_sin_eq_zero`), FT reduction (`olct_fourier_reduction`, `norm_olct_fourier`), and
   Parseval's identity (`olct_parseval`).
2. **Fundamental differential, integral, and PPR identities** (Subsection 2.2):
   - Identity 1 (`\label{id1}`, `\eqref{6}`): Waring's product-conjugate differential identity
     `identity1_waring` using `Nat.waringCoeff`.
   - Identity 2: Lagrange's modulated modulus-squared expansion
     `identity2_lagrange`, together with `identity2_diagonal_counterexample` documenting the
     off-diagonal index range $0 \le i < z \le q$.
   - Identity 3: finite-interval and
     whole-line repeated integration by parts `identity3_interval_ibp`, `identity3_whole_line_ibp`,
     and `identity3_schwartz_ibp`.
   - Identity 4: FT Plancherel–Parseval–Rayleigh (PPR) identity
     `identity4_fourier_ppr`.
3. **Moments, Lagrange series $E_{p, f}$, modulate helpers, and Gaussian moments** (Subsection 2.3):
   `weightedMoment2p` (`\eqref{51}`), `momentP` (`\eqref{52}`, `\eqref{92}`), `moment2p_eq_momentP`,
   `signalEnergy`, `lagrangeHpwInnerDiag`, `lagrangeHpwInnerCross`, `lagrangeHpwSeries`
   (`\eqref{75}`), `lagrangeHpwSeries_eq_weightedHpwFunctional`,
   `schwartz_lagrangeHpwSeries_eq_weightedHpwFunctional`, modulation/integrability helpers
   (`integrable_weighted_deriv_norm_sq_modulate`, `contDiff_modulate_real`,
   `memLp_iteratedDeriv_modulate_real`), and exact Gaussian moment formulas (`gaussian_one_apply`,
   `gaussian_deriv1_complex`, `gaussian_deriv2_complex`, `integral_mul_exp_neg_mul_sq`,
   `integral_sq_mul_exp_neg_mul_sq`, `gaussian_integral_sq_weighted`, `gaussian_integral_pow4`,
   `gaussian_integral_deriv2_norm_sq`, `integral_exp_neg_mul_sq_sub`,
   `integral_mul_exp_neg_mul_sq_sub`, `integral_sq_mul_exp_neg_mul_sq_sub`).

## Source correspondence

* Section 2.1 (`\label{sec2}`, `\eqref{1}`): `olct`, `olct_eq_integral_of_ne_zero`,
  `olct_eq_chirp_of_eq_zero`, `olct_lct_reduction`, `olct_lct_reduction_of_eq_zero`,
  `olct_schwartz_lct_reduction`, `olct_lp_lct_reduction`, `olct_frft_of_sin_ne_zero`,
  `olct_frft_of_sin_eq_zero`, `olct_fourier_reduction`, `olct_parseval`.
* Section 2.2 (`\label{id1}`, `\eqref{6}`, `\eqref{9}`, `\eqref{11}`, `\eqref{12}`, `\eqref{5}`):
  `identity1_waring`, `identity2_lagrange`, `identity2_diagonal_counterexample`,
  `identity3_interval_ibp`, `identity3_whole_line_ibp`, `identity4_fourier_ppr`.
* Section 2.3 (`\eqref{51}`, `\eqref{52}`, `\eqref{75}`): `weightedMoment2p`, `momentP`,
  `signalEnergy`, `lagrangeHpwSeries`, `lagrangeHpwSeries_eq_weightedHpwFunctional`.

## Formalization Notes

* In Identity 2 (`\eqref{9}`), the printed cross sum is indexed by $0 \le i \le z \le q$ rather
  than $0 \le i < z \le q$ (`identity2_diagonal_counterexample`).
-/

public section

noncomputable section

open Filter MeasureTheory SchwartzMap
open PaperLib (Nat.waringCoeff)
open scoped ENNReal FourierTransform InnerProductSpace MatrixGroups RealInnerProductSpace Real
  Topology

namespace Papers.arxiv_2507_00010

/-! ### Section 2.1: Definition of the 1D OLCT and Special Cases -/

section OlctDefinition

private lemma lp_norm_sq_complex_local (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖g‖ ^ 2 = ∫ x : ℝ, ‖g x‖ ^ 2 := by
  have hre : ‖g‖ ^ 2 = RCLike.re ⟪g, g⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (g x)

/-- Pointwise 1D offset linear canonical transform $O_f^J(\xi)$ (`\eqref{1}`) for
$J = (M, \tau, \eta)$ with $M \in \mathrm{SL}(2, \mathbb{R})$ and offsets
$\tau, \eta \in \mathbb{R}$, combining the nondegenerate integral branch ($M_{0,1} \neq 0$) and
the degenerate chirp-scaling branch ($M_{0,1} = 0$). -/
@[expose]
def olct (M : SL(2, ℝ)) (τ η : ℝ) (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  if M 0 1 = 0 then
    (((M 1 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
      Complex.exp (((M 1 0 * M 1 1 * (ξ - τ) ^ 2 / 2 + ξ * η : ℝ) : ℂ) * Complex.I) *
      f (M 1 1 * ξ - M 1 1 * τ)
  else
    olct1D M τ η f ξ

/-- Definitional unfolding of `olct`. -/
theorem olct_def (M : SL(2, ℝ)) (τ η : ℝ) (f : ℝ → ℂ) (ξ : ℝ) :
    olct M τ η f ξ =
      if M 0 1 = 0 then
        (((M 1 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
          Complex.exp (((M 1 0 * M 1 1 * (ξ - τ) ^ 2 / 2 + ξ * η : ℝ) : ℂ) * Complex.I) *
          f (M 1 1 * ξ - M 1 1 * τ)
      else
        olct1D M τ η f ξ :=
  rfl

/-- Agreement `olct M τ η f ξ = olct1D M τ η f ξ` in the nondegenerate regime `M 0 1 ≠ 0`. -/
theorem olct_eq_olct1D_of_ne_zero {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (τ η : ℝ) (f : ℝ → ℂ)
    (ξ : ℝ) :
    olct M τ η f ξ = olct1D M τ η f ξ := by
  rw [olct_def, ite_eq_right hb]

/-- Integral representation of `olct` in the nondegenerate regime `M 0 1 ≠ 0` (`\eqref{1}`). -/
theorem olct_eq_integral_of_ne_zero {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (τ η : ℝ) (f : ℝ → ℂ)
    (ξ : ℝ) :
    olct M τ η f ξ = ∫ t : ℝ, f t * olctKernel1D M τ η t ξ := by
  rw [olct_eq_olct1D_of_ne_zero hb, olct1D_def]

/-- Chirp-scaling formula for `olct` in the degenerate regime `M 0 1 = 0` (`\eqref{1}`). -/
theorem olct_eq_chirp_of_eq_zero {M : SL(2, ℝ)} (hb : M 0 1 = 0) (τ η : ℝ) (f : ℝ → ℂ)
    (ξ : ℝ) :
    olct M τ η f ξ =
      (((M 1 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
        Complex.exp (((M 1 0 * M 1 1 * (ξ - τ) ^ 2 / 2 + ξ * η : ℝ) : ℂ) * Complex.I) *
        f (M 1 1 * ξ - M 1 1 * τ) := by
  rw [olct_def, ite_eq_left hb]

/-- On `𝓢(ℝ, ℂ)`, `olct` agrees pointwise with `olct1DSchwartz` for all `M : SL(2, ℝ)` and
offsets `τ, η : ℝ`. -/
theorem olct_schwartz_eq_olct1DSchwartz (M : SL(2, ℝ)) (τ η : ℝ) (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    olct M τ η f ξ = olct1DSchwartz M τ η f ξ := by
  by_cases hb : M 0 1 = 0
  · rw [olct_eq_chirp_of_eq_zero hb, olct1DSchwartz_apply_of_eq_zero hb]
  · rw [olct_eq_olct1D_of_ne_zero hb, olct1D_schwartz hb]

/-- Reduction of the nondegenerate OLCT (`M 0 1 ≠ 0`) to the linear canonical transform integral
when `τ = 0` and `η = 0`. -/
theorem olct_lct_reduction {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (f : ℝ → ℂ) (ξ : ℝ) :
    olct M 0 0 f ξ = ∫ t : ℝ, f t * lctKernel1D M t ξ := by
  rw [olct_eq_olct1D_of_ne_zero hb, olct1D_zero_offset]

/-- Reduction of the degenerate OLCT (`M 0 1 = 0`) to the LCT chirp-scaling formula when `τ = 0`
and `η = 0`. -/
theorem olct_lct_reduction_of_eq_zero {M : SL(2, ℝ)} (hb : M 0 1 = 0) (f : ℝ → ℂ) (ξ : ℝ) :
    olct M 0 0 f ξ =
      (((M 1 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
        Complex.exp (((M 1 0 * M 1 1 * ξ ^ 2 / 2 : ℝ) : ℂ) * Complex.I) * f (M 1 1 * ξ) := by
  rw [olct_eq_chirp_of_eq_zero hb]
  simp

/-- Reduction of the Schwartz OLCT to `lct1DSchwartz` when `τ = 0` and `η = 0`. -/
theorem olct_schwartz_lct_reduction (M : SL(2, ℝ)) (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    olct M 0 0 f ξ = lct1DSchwartz M f ξ := by
  rw [olct_schwartz_eq_olct1DSchwartz, olct1DSchwartz_zero_offset]

/-- Reduction of the `L²(ℝ)` OLCT isometry `olct1DLIE` to `lct1DLIE` at zero offsets `(0, 0)`. -/
theorem olct_lp_lct_reduction (M : SL(2, ℝ)) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    olct1DLIE M 0 0 f = lct1DLIE M f := by
  rw [olct1DLIE_zero_offset]

/-- Integral representation of `olct (Matrix.SpecialLinearGroup.rotation α) 0 0` (the FrFT of
angle `α`) when `Real.sin α ≠ 0`. -/
theorem olct_frft_of_sin_ne_zero {α : ℝ} (hsin : Real.sin α ≠ 0) (f : ℝ → ℂ) (ξ : ℝ) :
    olct (Matrix.SpecialLinearGroup.rotation α) 0 0 f ξ =
      lctNormConst (Real.sin α) *
        ∫ t : ℝ, f t * Complex.exp
          (((Real.cos α * t ^ 2 / (2 * Real.sin α) - t * ξ / Real.sin α +
              Real.cos α * ξ ^ 2 / (2 * Real.sin α) : ℝ) : ℂ) * Complex.I) := by
  have hb : (Matrix.SpecialLinearGroup.rotation α) 0 1 ≠ 0 := by
    simpa [Matrix.SpecialLinearGroup.coe_rotation] using hsin
  rw [olct_eq_integral_of_ne_zero hb, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [olctKernel1D_def, lctKernel1D_def]
  have ha : (Matrix.SpecialLinearGroup.rotation α) 0 0 = Real.cos α := by
    simp [Matrix.SpecialLinearGroup.coe_rotation]
  have hb' : (Matrix.SpecialLinearGroup.rotation α) 0 1 = Real.sin α := by
    simp [Matrix.SpecialLinearGroup.coe_rotation]
  have hd : (Matrix.SpecialLinearGroup.rotation α) 1 1 = Real.cos α := by
    simp [Matrix.SpecialLinearGroup.coe_rotation]
  rw [ha, hb', hd, zero_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, sub_zero]
  have hexp :
      Complex.exp (((Real.cos α * t ^ 2 / (2 * Real.sin α) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(((ξ * t / Real.sin α : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((Real.cos α * ξ ^ 2 / (2 * Real.sin α) : ℝ) : ℂ) * Complex.I) =
        Complex.exp
          (((Real.cos α * t ^ 2 / (2 * Real.sin α) - t * ξ / Real.sin α +
              Real.cos α * ξ ^ 2 / (2 * Real.sin α) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc f t *
        (lctNormConst (Real.sin α) *
          Complex.exp (((Real.cos α * t ^ 2 / (2 * Real.sin α) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(((ξ * t / Real.sin α : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((Real.cos α * ξ ^ 2 / (2 * Real.sin α) : ℝ) : ℂ) * Complex.I))
      = lctNormConst (Real.sin α) * (f t *
          (Complex.exp (((Real.cos α * t ^ 2 / (2 * Real.sin α) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-(((ξ * t / Real.sin α : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (((Real.cos α * ξ ^ 2 / (2 * Real.sin α) : ℝ) : ℂ) * Complex.I))) := by
        ring
    _ = _ := by rw [hexp]

/-- Degenerate chirp-scaling reduction of `olct (Matrix.SpecialLinearGroup.rotation α) 0 0` when
`Real.sin α = 0`. -/
theorem olct_frft_of_sin_eq_zero {α : ℝ} (hsin : Real.sin α = 0) (f : ℝ → ℂ) (ξ : ℝ) :
    olct (Matrix.SpecialLinearGroup.rotation α) 0 0 f ξ =
      (((Real.cos α : ℝ) : ℂ) ^ (1 / 2 : ℂ)) * f (Real.cos α * ξ) := by
  have hb : (Matrix.SpecialLinearGroup.rotation α) 0 1 = 0 := by
    simpa [Matrix.SpecialLinearGroup.coe_rotation] using hsin
  have hc : (Matrix.SpecialLinearGroup.rotation α) 1 0 = 0 := by
    simpa [Matrix.SpecialLinearGroup.coe_rotation] using hsin
  have hd : (Matrix.SpecialLinearGroup.rotation α) 1 1 = Real.cos α := by
    simp [Matrix.SpecialLinearGroup.coe_rotation]
  rw [olct_eq_chirp_of_eq_zero hb, hc, hd]
  simp

/-- Reduction of the OLCT to the Fourier transform at `Matrix.SpecialLinearGroup.fourierMatrix`
and zero offsets `(0, 0)`. -/
theorem olct_fourier_reduction (f : ℝ → ℂ) (ξ : ℝ) :
    olct Matrix.SpecialLinearGroup.fourierMatrix 0 0 f ξ =
      Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) * bochnerFourier f ξ := by
  have hb : Matrix.SpecialLinearGroup.fourierMatrix 0 1 ≠ 0 := by
    rw [Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_one]
    exact one_ne_zero
  rw [olct_eq_olct1D_of_ne_zero hb, olct1D_fourierMatrix]

/-- Equality of moduli `‖olct Matrix.SpecialLinearGroup.fourierMatrix 0 0 f ξ‖ =
‖bochnerFourier f ξ‖`. -/
theorem norm_olct_fourier (f : ℝ → ℂ) (ξ : ℝ) :
    ‖olct Matrix.SpecialLinearGroup.fourierMatrix 0 0 f ξ‖ = ‖bochnerFourier f ξ‖ := by
  rw [olct_fourier_reduction, norm_mul, ← neg_mul, ← Complex.ofReal_neg,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Parseval energy conservation for the 1D OLCT on `L¹(ℝ) ∩ L²(ℝ)` (`\eqref{528}`), covering both
`M 0 1 ≠ 0` and `M 0 1 = 0`. -/
theorem olct_parseval (M : SL(2, ℝ)) (τ η : ℝ) {f : ℝ → ℂ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ∫ ξ : ℝ, ‖olct M τ η f ξ‖ ^ 2 = ∫ t : ℝ, ‖f t‖ ^ 2 := by
  by_cases hb : M 0 1 = 0
  · have hL : ∫ ξ : ℝ, ‖olct M τ η f ξ‖ ^ 2 =
        ∫ ξ : ℝ, ‖(olct1DLIE M τ η (hf₂.toLp f)) ξ‖ ^ 2 := by
      refine integral_congr_ae ((coeFn_olct1DLIE_toLp_of_eq_zero hb τ η hf₂).symm.mono
        fun ξ hξ ↦ ?_)
      dsimp only at hξ ⊢
      rw [olct_eq_chirp_of_eq_zero hb, hξ]
    have hR : ∫ t : ℝ, ‖f t‖ ^ 2 = ∫ t : ℝ, ‖(hf₂.toLp f) t‖ ^ 2 :=
      integral_congr_ae (hf₂.coeFn_toLp.symm.mono fun t ht ↦ by dsimp only; rw [ht])
    rw [hL, hR, ← lp_norm_sq_complex_local, ← lp_norm_sq_complex_local, norm_olct1DLIE]
  · simp_rw [olct_eq_olct1D_of_ne_zero hb]
    exact integral_norm_sq_olct1D hb τ η hf₁ hf₂

end OlctDefinition

/-! ### Section 2.2: Differential, Integral, and Fourier PPR Identities -/

section FundamentalIdentities

/-- **Identity 1** (`\label{id1}`, `\eqref{6}`): Waring's product-conjugate differential identity
$$f(t)\overline{f^{(k)}(t)} + f^{(k)}(t)\overline{f(t)} =
\sum_{l=0}^{\lfloor k/2 \rfloor} (-1)^l \, w(k, l) \,
\frac{\mathrm{d}^{k - 2l}}{\mathrm{d}t^{k - 2l}} \|f^{(l)}(t)\|^2.$$ -/
theorem identity1_waring (f : ℝ → ℂ) {k : ℕ} (hk : 1 ≤ k) (hf : ContDiff ℝ k f) (t : ℝ) :
    f t * starRingEnd ℂ (iteratedDeriv k f t) +
        iteratedDeriv k f t * starRingEnd ℂ (f t) =
      ∑ l ∈ Finset.range (k / 2 + 1),
        (-1 : ℂ) ^ l * ((Nat.waringCoeff k l : ℕ) : ℂ) *
          iteratedDeriv (k - 2 * l) (fun s : ℝ ↦ ((‖iteratedDeriv l f s‖ ^ 2 : ℝ) : ℂ)) t :=
  iteratedDeriv_mul_conj_add f hk hf t

/-- **Identity 2**: Lagrange's modulated modulus-squared expansion
for $f_\alpha(t) = e^{-i 2\pi \xi_m t} f(t)$ with off-diagonal summation $0 \le i < z \le q$. -/
theorem identity2_lagrange (f : ℝ → ℂ) (ξₘ : ℝ) (q : ℕ) (hf : ContDiff ℝ q f) (t : ℝ) :
    ‖iteratedDeriv q
        (fun s : ℝ ↦ Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s) t‖ ^ 2 =
      ∑ n ∈ Finset.range (q + 1),
        lagrangeDiagCoeff q n (2 * Real.pi * ξₘ) * ‖iteratedDeriv n f t‖ ^ 2 +
        2 * ∑ i ∈ Finset.range (q + 1), ∑ z ∈ Finset.Ioo i (q + 1),
          lagrangeCrossCoeff q i z (2 * Real.pi * ξₘ) *
            (((-1 : ℂ) ^ ((q : ℂ) - ((i : ℂ) + (z : ℂ)) / 2) *
              iteratedDeriv i f t * starRingEnd ℂ (iteratedDeriv z f t)).re) :=
  norm_sq_iteratedDeriv_modulate f (2 * Real.pi * ξₘ) q hf t

/-- Counterexample demonstrating that in Identity 2 (`\eqref{9}`) the off-diagonal sum must be
strictly upper-triangular ($0 \le i < z \le q$) rather than $0 \le i \le z \le q$: at $q = 1$,
$\xi_m = 1$, $f(t) = 1$, $t = 0$, including the diagonal terms $i = z$ alters the value from
$4\pi^2$ to $12\pi^2$. -/
theorem identity2_diagonal_counterexample :
    let f : ℝ → ℂ := fun _ ↦ 1
    let γ : ℝ := 2 * Real.pi * 1
    let rhsWithDiagonal : ℝ :=
      (∑ n ∈ Finset.range 2, lagrangeDiagCoeff 1 n γ * ‖iteratedDeriv n f 0‖ ^ 2) +
        2 * ∑ i ∈ Finset.range 2, ∑ z ∈ Finset.Ico i 2,
          lagrangeCrossCoeff 1 i z γ *
            (((-1 : ℂ) ^ ((1 : ℂ) - ((i : ℂ) + (z : ℂ)) / 2) *
              iteratedDeriv i f 0 * starRingEnd ℂ (iteratedDeriv z f 0)).re)
    ‖iteratedDeriv 1
        (fun s : ℝ ↦ Complex.exp (-((γ * s : ℝ) : ℂ) * Complex.I) * f s) 0‖ ^ 2 =
        4 * Real.pi ^ 2 ∧
      rhsWithDiagonal = 12 * Real.pi ^ 2 ∧
      ‖iteratedDeriv 1
        (fun s : ℝ ↦ Complex.exp (-((γ * s : ℝ) : ℂ) * Complex.I) * f s) 0‖ ^ 2 ≠
        rhsWithDiagonal := by
  intro f γ rhsWithDiagonal
  have htrue := identity2_lagrange f 1 1 contDiff_const 0
  have hf0 : iteratedDeriv 0 f 0 = 1 := by simp [f]
  have hf1 : iteratedDeriv 1 f 0 = 0 := by
    rw [iteratedDeriv_one]
    exact deriv_const 0 (1 : ℂ)
  have hIoo0 : Finset.Ioo 0 2 = {1} := by decide
  have hIoo1 : Finset.Ioo 1 2 = ∅ := by decide
  have hlhs :
      ‖iteratedDeriv 1
        (fun s : ℝ ↦ Complex.exp (-((γ * s : ℝ) : ℂ) * Complex.I) * f s) 0‖ ^ 2 =
      4 * Real.pi ^ 2 := by
    rw [htrue, Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ,
      Finset.sum_range_one, hIoo0, hIoo1]
    simp only [Finset.sum_singleton, Finset.sum_empty, hf0, hf1, norm_one, norm_zero,
      lagrangeDiagCoeff_def, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_pow,
      one_mul, tsub_zero, Nat.sub_self, mul_zero, pow_zero, mul_one, map_zero, Complex.zero_re,
      add_zero]
    ring
  have hIco0 : Finset.Ico 0 2 = {0, 1} := by decide
  have hIco1 : Finset.Ico 1 2 = {1} := by decide
  have hrhs : rhsWithDiagonal = 12 * Real.pi ^ 2 := by
    dsimp only [rhsWithDiagonal]
    rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one,
      hIco0, hIco1, Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_singleton]
    simp only [hf0, hf1, norm_one, norm_zero, lagrangeDiagCoeff_def, lagrangeCrossCoeff_def,
      Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_pow, one_mul, tsub_zero,
      Nat.sub_self, mul_zero, pow_zero, pow_one, mul_one, Nat.cast_zero, add_zero, zero_div,
      sub_zero, Complex.cpow_one, map_zero, Complex.zero_re, map_one, Complex.neg_re,
      Complex.one_re]
    dsimp only [γ]
    ring
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  nlinarith [Real.pi_pos]

/-- Polynomial-weighted function $\omega_p(t) = (t - t_m)^p \omega(t)$ (`\eqref{91}`). -/
@[expose]
def weightedPower (ω : ℝ → ℝ) (p : ℕ) (tₘ t : ℝ) : ℝ :=
  (t - tₘ) ^ p * ω t

/-- Definitional unfolding of `weightedPower`. -/
@[simp, grind =]
theorem weightedPower_def (ω : ℝ → ℝ) (p : ℕ) (tₘ t : ℝ) :
    weightedPower ω p tₘ t = (t - tₘ) ^ p * ω t :=
  rfl

/-- **Identity 3 (finite interval)**: repeated integration by parts on $[a, b]$. -/
theorem identity3_interval_ibp (i p : ℕ) (tₘ : ℝ) {ω h : ℝ → ℝ}
    (hω : ContDiff ℝ i (weightedPower ω p tₘ)) (hh : ContDiff ℝ i h) (a b : ℝ) :
    ∫ t in a..b, weightedPower ω p tₘ t * iteratedDeriv i h t =
      (∑ r ∈ Finset.range i,
        (-1 : ℝ) ^ r *
          (iteratedDeriv r (weightedPower ω p tₘ) b * iteratedDeriv (i - 1 - r) h b)) -
      (∑ r ∈ Finset.range i,
        (-1 : ℝ) ^ r *
          (iteratedDeriv r (weightedPower ω p tₘ) a * iteratedDeriv (i - 1 - r) h a)) +
      (-1 : ℝ) ^ i * ∫ t in a..b, iteratedDeriv i (weightedPower ω p tₘ) t * h t :=
  intervalIntegral_mul_iteratedDeriv i hω hh a b

/-- **Identity 3 (whole real line)**: repeated integration by parts
on $\mathbb{R}$ when boundary sums vanish at $\pm \infty$. -/
theorem identity3_whole_line_ibp (i p : ℕ) (tₘ : ℝ) {ω h : ℝ → ℝ}
    (hω : ContDiff ℝ i (weightedPower ω p tₘ)) (hh : ContDiff ℝ i h)
    (hint1 : Integrable (fun t : ℝ ↦ weightedPower ω p tₘ t * iteratedDeriv i h t) volume)
    (hint2 : Integrable (fun t : ℝ ↦ iteratedDeriv i (weightedPower ω p tₘ) t * h t) volume)
    (htop : Tendsto (fun t : ℝ ↦ ∑ r ∈ Finset.range i,
      (-1 : ℝ) ^ r *
        (iteratedDeriv r (weightedPower ω p tₘ) t * iteratedDeriv (i - 1 - r) h t)) atTop (𝓝 0))
    (hbot : Tendsto (fun t : ℝ ↦ ∑ r ∈ Finset.range i,
      (-1 : ℝ) ^ r *
        (iteratedDeriv r (weightedPower ω p tₘ) t * iteratedDeriv (i - 1 - r) h t)) atBot (𝓝 0)) :
    ∫ t : ℝ, weightedPower ω p tₘ t * iteratedDeriv i h t =
      (-1 : ℝ) ^ i * ∫ t : ℝ, iteratedDeriv i (weightedPower ω p tₘ) t * h t :=
  integral_mul_iteratedDeriv i hω hh hint1 hint2 htop hbot

/-- **Identity 3 (Schwartz specialization)**: repeated integration by parts on $\mathbb{R}$ for
`h : 𝓢(ℝ, ℝ)` and temperate-growth weight `ω`. -/
theorem identity3_schwartz_ibp (i p : ℕ) (tₘ : ℝ) {ω : ℝ → ℝ}
    (hω : Function.HasTemperateGrowth ω) (h : 𝓢(ℝ, ℝ)) :
    ∫ t : ℝ, weightedPower ω p tₘ t * iteratedDeriv i h t =
      (-1 : ℝ) ^ i * ∫ t : ℝ, iteratedDeriv i (weightedPower ω p tₘ) t * h t := by
  have hwp : weightedPower ω p tₘ = fun s : ℝ ↦ (s - tₘ) ^ p * ω s :=
    funext fun s ↦ weightedPower_def ω p tₘ s
  rw [hwp]
  exact schwartz_integral_sub_pow_mul_iteratedDeriv i p tₘ hω h

/-- **Identity 4**: higher-order Plancherel–Parseval–Rayleigh (PPR) identity in the
Fourier domain:
$$\int_{\mathbb{R}} (\xi - \xi_m)^{2p} \|\hat{f}(\xi)\|^2\,\mathrm{d}\xi =
\frac{1}{(2\pi)^{2p}} \int_{\mathbb{R}} \|f_\alpha^{(p)}(t)\|^2\,\mathrm{d}t.$$ -/
theorem identity4_fourier_ppr (p : ℕ) (ξₘ : ℝ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ p f)
    (hf_int : ∀ k ≤ p, Integrable (iteratedDeriv k f) volume)
    (hf_memLp : ∀ k ≤ p, MemLp (iteratedDeriv k f) 2 volume) :
    ∫ ξ : ℝ, (ξ - ξₘ) ^ (2 * p) * ‖(𝓕 f) ξ‖ ^ 2 =
      ((2 * Real.pi) ^ (2 * p))⁻¹ *
        ∫ t : ℝ, ‖iteratedDeriv p (fun s : ℝ ↦
          Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s) t‖ ^ 2 :=
  integral_sub_pow_mul_norm_fourier_sq p ξₘ hf hf_int hf_memLp

end FundamentalIdentities

/-! ### Section 2.3: Moments, Lagrange Series $E_{p, f}$, and FT Uncertainty Principles -/

section FourierUncertainty

/-- Weighted $2p$-order spatial moment $(\mu_{2p})_{\omega, |f|^2}$ (`\eqref{51}`). -/
@[expose]
def weightedMoment2p (ω : ℝ → ℝ) (p : ℕ) (tₘ : ℝ) (f : ℝ → ℂ) : ℝ :=
  ∫ t : ℝ, ω t ^ 2 * (t - tₘ) ^ (2 * p) * ‖f t‖ ^ 2

/-- Definitional unfolding of `weightedMoment2p`. -/
@[simp, grind =]
theorem weightedMoment2p_def (ω : ℝ → ℝ) (p : ℕ) (tₘ : ℝ) (f : ℝ → ℂ) :
    weightedMoment2p ω p tₘ f = ∫ t : ℝ, ω t ^ 2 * (t - tₘ) ^ (2 * p) * ‖f t‖ ^ 2 :=
  rfl

/-- Centered $p$-th order moment $(\mu_p)_{|f|^2} = \int_{\mathbb{R}} |x - x_m|^p \|f(x)\|^2\,dx$
(`\eqref{52}`, `\eqref{92}`, `\eqref{57}`). -/
@[expose]
def momentP (p : ℕ) (xₘ : ℝ) (f : ℝ → ℂ) : ℝ :=
  ∫ x : ℝ, |x - xₘ| ^ p * ‖f x‖ ^ 2

/-- Definitional unfolding of `momentP`. -/
@[simp, grind =]
theorem momentP_def (p : ℕ) (xₘ : ℝ) (f : ℝ → ℂ) :
    momentP p xₘ f = ∫ x : ℝ, |x - xₘ| ^ p * ‖f x‖ ^ 2 :=
  rfl

/-- Equality of even-order polynomial moment and `momentP (2 * p)`. -/
theorem moment2p_eq_momentP (p : ℕ) (xₘ : ℝ) (f : ℝ → ℂ) :
    (∫ x : ℝ, (x - xₘ) ^ (2 * p) * ‖f x‖ ^ 2) = momentP (2 * p) xₘ f := by
  rw [momentP_def]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [pow_mul, ← sq_abs (x - xₘ), ← pow_mul]

/-- Total signal energy $E_{|f|^2} = \int_{\mathbb{R}} \|f(t)\|^2\,\mathrm{d}t$. -/
@[expose]
def signalEnergy (f : ℝ → ℂ) : ℝ :=
  ∫ t : ℝ, ‖f t‖ ^ 2

/-- Definitional unfolding of `signalEnergy`. -/
@[simp, grind =]
theorem signalEnergy_def (f : ℝ → ℂ) :
    signalEnergy f = ∫ t : ℝ, ‖f t‖ ^ 2 :=
  rfl

/-- Diagonal integral term $I_{qn} = (-1)^{p - 2q} \int_{\mathbb{R}} \omega_p^{(p - 2q)}(t)
\|f^{(n)}(t)\|^2\,\mathrm{d}t$ in `\eqref{75}` (with the repaired sign $(-1)^{p - 2q}$ from
Appendix A `\eqref{792}`). -/
@[expose]
def lagrangeHpwInnerDiag (ω : ℝ → ℝ) (p q n : ℕ) (tₘ : ℝ) (f : ℝ → ℂ) : ℝ :=
  (-1 : ℝ) ^ (p - 2 * q) *
    ∫ t : ℝ, iteratedDeriv (p - 2 * q) (weightedPower ω p tₘ) t * ‖iteratedDeriv n f t‖ ^ 2

/-- Definitional unfolding of `lagrangeHpwInnerDiag`. -/
@[simp, grind =]
theorem lagrangeHpwInnerDiag_def (ω : ℝ → ℝ) (p q n : ℕ) (tₘ : ℝ) (f : ℝ → ℂ) :
    lagrangeHpwInnerDiag ω p q n tₘ f =
      (-1 : ℝ) ^ (p - 2 * q) *
        ∫ t : ℝ, iteratedDeriv (p - 2 * q) (weightedPower ω p tₘ) t * ‖iteratedDeriv n f t‖ ^ 2 :=
  rfl

/-- Off-diagonal cross integral term $I_{qiz}$ in `\eqref{75}` (with the repaired sign
$(-1)^{p - 2q}$ from Appendix A `\eqref{792}`). -/
@[expose]
def lagrangeHpwInnerCross (ω : ℝ → ℝ) (p q i z : ℕ) (tₘ : ℝ) (f : ℝ → ℂ) : ℝ :=
  (-1 : ℝ) ^ (p - 2 * q) *
    ∫ t : ℝ, iteratedDeriv (p - 2 * q) (weightedPower ω p tₘ) t *
      (((-1 : ℂ) ^ ((q : ℂ) - ((i : ℂ) + (z : ℂ)) / 2) *
        iteratedDeriv i f t * starRingEnd ℂ (iteratedDeriv z f t)).re)

/-- Definitional unfolding of `lagrangeHpwInnerCross`. -/
@[simp, grind =]
theorem lagrangeHpwInnerCross_def (ω : ℝ → ℝ) (p q i z : ℕ) (tₘ : ℝ) (f : ℝ → ℂ) :
    lagrangeHpwInnerCross ω p q i z tₘ f =
      (-1 : ℝ) ^ (p - 2 * q) *
        ∫ t : ℝ, iteratedDeriv (p - 2 * q) (weightedPower ω p tₘ) t *
          (((-1 : ℂ) ^ ((q : ℂ) - ((i : ℂ) + (z : ℂ)) / 2) *
            iteratedDeriv i f t * starRingEnd ℂ (iteratedDeriv z f t)).re) :=
  rfl

/-- Lagrange-expanded HPW series $E_{p, f} = \sum_{q=0}^{\lfloor p/2 \rfloor} D_q F_q$ from
`\eqref{75}`–`\eqref{320}`. -/
@[expose]
def lagrangeHpwSeries (ω : ℝ → ℝ) (p : ℕ) (tₘ ξₘ : ℝ) (f : ℝ → ℂ) : ℝ :=
  ∑ q ∈ Finset.range (p / 2 + 1),
    (-1 : ℝ) ^ q * (Nat.waringCoeff p q : ℝ) *
      ((∑ n ∈ Finset.range (q + 1),
          lagrangeDiagCoeff q n (2 * Real.pi * ξₘ) * lagrangeHpwInnerDiag ω p q n tₘ f) +
        2 * ∑ i ∈ Finset.range (q + 1), ∑ z ∈ Finset.Ioo i (q + 1),
          lagrangeCrossCoeff q i z (2 * Real.pi * ξₘ) *
            lagrangeHpwInnerCross ω p q i z tₘ f)

/-- Definitional unfolding of `lagrangeHpwSeries`. -/
@[simp, grind =]
theorem lagrangeHpwSeries_def (ω : ℝ → ℝ) (p : ℕ) (tₘ ξₘ : ℝ) (f : ℝ → ℂ) :
    lagrangeHpwSeries ω p tₘ ξₘ f =
      ∑ q ∈ Finset.range (p / 2 + 1),
        (-1 : ℝ) ^ q * (Nat.waringCoeff p q : ℝ) *
          ((∑ n ∈ Finset.range (q + 1),
              lagrangeDiagCoeff q n (2 * Real.pi * ξₘ) * lagrangeHpwInnerDiag ω p q n tₘ f) +
            2 * ∑ i ∈ Finset.range (q + 1), ∑ z ∈ Finset.Ioo i (q + 1),
              lagrangeCrossCoeff q i z (2 * Real.pi * ξₘ) *
                lagrangeHpwInnerCross ω p q i z tₘ f) :=
  rfl

private lemma integrable_finset_sum_local {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {ι : Type*} (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (f : ι → ℝ → E) (hf : ∀ i ∈ s, Integrable (f i) volume) :
    ∫ x : ℝ, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x : ℝ, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_local s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Equivalence between the Lagrange-expanded series $E_{p, f}$ (`\eqref{75}`) and the
integration-by-parts HPW functional `weightedHpwFunctional`**. -/
theorem lagrangeHpwSeries_eq_weightedHpwFunctional (ω : ℝ → ℝ) (p : ℕ) (tₘ ξₘ : ℝ)
    {f : ℝ → ℂ} (hf : ContDiff ℝ p f)
    (hdiag : ∀ q ≤ p / 2, ∀ n ≤ q, Integrable (fun t : ℝ ↦
      iteratedDeriv (p - 2 * q) (weightedPower ω p tₘ) t * ‖iteratedDeriv n f t‖ ^ 2) volume)
    (hcross : ∀ q ≤ p / 2, ∀ i ≤ q, ∀ z ∈ Finset.Ioo i (q + 1), Integrable (fun t : ℝ ↦
      iteratedDeriv (p - 2 * q) (weightedPower ω p tₘ) t *
        (((-1 : ℂ) ^ ((q : ℂ) - ((i : ℂ) + (z : ℂ)) / 2) *
          iteratedDeriv i f t * starRingEnd ℂ (iteratedDeriv z f t)).re)) volume) :
    lagrangeHpwSeries ω p tₘ ξₘ f = weightedHpwFunctional ω p tₘ ξₘ f := by
  rw [lagrangeHpwSeries_def, weightedHpwFunctional_def]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hqp : q ≤ p / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  have h2qp : 2 * q ≤ p := by
    rw [mul_comm]
    exact Nat.mul_le_of_le_div 2 q p hqp
  have hfq : ContDiff ℝ q f := hf.of_le (Nat.cast_le.mpr (by omega))
  let W : ℝ → ℝ := fun t ↦ iteratedDeriv (p - 2 * q) (weightedPower ω p tₘ) t
  have hint_pt : ∀ t : ℝ,
      W t * ‖iteratedDeriv q (fun s : ℝ ↦
        Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s) t‖ ^ 2 =
      (∑ n ∈ Finset.range (q + 1),
        lagrangeDiagCoeff q n (2 * Real.pi * ξₘ) * (W t * ‖iteratedDeriv n f t‖ ^ 2)) +
      2 * ∑ i ∈ Finset.range (q + 1), ∑ z ∈ Finset.Ioo i (q + 1),
        lagrangeCrossCoeff q i z (2 * Real.pi * ξₘ) * (W t *
          (((-1 : ℂ) ^ ((q : ℂ) - ((i : ℂ) + (z : ℂ)) / 2) *
            iteratedDeriv i f t * starRingEnd ℂ (iteratedDeriv z f t)).re)) := fun t ↦ by
    rw [identity2_lagrange f ξₘ q hfq t, mul_add, Finset.mul_sum, mul_left_comm (W t) 2,
      Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun n _ ↦ by ring
    · congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ by ring
  have hint_diag : Integrable (fun t : ℝ ↦ ∑ n ∈ Finset.range (q + 1),
      lagrangeDiagCoeff q n (2 * Real.pi * ξₘ) * (W t * ‖iteratedDeriv n f t‖ ^ 2)) volume :=
    integrable_finset_sum_local _ _ fun n hn ↦
      (hdiag q hqp n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))).const_mul _
  have hint_cross : Integrable (fun t : ℝ ↦ 2 * ∑ i ∈ Finset.range (q + 1),
      ∑ z ∈ Finset.Ioo i (q + 1), lagrangeCrossCoeff q i z (2 * Real.pi * ξₘ) * (W t *
        (((-1 : ℂ) ^ ((q : ℂ) - ((i : ℂ) + (z : ℂ)) / 2) *
          iteratedDeriv i f t * starRingEnd ℂ (iteratedDeriv z f t)).re))) volume := by
    refine Integrable.const_mul (integrable_finset_sum_local _ _ fun i hi ↦ ?_) 2
    exact integrable_finset_sum_local _ _ fun z hz ↦
      (hcross q hqp i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) z hz).const_mul _
  have hint_eq :
      (∫ t : ℝ, W t * ‖iteratedDeriv q (fun s : ℝ ↦
        Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s) t‖ ^ 2) =
      (∑ n ∈ Finset.range (q + 1),
        lagrangeDiagCoeff q n (2 * Real.pi * ξₘ) *
          ∫ t : ℝ, W t * ‖iteratedDeriv n f t‖ ^ 2) +
      2 * ∑ i ∈ Finset.range (q + 1), ∑ z ∈ Finset.Ioo i (q + 1),
        lagrangeCrossCoeff q i z (2 * Real.pi * ξₘ) *
          ∫ t : ℝ, W t * (((-1 : ℂ) ^ ((q : ℂ) - ((i : ℂ) + (z : ℂ)) / 2) *
            iteratedDeriv i f t * starRingEnd ℂ (iteratedDeriv z f t)).re) := by
    rw [integral_congr_ae (.of_forall hint_pt), integral_add hint_diag hint_cross,
      integral_const_mul, integral_finset_sum_local _ _ fun n hn ↦
        (hdiag q hqp n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))).const_mul _,
      integral_finset_sum_local _ _ fun i hi ↦ integrable_finset_sum_local _ _ fun z hz ↦
        (hcross q hqp i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) z hz).const_mul _]
    congr 1
    · refine Finset.sum_congr rfl fun n _ ↦ integral_const_mul _ _
    · congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [integral_finset_sum_local _ _ fun z hz ↦
        (hcross q hqp i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) z hz).const_mul _]
      refine Finset.sum_congr rfl fun z _ ↦ integral_const_mul _ _
  have hW_fun : (fun s : ℝ ↦ ω s * (s - tₘ) ^ p) = weightedPower ω p tₘ :=
    funext fun s ↦ by rw [weightedPower_def, mul_comm]
  simp_rw [hW_fun]
  change (-1 : ℝ) ^ q * (Nat.waringCoeff p q : ℝ) *
      ((∑ n ∈ Finset.range (q + 1),
          lagrangeDiagCoeff q n (2 * Real.pi * ξₘ) * lagrangeHpwInnerDiag ω p q n tₘ f) +
        2 * ∑ i ∈ Finset.range (q + 1), ∑ z ∈ Finset.Ioo i (q + 1),
          lagrangeCrossCoeff q i z (2 * Real.pi * ξₘ) *
            lagrangeHpwInnerCross ω p q i z tₘ f) =
    (-1 : ℝ) ^ (p - q) * (Nat.waringCoeff p q : ℝ) *
      ∫ t : ℝ, W t * ‖iteratedDeriv q (fun s : ℝ ↦
        Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s) t‖ ^ 2
  rw [hint_eq]
  have hp_eq : p = 2 * q + (p - 2 * q) := (Nat.add_sub_of_le h2qp).symm
  have hsign : (-1 : ℝ) ^ (p - q) = (-1 : ℝ) ^ q * (-1 : ℝ) ^ (p - 2 * q) := by
    rw [show p - q = q + (p - 2 * q) from by rw [hp_eq]; omega, pow_add]
  simp only [lagrangeHpwInnerDiag_def, lagrangeHpwInnerCross_def]
  rw [hsign]
  simp only [Finset.mul_sum, mul_add]
  refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun n _ ↦ by ring)
    (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun z _ ↦ by ring)

/-- Schwartz specialization of `lagrangeHpwSeries_eq_weightedHpwFunctional`. -/
theorem schwartz_lagrangeHpwSeries_eq_weightedHpwFunctional {ω : ℝ → ℝ}
    (hω : Function.HasTemperateGrowth ω) (p : ℕ) (tₘ ξₘ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    lagrangeHpwSeries ω p tₘ ξₘ f = weightedHpwFunctional ω p tₘ ξₘ f := by
  have hwp_tg : Function.HasTemperateGrowth (weightedPower ω p tₘ) := by
    have h1 : Function.HasTemperateGrowth (((fun x : ℝ ↦ x) - fun _ : ℝ ↦ tₘ) ^ p * ω) :=
      ((Function.HasTemperateGrowth.id'.sub (Function.HasTemperateGrowth.const tₘ)).pow p).mul hω
    rwa [show (((fun x : ℝ ↦ x) - fun _ : ℝ ↦ tₘ) ^ p * ω) = weightedPower ω p tₘ from
      funext fun t ↦ by simp [weightedPower_def]] at h1
  have hder_tg : ∀ m : ℕ,
      Function.HasTemperateGrowth (iteratedDeriv m (weightedPower ω p tₘ)) := fun m ↦ by
    refine ⟨contDiff_infty.mpr fun n ↦ ?_, fun n ↦ ?_⟩
    · rw [contDiff_nat_iff_iteratedDeriv]
      refine ⟨fun j _ ↦ ?_, fun j _ ↦ ?_⟩
      · have hc := (hwp_tg.1.of_le (WithTop.coe_le_coe.mpr le_top)).continuous_iteratedDeriv
          (m + j) le_rfl
        exact hc.congr fun t ↦ by
          rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
            ← Function.iterate_add_apply, add_comm]
      · have hd := (hwp_tg.1.of_le (WithTop.coe_le_coe.mpr le_top)).differentiable_iteratedDeriv
          (m + j) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top (m + j)))
        exact fun t ↦ (hd t).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
          rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
            ← Function.iterate_add_apply, add_comm])
    · obtain ⟨k, C, _, hC⟩ := hwp_tg.norm_iteratedFDeriv_le_uniform (m + n)
      refine ⟨k, C, fun x ↦ ?_⟩
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      have hn : ‖iteratedDeriv n (iteratedDeriv m (weightedPower ω p tₘ)) x‖ =
          ‖iteratedFDeriv ℝ (m + n) (weightedPower ω p tₘ) x‖ := by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
          iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
          add_comm]
      rw [hn]
      exact hC (m + n) le_rfl x
  have hsch_deriv : ∀ n : ℕ, ∃ ψ : 𝓢(ℝ, ℂ), (ψ : ℝ → ℂ) = iteratedDeriv n (f : ℝ → ℂ) := by
    intro n
    refine ⟨(SchwartzMap.derivCLM ℝ ℂ)^[n] f, funext fun t ↦ ?_⟩
    induction n generalizing f t with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply, ih (SchwartzMap.derivCLM ℝ ℂ f), iteratedDeriv_succ']
      rfl
  refine lagrangeHpwSeries_eq_weightedHpwFunctional ω p tₘ ξₘ
    ((f.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)) ?_ ?_
  · intro q _ n _
    obtain ⟨ψ, hψ⟩ := hsch_deriv n
    have hmem : MemLp (fun t : ℝ ↦ ‖ψ t‖) 2 volume := (ψ.memLp 2 volume).norm
    have hdom : Integrable (fun t : ℝ ↦
        ‖iteratedDeriv (p - 2 * q) (weightedPower ω p tₘ) t‖ * ‖ψ t‖ * ‖ψ t‖) volume := by
      have h1 := ((SchwartzMap.smulLeftCLM ℂ
        (iteratedDeriv (p - 2 * q) (weightedPower ω p tₘ)) ψ).memLp 2 volume).norm.integrable_mul
        hmem
      refine h1.congr (Eventually.of_forall fun t ↦ ?_)
      dsimp only [Pi.mul_apply]
      rw [SchwartzMap.smulLeftCLM_apply_apply (hder_tg _), norm_smul, Real.norm_eq_abs]
    refine hdom.mono' ?_ (Eventually.of_forall fun t ↦ ?_)
    · have hc1 : Continuous (iteratedDeriv (p - 2 * q) (weightedPower ω p tₘ)) :=
        (hder_tg _).1.continuous
      have hc2 : Continuous (fun t : ℝ ↦ ‖iteratedDeriv n f t‖ ^ 2) := by
        rw [← hψ]
        fun_prop
      exact (hc1.mul hc2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖iteratedDeriv n f t‖),
        Real.norm_eq_abs, ← hψ, sq, mul_assoc]
  · intro q _ i _ z _
    obtain ⟨ψi, hψi⟩ := hsch_deriv i
    obtain ⟨ψz, hψz⟩ := hsch_deriv z
    have hmemz : MemLp (fun t : ℝ ↦ ‖ψz t‖) 2 volume := (ψz.memLp 2 volume).norm
    have hdom : Integrable (fun t : ℝ ↦
        ‖iteratedDeriv (p - 2 * q) (weightedPower ω p tₘ) t‖ * ‖ψi t‖ * ‖ψz t‖) volume := by
      have h1 := ((SchwartzMap.smulLeftCLM ℂ
        (iteratedDeriv (p - 2 * q) (weightedPower ω p tₘ)) ψi).memLp 2 volume).norm.integrable_mul
        hmemz
      refine h1.congr (Eventually.of_forall fun t ↦ ?_)
      dsimp only [Pi.mul_apply]
      rw [SchwartzMap.smulLeftCLM_apply_apply (hder_tg _), norm_smul, Real.norm_eq_abs]
    refine hdom.mono' ?_ (Eventually.of_forall fun t ↦ ?_)
    · have hc1 : Continuous (iteratedDeriv (p - 2 * q) (weightedPower ω p tₘ)) :=
        (hder_tg _).1.continuous
      have hc2 : Continuous (fun t : ℝ ↦
          ((-1 : ℂ) ^ ((q : ℂ) - ((i : ℂ) + (z : ℂ)) / 2) *
            iteratedDeriv i f t * starRingEnd ℂ (iteratedDeriv z f t)).re) := by
        rw [← hψi, ← hψz]
        fun_prop
      exact (hc1.mul hc2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)).trans_eq (mul_assoc _ _ _).symm
      refine (Complex.abs_re_le_norm _).trans ?_
      have hunit : ‖(-1 : ℂ) ^ ((q : ℂ) - ((i : ℂ) + (z : ℂ)) / 2)‖ = 1 := by
        rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one,
          show (Real.pi : ℂ) * Complex.I * ((q : ℂ) - ((i : ℂ) + (z : ℂ)) / 2) =
            (((Real.pi * ((q : ℝ) - ((i : ℝ) + (z : ℝ)) / 2) : ℝ) : ℂ) * Complex.I) from by
            push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_mul, hunit, one_mul, Complex.norm_conj, hψi, hψz]

/-- Pointwise formula for the unit complex Gaussian Schwartz function `SchwartzMap.gaussian 1`. -/
theorem gaussian_one_apply (t : ℝ) :
    (SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num)) t =
      ((Real.exp (-t ^ 2) : ℝ) : ℂ) := by
  simp only [SchwartzMap.gaussian_apply, neg_mul, one_mul, Real.norm_eq_abs]
  norm_cast
  rw [sq_abs]

private lemma gaussian_deriv1_real (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2)) (-2 * s * Real.exp (-s ^ 2)) s := by
  have hsub : HasDerivAt (fun x : ℝ ↦ -x ^ 2) (-2 * s) s := by
    convert (hasDerivAt_pow 2 s).neg using 1
    ring
  convert hsub.exp using 1
  ring

/-- First complex derivative of the real Gaussian `x ↦ (Real.exp (-x ^ 2) : ℂ)`. -/
theorem gaussian_deriv1_complex (s : ℝ) :
    deriv (fun x : ℝ ↦ ((Real.exp (-x ^ 2) : ℝ) : ℂ)) s =
      (((-2 * s * Real.exp (-s ^ 2) : ℝ) : ℂ)) := by
  have hcomp : HasDerivAt (Complex.ofRealCLM ∘ fun x : ℝ ↦ Real.exp (-x ^ 2))
      (Complex.ofRealCLM (-2 * s * Real.exp (-s ^ 2))) s :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (gaussian_deriv1_real s)
  have hfn : (Complex.ofRealCLM ∘ fun x : ℝ ↦ Real.exp (-x ^ 2)) =
      fun x : ℝ ↦ ((Real.exp (-x ^ 2) : ℝ) : ℂ) := by
    ext x
    simp
  rw [hfn, Complex.ofRealCLM_apply] at hcomp
  exact hcomp.deriv

/-- Second complex derivative of the real Gaussian `x ↦ (Real.exp (-x ^ 2) : ℂ)`. -/
theorem gaussian_deriv2_complex (t : ℝ) :
    iteratedDeriv 2 (fun x : ℝ ↦ ((Real.exp (-x ^ 2) : ℝ) : ℂ)) t =
      (((4 * t ^ 2 - 2) * Real.exp (-t ^ 2) : ℝ) : ℂ) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext gaussian_deriv1_complex]
  have hd : HasDerivAt (fun s : ℝ ↦ -2 * s * Real.exp (-s ^ 2))
      ((4 * t ^ 2 - 2) * Real.exp (-t ^ 2)) t := by
    have hpoly : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2)
    convert hpoly.mul (gaussian_deriv1_real t) using 1
    ring
  have hcomp : HasDerivAt (Complex.ofRealCLM ∘ fun s : ℝ ↦ -2 * s * Real.exp (-s ^ 2))
      (Complex.ofRealCLM ((4 * t ^ 2 - 2) * Real.exp (-t ^ 2))) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd
  have hfn : (Complex.ofRealCLM ∘ fun s : ℝ ↦ -2 * s * Real.exp (-s ^ 2)) =
      fun s : ℝ ↦ (((-2 * s * Real.exp (-s ^ 2) : ℝ) : ℂ)) := by
    ext s
    simp
  rw [hfn, Complex.ofRealCLM_apply] at hcomp
  exact hcomp.deriv

/-- First moment of the centered real Gaussian:
`∫ t : ℝ, t * Real.exp (-c * t ^ 2) = 0`. -/
theorem integral_mul_exp_neg_mul_sq (c : ℝ) :
    ∫ t : ℝ, t * Real.exp (-c * t ^ 2) = 0 := by
  have hodd : (fun t : ℝ ↦ (-t) * Real.exp (-c * (-t) ^ 2)) =
      fun t : ℝ ↦ -(t * Real.exp (-c * t ^ 2)) := by
    ext t
    ring_nf
  have hneg := integral_neg_eq_self (fun t : ℝ ↦ t * Real.exp (-c * t ^ 2)) volume
  simp only [hodd, integral_neg] at hneg
  linarith

/-- Second moment of the centered real Gaussian for `c > 0`:
`∫ t : ℝ, t ^ 2 * Real.exp (-c * t ^ 2) = Real.sqrt (Real.pi / c) / (2 * c)`. -/
theorem integral_sq_mul_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) :
    ∫ t : ℝ, t ^ 2 * Real.exp (-c * t ^ 2) = Real.sqrt (Real.pi / c) / (2 * c) := by
  have hi0 : Integrable (fun t : ℝ ↦ Real.exp (-c * t ^ 2)) volume :=
    integrable_exp_neg_mul_sq hc
  have hi1 : Integrable (fun t : ℝ ↦ t * Real.exp (-c * t ^ 2)) volume :=
    (integrable_rpow_mul_exp_neg_mul_sq hc (by norm_num : (-1 : ℝ) < 1)).congr
      (Eventually.of_forall fun t ↦ by dsimp only; rw [Real.rpow_one])
  have hi2 : Integrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-c * t ^ 2)) volume :=
    (integrable_rpow_mul_exp_neg_mul_sq hc (by norm_num : (-1 : ℝ) < 2)).congr
      (Eventually.of_forall fun t ↦ by dsimp only; rw [Real.rpow_two])
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t * Real.exp (-c * t ^ 2))
      (Real.exp (-c * x ^ 2) - 2 * c * (x ^ 2 * Real.exp (-c * x ^ 2))) x := fun x ↦ by
    have hpoly : HasDerivAt (fun t : ℝ ↦ -c * t ^ 2) (-2 * c * x) x := by
      refine ((hasDerivAt_pow 2 x).const_mul (-c)).congr_deriv ?_
      ring
    refine ((hasDerivAt_id x).mul hpoly.exp).congr_deriv ?_
    simp only [id_eq, one_mul]
    ring
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hderiv
    (hi0.sub (hi2.const_mul (2 * c))) hi1
  rw [integral_sub hi0 (hi2.const_mul (2 * c)), integral_const_mul, integral_gaussian c] at hzero
  have heq : 2 * c * ∫ t : ℝ, t ^ 2 * Real.exp (-c * t ^ 2) = Real.sqrt (Real.pi / c) := by
    linarith
  rw [eq_div_iff (by positivity : 2 * c ≠ 0), mul_comm _ (2 * c)]
  exact heq

/-- Second moment of `t ↦ Real.exp (-2 * cₚ * t ^ 2)` for `0 < cₚ`. -/
theorem gaussian_integral_sq_weighted (cₚ : ℝ) (hcₚ : 0 < cₚ) :
    ∫ t : ℝ, t ^ 2 * Real.exp (-2 * cₚ * t ^ 2) =
      Real.sqrt (Real.pi / (2 * cₚ)) / (4 * cₚ) := by
  have hpt : (fun t : ℝ ↦ t ^ 2 * Real.exp (-2 * cₚ * t ^ 2)) =
      fun t : ℝ ↦ t ^ 2 * Real.exp (-(2 * cₚ) * t ^ 2) := funext fun t ↦ by ring_nf
  rw [hpt, integral_sq_mul_exp_neg_mul_sq (by positivity : 0 < 2 * cₚ),
    show 2 * (2 * cₚ) = 4 * cₚ by ring]

/-- Fourth moment of the unit squared Gaussian: `∫ t : ℝ, t ^ 4 * Real.exp (-2 * t ^ 2)`. -/
theorem gaussian_integral_pow4 :
    ∫ t : ℝ, t ^ 4 * Real.exp (-2 * t ^ 2) = 3 / 16 * Real.sqrt (Real.pi / 2) := by
  have hi2 : Integrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-2 * t ^ 2)) volume :=
    (integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (-1 : ℝ) < 2)).congr (Eventually.of_forall fun t ↦ by
      dsimp only; rw [Real.rpow_two])
  have hi3 : Integrable (fun t : ℝ ↦ t ^ 3 * Real.exp (-2 * t ^ 2)) volume :=
    (integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (-1 : ℝ) < 3)).congr (Eventually.of_forall fun t ↦ by
      dsimp only; norm_cast)
  have hi4 : Integrable (fun t : ℝ ↦ t ^ 4 * Real.exp (-2 * t ^ 2)) volume :=
    (integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (-1 : ℝ) < 4)).congr (Eventually.of_forall fun t ↦ by
      dsimp only; norm_cast)
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 3 * Real.exp (-2 * t ^ 2))
      (3 * (x ^ 2 * Real.exp (-2 * x ^ 2)) - 4 * (x ^ 4 * Real.exp (-2 * x ^ 2))) x := fun x ↦ by
    have hpoly : HasDerivAt (fun t : ℝ ↦ -2 * t ^ 2) (-4 * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul (-2) using 1
      ring
    convert (hasDerivAt_pow 3 x).mul hpoly.exp using 1
    ring
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hderiv
    ((hi2.const_mul 3).sub (hi4.const_mul 4)) hi3
  rw [integral_sub (hi2.const_mul 3) (hi4.const_mul 4), integral_const_mul,
    integral_const_mul,
    show ∫ t : ℝ, t ^ 2 * Real.exp (-2 * t ^ 2) = Real.sqrt (Real.pi / 2) / 4 by
      simpa using gaussian_integral_sq_weighted 1 zero_lt_one] at hzero
  linarith

/-- Second-derivative $L^2$ energy of `t ↦ (Real.exp (-t ^ 2) : ℂ)`. -/
theorem gaussian_integral_deriv2_norm_sq :
    ∫ t : ℝ, ‖iteratedDeriv 2 (fun x : ℝ ↦ ((Real.exp (-x ^ 2) : ℝ) : ℂ)) t‖ ^ 2 =
      3 * Real.sqrt (Real.pi / 2) := by
  have hi4 : Integrable (fun t : ℝ ↦ t ^ 4 * Real.exp (-2 * t ^ 2)) volume :=
    (integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (-1 : ℝ) < 4)).congr (Eventually.of_forall fun t ↦ by
      dsimp only; norm_cast)
  have hi2 : Integrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-2 * t ^ 2)) volume :=
    (integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (-1 : ℝ) < 2)).congr (Eventually.of_forall fun t ↦ by
      dsimp only; rw [Real.rpow_two])
  have hi0 : Integrable (fun t : ℝ ↦ Real.exp (-2 * t ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)
  have hpt :
      (fun t : ℝ ↦ ‖iteratedDeriv 2 (fun x : ℝ ↦ ((Real.exp (-x ^ 2) : ℝ) : ℂ)) t‖ ^ 2) =
        fun t : ℝ ↦
          (16 * (t ^ 4 * Real.exp (-2 * t ^ 2)) - 16 * (t ^ 2 * Real.exp (-2 * t ^ 2))) +
            4 * Real.exp (-2 * t ^ 2) := by
    ext t
    rw [gaussian_deriv2_complex, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
      ← Real.exp_nat_mul]
    ring_nf
  rw [hpt,
    integral_add
      (f := fun t : ℝ ↦
        16 * (t ^ 4 * Real.exp (-2 * t ^ 2)) - 16 * (t ^ 2 * Real.exp (-2 * t ^ 2)))
      (g := fun t : ℝ ↦ 4 * Real.exp (-2 * t ^ 2))
      ((hi4.const_mul 16).sub (hi2.const_mul 16)) (hi0.const_mul 4),
    integral_sub
      (f := fun t : ℝ ↦ 16 * (t ^ 4 * Real.exp (-2 * t ^ 2)))
      (g := fun t : ℝ ↦ 16 * (t ^ 2 * Real.exp (-2 * t ^ 2)))
      (hi4.const_mul 16) (hi2.const_mul 16),
    integral_const_mul, integral_const_mul, integral_const_mul, gaussian_integral_pow4,
    show ∫ t : ℝ, t ^ 2 * Real.exp (-2 * t ^ 2) = Real.sqrt (Real.pi / 2) / 4 by
      simpa using gaussian_integral_sq_weighted 1 zero_lt_one,
    integral_gaussian 2]
  ring

private lemma exp_neg_mul_sq_sub_eq {c : ℝ} (hc : 0 < c) (α t : ℝ) :
    Real.exp (-c * t ^ 2 - 2 * α * t) =
      Real.exp (α ^ 2 / c) * Real.exp (-c * (t + α / c) ^ 2) := by
  rw [← Real.exp_add]
  congr 1
  field_simp [hc.ne']
  ring

/-- Zeroth moment of an exponentially shifted real Gaussian for `c > 0`:
`∫ t : ℝ, Real.exp (-c * t ^ 2 - 2 * α * t) = Real.sqrt (Real.pi / c) * Real.exp (α ^ 2 / c)`.
-/
theorem integral_exp_neg_mul_sq_sub {c : ℝ} (hc : 0 < c) (α : ℝ) :
    ∫ t : ℝ, Real.exp (-c * t ^ 2 - 2 * α * t) =
      Real.sqrt (Real.pi / c) * Real.exp (α ^ 2 / c) := by
  simp_rw [exp_neg_mul_sq_sub_eq hc α]
  rw [integral_const_mul, integral_add_right_eq_self (fun s : ℝ ↦ Real.exp (-c * s ^ 2)) (α / c),
    integral_gaussian c, mul_comm]

/-- First moment of an exponentially shifted real Gaussian for `c > 0`:
`∫ t : ℝ, t * Real.exp (-c * t ^ 2 - 2 * α * t)` equals
`-(α / c) * Real.sqrt (Real.pi / c) * Real.exp (α ^ 2 / c)`. -/
theorem integral_mul_exp_neg_mul_sq_sub {c : ℝ} (hc : 0 < c) (α : ℝ) :
    ∫ t : ℝ, t * Real.exp (-c * t ^ 2 - 2 * α * t) =
      -(α / c) * Real.sqrt (Real.pi / c) * Real.exp (α ^ 2 / c) := by
  let f1 : ℝ → ℝ := fun t ↦ Real.exp (α ^ 2 / c) * ((t + α / c) * Real.exp (-c * (t + α / c) ^ 2))
  let f2 : ℝ → ℝ := fun t ↦ (α / c) * Real.exp (α ^ 2 / c) * Real.exp (-c * (t + α / c) ^ 2)
  have hi1 : Integrable (fun s : ℝ ↦ s * Real.exp (-c * s ^ 2)) volume :=
    (integrable_rpow_mul_exp_neg_mul_sq hc (by norm_num : (-1 : ℝ) < 1)).congr
      (Eventually.of_forall fun t ↦ by dsimp only; rw [Real.rpow_one])
  have h1 : Integrable f1 volume := (hi1.comp_add_right (α / c)).const_mul _
  have h2 : Integrable f2 volume :=
    ((integrable_exp_neg_mul_sq hc).comp_add_right (α / c)).const_mul _
  have hint : ∀ t : ℝ, t * Real.exp (-c * t ^ 2 - 2 * α * t) = f1 t - f2 t := fun t ↦ by
    dsimp only [f1, f2]
    rw [exp_neg_mul_sq_sub_eq hc α t]
    ring
  simp_rw [hint]
  rw [integral_sub h1 h2]
  dsimp only [f1, f2]
  rw [integral_const_mul, integral_const_mul,
    integral_add_right_eq_self (fun s : ℝ ↦ s * Real.exp (-c * s ^ 2)) (α / c),
    integral_add_right_eq_self (fun s : ℝ ↦ Real.exp (-c * s ^ 2)) (α / c),
    integral_mul_exp_neg_mul_sq c, integral_gaussian c]
  ring

/-- Second moment of an exponentially shifted real Gaussian for `c > 0`:
`∫ t : ℝ, t ^ 2 * Real.exp (-c * t ^ 2 - 2 * α * t)` equals
`Real.sqrt (Real.pi / c) * Real.exp (α ^ 2 / c) * (1 / (2 * c) + α ^ 2 / c ^ 2)`. -/
theorem integral_sq_mul_exp_neg_mul_sq_sub {c : ℝ} (hc : 0 < c) (α : ℝ) :
    ∫ t : ℝ, t ^ 2 * Real.exp (-c * t ^ 2 - 2 * α * t) =
      Real.sqrt (Real.pi / c) * Real.exp (α ^ 2 / c) * (1 / (2 * c) + α ^ 2 / c ^ 2) := by
  let f1 : ℝ → ℝ := fun t ↦
    Real.exp (α ^ 2 / c) * ((t + α / c) ^ 2 * Real.exp (-c * (t + α / c) ^ 2))
  let f2 : ℝ → ℝ := fun t ↦
    2 * (α / c) * Real.exp (α ^ 2 / c) * ((t + α / c) * Real.exp (-c * (t + α / c) ^ 2))
  let f3 : ℝ → ℝ := fun t ↦
    (α / c) ^ 2 * Real.exp (α ^ 2 / c) * Real.exp (-c * (t + α / c) ^ 2)
  have hi2 : Integrable (fun s : ℝ ↦ s ^ 2 * Real.exp (-c * s ^ 2)) volume :=
    (integrable_rpow_mul_exp_neg_mul_sq hc (by norm_num : (-1 : ℝ) < 2)).congr
      (Eventually.of_forall fun t ↦ by dsimp only; rw [Real.rpow_two])
  have hi1 : Integrable (fun s : ℝ ↦ s * Real.exp (-c * s ^ 2)) volume :=
    (integrable_rpow_mul_exp_neg_mul_sq hc (by norm_num : (-1 : ℝ) < 1)).congr
      (Eventually.of_forall fun t ↦ by dsimp only; rw [Real.rpow_one])
  have h1 : Integrable f1 volume := (hi2.comp_add_right (α / c)).const_mul _
  have h2 : Integrable f2 volume := (hi1.comp_add_right (α / c)).const_mul _
  have h3 : Integrable f3 volume :=
    ((integrable_exp_neg_mul_sq hc).comp_add_right (α / c)).const_mul _
  have h12 : Integrable (fun t : ℝ ↦ f1 t - f2 t) volume := h1.sub h2
  have hint : ∀ t : ℝ, t ^ 2 * Real.exp (-c * t ^ 2 - 2 * α * t) = (f1 t - f2 t) + f3 t :=
    fun t ↦ by
      dsimp only [f1, f2, f3]
      rw [exp_neg_mul_sq_sub_eq hc α t]
      ring
  simp_rw [hint]
  rw [integral_add h12 h3, integral_sub h1 h2]
  dsimp only [f1, f2, f3]
  rw [integral_const_mul, integral_const_mul, integral_const_mul,
    integral_add_right_eq_self (fun s : ℝ ↦ s ^ 2 * Real.exp (-c * s ^ 2)) (α / c),
    integral_add_right_eq_self (fun s : ℝ ↦ s * Real.exp (-c * s ^ 2)) (α / c),
    integral_add_right_eq_self (fun s : ℝ ↦ Real.exp (-c * s ^ 2)) (α / c),
    integral_sq_mul_exp_neg_mul_sq hc, integral_mul_exp_neg_mul_sq c, integral_gaussian c]
  ring

/-- Helper deriving integrability of `iteratedDeriv (p - 2 * l) (ω * (· - tₘ) ^ p) * ‖h^(l)‖^2`
from the Lagrange diagonal and cross integrability hypotheses `hdiag` and `hcross`. -/
theorem integrable_weighted_deriv_norm_sq_modulate {ω : ℝ → ℝ} {p l : ℕ} (hlp : l ≤ p / 2)
    (tₘ ξₘ : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ p f)
    (hdiag : ∀ q ≤ p / 2, ∀ n ≤ q, Integrable (fun t : ℝ ↦
      iteratedDeriv (p - 2 * q) (weightedPower ω p tₘ) t * ‖iteratedDeriv n f t‖ ^ 2) volume)
    (hcross : ∀ q ≤ p / 2, ∀ i ≤ q, ∀ z ∈ Finset.Ioo i (q + 1), Integrable (fun t : ℝ ↦
      iteratedDeriv (p - 2 * q) (weightedPower ω p tₘ) t *
        (((-1 : ℂ) ^ ((q : ℂ) - ((i : ℂ) + (z : ℂ)) / 2) *
          iteratedDeriv i f t * starRingEnd ℂ (iteratedDeriv z f t)).re)) volume) :
    Integrable (fun t : ℝ ↦
      iteratedDeriv (p - 2 * l) (fun s : ℝ ↦ ω s * (s - tₘ) ^ p) t *
        ‖iteratedDeriv l (fun s : ℝ ↦
          Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s) t‖ ^ 2)
      volume := by
  have h2lp : 2 * l ≤ p := by
    rw [mul_comm]
    exact Nat.mul_le_of_le_div 2 l p hlp
  have hfl : ContDiff ℝ l f := hf.of_le (Nat.cast_le.mpr (by omega))
  have hwp_eq : (fun s : ℝ ↦ ω s * (s - tₘ) ^ p) = weightedPower ω p tₘ :=
    funext fun s ↦ by rw [weightedPower_def, mul_comm]
  rw [hwp_eq]
  let W : ℝ → ℝ := fun t ↦ iteratedDeriv (p - 2 * l) (weightedPower ω p tₘ) t
  have hpt : (fun t : ℝ ↦ W t * ‖iteratedDeriv l (fun s : ℝ ↦
        Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s) t‖ ^ 2) = fun t ↦
      (∑ n ∈ Finset.range (l + 1),
        lagrangeDiagCoeff l n (2 * Real.pi * ξₘ) * (W t * ‖iteratedDeriv n f t‖ ^ 2)) +
      2 * ∑ i ∈ Finset.range (l + 1), ∑ z ∈ Finset.Ioo i (l + 1),
        lagrangeCrossCoeff l i z (2 * Real.pi * ξₘ) * (W t *
          (((-1 : ℂ) ^ ((l : ℂ) - ((i : ℂ) + (z : ℂ)) / 2) *
            iteratedDeriv i f t * starRingEnd ℂ (iteratedDeriv z f t)).re)) := funext fun t ↦ by
    rw [identity2_lagrange f ξₘ l hfl t, mul_add, Finset.mul_sum, mul_left_comm (W t) 2,
      Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun n _ ↦ by ring
    · congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ by ring
  change Integrable (fun t : ℝ ↦ W t * ‖iteratedDeriv l (fun s : ℝ ↦
    Complex.exp (-((2 * Real.pi * ξₘ * s : ℝ) : ℂ) * Complex.I) * f s) t‖ ^ 2) volume
  rw [hpt]
  refine Integrable.add
    (integrable_finset_sum_local _ _ fun n hn ↦
      (hdiag l hlp n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))).const_mul _)
    (Integrable.const_mul (integrable_finset_sum_local _ _ fun i hi ↦
      integrable_finset_sum_local _ _ fun z hz ↦
        (hcross l hlp i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) z hz).const_mul _) 2)

/-- Smoothness preservation for frequency-modulated signals `s ↦ exp(-i γ s) * g s`. -/
theorem contDiff_modulate_real (γ : ℝ) {g : ℝ → ℂ} {p : ℕ} (hg : ContDiff ℝ p g) :
    ContDiff ℝ p (fun s : ℝ ↦ Complex.exp (-((γ * s : ℝ) : ℂ) * Complex.I) * g s) := by
  have hlin : ContDiff ℝ p (fun s : ℝ ↦ -((γ * s : ℝ) : ℂ) * Complex.I) :=
    (((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).neg).mul contDiff_const)
  exact (Complex.contDiff_exp.comp hlin).mul hg

private lemma iteratedDeriv_cexp_const_mul_local (c : ℂ) (m : ℕ) (t : ℝ) :
    iteratedDeriv m (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) t =
      c ^ m * Complex.exp (c * (t : ℂ)) := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ,
      show iteratedDeriv m (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) =
        fun s : ℝ ↦ c ^ m * Complex.exp (c * (s : ℂ)) from funext ih]
    have hlin : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) (c * 1) t :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).const_mul c
    rw [mul_one] at hlin
    rw [(hlin.cexp.const_mul (c ^ m)).deriv, pow_succ]
    ring

private lemma sq_sum_range_le_local {k : ℕ} (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range (k + 1), f j) ^ 2 ≤
      ((k + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (k + 1), f j ^ 2 := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range (k + 1)) (fun _ ↦ (1 : ℝ))
    (fun j ↦ |f j|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    sq_abs] at h
  have habs : (∑ j ∈ Finset.range (k + 1), f j) ^ 2 ≤
      (∑ j ∈ Finset.range (k + 1), |f j|) ^ 2 := by
    rw [← sq_abs (∑ j ∈ Finset.range (k + 1), f j)]
    exact pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) 2
  have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) h 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
  exact habs.trans hsq

/-- $L^2(\mathbb{R})$ membership of iterated derivatives of modulated signals
`s ↦ exp(-i γ s) * g s`. -/
theorem memLp_iteratedDeriv_modulate_real (γ : ℝ) {g : ℝ → ℂ} {p : ℕ} (hg_cd : ContDiff ℝ p g)
    (hg_memLp : ∀ k ≤ p, MemLp (iteratedDeriv k g) 2 volume) (k : ℕ) (hk : k ≤ p) :
    MemLp (iteratedDeriv k
      (fun s : ℝ ↦ Complex.exp (-((γ * s : ℝ) : ℂ) * Complex.I) * g s)) 2 volume := by
  have hmod_cd := contDiff_modulate_real γ hg_cd
  have hcont : Continuous (iteratedDeriv k
      (fun s : ℝ ↦ Complex.exp (-((γ * s : ℝ) : ℂ) * Complex.I) * g s)) :=
    hmod_cd.continuous_iteratedDeriv k (Nat.cast_le.mpr hk)
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_
  let c : ℂ := -((γ : ℂ) * Complex.I)
  have hfun : (fun s : ℝ ↦ Complex.exp (-((γ * s : ℝ) : ℂ) * Complex.I) * g s) =
      (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) * g := by
    ext s; simp only [Pi.mul_apply, c]; congr 2; push_cast; ring
  have hcexp : ContDiff ℝ k (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) :=
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hnorm_c : ‖c‖ = |γ| := by
    rw [show c = ((-γ : ℝ) : ℂ) * Complex.I from by simp only [c]; push_cast; ring,
      norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_neg]
  have hpt_le : ∀ t : ℝ, ‖iteratedDeriv k
      (fun s : ℝ ↦ Complex.exp (-((γ * s : ℝ) : ℂ) * Complex.I) * g s) t‖ ^ 2 ≤
      ((k + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℝ) ^ 2 * γ ^ (2 * (k - j)) * ‖iteratedDeriv j g t‖ ^ 2 := by
    intro t
    have hgk : ContDiff ℝ k g := hg_cd.of_le (Nat.cast_le.mpr hk)
    have hderiv_eq :
        iteratedDeriv k
            (fun s : ℝ ↦ Complex.exp (-((γ * s : ℝ) : ℂ) * Complex.I) * g s) t =
          Complex.exp (-((γ * t : ℝ) : ℂ) * Complex.I) *
            ∑ j ∈ Finset.range (k + 1),
              (Nat.choose k j : ℂ) * c ^ (k - j) * iteratedDeriv j g t := by
      rw [hfun, iteratedDeriv_mul hcexp.contDiffAt hgk.contDiffAt, ← Finset.sum_range_reflect,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [iteratedDeriv_cexp_const_mul_local, show k + 1 - 1 - j = k - j from by omega,
        Nat.choose_symm hjk, Nat.sub_sub_self hjk,
        show c * (t : ℂ) = (-((γ * t : ℝ) : ℂ)) * Complex.I from by simp only [c]; push_cast; ring]
      ring
    have hpt :
        ‖iteratedDeriv k
            (fun s : ℝ ↦ Complex.exp (-((γ * s : ℝ) : ℂ) * Complex.I) * g s) t‖ ≤
          ∑ j ∈ Finset.range (k + 1),
            (Nat.choose k j : ℝ) * |γ| ^ (k - j) * ‖iteratedDeriv j g t‖ := by
      rw [hderiv_eq, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, hnorm_c]
    refine ((pow_le_pow_left₀ (norm_nonneg _) hpt 2).trans
      (sq_sum_range_le_local (k := k)
        (fun j ↦ (Nat.choose k j : ℝ) * |γ| ^ (k - j) * ‖iteratedDeriv j g t‖))).trans_eq ?_
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm (k - j) 2, pow_mul, sq_abs, ← pow_mul]
  have hdom : Integrable
      (fun t : ℝ ↦ ((k + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℝ) ^ 2 * γ ^ (2 * (k - j)) * ‖iteratedDeriv j g t‖ ^ 2) volume :=
    Integrable.const_mul
      (integrable_finset_sum_local (Finset.range (k + 1)) _ fun j hj ↦
        ((hg_memLp j ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hk)).integrable_norm_pow
          two_ne_zero).const_mul _) _
  exact hdom.mono' ((hcont.norm.pow 2).aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpt_le t)

end FourierUncertainty

end Papers.arxiv_2507_00010

end
