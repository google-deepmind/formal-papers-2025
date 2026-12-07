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

public import Papers.arxiv_2507_00010.FourierUncertainty

import PaperLib.Analysis.Fourier.BochnerPlancherel
import PaperLib.Analysis.Fourier.Uncertainty.HeisenbergL2
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# OLCT Plancherel–Parseval–Rayleigh Identity and $2p$-Order HPW Uncertainty Principle

This module formalizes Subsections 3.1–3.2 and Appendix A of Jia-Yin Peng and Bing-Zhao Li, *"The
$2p$ order Heisenberg–Pauli–Weyl uncertainty principles related to the offset linear canonical
transform"*, `arXiv:2507.00010v2`:

1. **Chirp modulation and OLCT PPR identity** (Subsection 3.1, Theorem 3.1 `\label{thm3.1}`,
   `\eqref{14}`): `olctChirp`, `olctModChirp`, `olctShiftFreq`, `olctChirpSchwartz`,
   `olct_ppr_identity`, and `olct_schwartz_ppr_identity`.
2. **$2p$-order HPW uncertainty principle in the OLCT domain** (Subsection 3.2, Theorem 3.2
   `\label{thm3.2}`, `\eqref{17}`, and Appendix A `\eqref{21}`–`\eqref{80}`):
   `olct_schwartz_hpw_2p`, `olct_shw_2p_sq_le`, and `olct_hpw_2p`.
3. **First-order specializations and Fourier reduction** (Corollaries 1–3,
   `\eqref{70}`, `\eqref{72}`, `\eqref{86}`): `olct_hpw_order_one`,
   `olct_schwartz_hpw_order_one`, `olct_hpw_order_one_equality`,
   `olct_schwartz_hpw_order_one_equality`, `olct_heisenberg_order_one`,
   `olct_heisenberg_order_one_unit`, `olct_schwartz_heisenberg_order_one`,
   `olct_hpw_2p_fourier_reduction_eq`, `olct_hpw_2p_fourier_reduction`, and
   `olct_schwartz_hpw_2p_fourier_reduction`.

## Main declarations

* `Papers.arxiv_2507_00010.olctChirp`, `Papers.arxiv_2507_00010.olctChirp_def`,
  `Papers.arxiv_2507_00010.olctModChirp`, `Papers.arxiv_2507_00010.olctModChirp_def`,
  `Papers.arxiv_2507_00010.olctShiftFreq`, `Papers.arxiv_2507_00010.olctShiftFreq_def`,
  `Papers.arxiv_2507_00010.olctChirpSchwartz`: chirp-demodulated signal
  $g(t) = e^{i(a/(2b))t^2} f(t)$, frequency-modulated chirp signal $g_\beta(t)$, and shifted
  frequency center $\sigma_m = (\xi_m - \tau)/(2\pi b)$.
* `Papers.arxiv_2507_00010.olct_ppr_identity`,
  `Papers.arxiv_2507_00010.olct_schwartz_ppr_identity`: OLCT Plancherel–Parseval–Rayleigh
  identity (`\eqref{14}`).
* `Papers.arxiv_2507_00010.olct_hpw_2p`, `Papers.arxiv_2507_00010.olct_schwartz_hpw_2p`:
  $2p$-order HPW uncertainty principle in the OLCT domain (`\eqref{17}`).
* `Papers.arxiv_2507_00010.olct_hpw_order_one`,
  `Papers.arxiv_2507_00010.olct_schwartz_hpw_order_one`,
  `Papers.arxiv_2507_00010.olct_hpw_order_one_equality`,
  `Papers.arxiv_2507_00010.olct_schwartz_hpw_order_one_equality`,
  `Papers.arxiv_2507_00010.olct_heisenberg_order_one`,
  `Papers.arxiv_2507_00010.olct_heisenberg_order_one_unit`,
  `Papers.arxiv_2507_00010.olct_schwartz_heisenberg_order_one`,
  `Papers.arxiv_2507_00010.olct_hpw_2p_fourier_reduction_eq`,
  `Papers.arxiv_2507_00010.olct_hpw_2p_fourier_reduction`,
  `Papers.arxiv_2507_00010.olct_schwartz_hpw_2p_fourier_reduction`: first-order weighted and
  unweighted OLCT Heisenberg inequalities, `↔` equality characterization, and reduction of
  Theorem 3.2 to the Fourier HPW bound `\eqref{2.2.1}`.

## Source correspondence

* Section 3.1 (`\label{thm3.1}`, `\eqref{14}`): `olct_ppr_identity`, `olct_schwartz_ppr_identity`.
* Section 3.2 (`\label{thm3.2}`, `\eqref{53}`, `\eqref{17}`) and Appendix A
  (`\eqref{21}`–`\eqref{80}`): `olct_hpw_2p`, `olct_schwartz_hpw_2p`.
* Corollaries 1–3 (`\label{co1}`, `\eqref{70}`, `\eqref{72}`, `\eqref{86}`):
  `olct_hpw_order_one`, `olct_schwartz_hpw_order_one`, `olct_hpw_order_one_equality`,
  `olct_schwartz_hpw_order_one_equality`, `olct_heisenberg_order_one`,
  `olct_heisenberg_order_one_unit`, `olct_schwartz_heisenberg_order_one`,
  `olct_hpw_2p_fourier_reduction_eq`, `olct_hpw_2p_fourier_reduction`,
  `olct_schwartz_hpw_2p_fourier_reduction`.

## Formalization Notes

* Counterexamples documenting the chirp-modulation requirement in Theorem 3.2 (`\eqref{17}`), the
  derivative order $p$ vs $2p$ in the Remark after Theorem 3.2 (`line 427`), and the repaired
  Corollary 1 statements (`\eqref{70}` $\sqrt{E_{1,f}}$ vs $|E_{1,f}|$; `\eqref{72}` spatial offset
  $-\tau$, $c_0 \in \mathbb{C}$, and $\omega = 1$) are formalized in
  `Papers.arxiv_2507_00010.ErrataCounterexamples`.
-/

public section

noncomputable section

open Filter MeasureTheory SchwartzMap
open scoped ENNReal FourierTransform InnerProductSpace MatrixGroups RealInnerProductSpace Real
  Topology

namespace Papers.arxiv_2507_00010

/-! ### Section 3.1: Chirp Modulation and the OLCT PPR Identity -/

section OlctPpr

/-- Chirp-modulated signal $g(t) = e^{i (a / (2b)) t^2} f(t)$ (`\eqref{392}`). -/
@[expose]
def olctChirp (M : SL(2, ℝ)) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  Complex.exp ((M 0 0 / (2 * M 0 1) * t ^ 2 : ℝ) * Complex.I) * f t

/-- Definitional unfolding of `olctChirp`. -/
@[simp, grind =]
theorem olctChirp_def (M : SL(2, ℝ)) (f : ℝ → ℂ) (t : ℝ) :
    olctChirp M f t = Complex.exp ((M 0 0 / (2 * M 0 1) * t ^ 2 : ℝ) * Complex.I) * f t :=
  rfl

/-- Frequency-modulated chirp signal
$g_\beta(t) = e^{-i ((\xi_m - \tau)/b) t} e^{i (a/(2b)) t^2} f(t)$ (`\eqref{14}`). -/
@[expose]
def olctModChirp (M : SL(2, ℝ)) (τ ξₘ : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-((ξₘ - τ) / M 0 1 * t : ℝ) * Complex.I) * olctChirp M f t

/-- Definitional unfolding of `olctModChirp`. -/
@[simp, grind =]
theorem olctModChirp_def (M : SL(2, ℝ)) (τ ξₘ : ℝ) (f : ℝ → ℂ) (t : ℝ) :
    olctModChirp M τ ξₘ f t =
      Complex.exp (-((ξₘ - τ) / M 0 1 * t : ℝ) * Complex.I) * olctChirp M f t :=
  rfl

/-- Shifted frequency center $\sigma_m = (\xi_m - \tau) / (2\pi b)$ (`\eqref{382}`). -/
@[expose]
def olctShiftFreq (M : SL(2, ℝ)) (τ ξₘ : ℝ) : ℝ :=
  (ξₘ - τ) / (2 * Real.pi * M 0 1)

/-- Definitional unfolding of `olctShiftFreq`. -/
@[simp, grind =]
theorem olctShiftFreq_def (M : SL(2, ℝ)) (τ ξₘ : ℝ) :
    olctShiftFreq M τ ξₘ = (ξₘ - τ) / (2 * Real.pi * M 0 1) :=
  rfl

/-- Pointwise norm-squared invariance `‖olctChirp M f t‖ ^ 2 = ‖f t‖ ^ 2`. -/
theorem norm_sq_olctChirp (M : SL(2, ℝ)) (f : ℝ → ℂ) (t : ℝ) :
    ‖olctChirp M f t‖ ^ 2 = ‖f t‖ ^ 2 := by
  rw [olctChirp_def, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Pointwise norm-squared invariance `‖olctModChirp M τ ξₘ f t‖ ^ 2 = ‖f t‖ ^ 2`. -/
theorem norm_sq_olctModChirp (M : SL(2, ℝ)) (τ ξₘ : ℝ) (f : ℝ → ℂ) (t : ℝ) :
    ‖olctModChirp M τ ξₘ f t‖ ^ 2 = ‖f t‖ ^ 2 := by
  rw [olctModChirp_def, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul,
    norm_sq_olctChirp]

/-- Relation `olctModChirp M τ ξₘ f t = exp(-2π i (olctShiftFreq M τ ξₘ) t) * olctChirp M f t`.
-/
theorem olctModChirp_eq_fourierMod (M : SL(2, ℝ)) (τ ξₘ : ℝ) (f : ℝ → ℂ) (t : ℝ) :
    olctModChirp M τ ξₘ f t =
      Complex.exp (-((2 * Real.pi * olctShiftFreq M τ ξₘ * t : ℝ) : ℂ) * Complex.I) *
        olctChirp M f t := by
  rw [olctModChirp_def, olctShiftFreq_def]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  congr 2
  congr 1
  congr 1
  field_simp [hpi]

/-- Schwartz-space chirp modulation `chirpMulCLE (M 0 0 / M 0 1) f`. -/
@[expose]
def olctChirpSchwartz (M : SL(2, ℝ)) (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  chirpMulCLE (M 0 0 / M 0 1) f

/-- Definitional unfolding of `olctChirpSchwartz`. -/
@[simp, grind =]
theorem olctChirpSchwartz_def (M : SL(2, ℝ)) (f : 𝓢(ℝ, ℂ)) :
    olctChirpSchwartz M f = chirpMulCLE (M 0 0 / M 0 1) f :=
  rfl

/-- Coercion of `olctChirpSchwartz M f` to `ℝ → ℂ` equals `olctChirp M f`. -/
theorem olctChirpSchwartz_coe (M : SL(2, ℝ)) (f : 𝓢(ℝ, ℂ)) :
    (olctChirpSchwartz M f : ℝ → ℂ) = olctChirp M f := by
  ext t
  rw [olctChirpSchwartz_def, chirpMulCLE_apply, olctChirp_def]
  congr 2
  congr 1
  push_cast
  ring

/-- **Theorem 3.1** (`\label{thm3.1}`, `\eqref{14}`): Plancherel–Parseval–Rayleigh (PPR) identity
in the OLCT domain for $f \in L^1(\mathbb{R})$ when `M 0 1 ≠ 0` and $g_\beta \in C^p$ with
derivatives through order $p$ in $L^2(\mathbb{R})$:
$$\int_{\mathbb{R}} (\xi - \xi_m)^{2p} \|O_f^J(\xi)\|^2\,\mathrm{d}\xi =
b^{2p} \int_{\mathbb{R}} \|g_\beta^{(p)}(t)\|^2\,\mathrm{d}t.$$ -/
theorem olct_ppr_identity {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (τ η ξₘ : ℝ) (p : ℕ)
    {f : ℝ → ℂ} (hf₁ : Integrable f volume)
    (hcd : ContDiff ℝ p (olctModChirp M τ ξₘ f))
    (hder : ∀ k ≤ p, MemLp (iteratedDeriv k (olctModChirp M τ ξₘ f)) 2 volume) :
    ∫ ξ : ℝ, (ξ - ξₘ) ^ (2 * p) * ‖olct M τ η f ξ‖ ^ 2 =
      (M 0 1) ^ (2 * p) * ∫ t : ℝ, ‖iteratedDeriv p (olctModChirp M τ ξₘ f) t‖ ^ 2 := by
  have hmod : olctModChirp M τ ξₘ f = fun s : ℝ ↦
      Complex.exp (-((ξₘ - τ) / M 0 1 * s : ℝ) * Complex.I) *
        Complex.exp ((M 0 0 / (2 * M 0 1) * s ^ 2 : ℝ) * Complex.I) * f s := by
    ext s
    rw [olctModChirp_def, olctChirp_def, mul_assoc]
  simp_rw [olct_eq_olct1D_of_ne_zero hb]
  rw [hmod] at hcd hder ⊢
  exact olct1D_ppr_identity hb τ η ξₘ p hf₁ hcd hder

/-- Schwartz-space specialization of Theorem 3.1 (`\label{thm3.1}`, `\eqref{14}`). -/
theorem olct_schwartz_ppr_identity {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (τ η ξₘ : ℝ) (p : ℕ)
    (f : 𝓢(ℝ, ℂ)) :
    ∫ ξ : ℝ, (ξ - ξₘ) ^ (2 * p) * ‖olct M τ η f ξ‖ ^ 2 =
      (M 0 1) ^ (2 * p) * ∫ t : ℝ, ‖iteratedDeriv p (olctModChirp M τ ξₘ f) t‖ ^ 2 := by
  have holct : ∀ ξ : ℝ, olct M τ η f ξ = olct1DSchwartz M τ η f ξ :=
    olct_schwartz_eq_olct1DSchwartz M τ η f
  have hmod : olctModChirp M τ ξₘ f = fun s : ℝ ↦
      Complex.exp (-((ξₘ - τ) / M 0 1 * s : ℝ) * Complex.I) *
        Complex.exp ((M 0 0 / (2 * M 0 1) * s ^ 2 : ℝ) * Complex.I) * f s := by
    ext s
    rw [olctModChirp_def, olctChirp_def, mul_assoc]
  simp_rw [holct, hmod]
  exact olct1DSchwartz_ppr_identity hb τ η f ξₘ p

end OlctPpr

/-! ### Section 3.2 and Appendix A: $2p$-Order HPW Uncertainty Principle of the OLCT -/

section OlctHpw

/-- **Theorem 3.2** (`\label{thm3.2}`, `\eqref{17}`, Appendix A `\eqref{21}`–`\eqref{80}`):
$2p$-order Heisenberg–Pauli–Weyl uncertainty principle in the OLCT domain for Schwartz signals
$f \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ and temperate-growth real weight $\omega$:
$$\left((\mu_{2p})_{\omega, |f|^2}\right)^{\frac{1}{2p}}
\left((\mu_{2p})_{|O_f^J|^2}\right)^{\frac{1}{2p}}
\ge \frac{|b|}{2^{1/p}} |E_{p, g}(\sigma_m)|^{1/p},$$
where $g = \mathrm{olctChirp}\,M\,f$ and $\sigma_m = (\xi_m - \tau)/(2\pi b)$. -/
theorem olct_schwartz_hpw_2p {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (τ η : ℝ) {p : ℕ} (hp : 1 ≤ p)
    {ω : ℝ → ℝ} (hω : Function.HasTemperateGrowth ω) (tₘ ξₘ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    (|M 0 1| / (2 : ℝ) ^ (1 / (p : ℝ))) *
        (|lagrangeHpwSeries ω p tₘ (olctShiftFreq M τ ξₘ) (olctChirp M f)|) ^ (1 / (p : ℝ)) ≤
      (weightedMoment2p ω p tₘ f) ^ (1 / (2 * (p : ℝ))) *
        (momentP (2 * p) ξₘ (olct M τ η f)) ^ (1 / (2 * (p : ℝ))) := by
  let gSch : 𝓢(ℝ, ℂ) := olctChirpSchwartz M f
  have hgSch_coe : (gSch : ℝ → ℂ) = olctChirp M f := olctChirpSchwartz_coe M f
  have hf_hpw := schwartz_fourier_hpw_2p hp hω tₘ (olctShiftFreq M τ ξₘ) gSch
  rw [hgSch_coe] at hf_hpw
  have hwt_eq : weightedMoment2p ω p tₘ (olctChirp M f) = weightedMoment2p ω p tₘ f := by
    simp only [weightedMoment2p_def, norm_sq_olctChirp]
  have hppr_fourier := schwartz_integral_sub_pow_mul_norm_fourier_sq p (olctShiftFreq M τ ξₘ) gSch
  rw [hgSch_coe] at hppr_fourier
  have hmod_eq : (fun s : ℝ ↦
      Complex.exp (-((2 * Real.pi * olctShiftFreq M τ ξₘ * s : ℝ) : ℂ) * Complex.I) *
        olctChirp M f s) = olctModChirp M τ ξₘ f :=
    funext fun s ↦ (olctModChirp_eq_fourierMod M τ ξₘ f s).symm
  rw [hmod_eq] at hppr_fourier
  have hfreq_eq :
      momentP (2 * p) ξₘ (olct M τ η f) =
        (2 * Real.pi * |M 0 1|) ^ (2 * p) *
          momentP (2 * p) (olctShiftFreq M τ ξₘ) (𝓕 (olctChirp M f)) := by
    rw [← moment2p_eq_momentP, olct_schwartz_ppr_identity hb τ η ξₘ p f, ← moment2p_eq_momentP,
      hppr_fourier]
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hpow_abs : |M 0 1| ^ (2 * p) = (M 0 1) ^ (2 * p) := by
      rw [pow_mul, sq_abs, ← pow_mul]
    rw [mul_pow, hpow_abs]
    field_simp [hpi]
  have hfmom_nn : 0 ≤ momentP (2 * p) (olctShiftFreq M τ ξₘ) (𝓕 (olctChirp M f)) := by
    rw [momentP_def]
    exact integral_nonneg fun ξ ↦ mul_nonneg (pow_nonneg (abs_nonneg _) _) (sq_nonneg _)
  have hfreq_rpow :
      (momentP (2 * p) ξₘ (olct M τ η f)) ^ (1 / (2 * (p : ℝ))) =
        (2 * Real.pi * |M 0 1|) *
          (momentP (2 * p) (olctShiftFreq M τ ξₘ) (𝓕 (olctChirp M f))) ^ (1 / (2 * (p : ℝ))) := by
    rw [hfreq_eq, Real.mul_rpow (by positivity) hfmom_nn,
      ← Real.rpow_natCast (2 * Real.pi * |M 0 1|) (2 * p), ← Real.rpow_mul (by positivity),
      Nat.cast_mul, Nat.cast_ofNat, mul_one_div_cancel (by positivity : (2 : ℝ) * p ≠ 0),
      Real.rpow_one]
  rw [hwt_eq] at hf_hpw
  rw [hfreq_rpow]
  have hdiv :
      (|lagrangeHpwSeries ω p tₘ (olctShiftFreq M τ ξₘ) (olctChirp M f)| / 2) ^ (1 / (p : ℝ)) =
        (|lagrangeHpwSeries ω p tₘ (olctShiftFreq M τ ξₘ) (olctChirp M f)|) ^ (1 / (p : ℝ)) /
          (2 : ℝ) ^ (1 / (p : ℝ)) :=
    Real.div_rpow (abs_nonneg _) (by norm_num) (1 / (p : ℝ))
  rw [hdiv] at hf_hpw
  calc (|M 0 1| / (2 : ℝ) ^ (1 / (p : ℝ))) *
          (|lagrangeHpwSeries ω p tₘ (olctShiftFreq M τ ξₘ) (olctChirp M f)|) ^ (1 / (p : ℝ))
      = |M 0 1| *
          ((|lagrangeHpwSeries ω p tₘ (olctShiftFreq M τ ξₘ) (olctChirp M f)|) ^ (1 / (p : ℝ)) /
            (2 : ℝ) ^ (1 / (p : ℝ))) := by ring
    _ ≤ |M 0 1| *
          (2 * Real.pi * (weightedMoment2p ω p tₘ f) ^ (1 / (2 * (p : ℝ))) *
            (momentP (2 * p) (olctShiftFreq M τ ξₘ)
              (𝓕 (olctChirp M f))) ^ (1 / (2 * (p : ℝ)))) :=
        mul_le_mul_of_nonneg_left hf_hpw (abs_nonneg _)
    _ = (weightedMoment2p ω p tₘ f) ^ (1 / (2 * (p : ℝ))) *
          ((2 * Real.pi * |M 0 1|) *
            (momentP (2 * p) (olctShiftFreq M τ ξₘ)
              (𝓕 (olctChirp M f))) ^ (1 / (2 * (p : ℝ)))) := by ring

/-- Core $C^p$ Gram-determinant inequality for the $2p$-order HPW and SHW uncertainty principles in
the OLCT domain (`\eqref{21}`–`\eqref{80}`, `\eqref{32}`–`\eqref{36}`): for any unit-norm
`h : ℝ → ℂ`,
$$\left(\frac{|b|^p}{2} \sqrt{E_{p, g}(\sigma_m)^2 + 4 A^2}\right)^2 \le
(\mu_{2p})_{\omega, |f|^2} \, (\mu_{2p})_{|O_f^J|^2}.$$ -/
theorem olct_shw_2p_sq_le {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (τ η : ℝ) {p : ℕ} (hp : 1 ≤ p)
    {ω : ℝ → ℝ} (hω : ContDiff ℝ p ω) (tₘ ξₘ : ℝ) {f : ℝ → ℂ} (hf₁ : Integrable f volume)
    (hwt_int : Integrable (fun t : ℝ ↦ ω t ^ 2 * (t - tₘ) ^ (2 * p) * ‖f t‖ ^ 2) volume)
    (hg_cd : ContDiff ℝ p (olctChirp M f))
    (hg_memLp : ∀ k ≤ p, MemLp (iteratedDeriv k (olctChirp M f)) 2 volume)
    (hg_ibp_int : ∀ l ≤ p / 2, Integrable (fun t : ℝ ↦
      weightedPower ω p tₘ t *
        iteratedDeriv (p - 2 * l) (fun s : ℝ ↦
          ‖iteratedDeriv l (olctModChirp M τ ξₘ f) s‖ ^ 2) t)
      volume)
    (hg_bdry : ∀ l ≤ p / 2, ∀ r < p - 2 * l,
      Tendsto (fun t : ℝ ↦
        iteratedDeriv r (weightedPower ω p tₘ) t *
          iteratedDeriv (p - 2 * l - 1 - r) (fun s : ℝ ↦
            ‖iteratedDeriv l (olctModChirp M τ ξₘ f) s‖ ^ 2) t) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦
        iteratedDeriv r (weightedPower ω p tₘ) t *
          iteratedDeriv (p - 2 * l - 1 - r) (fun s : ℝ ↦
            ‖iteratedDeriv l (olctModChirp M τ ξₘ f) s‖ ^ 2) t) atBot (𝓝 0))
    (hdiag : ∀ q ≤ p / 2, ∀ n ≤ q, Integrable (fun t : ℝ ↦
      iteratedDeriv (p - 2 * q) (weightedPower ω p tₘ) t *
        ‖iteratedDeriv n (olctChirp M f) t‖ ^ 2) volume)
    (hcross : ∀ q ≤ p / 2, ∀ i ≤ q, ∀ z ∈ Finset.Ioo i (q + 1), Integrable (fun t : ℝ ↦
      iteratedDeriv (p - 2 * q) (weightedPower ω p tₘ) t *
        (((-1 : ℂ) ^ ((q : ℂ) - ((i : ℂ) + (z : ℂ)) / 2) *
          iteratedDeriv i (olctChirp M f) t *
          starRingEnd ℂ (iteratedDeriv z (olctChirp M f) t)).re)) volume)
    {h : ℝ → ℂ} (hh : MemLp h 2 volume) (hh_unit : ∫ t : ℝ, ‖h t‖ ^ 2 = 1) :
    let u : ℝ → ℂ := fun t : ℝ ↦ ((ω t * (t - tₘ) ^ p : ℝ) : ℂ) * olctModChirp M τ ξₘ f t
    let v : ℝ → ℂ := fun t : ℝ ↦ iteratedDeriv p (olctModChirp M τ ξₘ f) t
    let A : ℝ := shwAuxShift u v h
    ((|M 0 1| ^ p / 2) *
        shwLowerBoundNorm (lagrangeHpwSeries ω p tₘ (olctShiftFreq M τ ξₘ) (olctChirp M f)) A) ^ 2 ≤
      weightedMoment2p ω p tₘ f * momentP (2 * p) ξₘ (olct M τ η f) := by
  intro u v A
  let g : ℝ → ℂ := olctChirp M f
  have hwp_eq : (fun s : ℝ ↦ ω s * (s - tₘ) ^ p) = weightedPower ω p tₘ :=
    funext fun s ↦ by rw [weightedPower_def, mul_comm]
  have hmod_fun : olctModChirp M τ ξₘ f = fun s : ℝ ↦
      Complex.exp (-((2 * Real.pi * olctShiftFreq M τ ξₘ * s : ℝ) : ℂ) * Complex.I) * g s :=
    funext fun s ↦ olctModChirp_eq_fourierMod M τ ξₘ f s
  have hmod_cd : ContDiff ℝ p (olctModChirp M τ ξₘ f) := by
    rw [hmod_fun]
    exact contDiff_modulate_real (2 * Real.pi * olctShiftFreq M τ ξₘ) hg_cd
  have hmod_memLp : ∀ k ≤ p, MemLp (iteratedDeriv k (olctModChirp M τ ξₘ f)) 2 volume := by
    intro k hk
    rw [hmod_fun]
    exact memLp_iteratedDeriv_modulate_real (2 * Real.pi * olctShiftFreq M τ ξₘ) hg_cd
      hg_memLp k hk
  have hwt_g : Integrable (fun t : ℝ ↦ ω t ^ 2 * (t - tₘ) ^ (2 * p) * ‖g t‖ ^ 2) volume :=
    hwt_int.congr (Eventually.of_forall fun t ↦ by dsimp only [g]; rw [norm_sq_olctChirp])
  have h_rhs_g : ∀ l ≤ p / 2, Integrable (fun t : ℝ ↦
      iteratedDeriv (p - 2 * l) (fun s : ℝ ↦ ω s * (s - tₘ) ^ p) t *
        ‖iteratedDeriv l (fun s : ℝ ↦
          Complex.exp (-((2 * Real.pi * olctShiftFreq M τ ξₘ * s : ℝ) : ℂ) * Complex.I) * g s)
          t‖ ^ 2) volume :=
    fun _ hlp ↦ integrable_weighted_deriv_norm_sq_modulate hlp tₘ (olctShiftFreq M τ ξₘ)
      hg_cd hdiag hcross
  have hibp := MeasureTheory.weightedHpwFunctional_eq_two_mul_re_integral hp hω tₘ
    (olctShiftFreq M τ ξₘ) hg_cd hwt_g hg_memLp h_rhs_g
    (by simpa only [← hwp_eq, hmod_fun] using hg_ibp_int)
    (by simpa only [← hwp_eq, hmod_fun] using hg_bdry)
  rw [← hmod_fun] at hibp
  have hu_mem : MemLp u 2 volume := by
    have hu_meas : AEStronglyMeasurable u volume :=
      ((Complex.ofRealCLM.continuous.comp
          (hω.continuous.mul ((continuous_id.sub continuous_const).pow p))).aestronglyMeasurable.mul
        (hmod_memLp 0 (Nat.zero_le p)).aestronglyMeasurable)
    refine (memLp_two_iff_integrable_sq_norm hu_meas).mpr ?_
    refine hwt_int.congr (Eventually.of_forall fun t ↦ ?_)
    dsimp only [u]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, ← pow_mul,
      mul_comm p 2, norm_sq_olctModChirp]
  have hv_mem : MemLp v 2 volume := hmod_memLp p le_rfl
  have hint_uv : Integrable (fun t : ℝ ↦ u t * starRingEnd ℂ (v t)) volume := by
    refine (hu_mem.norm.integrable_mul hv_mem.norm).mono'
      (hu_mem.aestronglyMeasurable.mul
        (continuous_star.comp_aestronglyMeasurable hv_mem.aestronglyMeasurable))
      (.of_forall fun t ↦ ?_)
    rw [norm_mul, Complex.norm_conj]
    rfl
  have hE_eq : lagrangeHpwSeries ω p tₘ (olctShiftFreq M τ ξₘ) g =
      2 * ∫ t : ℝ, (u t * starRingEnd ℂ (v t)).re := by
    have hre_uv := integral_re hint_uv
    simp only [RCLike.re_to_complex] at hre_uv
    rw [lagrangeHpwSeries_eq_weightedHpwFunctional ω p tₘ (olctShiftFreq M τ ξₘ) hg_cd hdiag hcross,
      hibp, hre_uv]
    refine congrArg (2 * ·) (congrArg Complex.re (integral_congr_ae (.of_forall fun t ↦ ?_)))
    dsimp only [u, v, g]
    rw [← olctModChirp_eq_fourierMod]
    push_cast
    ring
  have hgram := re_integral_sq_add_shwAuxShift_sq_le hu_mem hv_mem hh hh_unit
  have hu_sq : (∫ t : ℝ, ‖u t‖ ^ 2) = weightedMoment2p ω p tₘ f := by
    rw [weightedMoment2p_def]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only [u]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, ← pow_mul,
      mul_comm p 2, norm_sq_olctModChirp]
  have hv_sq : (M 0 1) ^ (2 * p) * (∫ t : ℝ, ‖v t‖ ^ 2) =
      momentP (2 * p) ξₘ (olct M τ η f) := by
    rw [← moment2p_eq_momentP, olct_ppr_identity hb τ η ξₘ p hf₁ hmod_cd hmod_memLp]
  have hb_pow : (|M 0 1| ^ p) ^ 2 = (M 0 1) ^ (2 * p) := by
    rw [← pow_mul, mul_comm p 2, pow_mul, sq_abs, ← pow_mul]
  rw [mul_pow, div_pow, hb_pow, shwLowerBoundNorm_def, Real.sq_sqrt (by positivity), hE_eq]
  have h4 :
      ((M 0 1) ^ (2 * p) / 2 ^ 2) *
          ((2 * ∫ t : ℝ, (u t * starRingEnd ℂ (v t)).re) ^ 2 + 4 * A ^ 2) =
        (M 0 1) ^ (2 * p) *
          ((∫ t : ℝ, (u t * starRingEnd ℂ (v t)).re) ^ 2 + A ^ 2) := by
    ring
  rw [h4, ← hu_sq, ← hv_sq]
  calc (M 0 1) ^ (2 * p) *
          ((∫ t : ℝ, (u t * starRingEnd ℂ (v t)).re) ^ 2 + A ^ 2)
      ≤ (M 0 1) ^ (2 * p) * ((∫ t : ℝ, ‖u t‖ ^ 2) * (∫ t : ℝ, ‖v t‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hgram (Even.pow_nonneg (even_two_mul p) _)
    _ = (∫ t : ℝ, ‖u t‖ ^ 2) * ((M 0 1) ^ (2 * p) * (∫ t : ℝ, ‖v t‖ ^ 2)) := by ring

/-- Helper converting a squared bound `((|b|^p / 2) * B) ^ 2 ≤ M_t * M_ξ` (`B ≥ 0`, `M_t ≥ 0`,
`M_ξ ≥ 0`, `1 ≤ p`) into the $2p$-root uncertainty inequality
`(|b| / 2^{1/p}) * B^{1/p} ≤ M_t^{1/(2p)} * M_ξ^{1/(2p)}`. -/
private lemma rpow_uncertainty_of_sq_le {b B Mt Mξ : ℝ} {p : ℕ} (hp : 1 ≤ p) (hB : 0 ≤ B)
    (hMt : 0 ≤ Mt) (hMξ : 0 ≤ Mξ) (hsq : ((|b| ^ p / 2) * B) ^ 2 ≤ Mt * Mξ) :
    (|b| / (2 : ℝ) ^ (1 / (p : ℝ))) * B ^ (1 / (p : ℝ)) ≤
      Mt ^ (1 / (2 * (p : ℝ))) * Mξ ^ (1 / (2 * (p : ℝ))) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hlin : (|b| ^ p / 2) * B ≤ Mt ^ (1 / 2 : ℝ) * Mξ ^ (1 / 2 : ℝ) := by
    have hrhs_sq : (Mt ^ (1 / 2 : ℝ) * Mξ ^ (1 / 2 : ℝ)) ^ 2 = Mt * Mξ := by
      rw [mul_pow, ← Real.rpow_two (Mt ^ (1 / 2 : ℝ)), ← Real.rpow_mul hMt,
        ← Real.rpow_two (Mξ ^ (1 / 2 : ℝ)), ← Real.rpow_mul hMξ,
        one_div_mul_cancel two_ne_zero, Real.rpow_one, Real.rpow_one]
    rw [← hrhs_sq] at hsq
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hrpow := Real.rpow_le_rpow (by positivity : 0 ≤ (|b| ^ p / 2) * B) hlin
    (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ))
  rw [Real.mul_rpow (by positivity) hB, Real.div_rpow (by positivity) (by norm_num),
    ← Real.rpow_natCast |b| p, ← Real.rpow_mul (abs_nonneg _),
    mul_one_div_cancel hp_pos.ne', Real.rpow_one, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hMt, ← Real.rpow_mul hMξ,
    show (1 / 2 : ℝ) * (1 / (p : ℝ)) = 1 / (2 * (p : ℝ)) from by ring] at hrpow
  exact hrpow

/-- **Theorem 3.2 (general $C^p$ form)** (`\label{thm3.2}`, `\eqref{17}`): $2p$-order HPW
uncertainty principle in the OLCT domain for general $C^p$ signals $f \in L^1(\mathbb{R}) \cap
L^2(\mathbb{R})$ with finite weighted $2p$-moment whose chirp modulation
$g = \mathrm{olctChirp}\,M\,f$ satisfies the weighted integration-by-parts and square-integrability
hypotheses of Appendix A. -/
theorem olct_hpw_2p {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (τ η : ℝ) {p : ℕ} (hp : 1 ≤ p)
    {ω : ℝ → ℝ} (hω : ContDiff ℝ p ω) (tₘ ξₘ : ℝ) {f : ℝ → ℂ} (hf₁ : Integrable f volume)
    (hwt_int : Integrable (fun t : ℝ ↦ ω t ^ 2 * (t - tₘ) ^ (2 * p) * ‖f t‖ ^ 2) volume)
    (hg_cd : ContDiff ℝ p (olctChirp M f))
    (hg_memLp : ∀ k ≤ p, MemLp (iteratedDeriv k (olctChirp M f)) 2 volume)
    (hg_ibp_int : ∀ l ≤ p / 2, Integrable (fun t : ℝ ↦
      weightedPower ω p tₘ t *
        iteratedDeriv (p - 2 * l) (fun s : ℝ ↦
          ‖iteratedDeriv l (olctModChirp M τ ξₘ f) s‖ ^ 2) t)
      volume)
    (hg_bdry : ∀ l ≤ p / 2, ∀ r < p - 2 * l,
      Tendsto (fun t : ℝ ↦
        iteratedDeriv r (weightedPower ω p tₘ) t *
          iteratedDeriv (p - 2 * l - 1 - r) (fun s : ℝ ↦
            ‖iteratedDeriv l (olctModChirp M τ ξₘ f) s‖ ^ 2) t) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦
        iteratedDeriv r (weightedPower ω p tₘ) t *
          iteratedDeriv (p - 2 * l - 1 - r) (fun s : ℝ ↦
            ‖iteratedDeriv l (olctModChirp M τ ξₘ f) s‖ ^ 2) t) atBot (𝓝 0))
    (hdiag : ∀ q ≤ p / 2, ∀ n ≤ q, Integrable (fun t : ℝ ↦
      iteratedDeriv (p - 2 * q) (weightedPower ω p tₘ) t *
        ‖iteratedDeriv n (olctChirp M f) t‖ ^ 2) volume)
    (hcross : ∀ q ≤ p / 2, ∀ i ≤ q, ∀ z ∈ Finset.Ioo i (q + 1), Integrable (fun t : ℝ ↦
      iteratedDeriv (p - 2 * q) (weightedPower ω p tₘ) t *
        (((-1 : ℂ) ^ ((q : ℂ) - ((i : ℂ) + (z : ℂ)) / 2) *
          iteratedDeriv i (olctChirp M f) t *
          starRingEnd ℂ (iteratedDeriv z (olctChirp M f) t)).re)) volume) :
    (|M 0 1| / (2 : ℝ) ^ (1 / (p : ℝ))) *
        (|lagrangeHpwSeries ω p tₘ (olctShiftFreq M τ ξₘ) (olctChirp M f)|) ^ (1 / (p : ℝ)) ≤
      (weightedMoment2p ω p tₘ f) ^ (1 / (2 * (p : ℝ))) *
        (momentP (2 * p) ξₘ (olct M τ η f)) ^ (1 / (2 * (p : ℝ))) := by
  let c₀ : ℝ := (2 / Real.pi) ^ (1 / 4 : ℝ)
  let h₀ : ℝ → ℂ := fun t ↦ ((c₀ * Real.exp (-t ^ 2) : ℝ) : ℂ)
  have hh₀_norm_sq : ∀ t : ℝ, ‖h₀ t‖ ^ 2 = c₀ ^ 2 * Real.exp (-2 * t ^ 2) := fun t ↦ by
    dsimp only [h₀]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, ← Real.exp_nat_mul]
    ring_nf
  have hh₀_mem : MemLp h₀ 2 volume := by
    have hcont : Continuous h₀ :=
      Complex.ofRealCLM.continuous.comp
        (continuous_const.mul (Real.continuous_exp.comp (continuous_id.pow 2).neg))
    refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_
    exact ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)).const_mul (c₀ ^ 2)).congr
      (Eventually.of_forall fun t ↦ (hh₀_norm_sq t).symm)
  have hh₀_unit : ∫ t : ℝ, ‖h₀ t‖ ^ 2 = 1 := by
    simp_rw [hh₀_norm_sq]
    rw [integral_const_mul, show (fun t : ℝ ↦ Real.exp (-2 * t ^ 2)) =
        fun t : ℝ ↦ Real.exp (-(2 : ℝ) * t ^ 2) from funext fun t ↦ by ring_nf,
      integral_gaussian 2]
    have hc₀_sq : c₀ ^ 2 = Real.sqrt (2 / Real.pi) := by
      dsimp only [c₀]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 / Real.pi) ^ (1 / 4 : ℝ)) 2,
        ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hc₀_sq, ← Real.sqrt_mul (by positivity),
      div_mul_div_cancel₀ (by positivity : Real.pi ≠ 0), div_self two_ne_zero, Real.sqrt_one]
  have hsq_shw := olct_shw_2p_sq_le hb τ η hp hω tₘ ξₘ hf₁ hwt_int hg_cd hg_memLp hg_ibp_int
    hg_bdry hdiag hcross hh₀_mem hh₀_unit
  let E := lagrangeHpwSeries ω p tₘ (olctShiftFreq M τ ξₘ) (olctChirp M f)
  let A := shwAuxShift
    (fun t : ℝ ↦ ((ω t * (t - tₘ) ^ p : ℝ) : ℂ) * olctModChirp M τ ξₘ f t)
    (fun t : ℝ ↦ iteratedDeriv p (olctModChirp M τ ξₘ f) t) h₀
  have hEA : |E| ≤ shwLowerBoundNorm E A := by
    rw [← Real.sqrt_sq_eq_abs, shwLowerBoundNorm_def]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg A])
  have hsq : ((|M 0 1| ^ p / 2) * |E|) ^ 2 ≤
      weightedMoment2p ω p tₘ f * momentP (2 * p) ξₘ (olct M τ η f) := by
    have hle : ((|M 0 1| ^ p / 2) * |E|) ^ 2 ≤
        ((|M 0 1| ^ p / 2) * shwLowerBoundNorm E A) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hEA (by positivity)) 2
    dsimp only at hsq_shw
    refine hle.trans ?_
    dsimp only [E, A]
    exact hsq_shw
  have hMt : 0 ≤ weightedMoment2p ω p tₘ f := by
    rw [weightedMoment2p_def]
    exact integral_nonneg fun t ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) (Even.pow_nonneg (even_two_mul p) (t - tₘ)))
        (sq_nonneg _)
  have hMξ : 0 ≤ momentP (2 * p) ξₘ (olct M τ η f) := by
    rw [momentP_def]
    exact integral_nonneg fun ξ ↦ mul_nonneg (pow_nonneg (abs_nonneg _) _) (sq_nonneg _)
  exact rpow_uncertainty_of_sq_le hp (abs_nonneg _) hMt hMξ hsq

/-! ### Corollaries 1–3 of Theorem 3.2 -/

private lemma olct_order_one_ibp_re_eq {ω : ℝ → ℝ} (hω : ContDiff ℝ 1 ω) (tₘ : ℝ)
    {g : ℝ → ℂ} (hg_cd : ContDiff ℝ 1 g) (hg₂ : MemLp g 2 volume)
    (hwt_int : Integrable (fun t : ℝ ↦ ω t ^ 2 * (t - tₘ) ^ 2 * ‖g t‖ ^ 2) volume)
    (hg'_memLp : MemLp (iteratedDeriv 1 g) 2 volume)
    (h_deriv_int : Integrable (fun t : ℝ ↦ deriv (fun s : ℝ ↦ (s - tₘ) * ω s) t * ‖g t‖ ^ 2)
      volume) :
    ∫ t : ℝ, deriv (fun s : ℝ ↦ (s - tₘ) * ω s) t * ‖g t‖ ^ 2 =
      -(2 * ∫ t : ℝ, (ω t * (t - tₘ)) * (g t * starRingEnd ℂ (iteratedDeriv 1 g t)).re) := by
  let w : ℝ → ℝ := fun s ↦ (s - tₘ) * ω s
  let φ : ℝ → ℝ := fun t ↦ w t * ‖g t‖ ^ 2
  let ψ₁ : ℝ → ℝ := fun t ↦ ω t * (t - tₘ) * ‖g t‖
  let ψ₂ : ℝ → ℝ := fun t ↦ ‖g t‖
  have hψ₁_meas : AEStronglyMeasurable ψ₁ volume :=
    ((hω.continuous.mul (continuous_id.sub continuous_const)).mul
      hg_cd.continuous.norm).aestronglyMeasurable
  have hψ₁_mem : MemLp ψ₁ 2 volume := by
    refine (memLp_two_iff_integrable_sq hψ₁_meas).mpr ?_
    refine hwt_int.congr (Eventually.of_forall fun t ↦ ?_)
    dsimp only [ψ₁]
    ring
  have hφ_int : Integrable φ volume := by
    refine (hψ₁_mem.integrable_mul hg₂.norm).congr (Eventually.of_forall fun t ↦ ?_)
    dsimp only [Pi.mul_apply, φ, w, ψ₁]
    ring
  have hw_cd : ContDiff ℝ 1 w := (contDiff_id.sub contDiff_const).mul hω
  have hnorm_sq_deriv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ ‖g s‖ ^ 2)
        (2 * (g t * starRingEnd ℂ (iteratedDeriv 1 g t)).re) t := fun t ↦ by
    have hgd : HasDerivAt g (iteratedDeriv 1 g t) t := by
      rw [iteratedDeriv_one]
      exact (hg_cd.differentiable one_ne_zero t).hasDerivAt
    have hre : HasDerivAt (fun s : ℝ ↦ (g s).re) (iteratedDeriv 1 g t).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hgd
    have him : HasDerivAt (fun s : ℝ ↦ (g s).im) (iteratedDeriv 1 g t).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hgd
    have hfun : (fun s : ℝ ↦ ‖g s‖ ^ 2) =
        fun s : ℝ ↦ (g s).re * (g s).re + (g s).im * (g s).im := by
      ext s
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [hfun]
    convert (hre.mul hre).add (him.mul him) using 1
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hφ_deriv : ∀ t : ℝ,
      HasDerivAt φ
        (deriv w t * ‖g t‖ ^ 2 +
          2 * (ω t * (t - tₘ) * (g t * starRingEnd ℂ (iteratedDeriv 1 g t)).re)) t := fun t ↦ by
    have hwd : HasDerivAt w (deriv w t) t := (hw_cd.differentiable one_ne_zero t).hasDerivAt
    convert hwd.mul (hnorm_sq_deriv t) using 1
    dsimp only [w]
    ring
  have hcross_int :
      Integrable (fun t : ℝ ↦
        2 * (ω t * (t - tₘ) * (g t * starRingEnd ℂ (iteratedDeriv 1 g t)).re)) volume := by
    have hdom : Integrable (fun t : ℝ ↦ 2 * (‖ψ₁ t‖ * ‖iteratedDeriv 1 g t‖)) volume :=
      (hψ₁_mem.norm.integrable_mul hg'_memLp.norm).const_mul 2
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ 2 * (ω t * (t - tₘ) * (g t * starRingEnd ℂ (iteratedDeriv 1 g t)).re))
        volume := by
      have hg'cont : Continuous (iteratedDeriv 1 g) := hg_cd.continuous_iteratedDeriv 1 le_rfl
      have hre_cont : Continuous (fun t : ℝ ↦ (g t * starRingEnd ℂ (iteratedDeriv 1 g t)).re) :=
        Complex.reCLM.continuous.comp
          (hg_cd.continuous.mul (continuous_star.comp hg'cont))
      exact (continuous_const.mul ((hω.continuous.mul
        (continuous_id.sub continuous_const)).mul hre_cont)).aestronglyMeasurable
    refine hdom.mono' hmeas (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [abs_mul]
    have hre_le : |(g t * starRingEnd ℂ (iteratedDeriv 1 g t)).re| ≤
        ‖g t‖ * ‖iteratedDeriv 1 g t‖ := by
      refine (Complex.abs_re_le_norm _).trans_eq ?_
      rw [norm_mul, Complex.norm_conj]
    calc |ω t * (t - tₘ)| * |(g t * starRingEnd ℂ (iteratedDeriv 1 g t)).re|
        ≤ |ω t * (t - tₘ)| * (‖g t‖ * ‖iteratedDeriv 1 g t‖) :=
          mul_le_mul_of_nonneg_left hre_le (abs_nonneg _)
      _ = ‖ψ₁ t‖ * ‖iteratedDeriv 1 g t‖ := by
          dsimp only [ψ₁]
          rw [Real.norm_eq_abs, abs_mul (ω t * (t - tₘ)) ‖g t‖,
            abs_of_nonneg (norm_nonneg (g t))]
          ring
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hφ_deriv
    (h_deriv_int.add hcross_int) hφ_int
  rw [integral_add h_deriv_int hcross_int, integral_const_mul] at hzero
  linarith

/-- **Corollary 1 (general $C^1$ inequality)** (`\label{co1}`, repaired `\eqref{70}`): first-order
($p = 1$) weighted HPW uncertainty principle in the OLCT domain for $C^1$ weights and
$L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ signals:
$$\sqrt{(\mu_2)_{\omega, |f|^2}} \sqrt{(\mu_2)_{|O_f^J|^2}} \ge
\frac{|b|}{2} \left|\int_{\mathbb{R}} [(t - t_m)\omega(t)]' |f(t)|^2\,\mathrm{d}t\right|.$$ -/
theorem olct_hpw_order_one {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (τ η : ℝ) {ω : ℝ → ℝ}
    (hω : ContDiff ℝ 1 ω) (tₘ ξₘ : ℝ) {f : ℝ → ℂ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hwt_int : Integrable (fun t : ℝ ↦ ω t ^ 2 * (t - tₘ) ^ 2 * ‖f t‖ ^ 2) volume)
    (hg_cd : ContDiff ℝ 1 (olctModChirp M τ ξₘ f))
    (hg_memLp : MemLp (iteratedDeriv 1 (olctModChirp M τ ξₘ f)) 2 volume)
    (h_deriv_int : Integrable (fun t : ℝ ↦ deriv (fun s : ℝ ↦ (s - tₘ) * ω s) t * ‖f t‖ ^ 2)
      volume) :
    (|M 0 1| / 2) *
        |∫ t : ℝ, deriv (fun s : ℝ ↦ (s - tₘ) * ω s) t * ‖f t‖ ^ 2| ≤
      Real.sqrt (weightedMoment2p ω 1 tₘ f) * Real.sqrt (momentP 2 ξₘ (olct M τ η f)) := by
  let g : ℝ → ℂ := olctModChirp M τ ξₘ f
  have hg₂ : MemLp g 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hg_cd.continuous.aestronglyMeasurable).mpr ?_
    exact (hf₂.integrable_norm_pow two_ne_zero).congr
      (.of_forall fun t ↦ (norm_sq_olctModChirp M τ ξₘ f t).symm)
  have hwt_g : Integrable (fun t : ℝ ↦ ω t ^ 2 * (t - tₘ) ^ 2 * ‖g t‖ ^ 2) volume :=
    hwt_int.congr (.of_forall fun t ↦ by dsimp only [g]; rw [norm_sq_olctModChirp])
  have hderiv_g :
      Integrable (fun t : ℝ ↦ deriv (fun s : ℝ ↦ (s - tₘ) * ω s) t * ‖g t‖ ^ 2) volume :=
    h_deriv_int.congr (.of_forall fun t ↦ by dsimp only [g]; rw [norm_sq_olctModChirp])
  have hibp := olct_order_one_ibp_re_eq hω tₘ hg_cd hg₂ hwt_g hg_memLp hderiv_g
  have hint_norm_eq :
      ∫ t : ℝ, deriv (fun s : ℝ ↦ (s - tₘ) * ω s) t * ‖f t‖ ^ 2 =
        -(2 * ∫ t : ℝ, (ω t * (t - tₘ)) * (g t * starRingEnd ℂ (iteratedDeriv 1 g t)).re) := by
    rw [← hibp]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only [g]
    rw [norm_sq_olctModChirp]
  let u : ℝ → ℂ := fun t ↦ ((ω t * (t - tₘ) : ℝ) : ℂ) * g t
  let v : ℝ → ℂ := iteratedDeriv 1 g
  have hu_mem : MemLp u 2 volume := by
    have hu_meas : AEStronglyMeasurable u volume :=
      ((Complex.ofRealCLM.continuous.comp
          (hω.continuous.mul (continuous_id.sub continuous_const))).mul
        hg_cd.continuous).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm hu_meas).mpr ?_
    refine hwt_int.congr (.of_forall fun t ↦ ?_)
    dsimp only [u, g]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow,
      norm_sq_olctModChirp]
  have hv_mem : MemLp v 2 volume := hg_memLp
  have hhold := integral_mul_norm_le_Lp_mul_Lq (μ := volume) Real.HolderConjugate.two_two
    (by simpa using hu_mem : MemLp u (ENNReal.ofReal 2) volume)
    (by simpa using hv_mem : MemLp v (ENNReal.ofReal 2) volume)
  have hsq_eq : ∀ q : ℝ → ℝ, (∫ a : ℝ, q a ^ (2 : ℝ)) = ∫ a : ℝ, q a ^ (2 : ℕ) :=
    fun q ↦ integral_congr_ae (.of_forall fun a ↦ Real.rpow_two (q a))
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, hsq_eq, hsq_eq] at hhold
  have hu_norm_sq : (∫ t : ℝ, ‖u t‖ ^ 2) = weightedMoment2p ω 1 tₘ f := by
    rw [weightedMoment2p_def]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only [u, g]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow,
      norm_sq_olctModChirp]
  have hder_all : ∀ k ≤ 1, MemLp (iteratedDeriv k (olctModChirp M τ ξₘ f)) 2 volume := by
    intro k hk
    interval_cases k
    · simpa only [iteratedDeriv_zero] using hg₂
    · exact hg_memLp
  have hppr := olct_ppr_identity hb τ η ξₘ 1 hf₁ hg_cd hder_all
  have hfreq_eq : momentP 2 ξₘ (olct M τ η f) = (M 0 1) ^ 2 * ∫ t : ℝ, ‖v t‖ ^ 2 := by
    have hmom : momentP 2 ξₘ (olct M τ η f) = momentP (2 * 1) ξₘ (olct M τ η f) := rfl
    rw [hmom, ← moment2p_eq_momentP, hppr]
  have hv_sqrt :
      Real.sqrt (momentP 2 ξₘ (olct M τ η f)) = |M 0 1| * Real.sqrt (∫ t : ℝ, ‖v t‖ ^ 2) := by
    rw [hfreq_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have hint_uv : Integrable (fun t : ℝ ↦ u t * starRingEnd ℂ (v t)) volume := by
    refine (hu_mem.norm.integrable_mul hv_mem.norm).mono'
      (hu_mem.aestronglyMeasurable.mul
        (continuous_star.comp_aestronglyMeasurable hv_mem.aestronglyMeasurable))
      (.of_forall fun t ↦ ?_)
    rw [norm_mul, Complex.norm_conj]
    rfl
  have hre_uv : (∫ t : ℝ, (ω t * (t - tₘ)) * (g t * starRingEnd ℂ (iteratedDeriv 1 g t)).re) =
      (∫ t : ℝ, u t * starRingEnd ℂ (v t)).re := by
    have h1 := integral_re hint_uv
    simp only [RCLike.re_to_complex] at h1
    rw [← h1]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only [u, v]
    rw [mul_assoc (_ : ℂ), Complex.re_ofReal_mul]
  have hcs : |∫ t : ℝ, deriv (fun s : ℝ ↦ (s - tₘ) * ω s) t * ‖f t‖ ^ 2| ≤
      2 * (Real.sqrt (weightedMoment2p ω 1 tₘ f) * Real.sqrt (∫ t : ℝ, ‖v t‖ ^ 2)) := by
    rw [hint_norm_eq, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hre_uv]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
    have hnorm_uv : (fun a : ℝ ↦ ‖u a * starRingEnd ℂ (v a)‖) = fun a : ℝ ↦ ‖u a‖ * ‖v a‖ :=
      funext fun a ↦ by rw [norm_mul, Complex.norm_conj]
    rw [hnorm_uv, ← hu_norm_sq]
    exact hhold
  rw [hv_sqrt]
  calc (|M 0 1| / 2) * |∫ t : ℝ, deriv (fun s : ℝ ↦ (s - tₘ) * ω s) t * ‖f t‖ ^ 2|
      ≤ (|M 0 1| / 2) *
          (2 * (Real.sqrt (weightedMoment2p ω 1 tₘ f) * Real.sqrt (∫ t : ℝ, ‖v t‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = Real.sqrt (weightedMoment2p ω 1 tₘ f) * (|M 0 1| * Real.sqrt (∫ t : ℝ, ‖v t‖ ^ 2)) := by
        ring

/-- **Corollary 1 (Schwartz specialization)** (`\label{co1}`, repaired `\eqref{70}`). -/
theorem olct_schwartz_hpw_order_one {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (τ η : ℝ) {ω : ℝ → ℝ}
    (hω : Function.HasTemperateGrowth ω) (tₘ ξₘ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    (|M 0 1| / 2) *
        |∫ t : ℝ, deriv (fun s : ℝ ↦ (s - tₘ) * ω s) t * ‖f t‖ ^ 2| ≤
      Real.sqrt (weightedMoment2p ω 1 tₘ f) * Real.sqrt (momentP 2 ξₘ (olct M τ η f)) := by
  have h1 := olct_schwartz_hpw_2p hb τ η (p := 1) le_rfl hω tₘ ξₘ f
  have hser :
      lagrangeHpwSeries ω 1 tₘ (olctShiftFreq M τ ξₘ) (olctChirp M f) =
        -∫ t : ℝ, deriv (fun s : ℝ ↦ (s - tₘ) * ω s) t * ‖f t‖ ^ 2 := by
    rw [← olctChirpSchwartz_coe M f,
      schwartz_lagrangeHpwSeries_eq_weightedHpwFunctional hω 1 tₘ (olctShiftFreq M τ ξₘ)
        (olctChirpSchwartz M f),
      weightedHpwFunctional_order_one, olctChirpSchwartz_coe]
    congr 1
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [norm_sq_olctChirp, show (fun s : ℝ ↦ ω s * (s - tₘ)) = fun s : ℝ ↦ (s - tₘ) * ω s from
      funext fun s ↦ mul_comm _ _]
  rw [hser, abs_neg] at h1
  have hrpow1 : ∀ x : ℝ, x ^ (1 / ((1 : ℕ) : ℝ)) = x := fun x ↦ by norm_num
  have hrpow2 : ∀ x : ℝ, x ^ (1 / (2 * ((1 : ℕ) : ℝ))) = Real.sqrt x := fun x ↦ by
    rw [Nat.cast_one, mul_one, Real.sqrt_eq_rpow]
  rw [hrpow1, hrpow1, hrpow2, hrpow2] at h1
  simpa only [Nat.mul_one] using h1

/-- **Corollary 1 (exact `↔` equality characterization for $\omega = 1$)** (`\label{co1}`,
repaired `\eqref{72}`): for $\omega(t) = 1$, `M 0 1 ≠ 0`, and $C^1$ signals
$f \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ with finite spatial second moment and
`olctModChirp M τ ξₘ f ∈ C¹ ∩ H¹`, equality holds in `\eqref{70}` **if and only if** there exist
$c_0 \in \mathbb{C}$ and $c_p > 0$ such that
$$f(t) = c_0 \exp(-c_p(t - t_m)^2) \exp\left(i\left(\frac{\xi_m - \tau}{b} t -
\frac{a}{2b} t^2\right)\right) \qquad (\forall t \in \mathbb{R}).$$ -/
theorem olct_hpw_order_one_equality {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (τ η tₘ ξₘ : ℝ)
    {f : ℝ → ℂ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hwt_int : Integrable (fun t : ℝ ↦ (t - tₘ) ^ 2 * ‖f t‖ ^ 2) volume)
    (hg_cd : ContDiff ℝ 1 (olctModChirp M τ ξₘ f))
    (hg_memLp : MemLp (iteratedDeriv 1 (olctModChirp M τ ξₘ f)) 2 volume) :
    Real.sqrt (weightedMoment2p (fun _ ↦ 1) 1 tₘ f) * Real.sqrt (momentP 2 ξₘ (olct M τ η f)) =
        (|M 0 1| / 2) *
          |∫ t : ℝ, deriv (fun s : ℝ ↦ (s - tₘ) * (1 : ℝ)) t * ‖f t‖ ^ 2| ↔
      ∃ c₀ : ℂ, ∃ cₚ : ℝ, 0 < cₚ ∧ ∀ t : ℝ, f t =
        c₀ * ((Real.exp (-cₚ * (t - tₘ) ^ 2) : ℝ) : ℂ) *
          Complex.exp ((((ξₘ - τ) / M 0 1 * t -
            M 0 0 / (2 * M 0 1) * t ^ 2 : ℝ) : ℂ) * Complex.I) := by
  let g : ℝ → ℂ := olctModChirp M τ ξₘ f
  have hg₂ : MemLp g 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hg_cd.continuous.aestronglyMeasurable).mpr ?_
    exact (hf₂.integrable_norm_pow two_ne_zero).congr
      (.of_forall fun t ↦ (norm_sq_olctModChirp M τ ξₘ f t).symm)
  have hder_all : ∀ k ≤ 1, MemLp (iteratedDeriv k g) 2 volume := by
    intro k hk
    interval_cases k
    · simpa only [iteratedDeriv_zero] using hg₂
    · exact hg_memLp
  have hppr := olct_ppr_identity hb τ η ξₘ 1 hf₁ hg_cd hder_all
  constructor
  · intro heq
    have hderiv_1 : ∀ t : ℝ, deriv (fun s : ℝ ↦ (s - tₘ) * (1 : ℝ)) t = 1 := fun t ↦ by simp
    have hderiv_int : Integrable (fun t : ℝ ↦
        deriv (fun s : ℝ ↦ (s - tₘ) * (1 : ℝ)) t * ‖g t‖ ^ 2) volume := by
      simp_rw [hderiv_1, one_mul]
      exact (hf₂.integrable_norm_pow two_ne_zero).congr
        (.of_forall fun t ↦ (norm_sq_olctModChirp M τ ξₘ f t).symm)
    have hwt_g : Integrable (fun t : ℝ ↦ (1 : ℝ) ^ 2 * (t - tₘ) ^ 2 * ‖g t‖ ^ 2) volume := by
      refine hwt_int.congr (.of_forall fun t ↦ ?_)
      dsimp only [g]
      rw [one_pow, one_mul, norm_sq_olctModChirp]
    have hibp := olct_order_one_ibp_re_eq (contDiff_const (c := (1 : ℝ))) tₘ hg_cd hg₂ hwt_g
      hg_memLp hderiv_int
    let E : ℝ := ∫ t : ℝ, ‖f t‖ ^ 2
    have hE_nn : 0 ≤ E := integral_nonneg fun _ ↦ sq_nonneg _
    have hE_eq_rhs : ∫ t : ℝ, deriv (fun s : ℝ ↦ (s - tₘ) * (1 : ℝ)) t * ‖f t‖ ^ 2 = E := by
      simp_rw [hderiv_1, one_mul]
      rfl
    rw [hE_eq_rhs, abs_of_nonneg hE_nn] at heq
    rcases eq_or_lt_of_le hE_nn with hE0 | hE_pos
    · have hg_zero_int : ∫ t : ℝ, ‖g t‖ ^ 2 = 0 := by
        have h1 : ∫ t : ℝ, ‖g t‖ ^ 2 = E :=
          integral_congr_ae (.of_forall fun t ↦ norm_sq_olctModChirp M τ ξₘ f t)
        linarith
      have hg_sq_ae : (fun t : ℝ ↦ ‖g t‖ ^ 2) =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
          (hg₂.integrable_norm_pow two_ne_zero)).mp hg_zero_int
      have hg_pt_zero : ∀ t : ℝ, g t = 0 := by
        intro t
        by_contra hne
        have hopen : IsOpen {s : ℝ | g s ≠ 0} := hg_cd.continuous.isOpen_preimage _ isOpen_ne
        have hpos_m : 0 < volume {s : ℝ | g s ≠ 0} := hopen.measure_pos volume ⟨t, hne⟩
        have hsub : {s : ℝ | g s ≠ 0} ⊆ {s : ℝ | ‖g s‖ ^ 2 ≠ 0} := fun s hs h0 ↦
          hs (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
        have hnull : volume {s : ℝ | ‖g s‖ ^ 2 ≠ 0} = 0 := by
          rw [← ae_iff]
          exact hg_sq_ae
        exact hpos_m.ne' (measure_mono_null hsub hnull)
      refine ⟨0, 1, one_pos, fun t ↦ ?_⟩
      have hgt := hg_pt_zero t
      dsimp only [g] at hgt
      rw [olctModChirp_def, olctChirp_def] at hgt
      rcases mul_eq_zero.mp hgt with hexp1 | hrest
      · exact absurd hexp1 (Complex.exp_ne_zero _)
      · rcases mul_eq_zero.mp hrest with hexp2 | hft
        · exact absurd hexp2 (Complex.exp_ne_zero _)
        · simp [hft]
    · let u : ℝ → ℂ := fun t ↦ ((t - tₘ : ℝ) : ℂ) * g t
      let v : ℝ → ℂ := iteratedDeriv 1 g
      have hu_mem : MemLp u 2 volume := by
        have hu_meas : AEStronglyMeasurable u volume :=
          ((Complex.ofRealCLM.continuous.comp (continuous_id.sub continuous_const)).mul
            hg_cd.continuous).aestronglyMeasurable
        refine (memLp_two_iff_integrable_sq_norm hu_meas).mpr ?_
        refine hwt_int.congr (.of_forall fun t ↦ ?_)
        dsimp only [u, g]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_olctModChirp]
      let U : Lp ℂ 2 volume := hu_mem.toLp u
      let V : Lp ℂ 2 volume := hg_memLp.toLp v
      have hU_sq : ‖U‖ ^ 2 = weightedMoment2p (fun _ ↦ 1) 1 tₘ f := by
        have h1 : ‖U‖ ^ 2 = ∫ t : ℝ, ‖U t‖ ^ 2 := by
          rw [← inner_self_eq_norm_sq (𝕜 := ℂ) U, L2.inner_def,
            ← integral_re (L2.integrable_inner U U)]
          exact integral_congr_ae (.of_forall fun t ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (U t))
        rw [h1, weightedMoment2p_def]
        refine integral_congr_ae (hu_mem.coeFn_toLp.mono fun t ht ↦ ?_)
        dsimp only at ht ⊢
        rw [ht]
        dsimp only [u, g]
        rw [one_pow, one_mul, Nat.mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
          sq_abs, norm_sq_olctModChirp]
      have hV_sq : ‖V‖ ^ 2 = ∫ t : ℝ, ‖v t‖ ^ 2 := by
        have h1 : ‖V‖ ^ 2 = ∫ t : ℝ, ‖V t‖ ^ 2 := by
          rw [← inner_self_eq_norm_sq (𝕜 := ℂ) V, L2.inner_def,
            ← integral_re (L2.integrable_inner V V)]
          exact integral_congr_ae (.of_forall fun t ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (V t))
        rw [h1]
        exact integral_congr_ae (hg_memLp.coeFn_toLp.mono fun t ht ↦ by dsimp only; rw [ht])
      have hfreq_eq : momentP 2 ξₘ (olct M τ η f) = (M 0 1) ^ 2 * ‖V‖ ^ 2 := by
        have hmom : momentP 2 ξₘ (olct M τ η f) = momentP (2 * 1) ξₘ (olct M τ η f) := rfl
        rw [hmom, ← moment2p_eq_momentP, hppr, hV_sq]
      have hre_inner : RCLike.re ⟪U, V⟫_ℂ = -(E / 2) := by
        rw [L2.inner_def, ← integral_re (L2.integrable_inner U V)]
        simp only [RCLike.re_to_complex]
        have h1 : ∫ t : ℝ, (⟪U t, V t⟫_ℂ).re = ∫ t : ℝ, (u t * starRingEnd ℂ (v t)).re := by
          refine integral_congr_ae ?_
          filter_upwards [hu_mem.coeFn_toLp, hg_memLp.coeFn_toLp] with t htu htv
          rw [htu, htv, RCLike.inner_apply]
          change (v t * starRingEnd ℂ (u t)).re = (u t * starRingEnd ℂ (v t)).re
          simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
          ring
        rw [h1]
        have h_lhs : ∫ t : ℝ, deriv (fun s : ℝ ↦ (s - tₘ) * (1 : ℝ)) t * ‖g t‖ ^ 2 = E := by
          simp_rw [hderiv_1, one_mul]
          exact integral_congr_ae (.of_forall fun t ↦ norm_sq_olctModChirp M τ ξₘ f t)
        have h_rhs : ∫ t : ℝ, (1 * (t - tₘ)) * (g t * starRingEnd ℂ (iteratedDeriv 1 g t)).re =
            ∫ t : ℝ, (u t * starRingEnd ℂ (v t)).re := by
          refine integral_congr_ae (.of_forall fun t ↦ ?_)
          dsimp only [u, v]
          rw [one_mul, mul_assoc, Complex.re_ofReal_mul]
        rw [h_lhs, h_rhs] at hibp
        linarith
      have hsq_eq := congrArg (· ^ 2) heq
      rw [mul_pow, Real.sq_sqrt (by rw [← hU_sq]; exact sq_nonneg _),
        Real.sq_sqrt (by rw [hfreq_eq]; exact mul_nonneg (sq_nonneg _) (sq_nonneg _)),
        mul_pow, div_pow, sq_abs, ← hU_sq, hfreq_eq] at hsq_eq
      have hprod_eq : ‖U‖ ^ 2 * ‖V‖ ^ 2 = (E / 2) ^ 2 := by
        have h1 : (M 0 1) ^ 2 * (‖U‖ ^ 2 * ‖V‖ ^ 2) = (M 0 1) ^ 2 * (E / 2) ^ 2 := by
          linarith
        exact mul_left_cancel₀ (pow_ne_zero 2 hb) h1
      have hUV_pos : 0 < ‖U‖ * ‖V‖ := by
        by_contra hle
        have h0 : ‖U‖ * ‖V‖ = 0 :=
          le_antisymm (not_lt.mp hle) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        have h0sq : ‖U‖ ^ 2 * ‖V‖ ^ 2 = 0 := by rw [← mul_pow, h0, zero_pow two_ne_zero]
        rw [h0sq] at hprod_eq
        nlinarith [sq_pos_of_pos (div_pos hE_pos two_pos)]
      have hU_pos : 0 < ‖U‖ := pos_of_mul_pos_left hUV_pos (norm_nonneg _)
      have hUV_eq : ‖U‖ * ‖V‖ = E / 2 := by
        have h1 : (‖U‖ * ‖V‖) ^ 2 = (E / 2) ^ 2 := by rw [mul_pow, hprod_eq]
        nlinarith [hUV_pos, div_pos hE_pos two_pos]
      let c : ℝ := ‖V‖ / ‖U‖
      let cₚ : ℝ := c / 2
      have hc_pos : 0 < c := div_pos (pos_of_mul_pos_right hUV_pos (norm_nonneg _)) hU_pos
      have hcₚ_pos : 0 < cₚ := div_pos hc_pos two_pos
      have hsum_norm : ‖V + (c : ℂ) • U‖ ^ 2 = 0 := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          Complex.conj_ofReal, map_add, RCLike.re_to_complex, Complex.add_re,
          Complex.re_ofReal_mul]
        have hVV : (⟪V, V⟫_ℂ).re = ‖V‖ ^ 2 := by
          simpa only [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) V
        have hUU : (⟪U, U⟫_ℂ).re = ‖U‖ ^ 2 := by
          simpa only [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) U
        have hVU : (⟪V, U⟫_ℂ).re = (⟪U, V⟫_ℂ).re := by
          rw [← inner_conj_symm U V]
          exact Complex.conj_re _
        have hre1 : (⟪U, V⟫_ℂ).re = -(‖U‖ * ‖V‖) := by
          simpa only [RCLike.re_to_complex, hUV_eq] using hre_inner
        rw [hVV, hUU, hVU, hre1]
        dsimp only [c]
        field_simp [hU_pos.ne']
        ring
      have hLp0 : V + (c : ℂ) • U = 0 := by
        rw [sq_eq_zero_iff, norm_eq_zero] at hsum_norm
        exact hsum_norm
      have hae0 : (fun t : ℝ ↦ v t + (c : ℂ) * u t) =ᵐ[volume] 0 := by
        have hcoe0 : ⇑(V + (c : ℂ) • U) =ᵐ[volume] (0 : ℝ → ℂ) := by
          rw [hLp0]
          exact Lp.coeFn_zero ℂ 2 volume
        filter_upwards [hcoe0, Lp.coeFn_add V ((c : ℂ) • U), hg_memLp.coeFn_toLp,
          Lp.coeFn_smul (c : ℂ) U, hu_mem.coeFn_toLp] with t h0 hadd hv' hsm hu'
        have h1 : (V + (c : ℂ) • U) t = v t + (c : ℂ) * u t := by
          rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hv', hu']
        rw [← h1]
        exact h0
      have hcont_sum : Continuous (fun t : ℝ ↦ v t + (c : ℂ) * u t) :=
        (hg_cd.continuous_iteratedDeriv 1 le_rfl).add
          (continuous_const.mul
            ((Complex.ofRealCLM.continuous.comp (continuous_id.sub continuous_const)).mul
              hg_cd.continuous))
      have hpt_sum : ∀ t : ℝ, v t + (c : ℂ) * u t = 0 := by
        intro t
        by_contra hne
        have hopen : IsOpen {s : ℝ | v s + (c : ℂ) * u s ≠ 0} :=
          hcont_sum.isOpen_preimage _ isOpen_ne
        have hpos_m : 0 < volume {s : ℝ | v s + (c : ℂ) * u s ≠ 0} :=
          hopen.measure_pos volume ⟨t, hne⟩
        have hnull : volume {s : ℝ | v s + (c : ℂ) * u s ≠ 0} = 0 := by
          rw [← ae_iff]
          exact hae0
        exact hpos_m.ne' hnull
      let q : ℝ → ℂ := fun t ↦ Complex.exp ((cₚ * (t - tₘ) ^ 2 : ℝ) : ℂ) * g t
      have hq_deriv : ∀ t : ℝ, HasDerivAt q 0 t := fun t ↦ by
        have hpoly : HasDerivAt (fun s : ℝ ↦ cₚ * (s - tₘ) ^ 2) (2 * cₚ * (t - tₘ)) t :=
          ((((hasDerivAt_id t).sub_const tₘ).pow 2).const_mul cₚ).congr_deriv (by simp; ring)
        have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp ((cₚ * (s - tₘ) ^ 2 : ℝ) : ℂ))
            ((((2 * cₚ * (t - tₘ) : ℝ) : ℂ)) * Complex.exp ((cₚ * (t - tₘ) ^ 2 : ℝ) : ℂ)) t := by
          refine ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hpoly).cexp).congr_deriv ?_
          simp only [Function.comp_apply, Complex.ofRealCLM_apply]
          ring
        have hgd : HasDerivAt g (-((c : ℂ) * u t)) t := by
          have hvt : v t = -((c : ℂ) * u t) := eq_neg_of_add_eq_zero_left (hpt_sum t)
          dsimp only [v] at hvt
          rw [iteratedDeriv_one] at hvt
          rw [← hvt]
          exact (hg_cd.differentiable one_ne_zero t).hasDerivAt
        convert hexp.mul hgd using 1
        dsimp only [u, cₚ]
        push_cast
        ring
      have hq_const : ∀ t : ℝ, q t = q tₘ := fun t ↦
        is_const_of_deriv_eq_zero
          (fun x ↦ (hq_deriv x).differentiableAt)
          (fun x ↦ (hq_deriv x).deriv)
          t tₘ
      refine ⟨q tₘ, cₚ, hcₚ_pos, fun t ↦ ?_⟩
      have hgt : g t = q tₘ * ((Real.exp (-cₚ * (t - tₘ) ^ 2) : ℝ) : ℂ) := by
        have h1 : Complex.exp ((cₚ * (t - tₘ) ^ 2 : ℝ) : ℂ) * g t = q tₘ := hq_const t
        have h2 := congrArg (Complex.exp (-((cₚ * (t - tₘ) ^ 2 : ℝ) : ℂ)) * ·) h1
        rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul] at h2
        rw [h2, mul_comm, Complex.ofReal_exp]
        congr 2
        push_cast
        ring
      have hft : f t = g t * Complex.exp ((((ξₘ - τ) / M 0 1 * t -
          M 0 0 / (2 * M 0 1) * t ^ 2 : ℝ) : ℂ) * Complex.I) := by
        dsimp only [g]
        rw [olctModChirp_def, olctChirp_def]
        have hexp0 :
            -((ξₘ - τ) / M 0 1 * t : ℝ) * Complex.I +
              (M 0 0 / (2 * M 0 1) * t ^ 2 : ℝ) * Complex.I +
              (((ξₘ - τ) / M 0 1 * t - M 0 0 / (2 * M 0 1) * t ^ 2 : ℝ) : ℂ) * Complex.I = 0 := by
          push_cast
          ring
        calc f t = f t * Complex.exp 0 := by simp
          _ = f t * (Complex.exp (-((ξₘ - τ) / M 0 1 * t : ℝ) * Complex.I) *
                Complex.exp ((M 0 0 / (2 * M 0 1) * t ^ 2 : ℝ) * Complex.I) *
                Complex.exp ((((ξₘ - τ) / M 0 1 * t -
                  M 0 0 / (2 * M 0 1) * t ^ 2 : ℝ) : ℂ) * Complex.I)) := by
              rw [← Complex.exp_add, ← Complex.exp_add, hexp0]
          _ = _ := by ring
      rw [hft, hgt]
  · rintro ⟨c₀, cₚ, hcₚ, hf_eq⟩
    have hf_fun : f = fun t : ℝ ↦
        c₀ * ((Real.exp (-cₚ * (t - tₘ) ^ 2) : ℝ) : ℂ) *
          Complex.exp ((((ξₘ - τ) / M 0 1 * t -
            M 0 0 / (2 * M 0 1) * t ^ 2 : ℝ) : ℂ) * Complex.I) :=
      funext hf_eq
    have hmod_eq : g = fun t : ℝ ↦ c₀ * ((Real.exp (-cₚ * (t - tₘ) ^ 2) : ℝ) : ℂ) := by
      ext t
      dsimp only [g]
      rw [olctModChirp_def, olctChirp_def, hf_fun]
      dsimp only
      have hexp0 :
          -((ξₘ - τ) / M 0 1 * t : ℝ) * Complex.I +
            (M 0 0 / (2 * M 0 1) * t ^ 2 : ℝ) * Complex.I +
            (((ξₘ - τ) / M 0 1 * t - M 0 0 / (2 * M 0 1) * t ^ 2 : ℝ) : ℂ) * Complex.I = 0 := by
        push_cast
        ring
      calc Complex.exp (-((ξₘ - τ) / M 0 1 * t : ℝ) * Complex.I) *
            (Complex.exp ((M 0 0 / (2 * M 0 1) * t ^ 2 : ℝ) * Complex.I) *
              (c₀ * ((Real.exp (-cₚ * (t - tₘ) ^ 2) : ℝ) : ℂ) *
                Complex.exp ((((ξₘ - τ) / M 0 1 * t -
                  M 0 0 / (2 * M 0 1) * t ^ 2 : ℝ) : ℂ) * Complex.I)))
          = c₀ * ((Real.exp (-cₚ * (t - tₘ) ^ 2) : ℝ) : ℂ) *
              Complex.exp (-((ξₘ - τ) / M 0 1 * t : ℝ) * Complex.I +
                (M 0 0 / (2 * M 0 1) * t ^ 2 : ℝ) * Complex.I +
                (((ξₘ - τ) / M 0 1 * t -
                  M 0 0 / (2 * M 0 1) * t ^ 2 : ℝ) : ℂ) * Complex.I) := by
            rw [Complex.exp_add, Complex.exp_add]; ring
        _ = c₀ * ((Real.exp (-cₚ * (t - tₘ) ^ 2) : ℝ) : ℂ) := by
            rw [hexp0, Complex.exp_zero, mul_one]
    have hnorm_f : ∀ t : ℝ, ‖f t‖ ^ 2 = ‖c₀‖ ^ 2 * Real.exp (-2 * cₚ * (t - tₘ) ^ 2) := fun t ↦ by
      rw [hf_fun]
      dsimp only
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), Complex.norm_exp_ofReal_mul_I, mul_one, mul_pow,
        ← Real.exp_nat_mul]
      congr 2
      ring
    have hderiv_mod : ∀ t : ℝ, iteratedDeriv 1 g t =
        c₀ * (((-2 * cₚ * (t - tₘ) * Real.exp (-cₚ * (t - tₘ) ^ 2) : ℝ) : ℂ)) := fun t ↦ by
      rw [hmod_eq, iteratedDeriv_one]
      have hd1 : HasDerivAt (fun s : ℝ ↦ -cₚ * (s - tₘ) ^ 2) (-2 * cₚ * (t - tₘ)) t :=
        ((((hasDerivAt_id t).sub_const tₘ).pow 2).const_mul (-cₚ)).congr_deriv (by simp; ring)
      have hd2 : HasDerivAt (fun s : ℝ ↦ ((Real.exp (-cₚ * (s - tₘ) ^ 2) : ℝ) : ℂ))
          (((-2 * cₚ * (t - tₘ) * Real.exp (-cₚ * (t - tₘ) ^ 2) : ℝ) : ℂ)) t :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd1.exp).congr_deriv (by simp; ring)
      exact (hd2.const_mul c₀).deriv
    have hwt_val : weightedMoment2p (fun _ ↦ 1) 1 tₘ f =
        ‖c₀‖ ^ 2 * (Real.sqrt (Real.pi / (2 * cₚ)) / (4 * cₚ)) := by
      rw [weightedMoment2p_def]
      have h1 : ∫ t : ℝ, (1 : ℝ) ^ 2 * (t - tₘ) ^ (2 * 1) * ‖f t‖ ^ 2 =
          ‖c₀‖ ^ 2 * ∫ t : ℝ, (t - tₘ) ^ 2 * Real.exp (-2 * cₚ * (t - tₘ) ^ 2) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        dsimp only
        rw [hnorm_f]
        ring
      rw [h1, integral_sub_right_eq_self (fun t : ℝ ↦ t ^ 2 * Real.exp (-2 * cₚ * t ^ 2)) tₘ,
        gaussian_integral_sq_weighted cₚ hcₚ]
    have hfreq_val : momentP 2 ξₘ (olct M τ η f) =
        (M 0 1) ^ 2 * (4 * cₚ ^ 2 * ‖c₀‖ ^ 2) *
          (Real.sqrt (Real.pi / (2 * cₚ)) / (4 * cₚ)) := by
      have hmom2 : momentP 2 ξₘ (olct M τ η f) = momentP (2 * 1) ξₘ (olct M τ η f) := rfl
      rw [hmom2, ← moment2p_eq_momentP]
      simp only [Nat.mul_one] at hppr ⊢
      rw [hppr]
      have h1 : ∫ t : ℝ, ‖iteratedDeriv 1 g t‖ ^ 2 =
          (4 * cₚ ^ 2 * ‖c₀‖ ^ 2) * ∫ t : ℝ, (t - tₘ) ^ 2 * Real.exp (-2 * cₚ * (t - tₘ) ^ 2) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        dsimp only
        rw [hderiv_mod, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow,
          mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]
        ring_nf
      rw [h1, integral_sub_right_eq_self (fun t : ℝ ↦ t ^ 2 * Real.exp (-2 * cₚ * t ^ 2)) tₘ,
        gaussian_integral_sq_weighted cₚ hcₚ]
      ring
    have hrhs_int :
        ∫ t : ℝ, deriv (fun s : ℝ ↦ (s - tₘ) * (1 : ℝ)) t * ‖f t‖ ^ 2 =
          ‖c₀‖ ^ 2 * Real.sqrt (Real.pi / (2 * cₚ)) := by
      have h1 : (fun t : ℝ ↦ deriv (fun s : ℝ ↦ (s - tₘ) * (1 : ℝ)) t * ‖f t‖ ^ 2) =
          fun t : ℝ ↦ ‖c₀‖ ^ 2 * Real.exp (-(2 * cₚ) * (t - tₘ) ^ 2) := by
        ext t
        have hd : deriv (fun s : ℝ ↦ (s - tₘ) * (1 : ℝ)) t = 1 := by simp
        rw [hd, one_mul, hnorm_f]
        ring_nf
      rw [h1, integral_const_mul,
        integral_sub_right_eq_self (fun t : ℝ ↦ Real.exp (-(2 * cₚ) * t ^ 2)) tₘ,
        integral_gaussian (2 * cₚ)]
    have hprod_sq :
        (weightedMoment2p (fun _ ↦ 1) 1 tₘ f) * (momentP 2 ξₘ (olct M τ η f)) =
          ((|M 0 1| / 2) * (‖c₀‖ ^ 2 * Real.sqrt (Real.pi / (2 * cₚ)))) ^ 2 := by
      rw [hwt_val, hfreq_val, mul_pow, div_pow, sq_abs]
      field_simp [hcₚ.ne']
      ring
    rw [hrhs_int, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)),
      ← Real.sqrt_mul (by rw [hwt_val]; positivity), hprod_sq,
      Real.sqrt_sq (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)))]

/-- **Corollary 1 (Schwartz `↔` equality characterization for $\omega = 1$)** (`\label{co1}`,
repaired `\eqref{72}`). -/
theorem olct_schwartz_hpw_order_one_equality {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (τ η tₘ ξₘ : ℝ)
    (f : 𝓢(ℝ, ℂ)) :
    Real.sqrt (weightedMoment2p (fun _ ↦ 1) 1 tₘ f) * Real.sqrt (momentP 2 ξₘ (olct M τ η f)) =
        (|M 0 1| / 2) *
          |∫ t : ℝ, deriv (fun s : ℝ ↦ (s - tₘ) * (1 : ℝ)) t * ‖f t‖ ^ 2| ↔
      ∃ c₀ : ℂ, ∃ cₚ : ℝ, 0 < cₚ ∧ ∀ t : ℝ, f t =
        c₀ * ((Real.exp (-cₚ * (t - tₘ) ^ 2) : ℝ) : ℂ) *
          Complex.exp ((((ξₘ - τ) / M 0 1 * t -
            M 0 0 / (2 * M 0 1) * t ^ 2 : ℝ) : ℂ) * Complex.I) := by
  have hwt : Integrable (fun t : ℝ ↦ (t - tₘ) ^ 2 * ‖f t‖ ^ 2) volume := by
    have htg : Function.HasTemperateGrowth (fun t : ℝ ↦ t - tₘ) :=
      Function.HasTemperateGrowth.id'.sub (Function.HasTemperateGrowth.const tₘ)
    let ψ : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun t : ℝ ↦ t - tₘ) f
    refine ((ψ.memLp 2 volume).integrable_norm_pow two_ne_zero).congr (.of_forall fun t ↦ ?_)
    dsimp only [ψ]
    rw [SchwartzMap.smulLeftCLM_apply_apply htg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  let g₀ : 𝓢(ℝ, ℂ) := olctChirpSchwartz M f
  have hg₀_coe : (g₀ : ℝ → ℂ) = olctChirp M f := olctChirpSchwartz_coe M f
  have hg₀_cd : ContDiff ℝ 1 (olctChirp M f) := by
    rw [← hg₀_coe]
    exact (g₀.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)
  have hg₀_memLp : ∀ k ≤ 1, MemLp (iteratedDeriv k (olctChirp M f)) 2 volume := by
    intro k hk
    rw [← hg₀_coe]
    interval_cases k
    · simpa only [iteratedDeriv_zero] using g₀.memLp 2 volume
    · refine ((SchwartzMap.derivCLM ℝ ℂ g₀).memLp 2 volume).ae_eq (.of_forall fun t ↦ ?_)
      rw [iteratedDeriv_one]
      rfl
  have hmod_fun : olctModChirp M τ ξₘ f = fun s : ℝ ↦
      Complex.exp (-((2 * Real.pi * olctShiftFreq M τ ξₘ * s : ℝ) : ℂ) * Complex.I) *
        olctChirp M f s :=
    funext fun s ↦ olctModChirp_eq_fourierMod M τ ξₘ f s
  have hg_cd : ContDiff ℝ 1 (olctModChirp M τ ξₘ f) := by
    rw [hmod_fun]
    exact contDiff_modulate_real (2 * Real.pi * olctShiftFreq M τ ξₘ) hg₀_cd
  have hg_memLp : MemLp (iteratedDeriv 1 (olctModChirp M τ ξₘ f)) 2 volume := by
    rw [hmod_fun]
    exact memLp_iteratedDeriv_modulate_real (2 * Real.pi * olctShiftFreq M τ ξₘ) hg₀_cd
      hg₀_memLp 1 le_rfl
  exact olct_hpw_order_one_equality hb τ η tₘ ξₘ f.integrable (f.memLp 2 volume) hwt hg_cd hg_memLp

/-- **Corollary 2 (general $L^1 \cap L^2$ form)** (`\label{86}`, `\eqref{86}`): first-order
($p = 1$) unweighted ($\omega(t) = 1$) Heisenberg uncertainty principle in the OLCT domain for
any $f \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ with finite spatial and OLCT frequency second
moments:
$$(\mu_2)_{1, |f|^2} (\mu_2)_{|O_f^J|^2} \ge \frac{b^2}{4} \|f\|_2^4.$$ -/
theorem olct_heisenberg_order_one {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (τ η tₘ ξₘ : ℝ)
    {f : ℝ → ℂ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (ht_mom : Integrable (fun t : ℝ ↦ (t - tₘ) ^ 2 * ‖f t‖ ^ 2) volume)
    (hF_mom : Integrable (fun ξ : ℝ ↦ (ξ - ξₘ) ^ 2 * ‖olct M τ η f ξ‖ ^ 2) volume) :
    ((M 0 1) ^ 2 / 4) * (signalEnergy f) ^ 2 ≤
      weightedMoment2p (fun _ ↦ 1) 1 tₘ f * momentP 2 ξₘ (olct M τ η f) := by
  let g₀ : ℝ → ℂ := olctChirp M f
  let σₘ : ℝ := olctShiftFreq M τ ξₘ
  let c : ℝ := 2 * Real.pi * M 0 1
  have hc : c ≠ 0 := by positivity [hb]
  have hg₀_cont : Continuous (fun t : ℝ ↦
      Complex.exp ((M 0 0 / (2 * M 0 1) * t ^ 2 : ℝ) * Complex.I)) := by fun_prop
  have hg₀₁ : Integrable g₀ volume :=
    hf₁.norm.mono' (hg₀_cont.aestronglyMeasurable.mul hf₁.aestronglyMeasurable)
      (.of_forall fun t ↦ by dsimp only [g₀]; rw [olctChirp_def, norm_mul,
        Complex.norm_exp_ofReal_mul_I, one_mul])
  have hg₀₂ : MemLp g₀ 2 volume :=
    hf₂.mono (hg₀_cont.aestronglyMeasurable.mul hf₂.aestronglyMeasurable)
      (.of_forall fun t ↦ by dsimp only [g₀]; rw [olctChirp_def, norm_mul,
        Complex.norm_exp_ofReal_mul_I, one_mul])
  have hx_g₀ : Integrable (fun t : ℝ ↦ ⟪t - tₘ, (1 : ℝ)⟫_ℝ ^ 2 * ‖g₀ t‖ ^ 2) volume := by
    refine ht_mom.congr (.of_forall fun t ↦ ?_)
    dsimp only [g₀]
    rw [RCLike.inner_apply, conj_trivial, one_mul, norm_sq_olctChirp]
  have hnorm_olct_sq : ∀ ξ : ℝ,
      ‖olct M τ η f ξ‖ ^ 2 = |c|⁻¹ * ‖𝓕 g₀ ((ξ - τ) / c)‖ ^ 2 := fun ξ ↦ by
    rw [olct_eq_olct1D_of_ne_zero hb, olct1D_eq_chirp_bochnerFourier hb]
    have hchirp_eq : (fun t : ℝ ↦
        Complex.exp (((M 0 0 * t ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) * f t) = g₀ := by
      ext t
      dsimp only [g₀]
      rw [olctChirp_def]
      congr 2
      push_cast
      ring
    rw [hchirp_eq, bochnerFourier_eq_smul_fourier, Module.finrank_self, Nat.cast_one]
    have hnorm_phase : ‖lctPhaseFactor (M 0 1)‖ = 1 := norm_lctPhaseFactor hb
    have hnorm_exp1 : ‖Complex.exp (((η * ξ : ℝ) : ℂ) * Complex.I)‖ = 1 :=
      Complex.norm_exp_ofReal_mul_I _
    have hnorm_exp2 : ‖Complex.exp (((M 1 1 * (ξ - τ) ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)‖ =
        1 :=
      Complex.norm_exp_ofReal_mul_I _
    have hpi : (2 * Real.pi : ℝ) > 0 := Real.two_pi_pos
    have hb_pos : 0 < |M 0 1| := abs_pos.mpr hb
    rw [norm_mul, norm_mul, norm_mul, norm_mul, hnorm_phase, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hb_pos.le _), hnorm_exp1, mul_one, hnorm_exp2,
      mul_one, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hpi.le _), mul_pow, mul_pow,
      ← Real.rpow_natCast (|M 0 1| ^ (-(1 / 2 : ℝ))) 2,
      ← Real.rpow_natCast ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) 2,
      ← Real.rpow_mul hb_pos.le, ← Real.rpow_mul hpi.le,
      show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 from by norm_num,
      show (-(1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = -1 from by norm_num,
      Real.rpow_neg_one, Real.rpow_neg_one, ← mul_assoc, ← mul_inv]
    congr 1
    · dsimp only [c]
      rw [abs_mul, abs_of_pos hpi, mul_comm]
    · congr 2
      rw [smul_eq_mul]
      dsimp only [c]
      field_simp [hb, Real.pi_ne_zero]
  let F : ℝ → ℝ := fun ξ ↦ (ξ - ξₘ) ^ 2 * ‖olct M τ η f ξ‖ ^ 2
  have hF_eval : ∀ σ : ℝ, F (c * σ + τ) = |c| * ((σ - σₘ) ^ 2 * ‖𝓕 g₀ σ‖ ^ 2) := fun σ ↦ by
    dsimp only [F]
    rw [hnorm_olct_sq (c * σ + τ)]
    have harg : (c * σ + τ - τ) / c = σ := by
      rw [add_sub_cancel_right, mul_div_cancel_left₀ σ hc]
    have hsub : c * σ + τ - ξₘ = c * (σ - σₘ) := by
      dsimp only [σₘ, c]
      rw [olctShiftFreq_def]
      have hpi_b : 2 * Real.pi * M 0 1 ≠ 0 := hc
      field_simp [hpi_b]
      ring
    rw [harg, hsub, mul_pow, ← sq_abs c]
    have hc_pos : 0 < |c| := abs_pos.mpr hc
    field_simp [hc_pos.ne']
  have hξ_g₀ : Integrable (fun σ : ℝ ↦ ⟪σ - σₘ, (1 : ℝ)⟫_ℝ ^ 2 * ‖𝓕 g₀ σ‖ ^ 2) volume := by
    have hcomp : Integrable (fun σ : ℝ ↦ F (c * σ + τ)) volume :=
      (hF_mom.comp_add_right τ).comp_mul_left' hc
    refine ((hcomp.const_mul |c|⁻¹)).congr (.of_forall fun σ ↦ ?_)
    dsimp only
    rw [hF_eval σ, ← mul_assoc, inv_mul_cancel₀ (abs_pos.mpr hc).ne', one_mul,
      RCLike.inner_apply, conj_trivial, one_mul]
  have hmom_rel :
      momentP 2 ξₘ (olct M τ η f) =
        c ^ 2 * ∫ σ : ℝ, ⟪σ - σₘ, (1 : ℝ)⟫_ℝ ^ 2 * ‖𝓕 g₀ σ‖ ^ 2 := by
    have hF_eq : momentP 2 ξₘ (olct M τ η f) = ∫ ξ : ℝ, F ξ := by
      rw [momentP_def]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp only [F]
      rw [sq_abs]
    have hscale := Measure.integral_comp_mul_left (fun y : ℝ ↦ F (y + τ)) c
    have htrans : ∫ ξ : ℝ, F ξ = ∫ y : ℝ, F (y + τ) :=
      (integral_add_right_eq_self F τ).symm
    have h1 : ∫ σ : ℝ, F (c * σ + τ) = |c| * ∫ σ : ℝ, (σ - σₘ) ^ 2 * ‖𝓕 g₀ σ‖ ^ 2 := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall hF_eval)
    rw [hF_eq, htrans]
    have h2 : ∫ y : ℝ, F (y + τ) = |c| * ∫ σ : ℝ, F (c * σ + τ) := by
      rw [hscale, smul_eq_mul, abs_inv, ← mul_assoc, mul_inv_cancel₀ (abs_pos.mpr hc).ne', one_mul]
    rw [h2, h1, ← mul_assoc, ← sq, sq_abs]
    refine congrArg (c ^ 2 * ·) (integral_congr_ae (.of_forall fun σ ↦ ?_))
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, one_mul]
  have hdir := MeasureTheory.directional_heisenberg_uncertainty_of_integrable (E := ℝ)
    (e := (1 : ℝ)) norm_one tₘ σₘ hg₀₁ hg₀₂ hx_g₀ hξ_g₀
  have hE_g₀ : ∫ t : ℝ, ‖g₀ t‖ ^ 2 = signalEnergy f := by
    rw [signalEnergy_def]
    exact integral_congr_ae (.of_forall fun t ↦ norm_sq_olctChirp M f t)
  have hW_g₀ : ∫ t : ℝ, ⟪t - tₘ, (1 : ℝ)⟫_ℝ ^ 2 * ‖g₀ t‖ ^ 2 =
      weightedMoment2p (fun _ ↦ 1) 1 tₘ f := by
    rw [weightedMoment2p_def]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only [g₀]
    rw [RCLike.inner_apply, conj_trivial, one_mul, one_pow, one_mul, Nat.mul_one,
      norm_sq_olctChirp]
  rw [hE_g₀, hW_g₀] at hdir
  have h16 : (16 * Real.pi ^ 2 : ℝ) * weightedMoment2p (fun _ ↦ 1) 1 tₘ f *
      (∫ σ : ℝ, ⟪σ - σₘ, (1 : ℝ)⟫_ℝ ^ 2 * ‖𝓕 g₀ σ‖ ^ 2) =
      (4 / (M 0 1) ^ 2) * (weightedMoment2p (fun _ ↦ 1) 1 tₘ f * momentP 2 ξₘ (olct M τ η f)) := by
    rw [hmom_rel]
    dsimp only [c]
    field_simp [hb]
    ring
  rw [h16] at hdir
  have hmul := mul_le_mul_of_nonneg_left hdir (by positivity : (0 : ℝ) ≤ (M 0 1) ^ 2 / 4)
  have hid : ((M 0 1) ^ 2 / 4) * (4 / (M 0 1) ^ 2) = 1 := by
    field_simp [hb]
  calc ((M 0 1) ^ 2 / 4) * (signalEnergy f) ^ 2
      ≤ ((M 0 1) ^ 2 / 4) * ((4 / (M 0 1) ^ 2) *
          (weightedMoment2p (fun _ ↦ 1) 1 tₘ f * momentP 2 ξₘ (olct M τ η f))) := hmul
    _ = (((M 0 1) ^ 2 / 4) * (4 / (M 0 1) ^ 2)) *
          (weightedMoment2p (fun _ ↦ 1) 1 tₘ f * momentP 2 ξₘ (olct M τ η f)) := by ring
    _ = weightedMoment2p (fun _ ↦ 1) 1 tₘ f * momentP 2 ξₘ (olct M τ η f) := by rw [hid, one_mul]

/-- **Corollary 2 (unit-norm / mean-frequency specialization)** (`\label{86}`, `line 454`):
when $\|f\|_2 = 1$ and $\xi_m = \int_{\mathbb{R}} \xi \|O_f^J(\xi)\|^2\,\mathrm{d}\xi$, `\eqref{86}`
reduces to
$$(\mu_2)_{1, |f|^2} (\mu_2)_{|O_f^J|^2} \ge \frac{b^2}{4}.$$ -/
theorem olct_heisenberg_order_one_unit {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (τ η tₘ : ℝ)
    {f : ℝ → ℂ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hunit : signalEnergy f = 1)
    (ht_mom : Integrable (fun t : ℝ ↦ (t - tₘ) ^ 2 * ‖f t‖ ^ 2) volume)
    (hF_mom : Integrable
      (fun ξ : ℝ ↦ (ξ - ∫ s : ℝ, s * ‖olct M τ η f s‖ ^ 2) ^ 2 * ‖olct M τ η f ξ‖ ^ 2)
      volume) :
    let ξₘ : ℝ := ∫ s : ℝ, s * ‖olct M τ η f s‖ ^ 2
    (M 0 1) ^ 2 / 4 ≤ weightedMoment2p (fun _ ↦ 1) 1 tₘ f * momentP 2 ξₘ (olct M τ η f) := by
  intro ξₘ
  have h := olct_heisenberg_order_one hb τ η tₘ ξₘ hf₁ hf₂ ht_mom hF_mom
  simpa only [hunit, one_pow, mul_one] using h

/-- **Corollary 2 (Schwartz specialization)** (`\label{86}`, `\eqref{86}`). -/
theorem olct_schwartz_heisenberg_order_one {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (τ η tₘ ξₘ : ℝ)
    (f : 𝓢(ℝ, ℂ)) :
    ((M 0 1) ^ 2 / 4) * (signalEnergy f) ^ 2 ≤
      weightedMoment2p (fun _ ↦ 1) 1 tₘ f * momentP 2 ξₘ (olct M τ η f) := by
  have h1 := olct_schwartz_hpw_order_one hb τ η (Function.HasTemperateGrowth.const (1 : ℝ)) tₘ ξₘ f
  have hderiv : ∀ t : ℝ, deriv (fun s : ℝ ↦ (s - tₘ) * (1 : ℝ)) t = 1 := fun t ↦ by simp
  simp_rw [hderiv, one_mul] at h1
  change (|M 0 1| / 2) * |∫ t : ℝ, ‖f t‖ ^ 2| ≤ _ at h1
  rw [← signalEnergy_def] at h1
  have hE_nn : 0 ≤ signalEnergy f := by
    rw [signalEnergy_def]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  rw [abs_of_nonneg hE_nn] at h1
  have hwt_nn : 0 ≤ weightedMoment2p (fun _ ↦ 1) 1 tₘ f := by
    rw [weightedMoment2p_def]
    exact integral_nonneg fun t ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) (Even.pow_nonneg (even_two_mul 1) (t - tₘ)))
        (sq_nonneg _)
  have hmom_nn : 0 ≤ momentP 2 ξₘ (olct M τ η f) := by
    rw [momentP_def]
    exact integral_nonneg fun _ ↦ mul_nonneg (pow_nonneg (abs_nonneg _) _) (sq_nonneg _)
  have hsq := pow_le_pow_left₀
    (mul_nonneg (div_nonneg (abs_nonneg _) (by norm_num)) hE_nn) h1 2
  rw [mul_pow, div_pow, sq_abs, mul_pow, Real.sq_sqrt hwt_nn, Real.sq_sqrt hmom_nn] at hsq
  simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using hsq

/-- **Corollary 3 (term-for-term reduction equations)** (`line 457`): at the Fourier parameter
`Matrix.SpecialLinearGroup.fourierMatrix` ($a = 0, b = 1, c = -1, d = 0$) with zero offsets
$\tau = \eta = 0$ and angular frequency center $\xi_m = 2\pi \nu_m$, both sides of Theorem 3.2
(`olct_hpw_2p`) agree identically with `\eqref{2.2.1}` (`fourier_hpw_2p`) for any `f : ℝ → ℂ` and
`ω : ℝ → ℝ`. -/
theorem olct_hpw_2p_fourier_reduction_eq {p : ℕ} (hp : 1 ≤ p) (ω : ℝ → ℝ) (tₘ νₘ : ℝ)
    (f : ℝ → ℂ) :
    (|Matrix.SpecialLinearGroup.fourierMatrix 0 1| / (2 : ℝ) ^ (1 / (p : ℝ))) *
        (|lagrangeHpwSeries ω p tₘ
          (olctShiftFreq Matrix.SpecialLinearGroup.fourierMatrix 0 (2 * Real.pi * νₘ))
          (olctChirp Matrix.SpecialLinearGroup.fourierMatrix f)|) ^ (1 / (p : ℝ)) =
      (|lagrangeHpwSeries ω p tₘ νₘ f| / 2) ^ (1 / (p : ℝ)) ∧
    (weightedMoment2p ω p tₘ f) ^ (1 / (2 * (p : ℝ))) *
        (momentP (2 * p) (2 * Real.pi * νₘ)
          (olct Matrix.SpecialLinearGroup.fourierMatrix 0 0 f)) ^ (1 / (2 * (p : ℝ))) =
      2 * Real.pi *
        (weightedMoment2p ω p tₘ f) ^ (1 / (2 * (p : ℝ))) *
        (momentP (2 * p) νₘ (𝓕 f)) ^ (1 / (2 * (p : ℝ))) := by
  have hb : Matrix.SpecialLinearGroup.fourierMatrix 0 1 = 1 :=
    Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_one
  have ha : Matrix.SpecialLinearGroup.fourierMatrix 0 0 = 0 :=
    Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_zero
  have hshift :
      olctShiftFreq Matrix.SpecialLinearGroup.fourierMatrix 0 (2 * Real.pi * νₘ) = νₘ := by
    rw [olctShiftFreq_def, hb, sub_zero]
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [hpi]
  have hchirp : olctChirp Matrix.SpecialLinearGroup.fourierMatrix f = f := by
    ext t
    rw [olctChirp_def, ha, zero_div, zero_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      one_mul]
  constructor
  · rw [hb, abs_one, hshift, hchirp, Real.div_rpow (abs_nonneg _) (by norm_num)]
    ring
  · have hmom :
        momentP (2 * p) (2 * Real.pi * νₘ)
            (olct Matrix.SpecialLinearGroup.fourierMatrix 0 0 f) =
          (2 * Real.pi) ^ (2 * p) * momentP (2 * p) νₘ (𝓕 f) := by
      rw [← moment2p_eq_momentP, ← moment2p_eq_momentP]
      have hscale := Measure.integral_comp_mul_left
        (fun ξ : ℝ ↦ (ξ - 2 * Real.pi * νₘ) ^ (2 * p) *
          ‖olct Matrix.SpecialLinearGroup.fourierMatrix 0 0 f ξ‖ ^ 2)
        (2 * Real.pi)
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have habs : |2 * Real.pi| = 2 * Real.pi := abs_of_pos (by positivity)
      have hsub_int :
          ∫ y : ℝ, (y - 2 * Real.pi * νₘ) ^ (2 * p) *
              ‖olct Matrix.SpecialLinearGroup.fourierMatrix 0 0 f y‖ ^ 2 =
            (2 * Real.pi) * ∫ ν : ℝ, (2 * Real.pi * ν - 2 * Real.pi * νₘ) ^ (2 * p) *
              ‖olct Matrix.SpecialLinearGroup.fourierMatrix 0 0 f (2 * Real.pi * ν)‖ ^ 2 := by
        rw [hscale, smul_eq_mul, abs_inv, habs]
        field_simp [hpi]
      have hinner :
          ∫ ν : ℝ, (2 * Real.pi * ν - 2 * Real.pi * νₘ) ^ (2 * p) *
              ‖olct Matrix.SpecialLinearGroup.fourierMatrix 0 0 f (2 * Real.pi * ν)‖ ^ 2 =
            (2 * Real.pi) ^ (2 * p - 1) *
              ∫ ν : ℝ, (ν - νₘ) ^ (2 * p) * ‖(𝓕 f) ν‖ ^ 2 := by
        rw [← integral_const_mul ((2 * Real.pi) ^ (2 * p - 1))]
        refine integral_congr_ae (.of_forall fun ν ↦ ?_)
        dsimp only
        rw [norm_olct_fourier, MeasureTheory.bochnerFourier_eq_smul_fourier,
          Module.finrank_self, Nat.cast_one, smul_eq_mul, inv_mul_cancel_left₀ hpi,
          norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _),
          mul_pow, ← Real.rpow_natCast ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) 2,
          ← Real.rpow_mul (by positivity),
          show (-(1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = -1 from by norm_num, Real.rpow_neg_one]
        have hsub : 2 * Real.pi * ν - 2 * Real.pi * νₘ = 2 * Real.pi * (ν - νₘ) := by ring
        have hpow_split :
            (2 * Real.pi) ^ (2 * p) = (2 * Real.pi) ^ (2 * p - 1) * (2 * Real.pi) := by
          conv_lhs => rw [show 2 * p = (2 * p - 1) + 1 by omega, pow_add, pow_one]
        rw [hsub, mul_pow, hpow_split]
        field_simp [hpi]
      have hpow_tot : (2 * Real.pi) * (2 * Real.pi) ^ (2 * p - 1) = (2 * Real.pi) ^ (2 * p) := by
        conv_rhs => rw [show 2 * p = 1 + (2 * p - 1) by omega, pow_add, pow_one]
      rw [hsub_int, hinner, ← mul_assoc, hpow_tot]
    have hfmom_nn : 0 ≤ momentP (2 * p) νₘ (𝓕 f) := by
      rw [momentP_def]
      exact integral_nonneg fun ξ ↦ mul_nonneg (pow_nonneg (abs_nonneg _) _) (sq_nonneg _)
    rw [hmom, Real.mul_rpow (by positivity) hfmom_nn,
      ← Real.rpow_natCast (2 * Real.pi) (2 * p), ← Real.rpow_mul (by positivity),
      Nat.cast_mul, Nat.cast_ofNat, mul_one_div_cancel (by positivity : (2 : ℝ) * p ≠ 0),
      Real.rpow_one]
    ring

/-- **Corollary 3 (direct implication reducing Theorem 3.2 to `\eqref{2.2.1}`)** (`line 457`):
applying `olct_hpw_2p` at `Matrix.SpecialLinearGroup.fourierMatrix` ($a = 0, b = 1, c = -1, d = 0$),
offsets $\tau = \eta = 0$, and frequency center $\xi_m = 2\pi \nu_m$ derives the Fourier $2p$-order
HPW inequality `fourier_hpw_2p` directly. -/
theorem olct_hpw_2p_fourier_reduction {p : ℕ} (hp : 1 ≤ p) {ω : ℝ → ℝ} (hω : ContDiff ℝ p ω)
    (tₘ νₘ : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ p f) (hf₁ : Integrable f volume)
    (hf_memLp : ∀ k ≤ p, MemLp (iteratedDeriv k f) 2 volume)
    (hwt_int : Integrable (fun t : ℝ ↦ ω t ^ 2 * (t - tₘ) ^ (2 * p) * ‖f t‖ ^ 2) volume)
    (h_ibp_int : ∀ l ≤ p / 2, Integrable (fun t : ℝ ↦
      weightedPower ω p tₘ t *
        iteratedDeriv (p - 2 * l) (fun s : ℝ ↦ ‖iteratedDeriv l (fun r : ℝ ↦
          Complex.exp (-((2 * Real.pi * νₘ * r : ℝ) : ℂ) * Complex.I) * f r) s‖ ^ 2) t)
      volume)
    (h_bdry : ∀ l ≤ p / 2, ∀ r < p - 2 * l,
      Tendsto (fun t : ℝ ↦
        iteratedDeriv r (weightedPower ω p tₘ) t *
          iteratedDeriv (p - 2 * l - 1 - r) (fun s : ℝ ↦ ‖iteratedDeriv l (fun r : ℝ ↦
            Complex.exp (-((2 * Real.pi * νₘ * r : ℝ) : ℂ) * Complex.I) * f r) s‖ ^ 2) t)
        atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦
        iteratedDeriv r (weightedPower ω p tₘ) t *
          iteratedDeriv (p - 2 * l - 1 - r) (fun s : ℝ ↦ ‖iteratedDeriv l (fun r : ℝ ↦
            Complex.exp (-((2 * Real.pi * νₘ * r : ℝ) : ℂ) * Complex.I) * f r) s‖ ^ 2) t)
        atBot (𝓝 0))
    (hdiag : ∀ q ≤ p / 2, ∀ n ≤ q, Integrable (fun t : ℝ ↦
      iteratedDeriv (p - 2 * q) (weightedPower ω p tₘ) t * ‖iteratedDeriv n f t‖ ^ 2) volume)
    (hcross : ∀ q ≤ p / 2, ∀ i ≤ q, ∀ z ∈ Finset.Ioo i (q + 1), Integrable (fun t : ℝ ↦
      iteratedDeriv (p - 2 * q) (weightedPower ω p tₘ) t *
        (((-1 : ℂ) ^ ((q : ℂ) - ((i : ℂ) + (z : ℂ)) / 2) *
          iteratedDeriv i f t * starRingEnd ℂ (iteratedDeriv z f t)).re)) volume) :
    (|lagrangeHpwSeries ω p tₘ νₘ f| / 2) ^ (1 / (p : ℝ)) ≤
      2 * Real.pi *
        (weightedMoment2p ω p tₘ f) ^ (1 / (2 * (p : ℝ))) *
        (momentP (2 * p) νₘ (𝓕 f)) ^ (1 / (2 * (p : ℝ))) := by
  let F : SL(2, ℝ) := Matrix.SpecialLinearGroup.fourierMatrix
  have hb : F 0 1 ≠ 0 := by
    rw [Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_one]
    exact one_ne_zero
  have ha : F 0 0 = 0 := Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_zero
  have hb1 : F 0 1 = 1 := Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_one
  have hchirp : olctChirp F f = f := by
    ext t
    rw [olctChirp_def, ha, zero_div, zero_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      one_mul]
  have hmod : olctModChirp F 0 (2 * Real.pi * νₘ) f = fun r : ℝ ↦
      Complex.exp (-((2 * Real.pi * νₘ * r : ℝ) : ℂ) * Complex.I) * f r := by
    ext r
    rw [olctModChirp_def, hchirp, hb1, sub_zero, div_one]
  have holct := olct_hpw_2p hb 0 0 hp hω tₘ (2 * Real.pi * νₘ) hf₁ hwt_int
    (by rw [hchirp]; exact hf)
    (fun k hk ↦ by rw [hchirp]; exact hf_memLp k hk)
    (fun l hl ↦ by simp only [hmod]; exact h_ibp_int l hl)
    (fun l hl r hr ↦ by simp only [hmod]; exact h_bdry l hl r hr)
    (fun q hq n hn ↦ by rw [hchirp]; exact hdiag q hq n hn)
    (fun q hq i hi z hz ↦ by rw [hchirp]; exact hcross q hq i hi z hz)
  obtain ⟨hlhs, hrhs⟩ := olct_hpw_2p_fourier_reduction_eq hp ω tₘ νₘ f
  rwa [hlhs, hrhs] at holct

/-- **Corollary 3 (Schwartz specialization)** (`line 457`). -/
theorem olct_schwartz_hpw_2p_fourier_reduction {p : ℕ} (hp : 1 ≤ p) {ω : ℝ → ℝ}
    (hω : Function.HasTemperateGrowth ω) (tₘ νₘ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    (|lagrangeHpwSeries ω p tₘ νₘ f| / 2) ^ (1 / (p : ℝ)) ≤
      2 * Real.pi *
        (weightedMoment2p ω p tₘ f) ^ (1 / (2 * (p : ℝ))) *
        (momentP (2 * p) νₘ (𝓕 (f : ℝ → ℂ))) ^ (1 / (2 * (p : ℝ))) := by
  have hb : Matrix.SpecialLinearGroup.fourierMatrix 0 1 ≠ 0 := by
    rw [Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_one]
    exact one_ne_zero
  have holct := olct_schwartz_hpw_2p hb 0 0 hp hω tₘ (2 * Real.pi * νₘ) f
  obtain ⟨hlhs, hrhs⟩ := olct_hpw_2p_fourier_reduction_eq hp ω tₘ νₘ (f : ℝ → ℂ)
  rwa [hlhs, hrhs] at holct

end OlctHpw

end Papers.arxiv_2507_00010

end
