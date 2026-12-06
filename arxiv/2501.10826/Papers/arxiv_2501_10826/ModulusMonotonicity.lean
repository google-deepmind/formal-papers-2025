module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Lodone, "Phase variation and
   angular momentum of the Riemann, and, Dirichlet Xi functions", arXiv:2501.10826 (v1),
   https://arxiv.org/abs/2501.10826. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2501_10826.AngularMomentum

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Modulus Monotonicity Across the Critical Strip and Riemann–Siegel Approximation

Formalizes Section 3.3 (Eqs. `(3.7)–(3.8c)`, `\label{AngMomModQ3}`, `\label{VariazAngEModuloQ}`,
`\label{ZSinhECosh1}`, `\label{R0}`, `\label{CZero}`) of Giovanni Lodone, *"Phase variation and
angular momentum of the Riemann, and, Dirichlet Xi functions"* (`arXiv:2501.10826v1`).

## Main declarations

- `Papers.arxiv_2501_10826.hasDerivAt_normSq_stripPoint`: Cauchy–Riemann identity
  $\frac{\partial}{\partial \varepsilon}\|f(s(t, \varepsilon))\|^2 = 2\,\mathcal{L}[f](t,
  \varepsilon)$ (`\label{AngMomModQ3}`, Eq. `(3.7)`).
- `Papers.arxiv_2501_10826.hasDerivAt_log_normSq_stripPoint`: logarithmic modulus derivative
  $\frac{\partial}{\partial \varepsilon}\ln(\|f(s(t, \varepsilon))\|^2) =
  2\,\mathcal{L}[f](t, \varepsilon) / \|f(s(t, \varepsilon))\|^2$
  (`\label{VariazAngEModuloQ}`, Eq. `(3.8)`).
- `Papers.arxiv_2501_10826.strictMono_norm_of_sign_angularMomentum`,
  `Papers.arxiv_2501_10826.strictMono_norm_Icc_of_sign_angularMomentum`: strict monotonicity
  of $\|f(s(t, \varepsilon))\|$ in $\varepsilon$ from the sign of angular momentum.
- `Papers.arxiv_2501_10826.not_neg_angularMomentum_on_Ioo_of_monotoneOn`,
  `Papers.arxiv_2501_10826.not_pos_angularMomentum_on_Ioo_of_antitoneOn`,
  `Papers.arxiv_2501_10826.monotoneOn_norm_iff_nonneg_angularMomentum`,
  `Papers.arxiv_2501_10826.strictMono_norm_iff_sign_angularMomentum`: equivalence between
  monotonicity of $\|f(s(t, \varepsilon))\|$ across the critical strip and the sign of
  angular momentum.
- `Papers.arxiv_2501_10826.riemannSiegelScaleF`,
  `Papers.arxiv_2501_10826.riemannSiegelRemainderC0`,
  `Papers.arxiv_2501_10826.riemannSiegelRemainderR0`,
  `Papers.arxiv_2501_10826.riemannSiegelApproxZ`: approximate Riemann–Siegel expansion
  $Z(t, \varepsilon)$ and remainder $R_0(t)$, $C_0(p)$ (Eqs. `(3.8a)–(3.8c)`).
- `Papers.arxiv_2501_10826.riemannSiegelRemainderC0_zero`,
  `Papers.arxiv_2501_10826.riemannSiegelRemainderC0_one`,
  `Papers.arxiv_2501_10826.riemannSiegelRemainderC0_half`,
  `Papers.arxiv_2501_10826.riemannSiegelRemainderC0_half_lt_zero`: endpoint and midpoint
  values and ordering of $C_0(p)$ (`\label{CZero}`, Eq. `(3.8c)`).

## Source correspondence

- `AngMomPaper18Gen25-v1.tex`:
  - Subsection 3.3, Eq. `(3.7)` (`\label{AngMomModQ3}`): `hasDerivAt_normSq_stripPoint`,
    `angularMomentum_eq_half_deriv_normSq`.
  - Eq. `(3.8)` (`\label{VariazAngEModuloQ}`): `hasDerivAt_log_normSq_stripPoint`,
    `deriv_arctan_im_div_re_eq_half_deriv_log_normSq`.
  - Equivalence between modulus monotonicity along $\varepsilon$ and angular momentum sign:
    `strictMono_norm_of_sign_angularMomentum`, `strictMono_norm_Icc_of_sign_angularMomentum`,
    `not_neg_angularMomentum_on_Ioo_of_monotoneOn`,
    `not_pos_angularMomentum_on_Ioo_of_antitoneOn`,
    `monotoneOn_norm_iff_nonneg_angularMomentum`, `strictMono_norm_iff_sign_angularMomentum`.
  - Eqs. `(3.8a)–(3.8c)` (`\label{ZSinhECosh1}`, `\label{R0}`, `\label{CZero}`):
    `riemannSiegelScaleF`, `riemannSiegelRemainderC0`, `riemannSiegelRemainderR0`,
    `riemannSiegelApproxZ`, `riemannSiegelRemainderC0_zero`, `riemannSiegelRemainderC0_one`,
    `riemannSiegelRemainderC0_half`, `riemannSiegelRemainderC0_half_lt_zero`.
-/

public section

open Complex Real Filter Topology Set
open scoped ComplexConjugate

namespace Papers.arxiv_2501_10826

/-! ### Cauchy–Riemann modulus-squared derivative identities (`\label{AngMomModQ3}`) -/

private lemma hasDerivAt_comp_stripPoint_snd {f : ℂ → ℂ} {t ε : ℝ}
    (hf : DifferentiableAt ℂ f (stripPoint t ε)) :
    HasDerivAt (fun δ : ℝ ↦ f (stripPoint t δ)) (deriv f (stripPoint t ε)) ε := by
  have h1 := HasDerivAt.scomp ε hf.hasDerivAt (hasDerivAt_stripPoint_snd t ε)
  simpa [Function.comp_def, smul_eq_mul] using h1

private lemma hasDerivAt_normSq_stripPoint_of_differentiableAt {f : ℂ → ℂ} {t ε : ℝ}
    (hf : DifferentiableAt ℂ f (stripPoint t ε)) :
    HasDerivAt (fun δ : ℝ ↦ ‖f (stripPoint t δ)‖ ^ 2) (2 * angularMomentum f t ε) ε := by
  have hg := hasDerivAt_comp_stripPoint_snd hf
  have hre : HasDerivAt (fun δ : ℝ ↦ (f (stripPoint t δ)).re) (deriv f (stripPoint t ε)).re ε :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt ε hg
  have him : HasDerivAt (fun δ : ℝ ↦ (f (stripPoint t δ)).im) (deriv f (stripPoint t ε)).im ε :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt ε hg
  have hsum : HasDerivAt
      (fun δ : ℝ ↦ (f (stripPoint t δ)).re * (f (stripPoint t δ)).re +
        (f (stripPoint t δ)).im * (f (stripPoint t δ)).im)
      ((deriv f (stripPoint t ε)).re * (f (stripPoint t ε)).re +
        (f (stripPoint t ε)).re * (deriv f (stripPoint t ε)).re +
        ((deriv f (stripPoint t ε)).im * (f (stripPoint t ε)).im +
          (f (stripPoint t ε)).im * (deriv f (stripPoint t ε)).im)) ε :=
    (hre.mul hre).add (him.mul him)
  have hfn : (fun δ : ℝ ↦ (f (stripPoint t δ)).re * (f (stripPoint t δ)).re +
      (f (stripPoint t δ)).im * (f (stripPoint t δ)).im) =
      (fun δ : ℝ ↦ ‖f (stripPoint t δ)‖ ^ 2) := by
    ext δ
    rw [Complex.sq_norm, Complex.normSq_apply]
  rw [hfn] at hsum
  refine hsum.congr_deriv ?_
  rw [angularMomentum_of_differentiableAt hf, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- **Cauchy–Riemann modulus-squared derivative identity** (`\label{AngMomModQ3}`, Eq. `(3.7)`):
for any entire function $f$,
$$\frac{\partial}{\partial \varepsilon}\|f(s(t, \varepsilon))\|^2 =
2\,\mathcal{L}[f](t, \varepsilon).$$ -/
theorem hasDerivAt_normSq_stripPoint {f : ℂ → ℂ} (hf : Differentiable ℂ f) (t ε : ℝ) :
    HasDerivAt (fun δ : ℝ ↦ ‖f (stripPoint t δ)‖ ^ 2) (2 * angularMomentum f t ε) ε :=
  hasDerivAt_normSq_stripPoint_of_differentiableAt (hf (stripPoint t ε))

/-- Derivative form of Eq. `(3.7)`:
$\mathcal{L}[f](t, \varepsilon) = \frac{1}{2}\,\frac{\partial}{\partial \varepsilon}
\|f(s(t, \varepsilon))\|^2$. -/
theorem angularMomentum_eq_half_deriv_normSq {f : ℂ → ℂ} (hf : Differentiable ℂ f) (t ε : ℝ) :
    angularMomentum f t ε = (1 / 2) * deriv (fun δ : ℝ ↦ ‖f (stripPoint t δ)‖ ^ 2) ε := by
  rw [(hasDerivAt_normSq_stripPoint hf t ε).deriv]
  ring

/-- **Logarithmic modulus-squared derivative identity** (`\label{VariazAngEModuloQ}`, Eq. `(3.8)`):
away from zeros of an entire function $f$,
$$\frac{\partial}{\partial \varepsilon}\ln\!\left(\|f(s(t, \varepsilon))\|^2\right) =
2\,\frac{\mathcal{L}[f](t, \varepsilon)}{\|f(s(t, \varepsilon))\|^2}.$$ -/
theorem hasDerivAt_log_normSq_stripPoint {f : ℂ → ℂ} (hf : Differentiable ℂ f) {t ε : ℝ}
    (hne : f (stripPoint t ε) ≠ 0) :
    HasDerivAt (fun δ : ℝ ↦ Real.log (‖f (stripPoint t δ)‖ ^ 2))
      (2 * (angularMomentum f t ε / ‖f (stripPoint t ε)‖ ^ 2)) ε := by
  have hnorm_ne : ‖f (stripPoint t ε)‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  have hlog := (Real.hasDerivAt_log hnorm_ne).comp ε (hasDerivAt_normSq_stripPoint hf t ε)
  refine hlog.congr_deriv ?_
  ring

/-- Equality of horizontal phase derivative and vertical logarithmic-modulus derivative
(`\label{VariazAngEModuloQ}`, Eq. `(3.8)`): wherever $\mathrm{Re}\,f(s(t, \varepsilon)) \ne 0$,
$$\frac{\partial}{\partial t}\arctan\!\left(\frac{\mathrm{Im}\,f(s)}{\mathrm{Re}\,f(s)}\right)
= \frac{1}{2}\,\frac{\partial}{\partial \varepsilon}\ln\!\left(\|f(s)\|^2\right).$$ -/
theorem deriv_arctan_im_div_re_eq_half_deriv_log_normSq {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {t ε : ℝ} (hre : (f (stripPoint t ε)).re ≠ 0) :
    deriv (fun τ : ℝ ↦ Real.arctan ((f (stripPoint τ ε)).im / (f (stripPoint τ ε)).re)) t =
      (1 / 2) * deriv (fun δ : ℝ ↦ Real.log (‖f (stripPoint t δ)‖ ^ 2)) ε := by
  have hne : f (stripPoint t ε) ≠ 0 := by
    intro h0
    apply hre
    simp [h0]
  have hhor : DifferentiableAt ℝ (fun τ : ℝ ↦ f (stripPoint τ ε)) t := by
    have h1 := HasDerivAt.scomp t (hf (stripPoint t ε)).hasDerivAt (hasDerivAt_stripPoint_fst t ε)
    exact h1.differentiableAt
  rw [(hasDerivAt_arctan_im_div_re hhor hre).deriv, (hasDerivAt_log_normSq_stripPoint hf hne).deriv]
  ring

/-! ### Equivalence between modulus monotonicity in $\varepsilon$ and angular momentum sign -/

private lemma continuous_normSq_stripPoint {f : ℂ → ℂ} (hf : Differentiable ℂ f) (t : ℝ) :
    Continuous (fun δ : ℝ ↦ ‖f (stripPoint t δ)‖ ^ 2) := by
  have hstrip : Continuous (fun δ : ℝ ↦ stripPoint t δ) := by
    simp only [stripPoint_def]
    fun_prop
  have hc : Continuous (fun δ : ℝ ↦ f (stripPoint t δ)) := hf.continuous.comp hstrip
  exact (continuous_norm.comp hc).pow 2

private lemma strictMonoOn_norm_of_strictMonoOn_normSq {f : ℂ → ℂ} {t : ℝ} {s : Set ℝ}
    (hsq : StrictMonoOn (fun δ : ℝ ↦ ‖f (stripPoint t δ)‖ ^ 2) s) :
    StrictMonoOn (fun δ : ℝ ↦ ‖f (stripPoint t δ)‖) s := by
  intro a ha b hb hab
  have hlt : ‖f (stripPoint t a)‖ ^ 2 < ‖f (stripPoint t b)‖ ^ 2 := hsq ha hb hab
  have ha0 : 0 ≤ ‖f (stripPoint t a)‖ := norm_nonneg _
  have hb0 : 0 ≤ ‖f (stripPoint t b)‖ := norm_nonneg _
  nlinarith

private lemma strictAntiOn_norm_of_strictAntiOn_normSq {f : ℂ → ℂ} {t : ℝ} {s : Set ℝ}
    (hsq : StrictAntiOn (fun δ : ℝ ↦ ‖f (stripPoint t δ)‖ ^ 2) s) :
    StrictAntiOn (fun δ : ℝ ↦ ‖f (stripPoint t δ)‖) s := by
  intro a ha b hb hab
  have hlt : ‖f (stripPoint t b)‖ ^ 2 < ‖f (stripPoint t a)‖ ^ 2 := hsq ha hb hab
  have ha0 : 0 ≤ ‖f (stripPoint t a)‖ := norm_nonneg _
  have hb0 : 0 ≤ ‖f (stripPoint t b)‖ := norm_nonneg _
  nlinarith

private lemma monotoneOn_norm_of_monotoneOn_normSq {f : ℂ → ℂ} {t : ℝ} {s : Set ℝ}
    (hsq : MonotoneOn (fun δ : ℝ ↦ ‖f (stripPoint t δ)‖ ^ 2) s) :
    MonotoneOn (fun δ : ℝ ↦ ‖f (stripPoint t δ)‖) s := by
  intro a ha b hb hab
  have hle : ‖f (stripPoint t a)‖ ^ 2 ≤ ‖f (stripPoint t b)‖ ^ 2 := hsq ha hb hab
  have ha0 : 0 ≤ ‖f (stripPoint t a)‖ := norm_nonneg _
  have hb0 : 0 ≤ ‖f (stripPoint t b)‖ := norm_nonneg _
  nlinarith

private lemma antitoneOn_norm_of_antitoneOn_normSq {f : ℂ → ℂ} {t : ℝ} {s : Set ℝ}
    (hsq : AntitoneOn (fun δ : ℝ ↦ ‖f (stripPoint t δ)‖ ^ 2) s) :
    AntitoneOn (fun δ : ℝ ↦ ‖f (stripPoint t δ)‖) s := by
  intro a ha b hb hab
  have hle : ‖f (stripPoint t b)‖ ^ 2 ≤ ‖f (stripPoint t a)‖ ^ 2 := hsq ha hb hab
  have ha0 : 0 ≤ ‖f (stripPoint t a)‖ := norm_nonneg _
  have hb0 : 0 ≤ ‖f (stripPoint t b)‖ := norm_nonneg _
  nlinarith

private lemma pos_of_real_sign_eq_one {x : ℝ} (hs : Real.sign x = 1) : 0 < x := by
  unfold Real.sign at hs
  split_ifs at hs <;> linarith

private lemma neg_of_real_sign_eq_neg_one {x : ℝ} (hs : Real.sign x = -1) : x < 0 := by
  unfold Real.sign at hs
  split_ifs at hs <;> linarith

/-- If an entire function $f$ satisfies $\mathrm{sign}(\mathcal{L}[f](t, \varepsilon)) =
\mathrm{sign}(\varepsilon)$ everywhere, then for every $t \in \mathbb{R}$,
$\varepsilon \mapsto \|f(s(t, \varepsilon))\|$ is strictly increasing on $[0, \infty)$ and
strictly decreasing on $(-\infty, 0]$. -/
theorem strictMono_norm_of_sign_angularMomentum {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hsign : ∀ t ε : ℝ, Real.sign (angularMomentum f t ε) = Real.sign ε) (t : ℝ) :
    StrictMonoOn (fun ε : ℝ ↦ ‖f (stripPoint t ε)‖) (Set.Ici 0) ∧
      StrictAntiOn (fun ε : ℝ ↦ ‖f (stripPoint t ε)‖) (Set.Iic 0) := by
  refine ⟨strictMonoOn_norm_of_strictMonoOn_normSq ?_,
    strictAntiOn_norm_of_strictAntiOn_normSq ?_⟩
  · refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (continuous_normSq_stripPoint hf t).continuousOn ?_
    intro ε hε
    rw [interior_Ici, Set.mem_Ioi] at hε
    rw [(hasDerivAt_normSq_stripPoint hf t ε).deriv]
    have hs : Real.sign (angularMomentum f t ε) = 1 := by
      rw [hsign t ε, Real.sign_of_pos hε]
    have hpos : 0 < angularMomentum f t ε := pos_of_real_sign_eq_one hs
    linarith
  · refine strictAntiOn_of_deriv_neg (convex_Iic 0)
      (continuous_normSq_stripPoint hf t).continuousOn ?_
    intro ε hε
    rw [interior_Iic, Set.mem_Iio] at hε
    rw [(hasDerivAt_normSq_stripPoint hf t ε).deriv]
    have hs : Real.sign (angularMomentum f t ε) = -1 := by
      rw [hsign t ε, Real.sign_of_neg hε]
    have hneg : angularMomentum f t ε < 0 := neg_of_real_sign_eq_neg_one hs
    linarith

/-- Strip-restricted version of `strictMono_norm_of_sign_angularMomentum`: if
$\mathrm{sign}(\mathcal{L}[f](t, \varepsilon)) = \mathrm{sign}(\varepsilon)$ for
$|\varepsilon| < 1/2$, then for every $t \in \mathbb{R}$, $\varepsilon \mapsto
\|f(s(t, \varepsilon))\|$ is strictly increasing on $[0, 1/2]$ and strictly decreasing on
$[-1/2, 0]$. -/
theorem strictMono_norm_Icc_of_sign_angularMomentum {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hsign : ∀ t ε : ℝ, |ε| < 1 / 2 → Real.sign (angularMomentum f t ε) = Real.sign ε) (t : ℝ) :
    StrictMonoOn (fun ε : ℝ ↦ ‖f (stripPoint t ε)‖) (Set.Icc 0 (1 / 2)) ∧
      StrictAntiOn (fun ε : ℝ ↦ ‖f (stripPoint t ε)‖) (Set.Icc (-1 / 2) 0) := by
  refine ⟨strictMonoOn_norm_of_strictMonoOn_normSq ?_,
    strictAntiOn_norm_of_strictAntiOn_normSq ?_⟩
  · refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2))
      (continuous_normSq_stripPoint hf t).continuousOn ?_
    intro ε hε
    rw [interior_Icc, Set.mem_Ioo] at hε
    rw [(hasDerivAt_normSq_stripPoint hf t ε).deriv]
    have habs : |ε| < 1 / 2 := abs_lt.mpr ⟨by linarith [hε.1], hε.2⟩
    have hs : Real.sign (angularMomentum f t ε) = 1 := by
      rw [hsign t ε habs, Real.sign_of_pos hε.1]
    have hpos : 0 < angularMomentum f t ε := pos_of_real_sign_eq_one hs
    linarith
  · refine strictAntiOn_of_deriv_neg (convex_Icc (-1 / 2) 0)
      (continuous_normSq_stripPoint hf t).continuousOn ?_
    intro ε hε
    rw [interior_Icc, Set.mem_Ioo] at hε
    rw [(hasDerivAt_normSq_stripPoint hf t ε).deriv]
    have habs : |ε| < 1 / 2 := abs_lt.mpr ⟨by linarith [hε.1], by linarith [hε.2]⟩
    have hs : Real.sign (angularMomentum f t ε) = -1 := by
      rw [hsign t ε habs, Real.sign_of_neg hε.2]
    have hneg : angularMomentum f t ε < 0 := neg_of_real_sign_eq_neg_one hs
    linarith

/-- If $\varepsilon \mapsto \|f(s(t, \varepsilon))\|$ is monotone increasing on $(0, 1/2)$, then
$\mathcal{L}[f](t, \varepsilon)$ cannot be strictly negative at any $\varepsilon \in (0, 1/2)$. -/
theorem not_neg_angularMomentum_on_Ioo_of_monotoneOn {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {t : ℝ} (hmono : MonotoneOn (fun ε : ℝ ↦ ‖f (stripPoint t ε)‖) (Set.Ioo 0 (1 / 2)))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ¬ angularMomentum f t ε < 0 := by
  have hsq : MonotoneOn (fun δ : ℝ ↦ ‖f (stripPoint t δ)‖ ^ 2) (Set.Ioo 0 (1 / 2)) := by
    intro a ha b hb hab
    exact pow_le_pow_left₀ (norm_nonneg _) (hmono ha hb hab) 2
  have hd := (hasDerivAt_normSq_stripPoint hf t ε).tendsto_slope_zero
  have hd_gt : Tendsto
      (fun h : ℝ ↦ h⁻¹ • (‖f (stripPoint t (ε + h))‖ ^ 2 - ‖f (stripPoint t ε)‖ ^ 2))
      (𝓝[>] 0) (𝓝 (2 * angularMomentum f t ε)) :=
    hd.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
  have hnonneg : 0 ≤ 2 * angularMomentum f t ε := by
    refine ge_of_tendsto hd_gt (Filter.eventually_of_mem (Ioo_mem_nhdsGT (sub_pos.mpr hε1)) ?_)
    intro h hh
    rw [smul_eq_mul]
    have hle : ‖f (stripPoint t ε)‖ ^ 2 ≤ ‖f (stripPoint t (ε + h))‖ ^ 2 :=
      hsq ⟨hε0, hε1⟩ ⟨by linarith [hh.1], by linarith [hh.2]⟩ (by linarith [hh.1])
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hh.1)) (sub_nonneg.mpr hle)
  linarith

/-- If $\varepsilon \mapsto \|f(s(t, \varepsilon))\|$ is antitone (decreasing) on $(-1/2, 0)$, then
$\mathcal{L}[f](t, \varepsilon)$ cannot be strictly positive at any $\varepsilon \in (-1/2, 0)$. -/
theorem not_pos_angularMomentum_on_Ioo_of_antitoneOn {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {t : ℝ} (hanti : AntitoneOn (fun ε : ℝ ↦ ‖f (stripPoint t ε)‖) (Set.Ioo (-1 / 2) 0))
    {ε : ℝ} (hε0 : -1 / 2 < ε) (hε1 : ε < 0) :
    ¬ 0 < angularMomentum f t ε := by
  have hsq : AntitoneOn (fun δ : ℝ ↦ ‖f (stripPoint t δ)‖ ^ 2) (Set.Ioo (-1 / 2) 0) := by
    intro a ha b hb hab
    exact pow_le_pow_left₀ (norm_nonneg _) (hanti ha hb hab) 2
  have hd := (hasDerivAt_normSq_stripPoint hf t ε).tendsto_slope_zero
  have hd_gt : Tendsto
      (fun h : ℝ ↦ h⁻¹ • (‖f (stripPoint t (ε + h))‖ ^ 2 - ‖f (stripPoint t ε)‖ ^ 2))
      (𝓝[>] 0) (𝓝 (2 * angularMomentum f t ε)) :=
    hd.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
  have hnonpos : 2 * angularMomentum f t ε ≤ 0 := by
    refine le_of_tendsto hd_gt (Filter.eventually_of_mem (Ioo_mem_nhdsGT (neg_pos.mpr hε1)) ?_)
    intro h hh
    rw [smul_eq_mul]
    have hle : ‖f (stripPoint t (ε + h))‖ ^ 2 ≤ ‖f (stripPoint t ε)‖ ^ 2 :=
      hsq ⟨hε0, hε1⟩ ⟨by linarith [hh.1], by linarith [hh.2]⟩ (by linarith [hh.1])
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt hh.1)) (sub_nonpos.mpr hle)
  linarith

/-- Unconditional analytic equivalence for any entire function $f$: monotonicity of
$\varepsilon \mapsto \|f(s(t, \varepsilon))\|$ on $(0, 1/2)$ and antitonicity on $(-1/2, 0)$ for
all $t \in \mathbb{R}$ hold if and only if $\mathcal{L}[f](t, \varepsilon) \ge 0$ on
$0 < \varepsilon < 1/2$ and $\mathcal{L}[f](t, \varepsilon) \le 0$ on $-1/2 < \varepsilon < 0$. -/
theorem monotoneOn_norm_iff_nonneg_angularMomentum {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    ((∀ t : ℝ, MonotoneOn (fun ε : ℝ ↦ ‖f (stripPoint t ε)‖) (Set.Ioo 0 (1 / 2))) ∧
      (∀ t : ℝ, AntitoneOn (fun ε : ℝ ↦ ‖f (stripPoint t ε)‖) (Set.Ioo (-1 / 2) 0))) ↔
    ((∀ t ε : ℝ, 0 < ε → ε < 1 / 2 → 0 ≤ angularMomentum f t ε) ∧
      (∀ t ε : ℝ, -1 / 2 < ε → ε < 0 → angularMomentum f t ε ≤ 0)) := by
  constructor
  · rintro ⟨hmono, hanti⟩
    refine ⟨fun t ε hε0 hε1 ↦ not_lt.mp (not_neg_angularMomentum_on_Ioo_of_monotoneOn hf
      (hmono t) hε0 hε1),
      fun t ε hε0 hε1 ↦ not_lt.mp (not_pos_angularMomentum_on_Ioo_of_antitoneOn hf
      (hanti t) hε0 hε1)⟩
  · rintro ⟨hpos, hneg⟩
    refine ⟨fun t ↦ monotoneOn_norm_of_monotoneOn_normSq ?_,
      fun t ↦ antitoneOn_norm_of_antitoneOn_normSq ?_⟩
    · refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 (1 / 2))
        (continuous_normSq_stripPoint hf t).continuousOn ?_ ?_
      · intro ε _
        exact (hasDerivAt_normSq_stripPoint hf t ε).differentiableAt.differentiableWithinAt
      · intro ε hε
        rw [interior_Ioo, Set.mem_Ioo] at hε
        rw [(hasDerivAt_normSq_stripPoint hf t ε).deriv]
        have := hpos t ε hε.1 hε.2
        linarith
    · refine antitoneOn_of_deriv_nonpos (convex_Ioo (-1 / 2) 0)
        (continuous_normSq_stripPoint hf t).continuousOn ?_ ?_
      · intro ε _
        exact (hasDerivAt_normSq_stripPoint hf t ε).differentiableAt.differentiableWithinAt
      · intro ε hε
        rw [interior_Ioo, Set.mem_Ioo] at hε
        rw [(hasDerivAt_normSq_stripPoint hf t ε).deriv]
        have := hneg t ε hε.1 hε.2
        linarith

/-- Characterization of strict modulus monotonicity across the critical strip for any entire
function $f$ satisfying the Hadamard angular-momentum sign dichotomy (established for $\xi(s)$
and $\xi(s, \chi_{\mathrm{primitive}})$ by Lemmas 3 and 4):
$\varepsilon \mapsto \|f(s(t, \varepsilon))\|$ is strictly increasing on $[0, 1/2]$ and strictly
decreasing on $[-1/2, 0]$ for every $t \in \mathbb{R}$ if and only if
$\mathrm{sign}(\mathcal{L}[f](t, \varepsilon)) = \mathrm{sign}(\varepsilon)$ for all
$t \in \mathbb{R}$ and $|\varepsilon| < 1/2$. -/
theorem strictMono_norm_iff_sign_angularMomentum {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hHad : (∀ t ε : ℝ, 0 < ε → ε < 1 / 2 → 0 ≤ angularMomentum f t ε) →
      ∀ t ε : ℝ, |ε| < 1 / 2 → Real.sign (angularMomentum f t ε) = Real.sign ε) :
    ((∀ t : ℝ, StrictMonoOn (fun ε : ℝ ↦ ‖f (stripPoint t ε)‖) (Set.Icc 0 (1 / 2))) ∧
      (∀ t : ℝ, StrictAntiOn (fun ε : ℝ ↦ ‖f (stripPoint t ε)‖) (Set.Icc (-1 / 2) 0))) ↔
    (∀ t ε : ℝ, |ε| < 1 / 2 → Real.sign (angularMomentum f t ε) = Real.sign ε) := by
  constructor
  · rintro ⟨hmono, _⟩
    refine hHad fun t ε hε0 hε1 ↦ ?_
    have hmono_oo : MonotoneOn (fun δ : ℝ ↦ ‖f (stripPoint t δ)‖) (Set.Ioo 0 (1 / 2)) :=
      (hmono t).monotoneOn.mono Set.Ioo_subset_Icc_self
    exact not_lt.mp (not_neg_angularMomentum_on_Ioo_of_monotoneOn hf hmono_oo hε0 hε1)
  · intro hsign
    exact ⟨fun t ↦ (strictMono_norm_Icc_of_sign_angularMomentum hf hsign t).1,
      fun t ↦ (strictMono_norm_Icc_of_sign_angularMomentum hf hsign t).2⟩

/-! ### Approximate Riemann–Siegel $Z(t, \varepsilon)$ and $C_0(p)$ bounds (Eqs. `(3.8a)–(3.8c)`) -/

/-- Positive asymptotic scale factor $F(t) = (\pi / 2)^{1/4} t^{7/4} e^{-\pi t / 4}$ relating
$\xi(t, \varepsilon)$ to the Riemann–Siegel $Z(t, \varepsilon)$ function (Section 3.3). -/
@[expose] noncomputable def riemannSiegelScaleF (t : ℝ) : ℝ :=
  (Real.pi / 2) ^ (1 / 4 : ℝ) * t ^ (7 / 4 : ℝ) * Real.exp (-(Real.pi / 4) * t)

theorem riemannSiegelScaleF_def (t : ℝ) :
    riemannSiegelScaleF t =
      (Real.pi / 2) ^ (1 / 4 : ℝ) * t ^ (7 / 4 : ℝ) * Real.exp (-(Real.pi / 4) * t) := rfl

theorem riemannSiegelScaleF_pos {t : ℝ} (ht : 0 < t) : 0 < riemannSiegelScaleF t := by
  rw [riemannSiegelScaleF_def]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos ht _))
    (Real.exp_pos _)

/-- Leading Riemann–Siegel remainder coefficient (`\label{CZero}`, Eq. `(3.8c)`):
$$C_0(p) = \frac{\cos\!\left(2\pi(p^2 - p - \tfrac{1}{16})\right)}{\cos(2\pi p)}.$$ -/
@[expose] noncomputable def riemannSiegelRemainderC0 (p : ℝ) : ℝ :=
  Real.cos (2 * Real.pi * (p ^ 2 - p - 1 / 16)) / Real.cos (2 * Real.pi * p)

theorem riemannSiegelRemainderC0_def (p : ℝ) :
    riemannSiegelRemainderC0 p =
      Real.cos (2 * Real.pi * (p ^ 2 - p - 1 / 16)) / Real.cos (2 * Real.pi * p) := rfl

/-- Leading Riemann–Siegel remainder term $R_0(t)$ (`\label{R0}`, Eq. `(3.8b)`):
$$R_0(t) = (-1)^{N - 1}\left(\frac{2\pi}{t}\right)^{1/4} C_0(p),$$
where $N = \lfloor \sqrt{t / (2\pi)} \rfloor$ and $p = \sqrt{t / (2\pi)} - N$. -/
@[expose] noncomputable def riemannSiegelRemainderR0 (t : ℝ) : ℝ :=
  let N : ℕ := ⌊Real.sqrt (t / (2 * Real.pi))⌋₊
  let p : ℝ := Real.sqrt (t / (2 * Real.pi)) - N
  (-1 : ℝ) ^ ((N : ℤ) - 1) * (2 * Real.pi / t) ^ (1 / 4 : ℝ) * riemannSiegelRemainderC0 p

theorem riemannSiegelRemainderR0_def (t : ℝ) :
    riemannSiegelRemainderR0 t =
      let N : ℕ := ⌊Real.sqrt (t / (2 * Real.pi))⌋₊
      let p : ℝ := Real.sqrt (t / (2 * Real.pi)) - N
      (-1 : ℝ) ^ ((N : ℤ) - 1) * (2 * Real.pi / t) ^ (1 / 4 : ℝ) *
        riemannSiegelRemainderC0 p := rfl

/-- Approximate Riemann–Siegel expansion $Z(t, \varepsilon)$ (`\label{ZSinhECosh1}`, Eq. `(3.8a)`):
$$Z(t, \varepsilon) = 2\sum_{n=1}^N \frac{\cosh\!\left[\varepsilon\ln\sqrt{\tfrac{t}{2\pi n^2}}
\right]}{\sqrt{n}}\cos\!\left(t\ln\sqrt{\tfrac{t}{2 e \pi n^2}} - \tfrac{\pi}{8}\right)
+ 2i\sum_{n=1}^N \frac{\sinh\!\left[\varepsilon\ln\sqrt{\tfrac{t}{2\pi n^2}}\right]}{\sqrt{n}}
\sin\!\left(t\ln\sqrt{\tfrac{t}{2 e \pi n^2}} - \tfrac{\pi}{8}\right) + R_0(t).$$ -/
@[expose] noncomputable def riemannSiegelApproxZ (t ε : ℝ) : ℂ :=
  let N : ℕ := ⌊Real.sqrt (t / (2 * Real.pi))⌋₊
  let reSum : ℝ := 2 * ∑ n ∈ Finset.Icc 1 N,
    Real.cosh (ε * Real.log (Real.sqrt (t / (2 * Real.pi * (n : ℝ) ^ 2)))) / Real.sqrt n *
      Real.cos (t * Real.log (Real.sqrt (t / (2 * Real.exp 1 * Real.pi * (n : ℝ) ^ 2))) -
        Real.pi / 8)
  let imSum : ℝ := 2 * ∑ n ∈ Finset.Icc 1 N,
    Real.sinh (ε * Real.log (Real.sqrt (t / (2 * Real.pi * (n : ℝ) ^ 2)))) / Real.sqrt n *
      Real.sin (t * Real.log (Real.sqrt (t / (2 * Real.exp 1 * Real.pi * (n : ℝ) ^ 2))) -
        Real.pi / 8)
  ((reSum + riemannSiegelRemainderR0 t : ℝ) : ℂ) + (imSum : ℂ) * Complex.I

theorem riemannSiegelApproxZ_def (t ε : ℝ) :
    riemannSiegelApproxZ t ε =
      let N : ℕ := ⌊Real.sqrt (t / (2 * Real.pi))⌋₊
      let reSum : ℝ := 2 * ∑ n ∈ Finset.Icc 1 N,
        Real.cosh (ε * Real.log (Real.sqrt (t / (2 * Real.pi * (n : ℝ) ^ 2)))) / Real.sqrt n *
          Real.cos (t * Real.log (Real.sqrt (t / (2 * Real.exp 1 * Real.pi * (n : ℝ) ^ 2))) -
            Real.pi / 8)
      let imSum : ℝ := 2 * ∑ n ∈ Finset.Icc 1 N,
        Real.sinh (ε * Real.log (Real.sqrt (t / (2 * Real.pi * (n : ℝ) ^ 2)))) / Real.sqrt n *
          Real.sin (t * Real.log (Real.sqrt (t / (2 * Real.exp 1 * Real.pi * (n : ℝ) ^ 2))) -
            Real.pi / 8)
      ((reSum + riemannSiegelRemainderR0 t : ℝ) : ℂ) + (imSum : ℂ) * Complex.I := rfl

@[simp]
theorem riemannSiegelApproxZ_zero_im (t : ℝ) : (riemannSiegelApproxZ t 0).im = 0 := by
  simp only [riemannSiegelApproxZ_def, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.I_im, Complex.ofReal_re, Complex.I_re, mul_one, mul_zero, add_zero,
    zero_mul, Real.sinh_zero, zero_div, Finset.sum_const_zero]

theorem conj_riemannSiegelApproxZ (t ε : ℝ) :
    starRingEnd ℂ (riemannSiegelApproxZ t ε) = riemannSiegelApproxZ t (-ε) := by
  apply Complex.ext
  · simp only [riemannSiegelApproxZ_def, Complex.conj_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero,
      neg_mul, Real.cosh_neg]
  · simp only [riemannSiegelApproxZ_def, Complex.conj_im, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.I_im, Complex.ofReal_re, Complex.I_re, mul_one, mul_zero,
      add_zero, zero_add, neg_mul, Real.sinh_neg, neg_div, Finset.sum_neg_distrib, mul_neg]

/-- Reflection symmetry $C_0(1 - p) = C_0(p)$. -/
theorem riemannSiegelRemainderC0_symm (p : ℝ) :
    riemannSiegelRemainderC0 (1 - p) = riemannSiegelRemainderC0 p := by
  rw [riemannSiegelRemainderC0_def, riemannSiegelRemainderC0_def]
  have hnum : 2 * Real.pi * ((1 - p) ^ 2 - (1 - p) - 1 / 16) =
      2 * Real.pi * (p ^ 2 - p - 1 / 16) := by ring
  have hden : 2 * Real.pi * (1 - p) = 2 * Real.pi - 2 * Real.pi * p := by ring
  rw [hnum, hden, Real.cos_two_pi_sub]

/-- Exact endpoint value $C_0(0) = \cos(\pi / 8)$ (`\label{CZero}`, Eq. `(3.8c)`). -/
theorem riemannSiegelRemainderC0_zero :
    riemannSiegelRemainderC0 0 = Real.cos (Real.pi / 8) := by
  rw [riemannSiegelRemainderC0_def]
  have harg : 2 * Real.pi * ((0 : ℝ) ^ 2 - 0 - 1 / 16) = -(Real.pi / 8) := by ring
  rw [harg, Real.cos_neg]
  simp

/-- Exact endpoint value $C_0(1) = \cos(\pi / 8)$ (`\label{CZero}`, Eq. `(3.8c)`). -/
theorem riemannSiegelRemainderC0_one :
    riemannSiegelRemainderC0 1 = Real.cos (Real.pi / 8) := by
  have h1 : (1 : ℝ) = 1 - 0 := by norm_num
  rw [h1, riemannSiegelRemainderC0_symm, riemannSiegelRemainderC0_zero]

/-- Exact midpoint value $C_0(1 / 2) = \sin(\pi / 8)$ (`\label{CZero}`, Eq. `(3.8c)`). -/
theorem riemannSiegelRemainderC0_half :
    riemannSiegelRemainderC0 (1 / 2) = Real.sin (Real.pi / 8) := by
  rw [riemannSiegelRemainderC0_def]
  have hnum : 2 * Real.pi * ((1 / 2 : ℝ) ^ 2 - 1 / 2 - 1 / 16) =
      -(Real.pi / 8 + Real.pi / 2) := by ring
  have hden : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
  rw [hnum, Real.cos_neg, Real.cos_add_pi_div_two, hden, Real.cos_pi, neg_div_neg_eq, div_one]

/-- Strict ordering $C_0(1 / 2) < C_0(0)$ (`\label{CZero}`, Eq. `(3.8c)`). -/
theorem riemannSiegelRemainderC0_half_lt_zero :
    riemannSiegelRemainderC0 (1 / 2) < riemannSiegelRemainderC0 0 := by
  rw [riemannSiegelRemainderC0_half, riemannSiegelRemainderC0_zero]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin : Real.sin (Real.pi / 8) < Real.sin (Real.pi / 4) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hcos : Real.cos (Real.pi / 4) < Real.cos (Real.pi / 8) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  rw [Real.sin_pi_div_four] at hsin
  rw [Real.cos_pi_div_four] at hcos
  exact lt_trans hsin hcos

end Papers.arxiv_2501_10826
