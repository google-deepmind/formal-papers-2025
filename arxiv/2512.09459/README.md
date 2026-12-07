# The Complex-Step Integral Transform (`arXiv:2512.09459v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the analytical theory of the Complex-Step Integral
Transform (CSIT) from Rafael Abreu, Stephanie Durand, Jochen Kamm, Christine Thomas, and
Monika Pandey, *The Complex-Step Integral Transform* (`arXiv:2512.09459v1`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no imported megatheorems or
unproved conjectures.

## Formalization Notes

### Mathematical Notes and Statement Discrepancies (`arXiv:2512.09459v1`)

All notes below refer to the compiled preprint `arXiv:2512.09459v1`
(`CSHT_V0.tex`), with formal counterexamples and repaired
theorems in [`Papers/arxiv_2512_09459/Errata.lean`](Papers/arxiv_2512_09459/Errata.lean) (all declarations inside
`namespace Papers.arxiv_2512_09459`).

1. **Section 2.1, Theorem 2.1 — Real-valuedness of $f$ on $[x - H, x + H]$**
   - **Preprint statement**: Theorem 2.1 assumes only that $f$ is analytic on $\Omega_{H,Z}(x)$
     with $\sup_{z\in\Omega}|f^{(3)}(z)| \le M$ (following Definition 2.1, which takes
     $f : \mathbb{R} \to \mathbb{C}$), and states $(\mathcal{C}_{H,Z} f)(x) = f'(x) + \widetilde{E}(x;H,Z)$
     with $|\widetilde{E}(x;H,Z)| \le \frac{M}{6} H^2 + \frac{M}{18} Z^2$.
   - **Note**: For genuinely complex-valued analytic $f$, the integrand $\mathrm{Im}[f(x+\eta+i\tau)]/\tau$
     has a non-removable $1/\tau$ pole whenever $\mathrm{Im}[f(x+\eta)] \neq 0$, so the improper
     integral in Eq. (6) diverges logarithmically; moreover, the
     real-valued Taylor identity $\mathrm{Im}[f(x+\eta+i\tau)] = \tau\,\mathrm{Re}\,f'(x+\eta) + \mathcal{O}(\tau^3)$
     requires $f(x+\eta) \in \mathbb{R}$ for $\eta \in [-H, H]$.
   - **Counterexamples**:
     - `tendsto_csitTrunc_const_I_atTop`: $f(z) = i$ is entire ($f^{(3)} \equiv 0$), yet
       `csitTrunc H Z (fun _ ↦ I) x ε = Real.log (Z / ε) / Z → +∞` as $\varepsilon \to 0^+$.
     - `tendsto_csitTrunc_exp_I_pi_div_two`: $f(z) = e^{i z}$ diverges to $+\infty$ under
       `csitTrunc` at $x = \pi / 2$.
   - **Formalization**: `abs_csit_sub_deriv_le` adds the hypothesis
     `∀ η ∈ Icc (-H) H, (f ((x + η : ℝ) : ℂ)).im = 0` (and uses `(deriv f (x : ℂ)).re`), under
     which the sharp bound $\frac{M}{6} H^2 + \frac{M}{18} Z^2$ holds; for general complex-valued
     analytic functions, the $\mathbb{C}$-linear Schwarz-symmetric extension `csitComplex`
     satisfies the complex second-order bound `norm_csitComplex_sub_deriv_le`.

2. **Section 2.2 (Operator Properties — Linearity)**
   - **Preprint statement**: Section 2.2 states $\mathcal{C}_{H,Z}(\alpha f + \beta g) =
     \alpha\,\mathcal{C}_{H,Z} f + \beta\,\mathcal{C}_{H,Z} g$ for any $\alpha, \beta \in \mathbb{C}$.
   - **Note**: Because Eq. (6) takes the real-valued
     imaginary part $\mathrm{Im}[f(x+\eta+i\tau)]$, $\mathcal{C}_{H,Z}$ is $\mathbb{R}$-linear
     rather than $\mathbb{C}$-linear.
   - **Counterexample**: `csit_mul_I_id_ne`: for $f(z) = z$ (entire and real-valued on $\mathbb{R}$)
     and $\alpha = i \in \mathbb{C}$, `csit 1 1 id 0 = 1`, whereas
     `csit 1 1 (fun z ↦ I * z) 0 = 0`, so `(csit 1 1 (I * z) 0 : ℂ) ≠ I * (csit 1 1 id 0 : ℂ)`.
   - **Formalization**: `csit_add`, `csit_smul_real`, and `csit_linear_combination` formalize
     $\mathbb{R}$-linearity of `csit`; `csitComplex_const_mul` and `csitComplex_linear_combination`
     formalize full $\mathbb{C}$-linearity of the Schwarz-symmetric extension `csitComplex`.

3. **Section 3.1, Table 1 (`CSHT_V0.tex:524`), Section 3.4.3 (`CSHT_V0.tex:765–800`), and Section 4.2 (Eq. (60), `CSHT_V0.tex:1076`) — Missing $Z^{-1}$ normalization factor**
   - **Preprint statement**: For the normalized transform $\mathcal{C}_{H,Z}$ (which includes
     $1/(2 H Z)$ in Eq. (6)), Section 3.1 and Table 1 print:
     - $(\mathcal{C}_{H,Z}\sin x)(x) = \mathrm{Shi}(Z)\frac{\sin(H)}{H}\cos x$,
     - $(\mathcal{C}_{H,Z}\cos x)(x) = -\mathrm{Shi}(Z)\frac{\sin(H)}{H}\sin x$,
     - $(\mathcal{C}_{H,Z} e^x)(x) = \frac{\mathrm{Si}(Z)}{2H}(e^{x+H} - e^{x-H})$,
     - $\mathcal{C}_{H,Z}[e^{ix}] = i\,\mathrm{Shi}(Z)\frac{\sin(H)}{H}\,e^{ix}$,
     and Sections 3.4.3 and 4.2 state $\sigma_{H,Z}(k) = i k\,\mathrm{Shi}(Z k)\frac{\sin(k H)}{k H}$
     and $\omega_{\mathrm{CSIT}} = c k\,\mathrm{Shi}(Z k)\frac{\sin(k H)}{k H}$ (and $c k\,\mathrm{Shi}(Z k)$
     for $H = 0$).
   - **Note**: In every one of these formulas, the $1/Z$ factor from the normalization
     $1/(2 H Z)$ is omitted. Because $\mathrm{Shi}(Z k) = Z k + \mathcal{O}(Z^3 k^3)$ and
     $\mathrm{Si}(Z) = Z + \mathcal{O}(Z^3)$, the printed formulas vanish as $Z \to 0^+$ rather than
     converging to $f'(x)$ (or $i k$, or $c k$). Notice that Section 4.2 expands
     $\mathrm{Shi}(Z k) = Z k + \tfrac{1}{18}(Z k)^3 + \cdots$ and immediately states
     $\sigma_{H,Z}(k) = i k [1 + \mathcal{O}(Z^2 k^2 + H^2 k^2)]$, which requires
     $\mathrm{Shi}(Z k) / (Z k)$ rather than $\mathrm{Shi}(Z k)$.
   - **Counterexamples**: `csit_sin_ne_paper_formula`, `tendsto_paper_sin_zero`,
     `csit_exp_ne_paper_formula`.
   - **Formalization**: Formalized with the exact factor $Z^{-1}$ in `csit_sin_mul`, `csit_cos_mul`,
     `csit_exp`, `csitSymbol`, `csitComplex_exp_I_mul`, `csitDispersion`, and proved to satisfy
     the small-step limits (`tendsto_csit_sin`, `tendsto_csit_cos`, `tendsto_csit_exp`,
     `norm_csitSymbol_sub_le`, `csitDispersion_tendsto`).

4. **Section 3.1 (Complex Exponential Limit Sign)**
   - **Preprint statement**: Section 3.1 writes $\lim_{H,Z \to 0} \mathcal{C}_{H,Z}[e^{i x}] = -i\,e^{i x}$,
     matching the classical Hilbert transform $\mathcal{H}[e^{i x}] = -i\,e^{i x}$ rather than
     $+i\,e^{i x}$.
   - **Note**: The derivative of $e^{i x}$ is $+i\,e^{i x}$ (consistent with the $+i$ factor
     in the finite-$H,Z$ CSIT expression and $\sigma_{H,Z}(1)$ in Section 4.2).
   - **Counterexample**: `paper_expI_limit_ne_deriv` ($-i e^{0} \neq +i e^{0}$).
   - **Formalization**: `tendsto_csitComplex_exp_I` proves convergence to $+i\,e^{i x}$.

5. **Section 3.1 and Table 1 — Gaussian $\mathrm{erf}$ expression missing $\tau^{-1}$ weight**
   - **Preprint statement**: Table 1 and Section 3.1 state
     $(\mathcal{C}_{H,Z} e^{-x^2})(x) = \frac{1}{2H}\int_{-H}^H [-\frac{\sqrt{\pi}}{4}(\mathrm{erf}(x+\eta-iZ)
     + \mathrm{erf}(x+\eta+iZ) - 2\,\mathrm{erf}(x+\eta))]\,d\eta$.
   - **Note**: Differentiating $-\frac{\sqrt{\pi}}{4}(\mathrm{erf}(u - i Z) + \mathrm{erf}(u + i Z)
     - 2\,\mathrm{erf}(u))$ with respect to $Z$ gives $\mathrm{Im}[e^{-(u+iZ)^2}]$ rather than
     $\mathrm{Im}[e^{-(u+iZ)^2}]/Z$, so the expression omits both the $1/\tau$ weight in the inner
     integral and the $1/Z$ normalization. Consequently it is $\mathcal{O}(Z^2)$ rather than
     approaching $(e^{-x^2})' = -2 x e^{-x^2}$ as $H, Z \to 0^+$.
   - **Counterexample**: `paper_gaussian_inner_ne_csit_inner` at $u = 1/2, Z = 1/2$.
   - **Formalization**: `integral_im_exp_neg_sq` proves the exact identity for
     $\int_0^Z \mathrm{Im}[e^{-(u + i\tau)^2}]\,d\tau$, while `tendsto_csit_gaussian` proves
     $(\mathcal{C}_{H,Z} e^{-(\cdot)^2})(x) \to -2 x e^{-x^2}$ as $(H, Z) \to (0^+, 0^+)$.

6. **Section 3.4.3 (`CSHT_V0.tex:765–800`) and Section 4.2 — Asymptotic behavior of $\mathrm{Shi}(Z k)$**
   - **Preprint statement**: Section 3.4.3 states that $\mathrm{Shi}(Z k)$ "grows sublinearly for
     large $|k Z|$, effectively damping the amplitude of high-wavenumber modes", and that single
     CSIT ($H = 0$) suppresses high-$k$ modes via $\mathrm{Shi}(Z k)$ exponential damping.
   - **Note**: Because $\mathrm{sinhc}(t) = \frac{\sinh t}{t} \ge 1 + \frac{t^2}{6}$ grows
     exponentially, $\mathrm{Shi}(u) = \int_0^u \frac{\sinh t}{t}\,dt$ satisfies
     $\mathrm{Shi}(u)/u \ge 1 + u^2 / 18 \to +\infty$ and $\mathrm{Shi}(u) \ge \frac{1}{2}\sinh(u/2)$
     for $u \ge 2$. Thus $\mathrm{Shi}(Z k) / (Z k)$ strictly amplifies high-wavenumber modes rather
     than damping them; high-$k$ suppression in $\sigma_{H,Z}(k)$ comes from the $\mathrm{sinc}(k H)$
     factor (`norm_csitSymbol_le_div_abs`).
   - **Counterexample**: `not_bounded_shi_of_pos` and `tendsto_shi_div_atTop`
     (together with `Real.sinh_half_div_two_le_hyperbolicSineIntegral`).

7. **Section 3.5.1, Eqs. (48)–(50) (`CSHT_V0.tex:897–913`) — Missing modulus inside the logarithm**
   - **Preprint statement**: Eq. (48) writes
     $\frac{\mathrm{Im}[\arctan(B/A)]}{v} = \frac{1}{2v}\ln\bigl(\frac{A - i B}{A + i B}\bigr)$
     without absolute value bars inside $\ln$.
   - **Note**: The left-hand side is real-valued, whereas $(A - i B)/(A + i B)$ is in
     general complex (not positive real), so the complex logarithm $\ln\bigl(\frac{A - i B}{A + i B}\bigr)$
     has a nonzero imaginary part $i\,\arg\bigl(\frac{A - i B}{A + i B}\bigr)$. Only its real part
     $\frac{1}{2v}\ln\bigl|\frac{A - i B}{A + i B}\bigr|$ equals $\mathrm{Im}[\arctan(B/A)] / v$.
   - **Counterexample**: `paper_if_log_im_ne_zero` at $A = 1, B = 1, v = 1$.
   - **Formalization**: `im_arctan_div_eq_half_log_norm_ratio` proves the exact real identity using
     `Real.log (‖A - I * B‖ / ‖A + I * B‖)`.

## Source & Attribution

- **Title**: *The Complex-Step Integral Transform*
- **Author(s)**: Rafael Abreu, Stephanie Durand, Jochen Kamm, Christine Thomas, Monika Pandey
- **Copyright**: Copyright © 2025 Rafael Abreu, Stephanie Durand, Jochen Kamm, Christine Thomas,
  Monika Pandey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.09459 (`arXiv:2512.09459v1`,
  `CSHT_V0.tex`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2512_09459/`,
  `Papers/arxiv_2512_09459.lean`) and companion `README.md` are an AI-generated
  mathematical formalization adapted from the source preprint, translating the analytical
  definitions, theorems, and proofs into Lean 4 and documenting formal counterexamples and repairs
  for minor formula discrepancies in `## Formalization Notes`. No endorsement by or affiliation with the
  original authors or copyright holders is implied.

## Mathematical Scope

This formalization establishes all analytical definitions, existence and Taylor-remainder theorems,
operator properties, exact test-function evaluations, Fourier-symbol bounds, advection dispersion
identities, instantaneous-frequency identities, and Stieltjes inversion results in
`arXiv:2512.09459v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 — CSIT definitions, existence, sharp error bounds, and operator properties**:
  - `Papers.arxiv_2512_09459.Core`: rectangular and segment domains $\Omega_{H,Z}(x)$
    (`csitRect`, `csitOneSidedRect`, `csitSingleSeg`, `csitSymRect`), symmetric CSIT (`csitTrunc`,
    `csit`), single-step $H = 0$ CSIT (`csitSingle`), one-sided $\eta \in [0, H]$ CSIT
    (`csitOneSided`), and the $\mathbb{C}$-linear Schwarz-symmetric extension (`csitComplex`).
  - `Papers.arxiv_2512_09459.Theorems` & `Papers.arxiv_2512_09459.SingleOneSided`: Theorem 2.1
    existence (`tendsto_csitTrunc`), sharp second-order remainder bound
    $|(\mathcal{C}_{H,Z} f)(x) - \mathrm{Re}\,f'(x)| \le \frac{M}{6} H^2 + \frac{M}{18} Z^2$
    (`abs_csit_sub_deriv_le`) with sharp cubic witness (`csit_cube`) and transcendental sine
    witness (`abs_csit_sin_sub_cos_le`), single-step $\frac{M}{18} Z^2$ bound
    (`abs_csitSingle_sub_deriv_le`, `csitSingle_cube`), one-sided $\frac{H}{2}\mathrm{Re}\,f''(x)$
    linear-bias bound (`abs_csitOneSided_sub_deriv_sub_bias_le`, `csitOneSided_sq`),
    $\mathbb{R}$-linearity (`csit_add`, `csit_smul_real`, `csit_linear_combination`), translation
    invariance (`csit_translate`), and pointwise/strip boundedness (`abs_csit_le`,
    `abs_csit_le_of_strip`).
  - `Papers.arxiv_2512_09459.ComplexExtension` & `Papers.arxiv_2512_09459.ComplexProperties`:
    existence (`tendsto_csitComplexTrunc`), sharp complex remainder bound
    `norm_csitComplex_sub_deriv_le`, complex cubic witness `csitComplex_mul_I_cube`, full
    $\mathbb{C}$-linearity (`csitComplex_add`, `csitComplex_const_mul`,
    `csitComplex_linear_combination`, `csitComplex_finset_sum`), translation invariance
    (`csitComplex_translate`), uniform boundedness (`norm_csitComplex_le`), and agreement with
    `csit` under Schwarz reflection (`csitComplex_eq_of_conj_symm`).
- **Sections 3.1 & 4.2 — Analytical test functions and Fourier symbol**:
  - `PaperLib.Analysis.SpecialFunctions.HyperbolicSineIntegral` and
    `PaperLib.Analysis.SpecialFunctions.ShiBounds`: reusable theory of
    $\mathrm{sinhc}(x) = \sinh x / x$ and $\mathrm{Shi}(x) = \int_0^x \frac{\sinh t}{t}\,dt$
    (Maclaurin series, strict monotonicity, scaling integrals, fifth-order local remainder bound,
    and superlinear/exponential growth).
  - `Papers.arxiv_2512_09459.FourierSymbol` & `Papers.arxiv_2512_09459.AnalyticalExamples`:
    Fourier symbol $\sigma_{H,Z}(k) = i k \frac{\mathrm{Shi}(Z k)}{Z k}\frac{\sin(k H)}{k H}$
    (`csitSymbol`), pure-imaginary phase preservation (`csitSymbol_re_eq_zero`), second-order
    deviation bound (`norm_csitSymbol_sub_le`), high-wavenumber `sinc` envelope
    (`norm_csitSymbol_le_div_abs`), finite Fourier mode expansion (`csitComplex_finset_sum_exp_I`),
    exact closed forms and small-step limits on $\sin(k x)$, $\cos(k x)$, $e^x$, and $e^{i k x}$,
    and Gaussian pulse convergence (`tendsto_csit_gaussian`) and error-function integral identity
    (`integral_im_exp_neg_sq`).
- **Sections 3.4–3.5 & 4.1 — Advection dispersion, instantaneous frequency, and Stieltjes inversion**:
  - `Papers.arxiv_2512_09459.Applications`: centered FD, pseudospectral, and CSIT advection
    dispersion relations (`fdDispersion`, `psDispersion`, `csitDispersion`, `csitSingleDispersion`),
    plane-wave PDE identities (`advection_fd_plane_wave`, `advection_csit_plane_wave`), small-step
    convergence (`csitDispersion_tendsto`), high-$k$ amplification of $\mathrm{Shi}(Z k)/(Z k)$
    (`csitSingleDispersion_amplifies`, `tendsto_shi_div_atTop`), instantaneous frequency and damped
    convergence (`instFreq`, `dampedInstFreq`, `tendsto_dampedInstFreq`), complex-step arctangent
    identity (`im_arctan_div_eq_half_log_norm_ratio`), exact chirp recovery $f_0 + k_c t$
    (`instFreq_chirp`), and Stieltjes–Perron inversion stated directly on
    `MeasureTheory.resolventTransform` (`resolventTransform_eq_stieltjes_integral`,
    `tendsto_stieltjesInversion`, `tendsto_stieltjesInversion_of_no_atoms`).
- **Statement discrepancies and counterexamples**:
  - `Papers.arxiv_2512_09459.Errata` and [Formalization Notes](#formalization-notes).

Discrete FFT/interpolation grid experiments, numerical PDE simulations, and seismological data
plots (Sections 3.2–3.3, 3.4.2, 3.5.5, Algorithm 1) are outside the scope of mathematical
formalization.
