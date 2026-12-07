# Formalization of `arXiv:2512.12700v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xiaolei Yang's preprint *"Series decomposition of a class of special integrals"* (`arXiv:2512.12700v2`, `integral.tex`).

## Formalization Notes

All items below refer to the LaTeX source `integral.tex` (`arXiv:2512.12700v2`). Each discrepancy is accompanied by a verified Lean 4 counterexample theorem in [`Papers/arxiv_2512_12700/Examples.lean`](Papers/arxiv_2512_12700/Examples.lean) satisfying every standing assumption of the paper, together with the amended Lean statement.

---

### 1. Reversed exponential bounds in Eq. `(5)` for negative indices $k \le -1$

- **Source location**: `integral.tex`, Section 3, Step 2 (ii), Eq. `(5)` (line 161).
- **Note**: The manuscript writes, for $|k| \ge 1$,
  $$|A_k|\, e^{t\left(d\hat{J}\left(\frac{2k+1}{4x}\right)-1\right)} < |B_k| < |A_k|\, e^{t\left(d\hat{J}\left(\frac{2k-1}{4x}\right)-1\right)}.$$
  When $k \le -1$, one has $\left|\frac{2k+1}{4x}\right| < \left|\frac{2k-1}{4x}\right|$. Because $\hat{J}(\xi) = e^{-2\pi^2\sigma^2\xi^2}$ is radially decreasing, $\hat{J}\left(\frac{2k+1}{4x}\right) > \hat{J}\left(\frac{2k-1}{4x}\right)$, so the printed lower bound strictly exceeds the printed upper bound and Eq. `(5)` fails on both sides.
- **Lean counterexample**: `Papers.arxiv_2512_12700.erratum_one_eq5_neg_counterexample` (`Papers/arxiv_2512_12700/Examples.lean`), verified at $d = 1, \sigma = 1, t = 1, x = 1, k = -1$ on `exampleSpectrum` (which satisfies `IsSpectrumH2`).
- **Formalization**: Replace $k$ by $|k|$ inside $\hat{J}$, giving
  $$|A_k|\, e^{t\left(d\hat{J}\left(\frac{2|k|+1}{4x}\right)-1\right)} < |B_k| < |A_k|\, e^{t\left(d\hat{J}\left(\frac{2|k|-1}{4x}\right)-1\right)}$$
  for all $|k| \ge 1$, proved in `Papers.arxiv_2512_12700.blockB_two_sided` (`Papers/arxiv_2512_12700/Sharpness.lean`).

---

### 2. Reversed shift inequality in the proof of $|A_0| > |A_1|$

- **Source location**: `integral.tex`, Section 3, Step 2 (iii) (line 174).
- **Note**: To establish $|A_0| > |A_1|$, the text writes that $\left|\xi + \frac{1}{2x}\right| < |\xi|$ for $\xi \in \left(-\frac{1}{4x}, \frac{1}{4x}\right)$. On $\left(-\frac{1}{4x}, \frac{1}{4x}\right)$, however, $\xi + \frac{1}{2x} > \frac{1}{4x} > |\xi| \ge 0$, so the inequality points in the opposite direction (e.g., at $\xi = 0$ one gets $\frac{1}{2x} < 0$).
- **Lean counterexample**: `Papers.arxiv_2512_12700.erratum_two_abs_shift_counterexample` (`Papers/arxiv_2512_12700/Examples.lean`), giving a counterexample to the stated inequality for $x = 1$ at $\xi = 0 \in (-1/4, 1/4)$.
- **Formalization**: The true inequality is $|\xi| < \left|\xi + \frac{1}{2x}\right|$ for $\xi \in \left(-\frac{1}{4x}, \frac{1}{4x}\right)$, which implies $\hat{u}_0\left(\xi + \frac{1}{2x}\right) < \hat{u}_0(\xi)$ for $\xi \neq 0$ and still yields $|A_1| < |A_0|$; proved in `Papers.arxiv_2512_12700.abs_lt_abs_add_half_inv` and `Papers.arxiv_2512_12700.abs_blockA_strictAnti` (`Papers/arxiv_2512_12700/Sharpness.lean`).

---

### 3. Omitted $\|\hat{u}_0\|_{L^1(\mathbb{R})}$ factor and uncovered $x = x_0$ case in $c(x)$

- **Source location**: `integral.tex`, Section 3, Step 2 (lines 214–224).
- **Discrepancies**:
  1. The preceding near-origin estimate establishes $u(t, x) \ge \frac{3\sqrt{2}-2}{8}\|\hat{u}_0\|_{L^1(\mathbb{R})} e^{t(d\hat{J}(1/(8x_0))-1)}$ for $0 \le x < x_0$, but the summary definition of $c(x)$ omits the factor $\|\hat{u}_0\|_{L^1(\mathbb{R})}$ on $0 \le x < x_0$ (setting $c(x) := \frac{3\sqrt{2}-2}{8}$). Scaling $\hat{u}_0$ by a small positive constant scales $u(t, 0)$ linearly while leaving $\frac{3\sqrt{2}-2}{8}$ unchanged, violating $u(t, x) \ge c(x) e^{t(d\hat{J}(1/(4x_0))-1)}$ at $x = 0$.
  2. The piecewise definition of $c(x)$ covers $0 \le x < x_0$ and $x > x_0$, omitting $x = x_0$ (even though Eq. `(7)` gives the second bound for $x \ge x_0$).
  3. The subsequent choice of $\sigma$ writes $\hat{J}\left(\frac{1}{4x}\right) > 1 - \frac{\varepsilon}{d}$ (writing $x$ rather than $x_0$), whereas uniformity of $\sigma$ in $x$ uses $\hat{J}\left(\frac{1}{4x_0}\right) > 1 - \frac{\varepsilon}{d}$.
- **Lean counterexample**: `Papers.arxiv_2512_12700.erratum_three_missing_norm_counterexample` (`Papers/arxiv_2512_12700/Examples.lean`) constructs $\hat{u}_0(\xi) = \frac{1}{100} e^{-|\xi|} / \sqrt{|\xi|}$ (satisfying `IsSpectrumH2`), $d = 1$, $t = 1$, $x = 0$, and proves that $|u(1, 0)| < \frac{1}{25} < \frac{3\sqrt{2}-2}{8} e^{d\hat{J}(1/(4x_0)) - 1}$ for every $x_0 > 0$ and every $\sigma > 0$.
- **Formalization**: Include the factor $\|\hat{u}_0\|_{L^1(\mathbb{R})}$ in the near-origin branch (`near_origin_lower_bound` in `Papers/arxiv_2512_12700/Sharpness.lean`), include $|x| = x_0$ in the $A_0(|x|) + 2A_1(|x|)$ branch, and select $\sigma$ at frequency $\xi_0 = \frac{1}{4x_0}$; proved in `sharpness_from_H2` (`Papers/arxiv_2512_12700/Sharpness.lean`) and `theorem_one_sharp` (`Papers/arxiv_2512_12700/Examples.lean`).

---

### 4. Omitted $1/\sqrt{x}$ factor in intermediate Fresnel inequalities

- **Source location**: `integral.tex`, Section 4 (lines 230, 236–238).
- **Discrepancies**:
  1. In the first intermediate Fresnel inequality (line 236), the manuscript omits the scaling factor $\frac{1}{\sqrt{x}}$ present in the preceding identity and the combined bound (line 240), writing
     $$\int_0^{\frac{1}{4x}} \frac{e^{-\xi}}{\sqrt{\xi}} \cos(2\pi x \xi)\,d\xi > e^{-\frac{1}{4x}}\,\mathrm{FresnelC}(1) > 0.$$
     For large $x$ (e.g. $x = 4$, where $\frac{1}{\sqrt{x}} = \frac{1}{2} < e^{-1/16}$), this lower bound fails.
  2. The second intermediate Fresnel inequality (line 237) similarly omits $\frac{1}{\sqrt{x}}$ in front of $e^{-1/(4x)}(\mathrm{FresnelC}(\sqrt{3}) - \mathrm{FresnelC}(1))$. While that negative lower bound happens to be numerically weaker than the scaled bound for large $x$, adding the two printed inequalities does not produce the $\frac{1}{\sqrt{x}}$ factor in the combined bound (line 240).
  3. Line 230 writes $\frac{e^{-|\xi|}}{\sqrt{\xi}}$ rather than $\frac{e^{-|\xi|}}{\sqrt{|\xi|}}$.
- **Lean counterexample**: `Papers.arxiv_2512_12700.erratum_four_fresnel_scale_counterexample` (`Papers/arxiv_2512_12700/Examples.lean`) proves the negation of the printed first intermediate Fresnel inequality at $x = 4$.
- **Formalization**: Restore the factor $\frac{1}{\sqrt{x}}$ in both intermediate inequalities (`integral_exampleSpectrum_first_quarter_gt` and `integral_exampleSpectrum_tail_quarter_bounds` in `Papers/arxiv_2512_12700/Examples.lean`), from which the combined bound `integral_exampleSpectrum_three_quarters_gt` follows for all $x > 0$.

---

### 5. Swapped $\sin\theta$ and $\cos\theta$ in the Section 4 polar representation

- **Source location**: `integral.tex`, Section 4 (lines 253–257).
- **Note**: For $1 + 2\pi x i = \sqrt{1 + 4\pi^2 x^2}\, e^{i\theta}$, the text writes $\sin\theta = \frac{1}{\sqrt{1+4\pi^2 x^2}}$ and $\cos\theta = \frac{2\pi x}{\sqrt{1+4\pi^2 x^2}}$, exchanging $\sin\theta$ and $\cos\theta$ (and writes $(1 + 2\pi \xi i)^{-1/2}$ with $\xi$ in place of $x$ and a period inside the exponent $e^{-i\theta/2.}$). The final formula, $\sqrt{2\pi}\sqrt{\frac{\sqrt{1+4\pi^2 x^2}+1}{1+4\pi^2 x^2}}$, uses the correct $\cos\theta = \frac{1}{\sqrt{1+4\pi^2 x^2}}$ and is valid.
- **Lean counterexample**: `Papers.arxiv_2512_12700.erratum_five_polar_swap_counterexample` (`Papers/arxiv_2512_12700/Examples.lean`) verifies at $x = 0$ that the swapped expressions yield $\sqrt{1 + 0}\,(0 + 1\cdot i) = i \neq 1$.
- **Formalization**: Compute $\mathrm{Re}((1 + 2\pi x i)^{-1/2})$ directly via $(1 + 2\pi x i)^{-1/2}$ squaring to $(1 + 2\pi x i)^{-1}$ with positive real part, proving the final formula in `fourierInv_exampleSpectrum_eq` (`Papers/arxiv_2512_12700/Examples.lean`).

## Source & Attribution

- **Title**: *Series decomposition of a class of special integrals* (`integral.tex`)
- **Author(s)**: Xiaolei Yang
- **Copyright**: Copyright © 2025–2026 Xiaolei Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.12700v2 (`arXiv:2512.12700v2`, `math.AP`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable definitions, lemmas (Lemmas 1–2), Theorem 1, the Section 4 Fresnel/inverse-Fourier example, and Remark 1 from `integral.tex` (`arXiv:2512.12700v2`) are formalized **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no custom axioms. Remark 2 suggests exploring other series such as geometric series as an open direction rather than stating a theorem, and Section 5 contains acknowledgements.

Key formalization modeling notes:
- **Cauchy problem (`IsNonlocalCauchySolution`)**: solutions $u : \mathbb{R} \to \mathbb{R} \to \mathbb{C}$ are formalized in $L^\infty_{\mathrm{loc}}([0,\infty); C_b(\mathbb{R}))$ with pointwise time derivatives $u_t(t,x) = d (J * u)(t,x) - u(t,x)$ for $t > 0$ and tempered-distribution initial data pairing $\int_\mathbb{R} \varphi(x) u(0, x)\,dx = u_0(\varphi)$ for all $\varphi \in \mathscr{S}(\mathbb{R}, \mathbb{C})$. Existence (`nonlocalEvolutionSol_isNonlocalCauchySolution`) and uniqueness (`eq_nonlocalEvolutionSol_of_isNonlocalCauchySolution`) are proved in `Papers/arxiv_2512_12700/Preliminaries.lean`, so `theorem_one_upper` holds for every such Cauchy solution.
- **Spectral condition `(H2)` (`IsSpectrumH2`)**: requires `StrictAntiOn u0hat (Ioi 0)` (strictly radially decreasing on $(0, \infty)$, matching the strict inequalities in Section 3, Step 2 (iii) and accommodating the singularity of $\hat{u}_0(\xi) = e^{-|\xi|}/\sqrt{|\xi|}$ at $\xi = 0$) alongside `Integrable u0hat`.
- **Source statement repairs**: five local discrepancies in `integral.tex` (sign of $k$ in Eq. `(5)`, reversed shift inequality in Section 3, Step 2 (iii), missing $\|\hat{u}_0\|_{L^1}$ factor and boundary $x = x_0$ in $c(x)$, missing $1/\sqrt{x}$ scale in intermediate Fresnel inequalities, and swapped $\sin\theta/\cos\theta$ in Section 4 polar coordinates) are amended in the proved Lean statements and accompanied by Lean counterexamples in `Papers/arxiv_2512_12700/Examples.lean`; see `## Formalization Notes`.

## Section-to-Module Map

| Source section (`integral.tex`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| §1 Eq. `(1)`, `(H1)` | `Papers/arxiv_2512_12700/Preliminaries.lean` | `IsKernelH1`, `kernelFourier`, `IsNonlocalCauchySolution` |
| §2 Def. 1, Lemmas 1–2 | `Papers/arxiv_2512_12700/Preliminaries.lean` | `fourierInv_fourier_tempered_rn`, `fourierInv_fourier_tempered`, `centeredNormal`, `kernelFourier_centeredNormal`, `exists_centeredNormal_fourier_gt` |
| §3 Theorem 1, Eq. `(2)`, Step 1 | `Papers/arxiv_2512_12700/Preliminaries.lean` | `nonlocalEvolutionSymbol`, `nonlocalEvolutionSol`, `nonlocalEvolutionSol_isNonlocalCauchySolution`, `eq_nonlocalEvolutionSol_of_isNonlocalCauchySolution`, `nonlocalEvolutionSol_norm_le`, `theorem_one_upper` |
| §3 Step 2 (`(H2)`, Eqs. `(4)`–`(7)`, Leibniz) | `Papers/arxiv_2512_12700/Sharpness.lean` | `IsSpectrumH2`, `IsSpectrumH2At`, `nonlocalEvolutionSol_centeredNormal_eq_cos_integral`, `blockA`, `blockB`, `blockC`, `blockB_two_sided`, `blockB_zero_two_sided`, `abs_blockA_strictAnti`, `abs_blockB_strictAnti`, `hasSum_blockB`, `summable_norm_blockB`, `hasSum_blockC`, `leibniz_two_sided_estimate`, `near_origin_lower_bound`, `sharpness_from_H2` |
| §4 Fresnel example, $\mathscr{F}^{-1}(\hat{u}_0)$, Remark 1, Theorem 1 & Eq. `(3)` | `Papers/arxiv_2512_12700/Examples.lean` | `exampleSpectrum`, `integral_cos_div_sqrt_eq_fresnelC`, `integral_exampleSpectrum_first_quarter_gt`, `integral_exampleSpectrum_tail_quarter_bounds`, `integral_exampleSpectrum_three_quarters_gt`, `isSpectrumH2_div_sqrt_of_antitone`, `isSpectrumH2_exampleSpectrum`, `exampleProfile`, `fourierInv_exampleSpectrum_eq`, `exampleInitialData`, `sharpness_at_point`, `eventually_isSpectrumH2At_nhdsGT`, `theorem_one_sharp`, `theorem_one`, `joint_nonvacuity_example`, `erratum_*_counterexample` |
| Umbrella re-export | `Papers/arxiv_2512_12700.lean` | Re-exports `Preliminaries`, `Sharpness`, and `Examples` |

## Verification

- Built cleanly with `lake build`, linted with `lake exe runLinter --no-build`, checked with `lake exe module-system`, `lake exe axioms --module`, and static hygiene checks.
- Every theorem and lemma is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
