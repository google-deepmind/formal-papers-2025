# Formalization of `arXiv:2505.19160`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Raju Biswas, *"On certain subclasses of analytic and harmonic mappings"* (*Ukrainian Mathematical Journal*, 2026), built 100% under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2505_19160`.

## Formalization Notes

Formalization notes documenting four mathematical discrepancies identified in the compiled LaTeX source `Biswas.tex` of Raju Biswas, *"On certain subclasses of analytic and harmonic mappings"* (`arXiv:2505.19160`, submitted 2025-05-25), together with Lean counterexamples on canonical carriers satisfying all standing assumptions and the amended theorems proved in this formalization.

---

### 1. Theorem 2.3: Unconditional Lower-Bound Sharpness (`Biswas.tex:169–171, 215`)

- **Compiled statement**: Theorem 2.3 (`Biswas.tex:169–171`) states that for $M > 0$, $\alpha \in (0, 1]$, and $f = h + \overline{g} \in \mathcal{D}_{\mathcal{H}}^0(\alpha, M)$,
  $$|z| - \frac{M|z|^2}{2} \le |f(z)| \le |z| + \frac{M|z|^2}{2},$$
  and that for each $z \in \mathbb{D} \setminus \{0\}$, equality occurs for $f(z) = z + \frac{M}{2}z^2$ or its suitable rotations (repeated in `Biswas.tex:215`).
- **Note**: While both inequalities hold throughout $\mathbb{D}$ (`IsClassDH0.norm_le_and_ge`), the lower bound $|z| - M|z|^2/2$ is strictly negative whenever $M|z| > 2$. Since $|f(z)| \ge 0$, equality in the lower bound cannot be attained by any function $f$ when $M|z| > 2$.
- **Lean counterexample**:
  - `Papers.arxiv_2505_19160.lt_norm_of_two_lt_mul_norm` in [`HarmonicProperties.lean`](Papers/arxiv_2505_19160/HarmonicProperties.lean) shows $|z| - M|z|^2/2 < |f(z)|$ for every function $f : \mathbb{C} \to \mathbb{C}$ whenever $2 < M |z|$.
  - `Papers.arxiv_2505_19160.counterexample_growth_lower_bound` in [`HarmonicProperties.lean`](Papers/arxiv_2505_19160/HarmonicProperties.lean) constructs $M = 4$, $\alpha \in (0, 1]$, $f(z) = z + 2z^2 \in \mathcal{D}_{\mathcal{H}}^0(\alpha, 4)$, and $z = -3/4 \in \mathbb{D}$, proving
    $$|z| - \frac{4|z|^2}{2} = -\frac{3}{8} < \frac{3}{8} = |f(z)|.$$
- **Formalized statement**:
  - `Papers.arxiv_2505_19160.norm_quad_analytic_eq_lower` in [`HarmonicProperties.lean`](Papers/arxiv_2505_19160/HarmonicProperties.lean) proves lower-bound sharpness at $z = -r$ for $f(z) = z + \frac{M}{2}z^2 \in \mathcal{D}_{\mathcal{H}}^0(\alpha, M)$ under the exact condition $0 \le r < 1$ and $M r \le 2$ (alongside `norm_quad_analytic_rotate_eq_upper` and `norm_quad_analytic_eq_upper` for unrestricted upper-bound sharpness).

---

### 2. Section 3: Quartic Coefficient in the Local-Inverse Formula (`Biswas.tex:308`)

- **Compiled statement**: Equation `(\ref{eq3})` (`Biswas.tex:308`) states for $f \in \mathcal{S}$ with local inverse $f^{-1}(w) = w + \sum_{n=2}^{\infty} A_n w^n$ that
  $$H_{2,1}(F_{f^{-1}}/2) = \Gamma_1 \Gamma_3 - \Gamma_2^2 = \frac{1}{4}\left(A_2 A_4 - A_3^2 + \frac{1}{4} A_2^4\right) = \frac{1}{48}\left(13 a_2^4 - 12 a_2^2 a_3 - 12 a_3^2 + 12 a_2 a_4\right).$$
- **Note**: Substituting $\Gamma_1 = \frac{1}{2}A_2$, $\Gamma_2 = \frac{1}{2}A_3 - \frac{1}{4}A_2^2$, and $\Gamma_3 = \frac{1}{2}A_4 - \frac{1}{2}A_2 A_3 + \frac{1}{6}A_2^3$ yields
  $$\Gamma_1 \Gamma_3 - \Gamma_2^2 = \frac{1}{4}\left(A_2 A_4 - A_3^2 + \frac{1}{12} A_2^4\right).$$
  The parenthetical quartic coefficient is $\frac{1}{12}$ rather than $\frac{1}{4}$. (The subsequent expansion in $a_2, a_3, a_4$ on the next line of `(\ref{eq3})` already uses the correct $\frac{1}{12}$ coefficient and equals $\frac{1}{48}(13 a_2^4 - 12 a_2^2 a_3 - 12 a_3^2 + 12 a_2 a_4)$.)
- **Lean counterexample**:
  - `Papers.arxiv_2505_19160.not_invLogHankelDet_two_one_biswas_quarter_localInv` in [`KeyLemmas.lean`](Papers/arxiv_2505_19160/KeyLemmas.lean) evaluates $f(z) = z / (1 - z) \in \mathcal{S}$ (`isSchlicht_z_div_one_sub`) with local inverse $g(w) = w / (1 + w)$ (`isLocalInverseAtZero_z_div_one_sub`), where $A_2 = -1$, $A_3 = 1$, $A_4 = -1$, giving $H_{2,1}(F_{f^{-1}}/2) = \frac{1}{48}$ whereas $\frac{1}{4}(A_2 A_4 - A_3^2 + \frac{1}{4}A_2^4) = \frac{1}{16}$.
- **Formalized statement**:
  - `Papers.arxiv_2505_19160.invLogHankelDet_two_one_eq_localInv_repaired` in [`KeyLemmas.lean`](Papers/arxiv_2505_19160/KeyLemmas.lean) proves the exact identity with $\frac{1}{12} A_2^4$.

---

### 3. Lemma 4.2(ii): First Branch of $R(A, B, C)$ (`Biswas.tex:344`)

- **Compiled statement**: When recalling the Choi–Kim–Sugawa lemma for $Y(A, B, C) := \max_{z \in \overline{\mathbb{D}}} (|A + Bz + Cz^2| + 1 - |z|^2)$ in the case $AC < 0$, line `344` prints the first branch of $R(A, B, C)$ under $|C|(|B| + 4|A|) \le |AB|$ as
  $$|A| + |B| + |C|.$$
- **Note**: In Choi–Kim–Sugawa (*J. Math. Soc. Japan* **59** (2007), Lemma 2), when $AC < 0$ and $|C|(|B| + 4|A|) \le |AB|$, the maximum over $z \in \overline{\mathbb{D}}$ is attained at $z = \pm 1$ where the $A$ and $Cz^2$ terms carry opposite signs, yielding $|A| + |B| - |C|$ rather than $|A| + |B| + |C|$. (Section 5 of the paper avoids this branch in Sub-case 3.3 because it shows $|C|(|B|+4|A|) > |AB|$ on its parameter domain.)
- **Lean counterexample**:
  - `Papers.arxiv_2505_19160.not_choiKimSugawaR_biswas_first_branch` in [`KeyLemmas.lean`](Papers/arxiv_2505_19160/KeyLemmas.lean) proves at $(A, B, C) = (2, 10, -1)$ that $AC = -2 < 0$ and $|C|(|B|+4|A|) = 18 \le 20 = |AB|$, while `isGreatest_norm_quad_closedBall_two_ten_neg_one` proves the exact closed-disc maximum is $11 = |A| + |B| - |C|$, giving a counterexample to $|A| + |B| + |C| = 13$.
- **Formalized statement**:
  - `Papers.arxiv_2505_19160.choiKimSugawaR_first_branch` and `Papers.arxiv_2505_19160.choiKimSugawaY_neg_case` in [`KeyLemmas.lean`](Papers/arxiv_2505_19160/KeyLemmas.lean) prove the corrected formula $|A| + |B| - |C|$.

---

### 4. Theorem 5.1: Sharp Hankel Bound on $0 < M < 1/6$ (`Biswas.tex:351–356, 476, 572, 664`)

- **Compiled statement**: Theorem 5.1 (`Biswas.tex:351–356`) states that for every $f \in \mathcal{P}(M)$ with $0 < M \le 1 / \log 4$,
  $$|H_{2,1}(F_{f^{-1}}/2)| \le \begin{cases} \dfrac{M^2}{36}, & 0 < M \le \dfrac{1}{39}(6 + \sqrt{114}), \\[2mm] \dfrac{M^2}{144}(39M^2 - 12M + 2), & \dfrac{1}{39}(6 + \sqrt{114}) < M \le \dfrac{1}{\log 4}, \end{cases}$$
  and asserts that this bound is sharp.
- **Note**: In Sub-case 3.4.1 (`Biswas.tex:441, 476`), the quadratic
  $$\Omega_1(t) = (117M^3 - 153M^2 + 48M - 8)t^2 + (-156M^2 + 54M - 10)t + 4(1 - 3M)$$
  has a negative leading coefficient for $0 < M < 1/3$ and roots $t_2 < 0 < t_1 < 1$. Hence $\Omega_1(t) \ge 0$ holds for $t \in (0, t_1]$ rather than $t \in [t_1, 1)$ (swapping the parameter intervals in Sub-cases 3.4.1 and 3.4.3.1 at `Biswas.tex:476` and `572`). Evaluating the Sub-case 3.4.1 bound $\frac{M^2}{144}\Phi_1(x)$ with $\Phi_1(x) = -(39M^2 - 24M + 8)x^2 + 2(1 - 6M)x + 4$ on $x \in (0, t_1]$ instead of $[t_1, 1)$, its unique vertex $y_0 = \frac{1 - 6M}{39M^2 - 24M + 8}$ satisfies $0 < y_0 < t_1$ whenever $0 < M < 1/6$, yielding the strictly larger maximum
  $$\frac{M^2}{144}\Phi_1(y_0) = \frac{M^2(64M^2 - 36M + 11)}{48(39M^2 - 24M + 8)} > \frac{M^2}{36}$$
  for every $M \in (0, 1/6)$. In addition, the inequality in Case 4(III) (`Biswas.tex:664`) is reversed for every $M \ne 1/3$, since
  $$\frac{3(16M^2 - 6M + 1)}{39M^2 - 12M + 2} - 1 = \frac{(3M - 1)^2}{39M^2 - 12M + 2} > 0;$$
  under the corrected interval $[t_1, 1)$ for Sub-case 3.4.3.1, the interior bound on $[t_1, 1)$ is bounded by its endpoint $\frac{M^2}{144}\xi_1(t_1)\sqrt{\xi_2(t_1)} = \frac{M^2}{144}\Phi_1(t_1) \le \frac{M^2}{36}$ (`phi1Poly_t1_le_four`). Conversely, for $1/6 \le M \le 1/\log 4$, Theorem 5.1's stated two-branch bound holds verbatim.
- **Lean counterexamples**:
  - `Papers.arxiv_2505_19160.invLogHankelDet_two_one_counterexample_tenth` in [`HankelBounds.lean`](Papers/arxiv_2505_19160/HankelBounds.lean) constructs the schlicht function $f \in \mathcal{P}(1/10)$ generated by $p(z) = \frac{1 - z^2}{1 - \frac{3}{5}z + z^2}$ (`caratheodoryExtremalTwo (3/10) (-1)`) and proves
    $$|H_{2,1}(F_{f^{-1}}/2)| = \frac{4023481}{14400000000} > \frac{1}{3600} = \frac{(1/10)^2}{36}.$$
  - `Papers.arxiv_2505_19160.not_biswas_thm5_1_on_low_M` in [`HankelBounds.lean`](Papers/arxiv_2505_19160/HankelBounds.lean) refutes the universally quantified two-branch inequality over $0 < M \le 1/\log 4$.
  - `Papers.arxiv_2505_19160.exists_counterexample_forall_lt_sixth` in [`HankelBounds.lean`](Papers/arxiv_2505_19160/HankelBounds.lean) proves that for *every* $M \in (0, 1/6)$, there exists $f \in \mathcal{P}(M) \cap \mathcal{S}$ with $|H_{2,1}(F_{f^{-1}}/2)| > M^2/36$.
- **Amended statements**:
  - `Papers.arxiv_2505_19160.IsClassP.norm_invLogHankelDet_two_one_le` in [`HankelBounds.lean`](Papers/arxiv_2505_19160/HankelBounds.lean) establishes the sharp three-regime upper bound `hankelSharpBound M` across the entire univalence range $0 < M \le 1/\log 4$.
  - `Papers.arxiv_2505_19160.exists_isClassP_norm_invLogHankelDet_two_one_eq_sharp` in [`HankelBounds.lean`](Papers/arxiv_2505_19160/HankelBounds.lean) proves attainment of equality in `hankelSharpBound M` across all three parameter regimes for functions in $\mathcal{P}(M) \cap \mathcal{S}$.
  - `Papers.arxiv_2505_19160.IsClassP.norm_invLogHankelDet_two_one_le_biswas_range` in [`HankelBounds.lean`](Papers/arxiv_2505_19160/HankelBounds.lean) verifies Biswas's original two-branch bound on its valid domain $1/6 \le M \le 1/\log 4$.

## Source & Attribution

- **Title**: *On certain subclasses of analytic and harmonic mappings*
- **Author(s)**: Raju Biswas
- **Copyright**: Copyright © 2025 Raju Biswas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.19160 (`arXiv:2505.19160v1`, submitted 2025-05-25); Ukrainian Mathematical Journal, 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

Every formalizable definition, lemma, proposition, theorem, and remark in `Biswas.tex` (`arXiv:2505.19160`, submitted 2025-05-25) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or `sorry`s. In particular, the polynomial sign certificates visually illustrated by `Fig1.pdf`–`Fig12.pdf` in the source are proved algebraically and via Bernstein expansions in [`PolynomialBounds.lean`](Papers/arxiv_2505_19160/PolynomialBounds.lean), and cited background theorems (such as Ali–Ponnusamy–Singh univalence of $\mathcal{P}(M)$ and Avci–Złotkiewicz harmonic starlikeness) are proved directly rather than assumed.

Four mathematical discrepancies in the compiled preprint (`Biswas.tex`) were identified, disproved with explicit Lean counterexamples on canonical carriers satisfying all standing assumptions, and proved in sharp amended form; see `## Formalization Notes` for full details:

1. **Theorem 2.3 lower-bound sharpness (`Biswas.tex:169–171, 215`)**: equality in $|f(z)| \ge |z| - M|z|^2/2$ cannot hold when $M|z| > 2$ (`counterexample_growth_lower_bound` at $M=4, z=-3/4$); repaired sharpness holds under $M r \le 2$ (`norm_quad_analytic_eq_lower`).
2. **Section 3 local-inverse formula (`Biswas.tex:308`, `(\ref{eq3})`)**: the quartic coefficient inside the parenthetical $A_k$-formula is $1/12$ rather than $1/4$ (`not_invLogHankelDet_two_one_biswas_quarter_localInv` at $z/(1-z)$, repaired in `invLogHankelDet_two_one_eq_localInv_repaired`).
3. **Lemma 4.2(ii) first branch of $R(A, B, C)$ (`Biswas.tex:344`)**: the closed-disc maximum in the branch $|C|(|B|+4|A|) \le |AB|$ is $|A| + |B| - |C|$, not $|A| + |B| + |C|$ (`not_choiKimSugawaR_biswas_first_branch` at $(2, 10, -1)$, repaired in `choiKimSugawaR_first_branch`).
4. **Theorem 5.1 bound for $0 < M < 1/6$ (`Biswas.tex:351–356, 476, 572, 664`)**: due to an interval reversal for $\Omega_1(t) \ge 0$, the sharp upper bound on $(0, 1/6)$ is $\frac{M^2(64M^2 - 36M + 11)}{48(39M^2 - 24M + 8)} > \frac{M^2}{36}$, while Biswas's stated two-branch bound holds on $[1/6, 1/\log 4]$ (`invLogHankelDet_two_one_counterexample_tenth`, `exists_counterexample_forall_lt_sixth`, `IsClassP.norm_invLogHankelDet_two_one_le`, `exists_isClassP_norm_invLogHankelDet_two_one_eq_sharp`, and `IsClassP.norm_invLogHankelDet_two_one_le_biswas_range`).

In addition, minor notational typos in `Biswas.tex` are handled seamlessly without changing the mathematical content: line 73 in the abstract writes `+` instead of `-` in the defining inequality of $\mathcal{D}_{\mathcal{H}}^0(\alpha, M)$ (unlike line 124 and all Section 2 proofs); line 243 writes `(\ref{e1})` where `(\ref{re1})` is intended; line 257 writes $\Gamma(b-c)$ instead of $\Gamma(c-b)$ when recalling Bailey's integral; line 290 prints $A_3$ twice where $A_4$ is meant; and line 654 prints $39M^2-12+2$ for $39M^2-12M+2$.

## Module Architecture

| Module | Source Section (`Biswas.tex`) | Contents |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2505_19160/Defs.lean) | Sec. 1 & setup (`71–149, 357–363`) | $\mathcal{H}$, $\mathcal{H}^0$, canonical $h + \overline{g}$ decomposition, $D_\alpha$, $\mathcal{D}(\alpha, M)$, $\mathcal{D}_{\mathcal{H}}^0(\alpha, M)$, $\mathcal{B}_{\mathcal{H}}^0(M)$, $\mathcal{B}(M)$, $\mathcal{P}(M)$, Carathéodory map, Ali–Ponnusamy–Singh univalence, non-vacuity witnesses |
| [`HarmonicProperties.lean`](Papers/arxiv_2505_19160/HarmonicProperties.lean) | Sec. 2 (`131–241`) | Thms 2.1–2.5, Rems 2.1–2.2, sharpness witnesses, growth lower-bound repair & counterexample |
| [`HarmonicStarlikeness.lean`](Papers/arxiv_2505_19160/HarmonicStarlikeness.lean) | Sec. 2 (`95–98, 243–264`) | $\mathcal{S}_{\mathcal{H}}^*$, Avci–Złotkiewicz criterion (`lem10`), Thm 2.6 hypergeometric starlikeness radius |
| [`KeyLemmas.lean`](Papers/arxiv_2505_19160/KeyLemmas.lean) | Sec. 3–4 (`286–348`) | Sec. 3 Hankel identities & rotation covariance, `eq3` repair & counterexample, Lem. 4.1 (`lem1`) order-1/2/3 Carathéodory extremals, Lem. 4.2 (`lem2`) Choi–Kim–Sugawa repair & counterexample |
| [`PolynomialBounds.lean`](Papers/arxiv_2505_19160/PolynomialBounds.lean) | Sec. 5 (`385–703`) | Exact algebraic identities, Bernstein positivity certificates, root bounds `hankelRootT1`/`T4`, and numerical bound $1/\log 4 < 361/500$ |
| [`HankelBounds.lean`](Papers/arxiv_2505_19160/HankelBounds.lean) | Sec. 5 (`351–715`) | $\mathcal{P}(M)$ integration builder, Thm 5.1 (`Th1`) sharp 3-regime bound, extremals across all regimes, `[1/6, 1/\log 4]` preservation, and low-$M$ counterexamples |
| [`../arxiv-2505.19160.lean`](Papers/arxiv_2505_19160/) | Full paper | Public re-export umbrella for `Papers.arxiv_2505_19160` |

## Upstream Carriers Reused

- Planar harmonic mappings, Wirtinger derivatives, complex Jacobian, and canonical $h + \overline{g}$ decomposition: `PaperLib.Analysis.HarmonicMapping.Basic`
- Normalized analytic, Schwarz, Noshiro–Warschawski, and schlicht functions: `PaperLib.Analysis.UnivalentFunctions.Subordination` and `PaperLib.Analysis.Complex.UnivalentDistortion.AreaTheorem`
- Taylor coefficients at $0$: `PaperLib.Analysis.Prestarlike.Basic`
- Carathéodory class $\mathcal{P}$, Harnack inequalities, order-1/2 extremals, and Libera–Złotkiewicz parameterization: `PaperLib.Analysis.Complex.PositiveRealPart`, `PaperLib.Analysis.UnivalentFunctions.CaratheodoryCoeff`, `CaratheodorySchur`, `LiberaZlotkiewicz`
- Choi–Kim–Sugawa closed-disc quadratic maximum: `PaperLib.Analysis.UnivalentFunctions.QuadraticDiscMax`
- Inverse logarithmic Hankel determinants and rotations: `PaperLib.Analysis.UnivalentFunctions.LogarithmicHankel`
- Ordinary hypergeometric series ${}_2F_1$: `Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric` and `PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss`

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2505_19160'
```
