# Dispersive Equations with Invariant Measures (`arXiv:2509.23466`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

During the Lean 4 formalization of Nicola Garofalo, *"Dispersive equations with invariant measures"* (`arXiv:2509.23466v1`), three minor normalization and endpoint discrepancies were identified in `Schrodinger_OU.tex`: the $(2\pi)^{m/4}$ Gaussian normalization factor in Eq. (1.21), the chirp-matching condition $\Im \alpha = \frac{\cot t}{4}$ for Gaussian equality in Proposition 1.4, and the strict inequality $a b \sin^2 s > \frac{1}{16}$ required for $L^\infty$ uniqueness in Proposition 1.6. All three are local and repairable without affecting the main qualitative conclusions of the paper. For each item, the formalization provides both a machine-checked counterexample to the literal printed claim and the sharp amended theorem proved under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`). In addition, statements whose conclusion fails in dimension $m = 0$ carry an explicit positive-dimension guard `1 ≤ m` matching the paper's convention $m \in \mathbb{N} = \{1, 2, \dots\}$.

---

### 1. Normalization Factor $(2\pi)^{m/4}$ in Eq. (1.21) (`Schrodinger_OU.tex`, line 478)

- **Printed statement (`Schrodinger_OU.tex`, Section 1, Eq. (1.21))**: For $d\gamma(x) = (2\pi)^{-m/2} e^{-|x|^2/2}\,dx$ and $\psi(x) = e^{-|x|^2/4} \varphi(x)$, Eq. (1.21) writes
  $$\|\psi\|_{L^2(\mathbb{R}^m)} = \|\varphi\|_{L^2(\mathbb{R}^m, d\gamma)}.$$
  (The same $(2\pi)^{-m/2}$ density factor is omitted in the intermediate norm displays in the proof of Proposition 1.5, where only finiteness of the weighted $L^2$ norm is used.)
- **Mathematical resolution**: Because $|\psi(x)|^2\,dx = e^{-|x|^2/2}|\varphi(x)|^2\,dx = (2\pi)^{m/2}|\varphi(x)|^2\,d\gamma(x)$, taking square roots yields the exact identity
  $$\|\psi\|_{L^2(\mathbb{R}^m)} = (2\pi)^{m/4} \|\varphi\|_{L^2(\mathbb{R}^m, d\gamma)}.$$
  In particular, the membership equivalence $\psi \in L^2(\mathbb{R}^m) \iff \varphi \in L^2(\mathbb{R}^m, d\gamma)$ holds unchanged, and incorporating $(2\pi)^{-m/4}$ defines the unitary Bargmann equivalence `bargmannL2Equiv`.
- **Lean declarations (`Foundations.lean`)**:
  - Counterexample to literal equality without $(2\pi)^{m/4}$ (at $m = 1$, $\varphi \equiv 1 \in \mathscr{K}(\mathbb{R}^1)$): `Papers.arxiv_2509_23466.eLpNorm_bargmannPsi_const_one_ne`
  - Amended identities and unitary equivalence: `Papers.arxiv_2509_23466.eLpNorm_bargmannPsi_two_eq`, `Papers.arxiv_2509_23466.lpNorm_bargmannPsi_two_eq`, `Papers.arxiv_2509_23466.memLp_bargmannPsi_two_iff`, `Papers.arxiv_2509_23466.bargmannL2Equiv`

---

### 2. Chirp-Matching Condition for Gaussian Equality in Proposition 1.4 (`Schrodinger_OU.tex`, line 534, Eq. (1.26))

- **Printed statement (`Schrodinger_OU.tex`, Proposition 1.4)**: After the sharp dispersive estimate (1.26) for $1 \le p \le 2$ and $t \notin \pi\mathbb{Z}$, Proposition 1.4 states: *"Moreover, equality is attained in (1.26) by initial data $\varphi(x) = e^{-\alpha|x|^2 + \frac{|x|^2}{4}}$, $\Re\alpha > 0$."*
- **Mathematical resolution**: By Proposition 1.2 (Eq. (1.24)), for $\psi_\alpha(x) = e^{-|x|^2/4}\varphi_\alpha(x) = e^{-\alpha|x|^2}$, the dispersive $L^{p'}$ norm is proportional to the Fourier $L^{p'}$ norm of the chirped Gaussian
  $$z \longmapsto e^{i\frac{\cot t}{4}|z|^2} e^{-\alpha|z|^2} = \exp\!\left(-\Bigl(\Re\alpha + i\Bigl(\Im\alpha - \frac{\cot t}{4}\Bigr)\Bigr)|z|^2\right).$$
  For $m \ge 1$ and $1 \le p < 2$, Beckner's Hausdorff–Young inequality is saturated by a complex Gaussian $e^{-(a + i\beta)|z|^2}$ ($a > 0$) if and only if the quadratic phase chirp vanishes ($\beta = 0$). Consequently:
  - Equality in Eq. (1.26) holds whenever $\Re\alpha > 0$ and $\Im\alpha = \frac{\cot t}{4}$ (for instance, real $\alpha > 0$ at $t \in \frac{\pi}{2} + \pi\mathbb{Z}$ where $\cot t = 0$, or at $p = 2$ by Plancherel).
  - Whenever $m \ge 1$, $1 \le p < 2$, $\Re\alpha > 0$, and $\Im\alpha \ne \frac{\cot t}{4}$ (for instance, $\alpha = 1 > 0$ at $t = \pi/4$ where $\cot(\pi/4)/4 = 1/4 \ne 0$), strict inequality holds in Eq. (1.26).
- **Lean declarations (`UncertaintyPrinciples.lean`)**:
  - Counterexamples when $\Im\alpha \ne \frac{\cot t}{4}$: `Papers.arxiv_2509_23466.eLpNorm_bargmannPsi_ouUnitaryGroup_gaussian_lt_beckner` and parameter-free witness `Papers.arxiv_2509_23466.prop_disp_gaussian_equality_counterexample` ($m = 1, \alpha = 1, t = \pi/4, p = 1$)
  - Sharp amended equality theorem ($\Im\alpha = \frac{\cot t}{4}$): `Papers.arxiv_2509_23466.eLpNorm_bargmannPsi_ouUnitaryGroup_gaussian_eq_beckner`

---

### 3. Critical Endpoint $a b \sin^2 s = \frac{1}{16}$ in Proposition 1.6 (`Schrodinger_OU.tex`, line 568, Eq. (1.30))

- **Printed statement (`Schrodinger_OU.tex`, Proposition 1.6)**: Under the pointwise Gaussian bounds (1.30),
  $$|e^{-|x|^2/4} f(x, 0)| \le C e^{-a|x|^2}, \qquad |e^{-|x|^2/4} f(x, s)| \le C e^{-b|x|^2}$$
  with $C, a, b > 0$, Proposition 1.6 states: *"If $a b \sin^2 s \ge \frac{1}{16}$, then $f \equiv 0$ in $\mathbb{R}^m \times \mathbb{R}$."*
- **Mathematical resolution**: Unlike the $L^2$ Cowling–Escauriaza–Kenig–Ponce–Vega Hardy uncertainty principle (where $a' b' \ge \pi^2$ forces $h \equiv 0$, so Proposition 1.5 holds at equality $a b \sin^2 s = \frac{1}{16}$), the classical pointwise/$L^\infty$ Hardy uncertainty principle (Hardy 1933; Cowling–Escauriaza–Kenig–Ponce–Vega 2010, Theorem 1.2) forces $h \equiv 0$ only under the strict inequality $a' b' > \pi^2$, while at the critical threshold $a' b' = \pi^2$ the space of solutions is spanned by the Gaussian $e^{-a'|x|^2}$. Translating via Eq. (1.24) ($a' = a$, $b' = 16 b \pi^2 \sin^2 s$, $a' b' = 16 a b \pi^2 \sin^2 s$):
  - For $a b \sin^2 s > \frac{1}{16}$ ($m \ge 1$), $f \equiv 0$ identically.
  - At the critical value $a b \sin^2 s = \frac{1}{16}$, nonzero solutions exist: specifically, $f_0(x) = A \exp\bigl((-a + \frac{1}{4} - i\frac{\cot s}{4})|x|^2\bigr)$ satisfies Eq. (1.30) (for instance, $m = 1$, $C = 1$, $a = b = \frac{1}{4}$, $s = \frac{\pi}{2}$, where $f_0 \equiv 1 \in \mathscr{K}(\mathbb{R}^1)$ has $e^{i(\pi/2)\mathscr{L}} f_0 = f_0$ and $|e^{-|x|^2/4} f_0(x)| = e^{-|x|^2/4}$).
- **Lean declarations (`DispersiveUncertainty.lean` and `UncertaintyPrinciples.lean`)**:
  - Counterexample at $a b \sin^2 s = \frac{1}{16}$ ($m = 1, C = 1, a = b = 1/4, s = \pi/2, \varphi \equiv 1$): `Papers.arxiv_2509_23466.prop_main2_critical_counterexample`
  - Supercritical uniqueness ($a b \sin^2 s > \frac{1}{16}$): `Papers.arxiv_2509_23466.ouUnitaryGroup_eq_zero_of_bargmannPsi_bound_gt`, `Papers.arxiv_2509_23466.ouUnitaryGroup_eq_zero_of_bargmannPsi_ae_bound_gt`
  - Critical Gaussian characterization ($a b \sin^2 s = \frac{1}{16}$): `Papers.arxiv_2509_23466.exists_gaussian_of_bargmannPsi_ae_bound_eq`

---

### 4. Positive-Dimension Guard $m \ge 1$ (`Schrodinger_OU.tex`, line 339)

- **Printed convention (`Schrodinger_OU.tex`, Section 1, line 339)**: Throughout the manuscript, $m \in \mathbb{N}$ denotes a positive spatial dimension ($\mathbb{N} = \{1, 2, \dots\}$).
- **Lean formalization**: Because Lean's `ℕ` starts at `0` and `EuclideanSpace ℝ (Fin 0)` is the $0$-dimensional singleton space (where $e^{-a\|x\|^2} \equiv 1$ and the Fourier transform is an identity), the dispersive strictness/optimality claims and the $L^2$ and $L^\infty$ Hardy uncertainty principles fail at $m = 0$. The corresponding Lean declarations (`hardyUncertaintyL2_complex`, `hardyUncertaintyL2_real`, `hardyUncertaintyL2_of_eLpNorm_add_lt_top`, `eLpNorm_fourier_chirpedGaussianPhase_lt_beckner`, and `not_exists_const_fourier_chirpedGaussian_gt_two` in `DispersiveUncertainty.lean`; `eLpNorm_bargmannPsi_ouUnitaryGroup_gaussian_lt_beckner`, `not_exists_const_dispersive_ouUnitaryGroup_gt_two`, `ouUnitaryGroup_eq_zero_of_gaussian_memLp`, `ouUnitaryGroup_eq_zero_of_gaussian_eLpNorm_add_lt_top`, `ouUnitaryGroup_eq_zero_of_bargmannPsi_ae_bound_gt`, and `ouUnitaryGroup_eq_zero_of_bargmannPsi_bound_gt` in `UncertaintyPrinciples.lean`) therefore carry the explicit hypothesis `1 ≤ m`.

## Source & Attribution

- **Title**: *Dispersive equations with invariant measures*
- **Author(s)**: Nicola Garofalo
- **Copyright**: Copyright © 2025 Nicola Garofalo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.23466 (`arXiv:2509.23466v1`); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes 100% of Nicola Garofalo's paper *"Dispersive equations with invariant measures"* (`arXiv:2509.23466v1`, Sections 1–3). Every theorem in both the paper formalization (`Papers/arxiv_2509_23466/*.lean`) and its supporting Fourier-analytic `PaperLib` modules (`PaperLib/Analysis/Fourier/BecknerHardy/{Beckner,BecknerHypercontractivity,HardyMultidim}.lean`) is proved unconditionally under **standard Lean axioms** (`[propext, Classical.choice, Quot.sound]`), with zero `sorry`s and no custom axioms.

## Module Architecture

| Module | Lines | Scope |
|:--- | ---: |:--- |
| `PaperLib/Analysis/Fourier/BecknerHardy/BecknerHypercontractivity.lean` | 683 | Sharp 1D Beckner constant `becknerConst`, complex Mehler Gaussian hypercontractivity via Boolean CLT chaos, and asymmetric Hermite–Gaussian Fourier scaling |
| `PaperLib/Analysis/Fourier/BecknerHardy/Beckner.lean` | 1,120 | Multidimensional Beckner sharp Hausdorff–Young inequality (`1 ≤ p ≤ 2`), Gaussian saturation, and strict sub-extremality of chirped complex Gaussians |
| `PaperLib/Analysis/Fourier/BecknerHardy/HardyMultidim.lean` | 1,459 | Multidimensional $L^2$ Hardy uncertainty principle (`a b ≥ π²`, Cowling–Escauriaza–Kenig–Ponce–Vega) and multidimensional $L^\infty$ Hardy uncertainty (`a b > π²` uniqueness, `a b = π²` Gaussian characterization) |
| `Papers/arxiv_2509_23466/Foundations.lean` | 1,461 | Kolmogorov–Hörmander operators (Eq. (1.4)), covariance matrices (Eqs. (1.6) & (1.12)), Smoluchowski–Kramers & Kolmogorov examples, Gaussian measure $d\gamma$, Bargmann transform (Eq. (1.20)), and dense class $\mathscr{K}(\mathbb{R}^m)$ |
| `Papers/arxiv_2509_23466/OrnsteinUhlenbeck.lean` | 1,349 | Ornstein–Uhlenbeck operator $\mathscr{L}$, invariant measure identity $\int \mathscr{L}\varphi\,d\gamma = 0$, $L^2(d\gamma)$ symmetry, multivariate Hermite Hilbert basis, and strongly continuous $2\pi$-periodic unitary group $e^{it\mathscr{L}}$ |
| `Papers/arxiv_2509_23466/ComplexDriftTransform.lean` | 564 | Complex non-commutative Lie group left translations (Eq. (1.9)) and drift-removing transformation $v(x, t) = f(e^{it}x, t)$ (Eqs. (2.1)–(2.8)) |
| `Papers/arxiv_2509_23466/SchrodingerKernel.lean` | 782 | Explicit oscillatory integral kernel `ouSchrodingerKernel` on $J = J^+ \cup J^-$, kernel Bargmann–Fourier formula, and $\mathscr{K}(\mathbb{R}^m)$ / $L^2(d\gamma)$ preservation |
| `Papers/arxiv_2509_23466/SchrodingerEvolution.lean` | 1,140 | Verification that `ouSchrodingerKernel φ` solves $\partial_t f - i\mathscr{L} f = 0$ on $\mathbb{R}^m \times J$ (Proposition 1.1) and uniform local bounds on $\mathscr{L}(f(\cdot, t))$ |
| `Papers/arxiv_2509_23466/SemigroupIntertwining.lean` | 1,052 | Identification of $e^{it\mathscr{L}}\varphi$ with `ouSchrodingerKernel` on $J$, Bargmann–Fourier intertwining (Proposition 1.2, Eq. (1.24)) on $\mathscr{K}$ and $L^2(d\gamma)$, and global $\mathscr{K}$-stability (Remark 1.3) |
| `Papers/arxiv_2509_23466/DispersiveUncertainty.lean` | 1,189 | Multidimensional $L^2$ Hardy theorem (Theorem 2.1), non-singular time reduction $t \notin \pi\mathbb{Z} \to J^+$, Gaussian chirp family, and intertwining transfer lemmas |
| `Papers/arxiv_2509_23466/UncertaintyPrinciples.lean` | 691 | Sharp dispersive inequality & optimality (Proposition 1.4), $L^2(d\gamma)$ Hardy uniqueness (Proposition 1.5), and supercritical $L^\infty$ uniqueness & critical Gaussian characterization (Proposition 1.6) |
| `Papers/arxiv_2509_23466/HarmonicOscillator.lean` | 1,004 | Section 3 Appendix: Riccati gauge transformation (Lemma 3.1), harmonic oscillator $\leftrightarrow$ OU Cauchy equivalence (Proposition 3.2), unitary group $e^{itH}$, and Mehler/Fourier formulas (Corollaries 3.3 & 3.4) |

## Source-to-Lean Correspondence

| Paper Item (`Schrodinger_OU.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 1 Kolmogorov–Hörmander operators, Eqs. (1.6) & (1.12), Smoluchowski–Kramers Eq. (1.13), Kolmogorov Eq. (1.17) | `kolmogorovOp`, `kolmogorovEvolutionOp_comp_kolmogorovTranslation`, `covarianceMatrix_add`, `exists_posDef_covarianceMatrix_iff`, `charpoly_smoluchowskiB`, `det_covarianceMatrix_kolmogorovBlock` |
| Complex Lie group translation (Eq. (1.9)) & Section 2 drift removal (Eqs. (2.1)–(2.8)) | `complexSchrodingerTranslation_comp`, `complexSchrodingerOp_comp_complexSchrodingerTranslation`, `ouDriftFreeSchrodingerOp_ouDriftTransform_eq_zero_iff` |
| Bargmann transform (Eqs. (1.20)–(1.21)), class $\mathscr{K}(\mathbb{R}^m)$ (Eq. (1.22)), density in $L^2(d\gamma)$ | `bargmannPsi`, `memLp_bargmannPsi_two_iff`, `eLpNorm_bargmannPsi_two_eq`, `bargmannL2Equiv`, `IsInClassK`, `dense_classK_toLp` |
| OU operator $\mathscr{L}$, invariant measure $\int \mathscr{L}\varphi\,d\gamma = 0$, unitary group $e^{it\mathscr{L}}$ | `ouOperator`, `inner_ouOperator_eq_of_isInClassK`, `integral_ouOperator_eq_zero`, `ouHermiteBasis`, `ouUnitaryGroup`, `hasDerivAt_ouUnitaryGroup` |
| **Proposition 1.1** (Eq. (1.23)) | `ouSchrodingerKernel`, `ouSchrodingerKernel_zero`, `ouSchrodingerKernel_solves_pde` |
| **Proposition 1.2** (Eq. (1.24)) | `ouUnitaryGroup_toLp_eq_ouSchrodingerKernel_of_mem_J`, `bargmannPsi_ouUnitaryGroup_of_mem_JPos`, `bargmannPsi_ouUnitaryGroup_lp_of_integrable` |
| **Remark 1.3** (Eq. (1.25)) | `isInClassK_ouSchrodingerKernel`, `exists_isInClassK_ouUnitaryGroup` |
| **Proposition 1.4** (Eq. (1.26)) | `eLpNorm_bargmannPsi_ouUnitaryGroup_le_beckner`, `lpNorm_bargmannPsi_ouUnitaryGroup_le_beckner`, `not_exists_const_dispersive_ouUnitaryGroup_gt_two`, `eLpNorm_bargmannPsi_ouUnitaryGroup_gaussian_eq_beckner`, `eLpNorm_bargmannPsi_ouUnitaryGroup_gaussian_lt_beckner` |
| **Proposition 1.5** (Eq. (1.29)) | `ouUnitaryGroup_eq_zero_of_gaussian_memLp`, `ouUnitaryGroup_eq_zero_of_gaussian_eLpNorm_add_lt_top` |
| **Proposition 1.6** (Eq. (1.30)) | `ouUnitaryGroup_eq_zero_of_bargmannPsi_bound_gt`, `ouUnitaryGroup_eq_zero_of_bargmannPsi_ae_bound_gt`, `exists_gaussian_of_bargmannPsi_ae_bound_eq`, `prop_main2_critical_counterexample` |
| **Theorem 2.1** (Eq. (2.19)) | `hardyUncertaintyL2_complex`, `hardyUncertaintyL2_real`, `hardyUncertaintyL2_of_eLpNorm_add_lt_top` |
| **Lemma 3.1** (Eqs. (3.3)–(3.6)) | `riccati_gauge_operator_identity`, `riccati_gauge_pde_iff` |
| **Proposition 3.2** (Eqs. (3.7)–(3.9)) | `ho_cauchyProblem_iff_ou_cauchyProblem`, `hoUnitaryGroup`, `coeFn_hoUnitaryGroup_schwartz` |
| **Corollary 3.3** (Eq. (3.10)) | `coeFn_hoUnitaryGroup_schwartz_integral_of_mem_JPos` |
| **Corollary 3.4** (Eq. (3.11)) | `coeFn_hoUnitaryGroup_schwartz_fourier_of_mem_JPos` |
