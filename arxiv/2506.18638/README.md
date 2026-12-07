# A Selection of Distributions and Their Fourier Transforms with Applications in Magnetic Resonance Imaging

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kaibo Tang's preprint *A Selection of Distributions and Their Fourier Transforms with Applications in Magnetic Resonance Imaging* (`arXiv:2506.18638`, `math.FA`, 2025-06-23).

## Formalization Notes

The notes below record two minor typographical discrepancies in Kaibo Tang, *A Selection of Distributions and Their Fourier Transforms with Applications in Magnetic Resonance Imaging* (`arXiv:2506.18638`, `main.tex`), together with their Lean 4 repairs and compiling counterexamples.

### 1. Corollary 2.9 (`main.tex:187-196`): $\hat{f}$ vs. $\hat{\phi}$ on the Right-Hand Side

- **Source statement (`main.tex:187-196`)**:
  For $\phi \in \mathcal{S}(\mathbb{R}^n)$ and $f(x) = \Re[\phi(x)]$ or $f(x) = \Im[\phi(x)]$, the preprint prints
  $$\hat{f}(\xi) = \frac{1}{2}\left(\hat{f}(\xi) + \overline{\hat{f}(-\xi)}\right) \quad \text{and} \quad \hat{f}(\xi) = \frac{1}{2i}\left(\hat{f}(\xi) - \overline{\hat{f}(-\xi)}\right),$$
  writing $\hat{f}$ in place of $\hat{\phi}$ on the right-hand sides.
- **Note**:
  Because $f(x) = \Im[\phi(x)]$ is real-valued, Proposition 2.7 (`main.tex:173`) gives $\overline{\hat{f}(-\xi)} = \hat{f}(\xi)$, so the printed right-hand side for the imaginary part collapses identically to $\frac{1}{2i}(\hat{f}(\xi) - \hat{f}(\xi)) = 0$ for every $\phi \in \mathcal{S}(\mathbb{R}^n)$.
- **Formalized repair & counterexample**:
  - Amended identities proved in [`Papers/arxiv_2506_18638/FourierConventions.lean`](Papers/arxiv_2506_18638/FourierConventions.lean): `fourierMath_re`, `fourierMath_im`, `fourierEng_re`, and `fourierEng_im` replace $\hat{f}$ with $\hat{\phi}$ on the right-hand side:
    $$\widehat{\Re[\phi]}(\xi) = \frac{1}{2}\left(\hat{\phi}(\xi) + \overline{\hat{\phi}(-\xi)}\right), \qquad \widehat{\Im[\phi]}(\xi) = \frac{1}{2i}\left(\hat{\phi}(\xi) - \overline{\hat{\phi}(-\xi)}\right).$$
  - Compiling counterexample: `erratum_re_im_counterexample` in [`Papers/arxiv_2506_18638/FourierConventions.lean`](Papers/arxiv_2506_18638/FourierConventions.lean) instantiates $\phi(x) = i e^{-\pi\|x\|^2} \in \mathcal{S}(\mathbb{R}^1)$ with $f(x) = \Im[\phi(x)] = e^{-\pi\|x\|^2}$ and proves $\hat{f}_2(0) \neq \frac{1}{2i}(\hat{f}_2(0) - \overline{\hat{f}_2(-0)})$.

### 2. Corollary 3.12 (`main.tex:424-428`) and Table 1 (`main.tex:216`): Sign of $\mathcal{F}_2[\sin(2\pi x \xi_0)]$

- **Source statement (`main.tex:216`, `main.tex:424-428`)**:
  For $f(x) = \sin(2\pi x \xi_0)$, the engineering-convention Fourier transform $\hat{f}_2(\xi)$ is printed as
  $$\frac{1}{2i}\left[\delta(\xi + \xi_0) - \delta(\xi - \xi_0)\right].$$
- **Note**:
  Since $\sin(2\pi x \xi_0) = \frac{1}{2i}(e^{2\pi i x \xi_0} - e^{-2\pi i x \xi_0})$ and $\mathcal{F}_2[e^{2\pi i x \xi_0}] (\xi) = \delta(\xi - \xi_0)$ by Proposition 3.11 (`main.tex:402`), linearity yields the opposite order of the two Dirac masses:
  $$\mathcal{F}_2[\sin(2\pi x \xi_0)] (\xi) = \frac{1}{2i}\left[\delta(\xi - \xi_0) - \delta(\xi + \xi_0)\right],$$
  which also matches the mathematical-convention entry $\frac{\sqrt{2\pi}}{2i}[\delta(\xi - 2\pi\xi_0) - \delta(\xi + 2\pi\xi_0)]$ in Table 1 (`main.tex:216`) under the conversion formula $\hat{f}_2(\xi) = \sqrt{2\pi}\,\hat{f}_1(2\pi\xi)$ (`main.tex:131`).
- **Formalized repair & counterexample**:
  - Amended identities proved in [`Papers/arxiv_2506_18638/OneDimDistributions.lean`](Papers/arxiv_2506_18638/OneDimDistributions.lean) (`fourierEng_sinModDist`) and [`Papers/arxiv_2506_18638/FourierTable.lean`](Papers/arxiv_2506_18638/FourierTable.lean) (`table_row8_F2`).
  - Compiling counterexample: `erratum_sin_sign_counterexample` in [`Papers/arxiv_2506_18638/OneDimDistributions.lean`](Papers/arxiv_2506_18638/OneDimDistributions.lean) sets $\xi_0 = 1$ and pairs both distributions with the odd Schwartz test function $\varphi(x) = x e^{-\pi x^2}$, proving $\mathcal{F}_2[\sin(2\pi \cdot)] \neq \frac{1}{2i}(\delta_{-1} - \delta_1)$.

## Source & Attribution

- **Title**: *A Selection of Distributions and Their Fourier Transforms with Applications in Magnetic Resonance Imaging*
- **Author(s)**: Kaibo Tang
- **Copyright**: Copyright © 2025 Kaibo Tang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.18638 (`arXiv:2506.18638v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, propositions, theorems, corollaries, and all nine rows of Table 1 (in both the mathematical convention $\mathcal{F}_1$ and the engineering convention $\mathcal{F}_2$) are formalized in Lean 4 on Mathlib's canonical Schwartz space `𝓢(E, ℂ)` and tempered distribution space `𝓢'(E, ℂ)`. Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or `sorry`s.

Two typographical discrepancies in the source preprint are documented with compiling counterexamples and amended statements in `## Formalization Notes`:
1. **Corollary 2.9 (`main.tex:187-196`)**: the right-hand side printed $\hat{f}$ instead of $\hat{\phi}$, causing the imaginary-part formula to evaluate to $0$ for every Schwartz function $\phi$.
2. **Corollary 3.12 (`main.tex:424-428`) and Table 1 (`main.tex:216`)**: the engineering-convention Fourier transform $\mathcal{F}_2[\sin(2\pi x \xi_0)]$ was printed with the opposite sign $\frac{1}{2i}[\delta(\xi + \xi_0) - \delta(\xi - \xi_0)]$ instead of $\frac{1}{2i}[\delta(\xi - \xi_0) - \delta(\xi + \xi_0)]$.

## Module Map

- [`Papers/arxiv_2506_18638/SchwartzCriteria.lean`](Papers/arxiv_2506_18638/SchwartzCriteria.lean): Section 1 — Schwartz seminorm family $q_N$ on $\mathcal{S}(\mathbb{R}^n)$ (Definition 1.1), equivalence with the Fréchet seminorm topology, the continuity criterion for linear functionals on $\mathcal{S}$ (Proposition 1.3), the $L^1(\mathbb{R}^n) \hookrightarrow \mathcal{S}'(\mathbb{R}^n)$ embedding (Corollary 1.4), and the 1D bridge to $\mathcal{S}(\mathbb{R})$ and $\mathcal{S}'(\mathbb{R})$.
- [`Papers/arxiv_2506_18638/FourierConventions.lean`](Papers/arxiv_2506_18638/FourierConventions.lean): Section 2 — Mathematical ($\mathcal{F}_1$, Definition 2.1) and engineering ($\mathcal{F}_2$, Definition 2.5) Fourier transforms on $L^1(\mathbb{R}^n)$, $\mathcal{S}(\mathbb{R}^n)$, and $\mathcal{S}'(\mathbb{R}^n)$, Fourier inversion, homeomorphism properties (Corollary 2.3), conversion identities (Equations (9)–(10)), time/frequency shifting and scaling (Proposition 2.6), conjugation and partial-Fourier symmetry (Proposition 2.7), repaired real/imaginary formulas (Corollary 2.9), and the Note 1 counterexample.
- [`Papers/arxiv_2506_18638/OneDimDistributions.lean`](Papers/arxiv_2506_18638/OneDimDistributions.lean): Sections 3.1–3.4 — Rectangular and normalized $\sinc$ functions ($\mathcal{F}_2(\sqcap) = \sinc$), Gaussian self-reciprocity ($\mathcal{F}_2(e^{-\pi x^2}) = e^{-\pi\xi^2}$) via the paper's ODE initial-value-problem proof, constant function $1$ and Dirac delta $\delta$ ($\mathcal{F}_2(1) = \delta$, $\mathcal{F}_2(\delta) = 1$), complex exponentials, shifted Dirac deltas, cosine/sine transforms, and the Note 2 counterexample.
- [`Papers/arxiv_2506_18638/DiracCombPoisson.lean`](Papers/arxiv_2506_18638/DiracCombPoisson.lean): Section 3.5 — Dirac comb $\Sh \in \mathcal{S}'(\mathbb{R})$ continuity bound, Fourier coefficients of the $1$-periodization, the Poisson summation formula (Proposition 3.15), and $\mathcal{F}_2(\Sh) = \Sh$.
- [`Papers/arxiv_2506_18638/FourierTable.lean`](Papers/arxiv_2506_18638/FourierTable.lean): Table 1 (`main.tex:203-222`) — Complete verification of all nine distribution–Fourier-transform pairs under both $\mathcal{F}_1$ and $\mathcal{F}_2$.
