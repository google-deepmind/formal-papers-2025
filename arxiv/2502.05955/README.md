# Area-Minimizing Unit Vector Fields on Some Spherical Annuli (`arXiv:2502.05955`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Fabiano Brito, Jackeline Conrado, João Lucas, and Giovanni Nunes,
*"Area-minimizing unit vector fields on some spherical annuli"*, `arXiv:2502.05955` (2025).

## Formalization Notes

The notes below record three closely related typographical discrepancies in `main.tex` (`arXiv:2502.05955`) encountered during formalization.

### 1. Missing square on `π` in Theorem 1(i) (`main.tex:164`)

- **Source location**: `main.tex`, Theorem 1(i), line 164 (and commented statement at line 357).
- **Note**: Theorem 1(i) states the lower bound as
  $$\mathrm{area}(V) \geq 2\pi \cos(\alpha_0) + K_{\alpha_0},$$
  whereas the proof at `main.tex:407` derives
  $$\mathrm{area}(V) \geq K_{\alpha_0} + \cos(\alpha_0) \cdot 2\pi^2,$$
  where
  $$K_{\alpha_0} = \int_{-\alpha_0}^{\alpha_0} \int_0^{2\pi} \sqrt{1 - \cos^2(\alpha_0)\sec^2(\alpha)}\, d\beta\, d\alpha = 2\pi \int_{-\alpha_0}^{\alpha_0} \sqrt{1 - \cos^2(\alpha_0)\sec^2(\alpha)}\, d\alpha.$$
  Since $2\pi^2 \cos(\alpha_0) > 2\pi \cos(\alpha_0)$ for every $\alpha_0 \in (0, \pi/2)$, the bound $2\pi \cos(\alpha_0) + K_{\alpha_0}$ stated in Theorem 1(i) is strictly smaller than the actual minimum area achieved by the vector field in Theorem 1(ii).
- **Counterexample and formalization**:
  - `Papers.arxiv_2502_05955.theorem_one_minimizer_strictly_exceeds_uncorrected_bound` (`Papers/arxiv_2502_05955/MinimizerField.lean`) proves that for every $\alpha_0 \in (0, \pi/2)$, the admissible minimizer $V(\alpha, \beta) = \cos(\theta(\alpha)) e_1(\beta) + \sin(\theta(\alpha)) e_2(\alpha, \beta)$ with $\theta(\alpha) = \arcsin(\cot(\alpha_0)\tan(\alpha)) + \frac{\pi}{2}$ satisfies
    $$2\pi \cos(\alpha_0) + K_{\alpha_0} < \mathrm{area}(V) = 2\pi^2 \cos(\alpha_0) + K_{\alpha_0}.$$
  - `Papers.arxiv_2502_05955.theorem_one_sharp_lower_bound` (`Papers/arxiv_2502_05955/AnnulusMinimization.lean`) proves the sharp bound $\mathrm{area}(V) \ge 2\pi^2 \cos(\alpha_0) + K_{\alpha_0}$, and `theorem_one_lower_bound_stated` records the weaker stated inequality $\mathrm{area}(V) \ge 2\pi \cos(\alpha_0) + K_{\alpha_0}$ as an immediate corollary.

### 2. Typographical misprints in the intermediate integral (`main.tex:406`)

- **Source location**: `main.tex`, display equation (11), line 406.
- **Note**: In the inequality immediately preceding `K_{\alpha_0} + \cos(\alpha_0)\, 2\pi^2`, line 406 writes
  $$\int_{-\alpha_0}^{\alpha_0} \int_0^{2\pi} \sqrt{1 - \cos(\alpha_0)\sec^2(\alpha)}\, d\beta\, d\alpha + \cos(\alpha_0) \int_{-\alpha_0}^{\alpha_0} \int_0^{2\pi} (\theta_2)^2\, d\beta\, d\alpha,$$
  omitting the square on $\cos(\alpha_0)$ in the first integrand (defined as $\sqrt{1 - \cos^2(\alpha_0)\sec^2(\alpha)}$ in lines 390–391) and printing $(\theta_2)^2$ instead of $\theta_2$ in the second integrand (whose integral evaluates to $\int_{-\alpha_0}^{\alpha_0} \int_0^{2\pi} \theta_2\, d\beta\, d\alpha = 2\pi(\theta(\alpha_0) - \theta(-\alpha_0)) = 2\pi^2$).
- **Formalization**: `Papers.arxiv_2502_05955.sqrt_annulusRadicand_add_cos_mul_le_sqrt` and `Papers.arxiv_2502_05955.theorem_one_sharp_lower_bound` (`Papers/arxiv_2502_05955/AnnulusMinimization.lean`) use the intended integrand $\sqrt{1 - \cos^2(\alpha_0)\sec^2(\alpha)} + \cos(\alpha_0)\,\theta_2$.

## Source & Attribution

- **Title**: *Area-minimizing unit vector fields on some spherical annuli*
- **Author(s)**: Fabiano Brito, Jackeline Conrado, João Lucas, Giovanni Nunes
- **Copyright**: Copyright © 2025 Fabiano Brito, Jackeline Conrado, João Lucas, Giovanni Nunes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.05955 (`arXiv:2502.05955v1`); arXiv math.DG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in this formalization are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization covers all definitions, differential-geometric identities, and main results of Sections 1–3 of `arXiv:2502.05955`:
- the geographic orthonormal frame $\{e_1, e_2\}$ on $\mathbb{S}^2 \setminus \{N, S\} \subset \mathbb{R}^3$, spherical Levi-Civita covariant derivatives, geodesic curvatures $\gamma$ and $\delta$, and the Sasaki metric area formula for unit tangent vector fields;
- the equivalence between the Cartesian spherical annulus $A(-\alpha_0, \alpha_0)$ and the geographic coordinate region $A_{\alpha_0} = [-\alpha_0, \alpha_0] \times (0, 2\pi]$ for $\alpha_0 \in (0, \pi/2)$;
- the admissibility conditions of Definition 1 (`IsAdmissibleAnnulusField`), the algebraic sum-of-squares decomposition $J = H + I$, and Theorem 1(i), establishing the sharp lower bound $\mathrm{area}(V) \ge 2\pi^2 \cos(\alpha_0) + K_{\alpha_0}$ (as well as the weaker bound $2\pi \cos(\alpha_0) + K_{\alpha_0}$);
- Theorem 1(ii), showing that $\theta(\alpha) = \arcsin(\cot(\alpha_0)\tan(\alpha)) + \frac{\pi}{2}$ defines an admissible unit vector field $V(\alpha, \beta) = \cos(\theta(\alpha)) e_1(\beta) + \sin(\theta(\alpha)) e_2(\alpha, \beta)$ achieving the sharp minimum area $2\pi^2 \cos(\alpha_0) + K_{\alpha_0}$.

Expository background theorems quoted in Section 2 from prior literature (concerning punctured spheres $\mathbb{S}^2 \setminus \{N, S\}$, $\mathbb{S}^3 \setminus \{N, S\}$, and $\mathbb{S}^{2n+1} \setminus \{\pm p\}$) are not used in the proof of Theorem 1 and are omitted.

## Module Structure

- [`Papers/arxiv_2502_05955.lean`](Papers/arxiv_2502_05955/): public umbrella exporting the formalization.
- [`Papers/arxiv_2502_05955/SasakiGeometry.lean`](Papers/arxiv_2502_05955/SasakiGeometry.lean): geographic frame $\{e_1, e_2\}$ on $\mathbb{S}^2 \setminus \{N, S\}$, spherical Levi-Civita covariant derivatives, geodesic curvatures $\gamma$ and $\delta$ (equations `(2)`–`(4)`), Sasaki metric Gram determinant, and the area functional `annulusArea` (equations `(1)`, `(5)`, and `(8)`).
- [`Papers/arxiv_2502_05955/AnnulusMinimization.lean`](Papers/arxiv_2502_05955/AnnulusMinimization.lean): equivalence of Cartesian and coordinate spherical annuli (`sphericalAnnulusCartesian_eq_sphericalAnnulusParam`, equation `(6)`), Definition 1 (`IsAdmissibleAnnulusField`, equation `(7)`), reduced area integral (equation `(9)`), algebraic decomposition $J = H + I$ (equation `(10)`), geometric constant $K_{\alpha_0}$, and Theorem 1(i) (`theorem_one_sharp_lower_bound`, `theorem_one_lower_bound_stated`, equation `(11)`).
- [`Papers/arxiv_2502_05955/MinimizerField.lean`](Papers/arxiv_2502_05955/MinimizerField.lean): explicit minimizer angle $\theta(\alpha) = \arcsin(\cot(\alpha_0)\tan(\alpha)) + \frac{\pi}{2}$ and vector field `minimizerField`, boundary and interior derivative properties, admissibility and joint non-vacuity (`isAdmissibleAnnulusField_minimizerField`, `exists_isAdmissibleAnnulusField`), Theorem 1(ii) attainment (`theorem_one_minimizer_area_eq`), and counterexample verification (`theorem_one_minimizer_strictly_exceeds_uncorrected_bound`).
- `## Formalization Notes`: notes on typographical discrepancies in `arXiv:2502.05955`.
