# Numerical computation of the Schwarz function (`arXiv:2501.00898`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, module system) of the mathematical definitions, theorems,
analytic examples, and branch-switching analysis in:

- **Author**: Lloyd N. Trefethen
- **Title**: *Numerical computation of the Schwarz function*
- **Source**: `arXiv:2501.00898v1` (staged TeX source `p.tex`, submitted 2025-01-01; published in
  *Constructive Approximation*, 2025-09-08, DOI `10.1007/s00365-025-09719-2`)
- **Axioms**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only

## Formalization Notes

1. **Reflection domain of the Joukowsky $\rho$-ellipse (`p.tex`, lines 256–259, `arXiv:2501.00898`)**
   - *Statement discrepancy*: In Section 2 (`Example: ellipse`), after writing the Schwarz function
     $S(z) = \frac{1}{2}(\rho^2 + \rho^{-2}) z - \frac{1}{2}(\rho^2 - \rho^{-2})\sqrt{z^2 - 1}$ in
     Eq. (8) for $\rho > 1$, the prose suggests taking $\Omega$ to be $\mathbb{C}$ minus the
     branch cut $[-1, 1]$ and the rays $(-\infty, -a] \cup [a, \infty)$ with
     $a = \frac{1}{2}(\rho^2 + \rho^{-2})$, describing those rays as the reflection of $[-1, 1]$
     in the ellipse $E_\rho$. Under the Joukowsky parametrization $z = J(w) = \frac{1}{2}(w + w^{-1})$
     ($|w| > 1$), the Schwarz reflection across $E_\rho$ satisfies
     $$\overline{S(J(w))} = J\bigl(\rho^2 / \overline{w}\bigr),$$
     so the circle $|w| = 1$ (which projects onto the cut $[-1, 1]$) reflects across $|w| = \rho$
     to the circle $|w| = \rho^2$—that is, the confocal $\rho^2$-ellipse $E_{\rho^2}$, whose
     vertices on $\mathbb{R}$ are $\pm a$, rather than to the exterior rays
     $(-\infty, -a] \cup [a, \infty)$. Consequently:
     1. Points inside the three-slit candidate domain
        $\Omega_{\mathrm{cand}} = \mathbb{C} \setminus ([-1, 1] \cup (-\infty, -a] \cup [a, \infty))$
        that lie on $E_{\rho^2} \setminus \{\pm a\}$ reflect directly onto the cut $(-1, 1)$, so
        $\overline{S(\Omega^-)} \not\subseteq \Omega^+$.
     2. Points in $\Omega_{\mathrm{cand}}$ strictly outside $\overline{\mathrm{int}(E_{\rho^2})}$
        satisfy $|\rho^{-2}\overline{w}| > 1$, so applying $\overline{S}$ twice remains on the
        exterior sheet of $\sqrt{z^2 - 1}$ rather than returning to $z$ (the sheet-switching behavior
        analyzed later in Section 5 of the paper at $z = 3i$ for $\rho = 2$).
   - *Lean counterexamples*: For every $\rho > 1$ (verified on genuine canonical complex domains `ℂ`
     and `Papers.arxiv_2501_00898.ellipsePaperCandidateDomain ρ`),
     - `Papers.arxiv_2501_00898.reflect_ellipseSchwarz_semiMinor_mem_slit` proves that the minor-axis vertex
       $z_0 = \frac{1}{2}(\rho^2 - \rho^{-2})i$ lies in
       `Papers.arxiv_2501_00898.ellipsePaperCandidateDomain ρ \ E_ρ` (at $\rho = 2$, $z_0 = \frac{15}{8}i \neq \pm a$)
       and satisfies $\overline{S(z_0)} = 0 \in [-1, 1]$, outside `Papers.arxiv_2501_00898.ellipsePaperCandidateDomain ρ`;
     - `Papers.arxiv_2501_00898.not_isReflectionDomain_ellipsePaperCandidateDomain` proves universally that for every
       $\rho > 1$, every partition $(\Omega^+, \Omega^-)$, and every holomorphic function $S$ agreeing
       with $\overline{z}$ on $E_\rho$, `(Papers.arxiv_2501_00898.ellipsePaperCandidateDomain ρ, Ω^+, Ω^-, E_ρ, S)`
       cannot satisfy `Complex.IsReflectionDomain`;
     - `Papers.arxiv_2501_00898.schwarzInvolutionResidual_pos_of_notMem_closure` proves
       $\|\overline{S(\overline{S(z)})} - z\| > 0$ everywhere outside $\overline{\mathrm{int}(E_{\rho^2})}$,
       and `Papers.arxiv_2501_00898.ellipseSchwarz_two_orbit_threeI` exhibits the paper's Section 5 orbit
       $3i \mapsto \overline{S_1(3i)} \approx -0.4457i \mapsto \overline{S_1(\overline{S_1(3i)})} \approx -1.1057i \neq 3i$
       inside `Papers.arxiv_2501_00898.ellipsePaperCandidateDomain 2`.
   - *Amended statement*: `Papers.arxiv_2501_00898.isReflectionDomain_bernsteinEllipseBoundary` proves that taking
     the confocal open domain $\Omega = \mathrm{int}(E_{\rho^2}) \setminus [-1, 1]$ partitioned by
     $E_\rho$ into $\Omega^+ = \mathrm{int}(E_\rho) \setminus [-1, 1]$ and
     $\Omega^- = \mathrm{int}(E_{\rho^2}) \setminus \overline{\mathrm{int}(E_\rho)}$ yields a valid,
     preconnected `Complex.IsReflectionDomain` with Schwarz function `Papers.arxiv_2501_00898.ellipseSchwarz ρ`
     matching Eq. (8).

## Source & Attribution

- **Title**: *Numerical computation of the Schwarz function*
- **Author(s)**: Lloyd N. Trefethen
- **Copyright**: Copyright © 2025 Lloyd N. Trefethen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.00898 (`arXiv:2501.00898`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all formal mathematical results in the compiled paper
`p.tex`:

- **Section 2**: real-axis Schwarz reflection (Theorem 1, Eq. (1)),
  analytic Jordan curves and arcs (`IsAnalyticJordanCurve`, `IsAnalyticJordanArc`), local
  existence/uniqueness, unit derivative modulus `‖deriv S z₀‖ = 1`, isometric real differential of
  `z ↦ conj (S z)`, and involution persistence (Eq. (3)), reflection domains
  (Definition 1, Eqs. (4)–(5)), Schwarz reflection across an analytic curve (Theorem 2, Eq. (6)),
  imaginary boundary values (Eq. (7)), punctured-plane maximality for the unit circle,
  and the Joukowsky $\rho$-ellipse $E_\rho$ (Eq. (8)).
- **Section 3**: sub-arc invariance for the upper half-ellipse (`p.tex` lines
  353–354) and the single-branch involution residual `schwarzInvolutionResidual` (Eq. (11)).
- **Section 5**: multi-branch error `schwarzTwoBranchError` (Eq. (14)), confocal
  sheet-switching outside `closure E_{ρ²}`, and exact closed-form plus four-decimal orbits from
  `1.3i` and `3i` at `ρ = 2` (`p.tex` lines 479–509).

Sections 3–4 numerical experiments executed in MATLAB (`r = aaa(F,Z)`, empirical pole plots in
Figures 2–4) and Section 6 qualitative PDE motivation (AAALS, Hele-Shaw flow, Helmholtz equations)
contain no formal theorem statements and are omitted as out-of-scope empirical/expository material.
Section 2's reflection-domain description for $E_\rho$ (`p.tex` lines 256–259) is documented and
repaired in `## Formalization Notes`.

## Source-to-Module Map

| Source Section / Item | `p.tex` Lines | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Sec. 2, Theorem 1 | 78–105 | `ReflectionPrinciples` | `Papers.arxiv_2501_00898.analyticOnNhd_schwarzReflection_interior`, `Papers.arxiv_2501_00898.exists_unique_analyticOnNhd_conj_of_connected` |
| Sec. 2, Jordan curves/arcs & Eqs. (2)–(3) | 129–169, 353–354 | `ReflectionPrinciples` | `Papers.arxiv_2501_00898.unitCircleArc`, `Papers.arxiv_2501_00898.IsAnalyticJordanCurve`, `Papers.arxiv_2501_00898.IsAnalyticJordanArc`, `Papers.arxiv_2501_00898.IsAnalyticJordanCurveOrArc.exists_isReflectionDomain`, `Papers.arxiv_2501_00898.eqOn_of_schwarzFunction_on_regularAnalyticCurve`, `Papers.arxiv_2501_00898.norm_deriv_eq_one_of_schwarzFunction`, `Papers.arxiv_2501_00898.conj_comp_conj_eq_self_of_schwarzFunction` |
| Sec. 2, Def. 1 & Theorem 2 | 172–211 | `ReflectionPrinciples` | `Papers.arxiv_2501_00898.IsReflectionDomain.nonempty_pos_of_nonempty_curve`, `Papers.arxiv_2501_00898.analyticOnNhd_schwarzFunctionReflection_interior`, `Papers.arxiv_2501_00898.exists_unique_analyticOnNhd_reflectionDomain` |
| Sec. 2, Imaginary reflection (Eq. (7)) | 215–221 | `ReflectionPrinciples` | `Papers.arxiv_2501_00898.schwarzFunctionImagReflection`, `Papers.arxiv_2501_00898.analyticOnNhd_schwarzFunctionImagReflection`, `Papers.arxiv_2501_00898.schwarzFunctionImagReflection_reflect`, `Papers.arxiv_2501_00898.analyticOnNhd_schwarzFunctionImagReflection_unitCircle_witness` |
| Sec. 2, Unit circle example & maximality | 231–238 | `ReflectionPrinciples` | `Papers.arxiv_2501_00898.isAnalyticJordanCurve_unitCircle`, `Papers.arxiv_2501_00898.isReflectionDomain_unitCircle_puncturedPlane`, `Papers.arxiv_2501_00898.subset_compl_zero_of_isReflectionDomain_unitCircle` |
| Sec. 2, $\rho$-ellipse geometry & Jordan arc/curve | 242–247, 353–354 | `JoukowskyEllipse` | `Papers.arxiv_2501_00898.bernsteinSemiMajor_add_bernsteinSemiMinor`, `Papers.arxiv_2501_00898.mem_bernsteinEllipseBoundary_iff_focal_sum`, `Papers.arxiv_2501_00898.isAnalyticJordanCurve_bernsteinEllipseBoundary`, `Papers.arxiv_2501_00898.isAnalyticJordanArc_upperBernsteinEllipseBoundary` |
| Sec. 2, Branch cut & Schwarz function (Eq. (8)) | 248–255, 353–354 | `JoukowskyEllipse` | `Papers.arxiv_2501_00898.joukowskySqrt`, `Papers.arxiv_2501_00898.ellipseSchwarz`, `Papers.arxiv_2501_00898.analyticOnNhd_ellipseSchwarz`, `Papers.arxiv_2501_00898.not_analyticAt_ellipseSchwarz_one`, `Papers.arxiv_2501_00898.ellipseSchwarz_eq_conj_on_boundary`, `Papers.arxiv_2501_00898.eqOn_ellipseSchwarz_of_upperHalf_schwarzFunction` |
| Sec. 2, Confocal reflection domain & continuation witness | 256–260 | `JoukowskyEllipse` | `Papers.arxiv_2501_00898.ellipsePaperCandidateDomain`, `Papers.arxiv_2501_00898.not_isReflectionDomain_ellipsePaperCandidateDomain`, `Papers.arxiv_2501_00898.isReflectionDomain_bernsteinEllipseBoundary`, `Papers.arxiv_2501_00898.analyticOnNhd_schwarzFunctionReflection_ellipse_witness` |
| Sec. 3 & 5, Involution residual & two-branch orbits (Eqs. (11), (14)) | 360–371, 479–509 | `JoukowskyEllipse` | `Papers.arxiv_2501_00898.schwarzInvolutionResidual`, `Papers.arxiv_2501_00898.schwarzTwoBranchError`, `Papers.arxiv_2501_00898.schwarzInvolutionResidual_pos_of_notMem_closure`, `Papers.arxiv_2501_00898.reflect_ellipseSchwarzOtherBranch_reflect_ellipseSchwarz`, `Papers.arxiv_2501_00898.ellipseSchwarz_two_orbit_onePointThreeI`, `Papers.arxiv_2501_00898.ellipseSchwarz_two_orbit_threeI` |

All modules are exported through [the umbrella module](Papers/arxiv_2501_00898/):

- `Papers/arxiv-2501.00898/ReflectionPrinciples.lean`
- `Papers/arxiv-2501.00898/JoukowskyEllipse.lean`
