# Some Analytical Properties of Multivariate Fractal Functions in Lebesgue Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kiran Rani and Rattan Lal, *"Some Analytical Properties of Multivariate
Fractal Functions in Lebesgue Spaces"*, `arXiv:2504.06117v1` (2025), inside
`namespace Papers.arxiv_2504_06117` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies in `arXiv:2504.06117v1` (*"Some Analytical Properties
of Multivariate Fractal Functions in Lebesgue Spaces"*, Kiran Rani and Rattan Lal) accompanied by
compiling counterexamples in `Papers/arxiv_2504_06117/BasisAndExamples.lean`, followed by minor
typographical and formalization notes.

### Statement Discrepancies with Compiling Counterexamples

1. **Equation (2) (`\eqref{D5}`, `SAPMFFLS.tex` line 219) — Affine intercept $\beta_{k, j_k}$**:
   - **Source statement (`arXiv:2504.06117v1`)**: Equation (2) displays the affine contractions
     $v_{k, j_k}(y) = \alpha_{k, j_k} y + \beta_{k, j_k}$ with
     $$\beta_{k, j_k} = \frac{y_{k, j_k} y_k - y_{k, j_{k-1}} y_{k, 0}}{y_{k, N_k} - y_{k, 0}} \quad (\text{odd } j_k), \qquad \beta_{k, j_k} = \frac{y_{k, j_{k-1}} y_{k, N_k} - y_{k, j_k} y_{k, 0}}{y_{k, N_k} - y_{k, 0}} \quad (\text{even } j_k).$$
   - **Note**: Besides the typographical variable $y_k$ (for $y_{k, N_k}$) in the odd-index
     formula and nested subscript $y_{k, j_{k-1}}$ (for $y_{k, j_k - 1}$), both numerators swap
     $y_{k, j_k}$ and $y_{k, j_k - 1}$: for even $j_k$, substituting $y = y_{k, 0}$ into the
     printed formula gives
     $$\alpha_{k, j_k} y_{k, 0} + \beta_{k, j_k} = \frac{(y_{k, j_k - 1} - y_{k, j_k}) y_{k, 0} + y_{k, j_k - 1} y_{k, N_k} - y_{k, j_k} y_{k, 0}}{y_{k, N_k} - y_{k, 0}} \ne y_{k, j_k},$$
     whereas equation (1) (`\eqref{D1}`, line 165) requires $v_{k, j_k}(y_{k, 0}) = y_{k, j_k}$.
   - **Counterexample**: `Papers.arxiv_2504_06117.erratum_eqD5_affineBeta_counterexample`
     evaluates the printed even-index formula at $j = 2$ ($0$-based `1`) on the uniform partition
     $\{0, 1, 2\}$ of $[0, 2]$ (`GridIFS.canonicalUnitGrid`), obtaining $1 \ne 2$.
   - **Formalized statement**: `Papers.arxiv_2504_06117.GridIFS.ofAffine` uses
     $\beta_{k, j_k} = (y_{k, j_k - 1} y_{k, N_k} - y_{k, j_k} y_{k, 0}) / (y_{k, N_k} - y_{k, 0})$
     for $1$-based odd $j_k$ and
     $\beta_{k, j_k} = (y_{k, j_k} y_{k, N_k} - y_{k, j_k - 1} y_{k, 0}) / (y_{k, N_k} - y_{k, 0})$
     for $1$-based even $j_k$, satisfying all conditions of equation `\eqref{D1}`.

2. **Theorem 3.2 part (5) (`\label{thm3}`, `SAPMFFLS.tex` line 325) — Converse fixed-point implication**:
   - **Source statement (`arXiv:2504.06117v1`)**: *"The fixed points of $L$ and the
     $\mathcal{F}_{\Delta, L}^\alpha$ are same, whenever $\|\alpha\|_\infty \ne 0$."* (The proof on
     lines 382–383 proves only $Lf = f \implies f^\alpha = f$.)
   - **Note**: While $Lf = f \implies \mathcal{F}_{\Delta, L}^\alpha(f) = f$ holds
     unconditionally (`GridIFS.isFixedPt_fractalOp_of_isFixedPt`), the condition
     $\|\alpha\|_\infty \ne 0$ allows $\alpha$ to vanish outside a proper positive-measure subset,
     so $\alpha \cdot ((f - Lf) \circ \Theta_{\mathbf{j}}^{-1}) = 0$ in $L^q(\mu_p)$ can hold even
     when $Lf \ne f$.
   - **Counterexample**: `Papers.arxiv_2504_06117.erratum_thm3_part5_ae_counterexample`
     constructs on `exampleGrid` ($[-1, 1]^2$, $4 \times 4$ uniform weights $p_{\mathbf{j}} = 1/16$,
     $q = 2$) the scaling $\alpha = \frac{1}{2}\mathbf{1}_C$ on the depth-$2$ cylinder
     $C = \mathrm{range}(\Theta_{\mathbf{j}_0} \circ \Theta_{\mathbf{j}_0})$, bounded operator
     $L = \frac{1}{2}\mathrm{Id} \ne 0$, and $f = \mathbf{1}_{R_{\mathbf{j}_1}}$
     ($\mathbf{j}_0 \ne \mathbf{j}_1$), satisfying $\|\alpha\|_\infty = \frac{1}{2} \ne 0$,
     $\|\alpha\|_\infty < \|L\|^{-1} = 2$, and $\mathcal{F}_{\Delta, L}^\alpha(f) = f$, while
     $Lf = \frac{1}{2} f \ne f$.
   - **Formalized statement**: `Papers.arxiv_2504_06117.GridIFS.isFixedPt_of_isFixedPt_fractalFn`
     and `GridIFS.isFixedPt_fractalOp_iff` establish the converse and equivalence under the sharp
     condition that $\alpha(y) \ne 0$ for $\mu_p$-almost every $y$.

3. **Theorem 3.2 part (7) (`\label{thm3}`, `SAPMFFLS.tex` line 327) — Non-degenerate probability weights for non-compactness**:
   - **Source statement (`arXiv:2504.06117v1`)**: *"Under the condition
     $\|\alpha\|_\infty < \|L\|^{-1}$, the operator $\mathcal{F}_{\Delta, L}^\alpha$ fails to be a
     compact operator."*
   - **Note**: Section 3.1 (line 230) introduces $\boldsymbol{p}$ as a probability vector
     without excluding vertex vectors $p_{\mathbf{j}_0} = 1$, $p_{\mathbf{j}} = 0$
     ($\mathbf{j} \ne \mathbf{j}_0$). For such a vertex probability vector, $\mu_p$ is the Dirac
     measure at the unique fixed point of $\Theta_{\mathbf{j}_0}$ (`GridIFS.invMeasure_dirac`), so
     $L^q(\mathcal{I}^n, \mu_p)$ has dimension $1$ (`GridIFS.finiteDimensional_Lp_dirac`) and every
     bounded linear operator on $L^q(\mathcal{I}^n, \mu_p)$ is compact, contradicting the claim in
     the proof (line 385) that the range space has infinite dimension.
   - **Counterexample**: `Papers.arxiv_2504_06117.erratum_thm3_part7_dirac_compact` exhibits on
     `exampleGrid` with $p_{\mathbf{j}_0} = 1$, $L = \mathrm{Id} \ne 0$, and
     $\alpha = \frac{1}{2}$ that $\|\alpha\|_\infty < \|L\|^{-1} = 1$ holds and
     $\mathcal{F}_{\Delta, L}^\alpha$ is a compact operator.
   - **Formalized statement**: `Papers.arxiv_2504_06117.GridIFS.not_isCompactOperator_fractalOp`
     proves non-compactness whenever $p_{\mathbf{j}} < 1$ for all $\mathbf{j}$ (which implies
     $\neg\,\mathrm{FiniteDimensional}\,\mathbb{R}\,(L^q(G.\mathrm{Domain}, \mu_p))$ via
     `GridIFS.not_finiteDimensional_Lp`) and $\|\alpha\|_\infty \|L\| < 1$.

### Typographical and Formalization Notes

- **Section 2 (`SAPMFFLS.tex` lines 161, 183–210)**: Equation (1) (`\eqref{D1}`) implies at least
  two subintervals per coordinate ($N_k \ge 2$, proved as `GridIFS.two_le_N`) because each odd
  branch preserves orientation while each even branch reverses it; if $N_k = 1$ there is only a
  single odd branch $j_k = 1$ mapping $[y_{k,0}, y_{k,1}]$ onto itself with Lipschitz constant $1$,
  contradicting $\gamma_{k, 1} < 1$. For the continuous Read–Bajraktarević operator $T$ (line 200)
  to glue continuously across shared subrectangle faces and induce a hyperbolic skew-product IFS on
  $\mathcal{I}^n \times \mathbb{R}$ (`Dynamics.WeightedSkewProd`), `GridRBData` records adjacent
  subrectangle face-compatibility and base-variable Lipschitz continuity, instantiated canonically
  for affine vertical maps in `GridRBData.ofInterp`.
- **Theorem 3.1 (`\label{FIFinLp}`, `SAPMFFLS.tex` lines 244–273)**: Line 244 defines a subspace
  $L^q_0(\mathcal{I}^n, \mu_p)$ by a pointwise boundary condition on the $\mu_p$-null boundary
  $\partial\mathcal{I}^n$, and equation (3) (lines 247–248) writes a minus sign before
  $q_{j_1 \cdots j_n}$ inside $\alpha(\cdots)$ while lines 271–272 write $+ q_{j_1 \cdots j_n}$
  outside $\alpha$. `GridIFS.lpRBOp` and `GridIFS.existsUnique_lpFIF` formalize the contraction and
  unique fixed point directly on the full Banach space $L^q(G.\mathrm{Domain}, \mu_p)$
  ($1 \le q \le \infty$) with $+ q_{\mathbf{j}} \circ \Theta_{\mathbf{j}}^{-1}$ matching the proof's
  contraction estimate (lines 255–268) and concluding self-referential equation (lines 270–273).
- **Theorem 3.2 parts (3), (7), and (8) (`\label{thm3}`, `SAPMFFLS.tex` lines 320, 327–328, 373–376, 386)**:
  Parts (3) and (7) are stated with the multiplicative hypothesis $\|\alpha\|_\infty \|L\| < 1$
  used in equation `\eqref{eqn33}` (which coincides with $\|\alpha\|_\infty < \|L\|^{-1}$ whenever
  $L \ne 0$ and also covers $L = 0$). In part (8), line 386 invokes Hilbert-space adjoints, whereas
  `GridIFS.isFredholm_fractalOp` and `GridIFS.index_fractalOp_eq_zero` establish Fredholmness and
  index zero for all $1 \le q \le \infty$ directly from the topological automorphism of part (4).
- **Convexity theorem proof (`SAPMFFLS.tex` line 396)**: The proof writes
  $t_\alpha(y) = \alpha(y) Lf(v_{1, j_1}(y_1), \dots, v_{n, j_n}(y_n))$ with forward maps
  $v_{k, j_k}$ instead of the inverse maps $v_{k, j_k}^{-1}$ from equation `\eqref{D3}` (line 293);
  `GridIFS.convexOn_rbZeroNorm` proves convexity directly for $\|T_f^\alpha(0)\|_q$ as defined by
  equation `\eqref{D3}`.

## Source & Attribution

- **Title**: *Some Analytical Properties of Multivariate Fractal Functions in Lebesgue Spaces*
- **Author(s)**: Kiran Rani, Rattan Lal
- **Copyright**: Copyright © 2025 Kiran Rani, Rattan Lal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.06117 (`arXiv:2504.06117v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, theorems, concrete example constructions, and formalization notes
counterexamples in `arXiv:2504.06117v1` are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external megatheorems or unproved hypotheses:

- **Section 1 (Introduction and Preliminaries)**: Schauder bases and continuous linear equivalence
  transport are represented directly by `Mathlib`'s `SchauderBasis ℝ E`
  (`Mathlib.Analysis.Normed.Module.Bases`) and `TauCeti`'s `GeneralSchauderBasis.map`
  (`TauCeti.Analysis.Normed.Module.Bases.Map`), and Barnsley's invariant probability measure
  theorem for hyperbolic iterated function systems on complete metric spaces is proved in
  `PaperLib.Dynamics.IteratedFunctionSystem.InvariantMeasure` (`Dynamics.ifsInvariantMeasure`,
  `Dynamics.existsUnique_ifsInvariantMeasure`, `Dynamics.support_ifsInvariantMeasure_eq`) via
  pushforward of the Bernoulli product measure `Dynamics.bernoulliSymMeasure` along the coding map
  `Dynamics.ifsCodingMap` and bounded Lipschitz test-function / thickened closed-set uniqueness.
- **Section 2 (Multivariate Fractal Interpolation Functions)**: $n$-dimensional rectangular grids
  ($n \ge 2$) with alternating coordinate contractions (`GridIFS`), canonical affine realizations
  (`GridIFS.ofAffine`), continuous Read–Bajraktarević operators and unique continuous fractal
  interpolants (`GridIFS.contRBOp`, `GridIFS.contFIF`), and skew-product graph attractors on
  `Dynamics.WeightedSkewProd`.
- **Section 3.1 (Lebesgue Spaces with Respect to Invariant Measures)**: invariant probability
  measure $\mu_p$ on `G.Domain` (`GridIFS.invMeasure`), nullity of interior grid hyperplanes and
  subrectangle overlaps (`GridIFS.invMeasure_hyperplane_eq_zero`,
  `GridIFS.invMeasure_subrect_inter_eq_zero`), subrectangle measure and change-of-variables
  formulas, isometric subrectangle pullback (`GridIFS.subrectPullback`), infinite-dimensionality of
  $L^q(G.\mathrm{Domain}, \mu_p)$ ($1 \le q \le \infty$) for non-degenerate probability weights
  ($p_{\mathbf{j}} < 1$, `GridIFS.not_finiteDimensional_Lp`), and existence/uniqueness of $L^q$
  fractal interpolation functions (`GridIFS.existsUnique_lpFIF`, `GridIFS.lpFIF_ae_eq`).
- **Section 3.2 (Associated Fractal Operator, Concrete Example, and Schauder Basis)**: the
  Read–Bajraktarević operator `GridIFS.rbOp`, $\alpha$-fractal operator
  `GridIFS.fractalOp : Lp ℝ q (G.invMeasure p) →L[ℝ] Lp ℝ q (G.invMeasure p)`, all eight parts of
  Theorem `\label{thm3}` (with statement discrepancies and compiling counterexamples documented in
  `## Formalization Notes`), convexity of $\alpha \mapsto \|T_f^\alpha(0)\|_q$ (`GridIFS.convexOn_rbZeroNorm`),
  relative Lipschitz continuity (`GridIFS.relLipschitz_fractalFn`), the $[-1, 1]^2$ concrete
  example (`exampleGrid`, `exampleGermCont`, `exampleBaseCont`, `exampleBaseOp`,
  `exampleGrid_joint_witness`) corresponding to Figures 1–4 ($\alpha \in \{0.3, 0.5, 0.7, 0.9\}$),
  and fractal Schauder bases (`GridIFS.fractalSchauderBasis`, `GridIFS.exists_schauderBasis_L2`).

## Section-to-Module Mapping

| Paper Section (`SAPMFFLS.tex`) | Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (Barnsley invariant measure theorem, lines 147–151) | `PaperLib/Dynamics/IteratedFunctionSystem/InvariantMeasure.lean` | `Dynamics.ifsInvariantMeasure`, `Dynamics.existsUnique_ifsInvariantMeasure`, `Dynamics.support_ifsInvariantMeasure_eq` |
| Section 2 (Rectangular grid IFS, continuous FIF, graph attractor, eqs. `\eqref{D1}`, `\eqref{D5}`, lines 157–221) | `Papers/arxiv_2504_06117/GridIFS.lean` | `GridIFS`, `GridIFS.ofAffine`, `GridIFS.contRBOp`, `GridIFS.contFIF`, `GridIFS.existsUnique_contFIF`, `GridIFS.toProd_image_attractor_eq_contFIFGraph` |
| Section 3.1 ($\mu_p$ on $\mathcal{I}^n$, $L^q(\mathcal{I}^n, \mu_p)$, overlap nullity & change of variables, lines 226–265) | `Papers/arxiv_2504_06117/InvariantMeasureLp.lean` | `GridIFS.invMeasure`, `GridIFS.invMeasure_subrect_inter_eq_zero`, `GridIFS.subrectPullback`, `GridIFS.norm_subrectPullback`, `GridIFS.not_finiteDimensional_Lp` |
| Section 3.1 Theorem `\label{FIFinLp}` & Section 3.2 Theorem `\label{thm3}`, convexity, relative Lipschitz (lines 239–444) | `Papers/arxiv_2504_06117/FractalOperator.lean` | `GridIFS.existsUnique_lpFIF`, `GridIFS.fractalOp`, `GridIFS.fractalOpEquiv`, `GridIFS.opNorm_fractalOp_le`, `GridIFS.opNorm_fractalOp_inv_le`, `GridIFS.isFixedPt_fractalOp_iff`, `GridIFS.not_isCompactOperator_fractalOp`, `GridIFS.isFredholm_fractalOp`, `GridIFS.index_fractalOp_eq_zero`, `GridIFS.convexOn_rbZeroNorm`, `GridIFS.relLipschitz_fractalFn` |
| Section 3.2 Concrete $[-1, 1]^2$ example (Figures 1–4, lines 450–479), Schauder basis theorem (lines 485–496), and formalization notes witnesses | `Papers/arxiv_2504_06117/BasisAndExamples.lean` | `GridIFS.fractalSchauderBasis`, `GridIFS.fractalSchauderBasis_expansion`, `GridIFS.fractalSchauderBasis_coord_unique`, `GridIFS.exists_schauderBasis_L2`, `exampleGrid`, `exampleGermCont`, `exampleBaseOp`, `exampleGrid_joint_witness` |
