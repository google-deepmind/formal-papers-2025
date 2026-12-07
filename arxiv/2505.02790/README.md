# `arxiv-2505.02790`: *A note on the diameter of small sub-Riemannian balls*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marco Di Marco, Gianluca Somma, and Davide Vittone, *A note on the diameter of small sub-Riemannian balls* (`arXiv:2505.02790`, *Anal. Geom. Metr. Spaces* 14 (2026), no. 1, Paper No. 20250037). All declarations are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, inside `namespace Papers.arxiv_2505_02790`.

## Source & Attribution

- **Title**: *A note on the diameter of small sub-Riemannian balls*
- **Author(s)**: Marco Di Marco, Gianluca Somma, Davide Vittone
- **Copyright**: Copyright © 2026 Marco Di Marco, Gianluca Somma, Davide Vittone (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.02790 (`arXiv:2505.02790v2`); DOI: https://doi.org/10.1515/agms-2025-0037; Anal. Geom. Metr. Spaces 14 (2026), no. 1, Paper No. 20250037, 8 pp (Rank #140)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Standing Assumptions

- **Axioms**: Every theorem in this package depends only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms.
- **Compiled Scope**: Covers all definitions, main theorems, corollaries, and proofs of the compiled LaTeX source (`QUINQUIES.tex`), including:
  - $C^{1,1}$ sub-Riemannian manifolds and $C^{1,1}$-admissible curves, length, and Carnot–Carathéodory distance;
  - $C^0$ Carnot–Carathéodory structures, $C^0$-admissible curves, canonical measurable minimal-norm horizontal controls (`\cite[Lemma~3.68]{abb}`), and $C^0$ Carnot–Carathéodory distance;
  - `Theorem \ref{eps diam}` (`c0_small_ball_ediam`, `c0_small_ball_diam`): locally uniform small-ball diameter estimate $2r(1-\varepsilon) \le \mathrm{diam}(B(q, r)) \le 2r$ for $C^0$ structures;
  - `Lemma \ref{lem_esistenzacalibrazione}` (`exists_local_calibration`): local $C^1$ exact calibrations on positive-rank (`0 < m`) $C^{1,1}$ sub-Riemannian manifolds, proved under standard Lean axioms via smooth mollification of the Hamiltonian flow (`Appendix A` repair);
  - `Theorem \ref{teo_liscio}` (`c11_small_ball_ediam`, `c11_small_ball_diam`): locally uniform small-ball diameter identity $\mathrm{diam}(B(q, r)) = 2r$ for positive-rank (`0 < m`) $C^{1,1}$ structures;
  - `Corollary \ref{cor_esistgeod}` (`exists_length_minimizing_curve_through`): existence of a non-degenerate length-minimizing curve through any point on positive-rank (`0 < m`) $C^{1,1}$ structures;
  - `Theorem \ref{norm ext}` (`norm_ext_forward`, `norm_ext_iff_repaired`): forward characterization of normal extremals and repaired equivalence with the adjoint ODE and squared kinetic energy identity.
- **Positive-rank assumption (`0 < m`)**: Results in Section 2 and Appendix A (`exists_local_calibration`, `c11_small_ball_ediam`, `c11_small_ball_diam`, `exists_length_minimizing_curve_through`) carry the standing assumption `0 < m`, ruling out the degenerate rank-0 distribution (whose balls are singletons of diameter `0`, parallel to the explicit $\Delta_p \neq \{0\}$ requirement in Definition ).
- **Source Discrepancies**: Four statement/proof discrepancies in `Theorem \ref{norm ext}` and `Appendix A` are documented with compiling genuine-carrier counterexamples and formal repairs in [Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv_2505_02790.lean`](Papers/arxiv_2505_02790/): package root exporting all submodules.
- [`Defs.lean`](Papers/arxiv_2505_02790/Defs.lean): $C^{1,1}$ regularity in charts (`IsC11On`, `IsC11FunOn`, `IsC11VectorFieldOn`), `IsC11SubRiemannian`, `IsC0CarnotCaratheodory`, minimal-norm selector `minNormControlAt` / `c0MinControl`, CC lengths/distances/balls/diameters, `srHamiltonian`, `IsNormalExtremalOn`, and non-vacuity witness on $\mathbb{R} \times \mathbb{R}$.
- [`CurveCalculus.lean`](Papers/arxiv_2505_02790/CurveCalculus.lean): curve concatenation/reversal, compactness chart-subdivision, `IsAbsContCurveOn` calculus, and AC Fundamental Theorem of Calculus on open subsets.
- [`CCMetric.lean`](Papers/arxiv_2505_02790/CCMetric.lean): length splitting, concatenation/reversal invariances, `PseudoEMetricSpace` wrappers `WithC11CC` / `WithC0CC`, and `diam(B(q, r)) \le 2r`.
- [`MinControlMeasurability.lean`](Papers/arxiv_2505_02790/MinControlMeasurability.lean): proof of measurability and minimality of `c0MinControl` (ABB Lemma 3.68) via Tikhonov regularization.
- [`C0Diameter.lean`](Papers/arxiv_2505_02790/C0Diameter.lean): Euclidean-vs-CC local ball containment (`exists_open_c0Ball_subset`) and `Theorem \ref{eps diam}` (`c0_small_ball_ediam`, `c0_small_ball_diam`).
- [`C11OrthonormalFrame.lean`](Papers/arxiv_2505_02790/C11OrthonormalFrame.lean): `IsC11On` / `IsC11FunOn` / `IsC11VectorFieldOn` closure properties and local $C^{1,1}$ Gram–Schmidt orthonormalization (`exists_local_orthonormal_c11_frame`).
- [`Mollification.lean`](Papers/arxiv_2505_02790/Mollification.lean): smooth bump cutoffs and shrinking-bump mollifications preserving uniform Lipschitz bounds and converging uniformly in $C^1$.
- [`HamiltonianFlowBounds.lean`](Papers/arxiv_2505_02790/HamiltonianFlowBounds.lean): cutoff Hamiltonian vector field `hamVF`, uniform Lipschitz bounds, and two-sided Grönwall stability.
- [`SmoothExactness.lean`](Papers/arxiv_2505_02790/SmoothExactness.lean): smooth Hamiltonian exactness $df = \Lambda$, quantitative inverse-function linear approximation, and uniform $C^1$ limit theorem.
- [`MollificationFlow.lean`](Papers/arxiv_2505_02790/MollificationFlow.lean): existence of a $C^1$ calibration chart from a local normalized $C^{1,1}$ frame (`exists_c1_calibration_chart`).
- [`Calibration.lean`](Papers/arxiv_2505_02790/Calibration.lean): `Lemma \ref{lem_esistenzacalibrazione}` (`exists_local_calibration`) via hyperplane normalization, plus local Peano integral curves (`exists_integral_curve_on_open`).
- [`C11Diameter.lean`](Papers/arxiv_2505_02790/C11Diameter.lean): `exists_open_c11Ball_subset`, `Theorem \ref{teo_liscio}` (`c11_small_ball_ediam`, `c11_small_ball_diam`), and `Corollary \ref{cor_esistgeod}` (`exists_length_minimizing_curve_through`).
- [`NormalExtremalErrata.lean`](Papers/arxiv_2505_02790/NormalExtremalErrata.lean): `Theorem \ref{norm ext}` (`norm_ext_forward`, `norm_ext_iff_repaired`) and compiling $\mathbb{R} \times \mathbb{R}$ counterexamples for `Theorem \ref{norm ext}`.
- [`AppendixErrata.lean`](Papers/arxiv_2505_02790/AppendixErrata.lean): compiling $\mathbb{R} \times \mathbb{R}$ counterexamples for the `Appendix A` regularity claims on straightening and Hamiltonian flows.

## Formalization Notes

### Statement & Proof Discrepancy Notes: `arXiv:2505.02790`

Source reference: Marco Di Marco, Gianluca Somma, and Davide Vittone, *A note on the diameter of small sub-Riemannian balls*, `arXiv:2505.02790` (DOI: `10.1515/agms-2025-0037`, `QUINQUIES.tex`). All counterexamples below satisfy every standing assumption of their respective sections (`IsC11SubRiemannian` on the connected smooth manifold $\mathbb{R} \times \mathbb{R}$) and compile under standard Lean axioms.

### 1. Missing Adjoint Equation in the Converse of `Theorem \ref{norm ext}` (`QUINQUIES.tex:265-267`)

- **Compiled statement**: `Theorem \ref{norm ext}` (`QUINQUIES.tex:265-267`) states that a curve $(q, \lambda) : [a, b] \to T^*M$ is a normal extremal *if and only if* $h_i(t) = \langle \lambda(t), X_i(q(t)) \rangle$ for a.e. $t \in [a, b]$, where $\dot{q}(t) = \sum_{j=1}^m h_j(t) X_j(q(t))$ (note also the minor notation slip $\dot{\gamma}(t)$ for $\dot{q}(t)$ at `QUINQUIES.tex:266`).
- **Discrepancy**: The condition $\dot{q}(t) = \sum_{i=1}^m \langle \lambda(t), X_i(q(t))\rangle X_i(q(t))$ encodes only the first Hamilton equation $\dot{q} = \partial_\lambda H(q, \lambda)$ and leaves $\lambda(t)$ unconstrained by the adjoint equation $\dot{\lambda} = -\partial_q H(q, \lambda)$. As a result, the "if" direction does not hold in general.
- **Compiling witness**: `counterexample_norm_ext_converse` in [`NormalExtremalErrata.lean`](Papers/arxiv_2505_02790/NormalExtremalErrata.lean) exhibits the rank-2 orthonormal frame `stdPlanarFrame` ($X_0 = \partial_1, X_1 = \partial_2$) on $(\mathbb{R} \times \mathbb{R}, \top, g_{\mathrm{std}})$ and the curve $\gamma(t) = ((t, t^2),\, dx_1 + 2t\,dx_2)$, which satisfies $\dot{q}(t) = \sum_i \langle \lambda(t), X_i(q(t))\rangle X_i(q(t))$ with bounded controls on $[0, 1]$ while failing the adjoint ODE $\dot{\lambda} = -\partial_q H = 0$.
- **Sharp repair**: `norm_ext_forward` formalizes the valid forward implication, and `norm_ext_iff_repaired` proves the full equivalence when both Hamilton equations (horizontal velocity and adjoint equation) are assumed.

### 2. Missing Square in the Speed–Hamiltonian Identity of `Theorem \ref{norm ext}` (`QUINQUIES.tex:268`)

- **Compiled statement**: `QUINQUIES.tex:268` states $\frac{1}{2}\lvert \dot{q}(t) \rvert_{q(t)} = H(q(t), \lambda(t))$ along normal extremals.
- **Discrepancy**: Since $H(q, \lambda) = \frac{1}{2}\sum_{i=1}^m \langle \lambda, X_i(q)\rangle^2$ is quadratic (homogeneous of degree $2$ in velocity), the norm on the left-hand side must be squared: $\frac{1}{2}\lvert \dot{q}(t) \rvert_{q(t)}^2 = H(q(t), \lambda(t))$. Only at unit speed $\lvert \dot{q}(t)\rvert_{q(t)} = 1$ does the unsquared equality match $H = \frac{1}{2}$.
- **Compiling witness**: `counterexample_norm_ext_missing_sq` in [`NormalExtremalErrata.lean`](Papers/arxiv_2505_02790/NormalExtremalErrata.lean) exhibits the genuine constant-speed normal extremal $\gamma(t) = ((2t, 0),\, 2\,dx_1)$ for `stdPlanarFrame` on $(\mathbb{R} \times \mathbb{R}, \top, g_{\mathrm{std}})$, where $\frac{1}{2}\lvert \dot{q}(0)\rvert = 1 \neq 2 = H(q(0), \lambda(0))$.
- **Sharp repair**: `norm_ext_forward` in [`NormalExtremalErrata.lean`](Papers/arxiv_2505_02790/NormalExtremalErrata.lean) establishes $\frac{1}{2}\lvert \dot{q}(t)\rvert_{q(t)}^2 = H(q(t), \lambda(t))$ on $(a, b)$.

### 3. Flow Straightening in `Appendix A` Does Not Preserve $C^{1,1}$ Regularity (`QUINQUIES.tex:276`)

- **Compiled step**: At the start of the `Appendix A` proof of `Lemma \ref{lem_esistenzacalibrazione}` (`QUINQUIES.tex:276`), the text assumes that in a local coordinate chart around $p = 0$ one may simultaneously have $X_1 \equiv \partial_1$ on $U$ while preserving $C^{1,1}$ regularity of $X_1, \dots, X_m$.
- **Discrepancy**: Straightening a $C^{1,1}$ non-vanishing vector field $X_1$ via its flow produces a $C^{1,1}$ (not $C^2$) coordinate diffeomorphism $\Phi$, whose differential $d\Phi$ is only Lipschitz ($C^{0,1}$). Pushing forward or pulling back another $C^{1,1}$ vector field $X_2$ multiplies by $(d\Phi)^{-1}$, so the transformed vector field $\tilde{X}_2$ need not even be differentiable ($C^1$).
- **Compiling witness**: `counterexample_appendix_straightening_loses_c1` in [`AppendixErrata.lean`](Papers/arxiv_2505_02790/AppendixErrata.lean) constructs the global $C^{1,1}$ orthonormal frame `straightFrame` ($X_0(x_1, x_2) = \partial_1 + x_2\lvert x_2\rvert \partial_2$, $X_1 = \partial_2$) on $(\mathbb{R} \times \mathbb{R}, \top, \text{straightMetric})$ together with its explicit $C^1$ flow-straightening diffeomorphism $\Phi(t, y) = (t,\, y / (1 - t\lvert y\rvert))$ on $(-1/2, 1/2) \times (-1, 1)$. While $d\Phi_{(t, y)}(1, 0) = X_0(\Phi(t, y))$, pulling $X_1$ back yields $(0, (1 - t\lvert y\rvert)^2)$, which fails to be differentiable at $(t, 0)$ for every $t \in (-1/2, 1/2) \setminus \{0\}$.
- **Formalization repair**: [`Calibration.lean`](Papers/arxiv_2505_02790/Calibration.lean) avoids nonlinear flow straightening of $X_{i_0}$ altogether, normalizing $X$ only at the basepoint $p$ by an affine linear change of coordinates in the chart.

### 4. Hamiltonian Flow in `Appendix A` Is Not $C^{1,1}$ or $C^1$ (`QUINQUIES.tex:280-282, 315-319`)

- **Compiled steps**: `QUINQUIES.tex:280-282` applies the differential invertibility of $dQ_{(0,0)}$ to conclude that the normal Hamiltonian trajectory map $Q(t, x')$ is a diffeomorphism onto an open neighborhood $W$, and `QUINQUIES.tex:315-319` differentiates $t \mapsto \langle \Lambda(t, x'), dQ_{(t, x')}[(0, w)]\rangle$ using mixed derivatives justified by *"the fact that $Q$ is of class $C^{1,1}$"*.
- **Discrepancy**: When the frame $X_1, \dots, X_m$ is only $C^{1,1}$, the Hamiltonian $H(q, \lambda)$ is $C^{1,1}$ in $q$, so the Hamiltonian vector field $(\partial_\lambda H, -\partial_q H)$ is only locally Lipschitz ($C^{0,1}$). Solutions of a Lipschitz ODE are uniquely determined and locally Lipschitz in initial data, but the flow map $Q(t, x')$ need not be $C^{1,1}$ or even $C^1$ (differentiable) in $x'$.
- **Compiling witness**: `counterexample_appendix_ham_flow_not_c1` in [`AppendixErrata.lean`](Papers/arxiv_2505_02790/AppendixErrata.lean) constructs a global $C^{1,1}$ orthonormal frame `hamSplineFrame` ($X_0(x_1, x_2) = \sqrt{B(x_2)}\,\partial_1$, $X_1 = \partial_2$, where $B \ge 1/2$ is a $C^{1,1}$ spline equal to $1 + x_2^2$ on $[0, 1/2]$ and $1 - x_2^2$ on $[-1/2, 0]$) with $X_0(0, 0) = \partial_1$, $X_1(0, 0) = \partial_2$, and $C^{1,1}$ initial covectors $\xi(y) = B(y)^{-1/2} dx_1$ solving $H((0, y), \xi(y)) = \frac{1}{2}$. For any $r \in (0, 1/4]$, the unique normal extremals have second coordinate $y\cos(\omega(y)t)$ for $y \ge 0$ and $y\cosh(\omega(y)t)$ for $y < 0$, which fails to be differentiable in $y$ at $y = 0$ for every $t \in (-r, r) \setminus \{0\}$.
- **Formalization repair**: [`Mollification.lean`](Papers/arxiv_2505_02790/Mollification.lean), [`HamiltonianFlowBounds.lean`](Papers/arxiv_2505_02790/HamiltonianFlowBounds.lean), [`SmoothExactness.lean`](Papers/arxiv_2505_02790/SmoothExactness.lean), [`MollificationFlow.lean`](Papers/arxiv_2505_02790/MollificationFlow.lean), and [`Calibration.lean`](Papers/arxiv_2505_02790/Calibration.lean) carry out the smooth exactness computation on shrinking-bump mollified cutoff frames $X^{(k)}$, control the smooth flows uniformly via Grönwall stability and quantitative inverse-function estimates, and pass to the uniform $C^1$ limit $\Lambda = df$.
