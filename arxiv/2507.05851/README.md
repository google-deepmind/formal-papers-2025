# Some Poincaré–Sobolev Inequalities for Differential Forms (`arXiv:2507.05851v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vladimir Gol'dshtein, Yaroslav Kopylov, and Roman Panenko,
*Some Poincaré--Sobolev inequalities for differential forms*, `arXiv:2507.05851v2`
(2025-11-29 arXiv LaTeX snapshot `GKP2025.tex`).

## Scope & Foundations

Every compiled definition, lemma, corollary, remark, and theorem in `GKP2025.tex` is
formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`)
with no extra axioms, no `sorry`, and no imported megatheorems (the unnumbered Section 1
expository asymptotic sketch and numerical table in `GKP2025.tex`, lines 252–407, are
outside the formalization scope). All paper declarations reside in
`namespace Papers.arxiv_2507_05851`, located in
[Papers/arxiv_2507_05851/](Papers/arxiv_2507_05851/).

Four compiled-source statements or intermediate steps contain mathematical discrepancies
relative to their literal formulas (the scaling exponent in Theorem 2.1, the missing
polar Jacobian in Remark 1, two intermediate derivative/Lipschitz bounds in Section 4,
and the pullback composition order and missing circumradius factor in Theorem 4.1).
Each discrepancy is documented in `## Formalization Notes` alongside a compiling Lean
counterexample on genuine carriers and a sharp amended theorem.

## Canonical Shared Carriers

The formalization builds directly on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers:

* **Exterior powers, alternating forms, and currents** (`Mathlib` / `TauCeti`):
  `⋀[ℝ]^k E`, `TauCeti.alternatingFormEquiv`, `TauCeti.alternatingFormInner`,
  `TauCeti.Orientation.formCurrent`, `TauCeti.poincareHomotopy`,
  `TauCeti.Analysis.Calculus.Rademacher`, `TauCeti.Analysis.Convolution.Young`, and
  `TauCeti.MeasureTheory.Integral.NormRpow`.
* **Differential-form `L^p` / Sobolev spaces and mollification** (`PaperLib`,
  `namespace FormSobolev`):
  * `PaperLib.Analysis.Sobolev.FormSobolev.Pointwise` (`alternatingFormNorm`,
    `interiorContract`, `FormLp`, `HasDistributionalExtDerivOn`, `FormWppNorm`,
    `ClosedFormLp`, `ExactFormLp`)
  * `PaperLib.Analysis.Sobolev.FormSobolev.ManifoldMeasure` (`ManifoldFormLp`,
    `IsLocallyIntegrableForm`)
  * `PaperLib.Analysis.Sobolev.FormSobolev.Manifold`
    (`HasManifoldDistributionalExtDeriv`, `ManifoldClosedFormLp`,
    `ManifoldExactFormLp`)
  * `PaperLib.Analysis.Sobolev.FormSobolev.Mollification` (`standardMollifier`,
    `mollifyVec`, `mollifyForm`, Friedrichs approximation and commutation with `d`)

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1: Definitions 1–2, Iwaniec–Lutoborski operator `T`, Theorem 1.1, radial integral & Stirling asymptotics | [Preliminaries.lean](Papers/arxiv_2507_05851/Preliminaries.lean) | `OmegaLp`, `OmegaWpp`, `ClosedForms`, `ExactForms`, `ManifoldOmegaLp`, `ManifoldOmegaWpp`, `ilZeta`, `ilKernelCoord`, `ilOpKernel`, `ilOperatorLp`, `isCompactOperator_ilOperatorLp`, `isCompactOperator_ilOperatorLpOfPos`, `integral_ball_norm_rpow_one_sub`, `sphereArea_isEquivalent_stirling`, `sphereArea_isLittleO_superexp` |
| Section 2: radial homotopy `S`, Theorem 2.1 (repaired + counterexamples), Theorem 2.2, Remark 1 (repaired + counterexamples) | [HomotopyOperator.lean](Papers/arxiv_2507_05851/HomotopyOperator.lean) | `radialHomotopyRaw`, `radialHomotopyRaw_eq_poincareHomotopy`, `radialHomotopyIntervalLp`, `norm_radialHomotopyIntervalLp_le`, `counterexample_interv_large_r`, `counterexample_interv_small_r`, `radialHomotopyBallLp`, `norm_radialHomotopyBallLp_le`, `hasDistributionalExtDerivOn_radialHomotopyBallLp`, `radialHomotopyBallLpOfTwoLe`, `radialHomotopyBallOneFormLp`, `norm_radialHomotopyBallOneFormLp_le`, `norm_radialHomotopyBallOneForm_dim1_le`, `counterexample_remark1_const_oneForm`, `counterexample_remark1_unbounded_l1` |
| Section 3: Lipschitz pullback, Lemma 3.1, Lemma 3.2, Corollary 3.1, distributional commutation `d(β^* θ) = β^*(dθ)`, Theorem 3.1 | [LipschitzPullback.lean](Papers/arxiv_2507_05851/LipschitzPullback.lean) | `linearPullback`, `pullbackForm`, `pullbackForm_apply_basis`, `norm_pullbackForm_ae_le`, `pullbackLp`, `opNorm_pullbackLp_le`, `opNorm_pullbackLp_biLipschitz_le`, `hasDistributionalExtDerivOn_pullbackLp`, `pullbackLp_mem_exactFormLp`, `transferRightInverse`, `exists_rightInverse_of_biLipschitz`, `exists_rightInverse_of_biLipschitz_of_one_le` |
| Section 4 (geometry & map): centered regular `n`-simplex `Δ_R`, radial-angular bi-Lipschitz map `φ : Δ_R → B(0, R)` and `φ⁻¹`, `n^2`-Lipschitz bounds, intermediate counterexamples | [SimplexMap.lean](Papers/arxiv_2507_05851/SimplexMap.lean) | `RegularSimplex`, `standardRegularSimplex`, `simplexToBallMap`, `ballToSimplexMap`, `leftInvOn_ballToSimplexMap`, `rightInvOn_ballToSimplexMap`, `lipschitzOnWith_simplexToBallMap`, `lipschitzOnWith_ballToSimplexMap`, `counterexample_simplex_radial_deriv_gt_n`, `counterexample_simplex_inv_not_one_lipschitz` |
| Section 4 (main theorem): simplex homotopy operator `𝒮 = φ^* ∘ S ∘ (φ⁻¹)^*`, Theorem 4.1 (repaired for general `R > 0` and verbatim at `R = 1`), `1`-form estimate, counterexamples & non-vacuity witness | [RegularSimplex.lean](Papers/arxiv_2507_05851/RegularSimplex.lean) | `simplexHomotopyOp`, `simplexHomotopyOpOfTwoLe`, `hasDistributionalExtDerivOn_simplexHomotopyOp`, `exactFormLp_eq_closedFormLp_simplex`, `norm_simplexHomotopyOp_le`, `norm_simplexHomotopyOpOfTwoLe_le`, `norm_simplexHomotopyOp_unit_le`, `norm_simplexHomotopyOpOfTwoLe_unit_le`, `simplexHomotopyOneFormOp`, `norm_simplexHomotopyOneFormOp_le`, `counterexample_main_op_missing_circumradius`, `counterexample_main_op_literal_L1322`, `theorem_main_op_nonvacuous_witness` |

## Formalization Notes

Source snapshot: `GKP2025.tex` (`arXiv:2507.05851v2`,
2025-11-29 snapshot; Vladimir Gol'dshtein, Yaroslav Kopylov, Roman Panenko,
*Some Poincaré--Sobolev inequalities for differential forms*).

All items below refer strictly to compiled text before `\end{document}`. Each item
includes a compiling Lean 4 counterexample on the paper's actual differential-form and
geometric carriers together with a sharp amended theorem proved under standard Lean
axioms.

---

### 1. Theorem 2.1 (`GKP2025.tex`, lines 427–436 and 466–485)

#### Note

Theorem 2.1 states that on the open interval $]-r, r[$ with $1/p - 1/q \le 1$, the
one-dimensional radial homotopy operator $S : \Omega^1_p(]-r, r[) \to \Omega^0_q(]-r, r[)$
satisfies
$$
\|S\omega\|_{\Omega^0_q(]-r,r[)} \le 2r\,\|\omega\|_{\Omega^1_p(]-r,r[)}.
$$
In the proof (lines 466–485), Young's convolution inequality yields
$\||\omega| * \mathbf{1}_{B(r)}\|_q \le \|\mathbf{1}_{B(r)}\|_l\,\|\omega\|_p$ with
$1/l = 1 + 1/q - 1/p$. Evaluating $\|\mathbf{1}_{B(r)}\|_l$ on $]-r, r[$ gives
$(2r)^{1/l} = (2r)^{1 + 1/q - 1/p}$ rather than $2r$. When $p \ne q$, the omitted
exponent $1/q - 1/p$ violates the literal $2r$ bound in both regimes:

* For $p > q$ and large $r$ (e.g., $p = 2, q = 1, r = 10$), taking the constant $1$-form
  $\omega = dx$ gives $\|S(dx)\|_1 = r^2 = 100$ while
  $2r\,\|dx\|_2 = 2r\sqrt{2r} = 20\sqrt{20} < 100$.
* For $p < q$ and small $r$ (e.g., $p = 1, q = 2, r = 1/16$), taking
  $\omega = \mathbf{1}_{(0, 1/64)}\,dx$ gives $\|\omega\|_1 = 1/64$, so
  $2r\,\|\omega\|_1 = 1/512$, while $S\omega(x) = 1/64$ on $(1/64, 1/16)$ yields
  $\|S\omega\|_2 \ge \frac{1}{64}\sqrt{\frac{1}{16} - \frac{1}{64}} = \frac{\sqrt{3}}{512} > \frac{1}{512} = 2r\,\|\omega\|_1$.

#### Formalized counterexamples and repair

* **Counterexamples** (`Papers.arxiv_2507_05851.HomotopyOperator`):
  * `counterexample_interv_large_r` ($p = 2, q = 1, r = 10$, $\omega = dx$);
  * `counterexample_interv_small_r` ($p = 1, q = 2, r = 1/16$,
    $\omega = \mathbf{1}_{(0, 1/64)}\,dx$).
* **Amended statements** (`Papers.arxiv_2507_05851.HomotopyOperator`):
  * `norm_radialHomotopyIntervalLp_le`: for all $r > 0$ and $1 \le p, q \le \infty$ with
    $1/p - 1/q \le 1$,
    $\|S\omega\|_{\Omega^0_q(]-r,r[)} \le (2r)^{1 + 1/q - 1/p}\,\|\omega\|_{\Omega^1_p(]-r,r[)}$
    (with the natural limit exponent conventions at $p = \infty$ or $q = \infty$).
  * `norm_radialHomotopyIntervalLp_same_le`: when $p = q$, the exponent equals $1$ and
    the paper's literal constant $2r$ holds verbatim.

---

### 2. Remark 1 (`GKP2025.tex`, lines 626–651)

#### Note

Remark 1 states that for $1$-forms on the open $r$-ball $B(r) \subset \mathbb{R}^n$,
$$
\|S\omega\|_{\Omega^0_p(B(r))} \le \frac{r^{1 + \frac{n-1}{p}}\sqrt{n}}{(p + n - 1)^{1/p}}\,
\|\omega\|_{\Omega^1_p(B(r))}.
$$
In the polar-coordinate calculation (lines 647–649), after substituting $z = t\rho$,
the inner radial integral $\int_{S^{n-1}} \int_0^\rho |\omega|_{\langle z,\Omega\rangle}^p \, dz \, d\Omega$
is bounded by $\|\omega\|_{\Omega^1_p(B(r))}^p$ without the spherical volume factor
$z^{n-1}$ present in $dx = z^{n-1}\,dz\,d\Omega$. As a consequence, when $n \ge 2$:

1. For any $1 \le p < \infty$, the literal inequality fails for sufficiently small $r$ even
   on the constant $1$-form $\omega = dx_1$. At $n = 2, p = 2, r = 1/4$,
   $\|S(dx_1)\|_2 = \frac{1}{8}\|dx_1\|_2$, whereas Remark 1's right-hand side is
   $\frac{1}{8}\sqrt{2/3}\,\|dx_1\|_2$.
2. For $1 \le p \le n$ (for instance $n = 2, p = 1, r = 1$), the operator
   $S : \Omega^1_p(B(r)) \to \Omega^0_p(B(r))$ is unbounded: radial smooth $1$-forms
   $\omega_\varepsilon(x) = (\|x\|^2 + \varepsilon^2)^{-1} \sum_i x_i \, dx_i$ have
   uniformly bounded $L^1$ norm while $\|S\omega_\varepsilon\|_{L^1(B(1))} \to \infty$ as
   $\varepsilon \to 0^+$.

#### Formalized counterexamples and repair

* **Counterexamples** (`Papers.arxiv_2507_05851.HomotopyOperator`):
  * `counterexample_remark1_const_oneForm` ($n = 2, p = 2, r = 1/4$, $\omega = dx_1$);
  * `counterexample_remark1_unbounded_l1` ($n = 2, p = 1, r = 1$, smooth radial family
    with unbounded ratio $\|S\omega\|_{L^1} / \|\omega\|_{L^1}$).
* **Amended statements** (`Papers.arxiv_2507_05851.HomotopyOperator`):
  * `radialHomotopyBallOneFormLp` and `norm_radialHomotopyBallOneFormLp_le`: for
    $n < p < \infty$ and every $r > 0$, $S : \Omega^1_p(B(r)) \to \Omega^0_p(B(r))$ is
    bounded with $\|S\omega\|_p \le \frac{p r}{p - n}\,\|\omega\|_p$ (via Hardy's
    inequality / Minkowski's integral inequality along rays) and satisfies $d(S\omega) = \omega$
    distributionally for closed $1$-forms (`hasDistributionalExtDerivOn_radialHomotopyBallOneFormLp`).
  * `norm_radialHomotopyBallOneForm_dim1_le`: when $n = 1$ (where $z^{n-1} = 1$),
    Remark 1's argument is exact and yields $\|S\omega\|_p \le \frac{r}{p^{1/p}}\,\|\omega\|_p$
    for all $1 \le p < \infty$.

---

### 3. Section 4 Intermediate Derivative and Inverse-Lipschitz Bounds (`GKP2025.tex`, lines 1244, 1276, 1296)

#### Note

In Section 4, the paper constructs the piecewise radial-angular homeomorphism
$\varphi : \Delta \to B(R)$ between a centered regular $n$-simplex $\Delta$ of
circumradius $R$ (inradius $r = R/n$) and its circumscribed ball $B(R)$, and asserts
in the proof of its bi-Lipschitz property that:

1. All partial derivatives of $\varphi$ satisfy
   $\left|\frac{\partial \varphi_j}{\partial x_i}\right| \le n$ (lines 1244, 1276);
2. The inverse map $\varphi^{-1} : B(R) \to \Delta$ is $1$-Lipschitz (line 1296).

Both intermediate bounds fail for every $n \ge 2$:

* Along a facet normal $u$ at distance $\rho \in (r/3, r)$ from the origin,
  $\varphi(\rho u) = \bigl(1 + \frac{3(n-1)}{2r}(\rho - \frac{r}{3})\bigr)\rho u$, whose
  radial derivative approaches $\frac{5n - 3}{2} > n$ as $\rho \to r^-$ (for $n = 2$,
  $\frac{5 \cdot 2 - 3}{2} = \frac{7}{2} > 2$, and already at $\rho = \frac{19}{20}r$ the
  radial derivative is $\frac{67}{20} > 2$).
* Near a vertex of $\Delta$ (where $\varphi$ equals the identity along the vertex ray but
  stretches adjacent rays outward by factors $> 1$), $\varphi$ contracts pairs of points
  near the vertex ray and hence $\varphi^{-1}$ strictly expands their distance. At
  $n = 2, R = 2$ (inradius $r = 1$), the points $x_1 = -\frac{7}{5}u_0$ and
  $x_2 = -\frac{5}{7}u_0 + \frac{3}{7}u_1$ in $\Delta$ satisfy
  $\|\varphi(x_1) - \varphi(x_2)\| < \|x_1 - x_2\|$, so
  $\|\varphi^{-1}(y_1) - \varphi^{-1}(y_2)\| > \|y_1 - y_2\|$.

Despite these two intermediate bounds failing, the final bi-Lipschitz constant $n^2$
used to assemble Theorem 4.1 is valid for **both** $\varphi$ and $\varphi^{-1}$.

#### Formalized counterexamples and repair

* **Counterexamples** (`Papers.arxiv_2507_05851.SimplexMap`):
  * `counterexample_simplex_radial_deriv_gt_n` ($n = 2, R = 2$: directional derivative
    along $u_0$ at $\frac{19}{20} u_0$ equals $\frac{67}{20} > 2$, and two points in
    $\Delta$ satisfy $\|\varphi(x_2) - \varphi(x_1)\| > 2\|x_2 - x_1\|$);
  * `counterexample_simplex_inv_not_one_lipschitz` ($n = 2, R = 2$: explicit points
    $y_1, y_2 \in B(2)$ with $\|y_1 - y_2\| < \|\varphi^{-1}(y_1) - \varphi^{-1}(y_2)\|$).
* **Repaired proofs** (`Papers.arxiv_2507_05851.SimplexMap`):
  * `lipschitzOnWith_simplexToBallMap`: $\varphi$ is $n^2$-Lipschitz on $\Delta_R$ for all
    $n \ge 2$ and $R > 0$, proved via a sharp $2 \times 2$ radial-angular Jacobian bound.
  * `lipschitzOnWith_ballToSimplexMap`: $\varphi^{-1}$ is likewise $n^2$-Lipschitz on
    $B(0, R)$ for all $n \ge 2$ and $R > 0$ (matching the $C = n^2$ factor in Theorem 4.1).

---

### 4. Theorem 4.1 (`GKP2025.tex`, lines 1302–1324)

#### Note

Theorem 4.1 states that for an open regular $n$-simplex $\Delta$, $k \ge 2$, and
$p > \frac{n-1}{k-1}$, the homotopy operator $\mathscr{S} : \Omega^k_p(\Delta) \to \Omega^{k-1}_p(\Delta)$
defined in line 1308 by
$$
\mathscr{S} = (\varphi^{-1})^* S \varphi^*
$$
satisfies, for every $\omega \in B^k_p(\Delta)$,
$$
\|\mathscr{S}\omega\|_{\Omega^{k-1}_p(\Delta)} \le
\frac{n^{\frac{4(pk+n)-2p}{p}}\sqrt{\binom{n}{k}}(n - k + 1)}{(p(k-1) - n + 1)^{1/p}}
\left(\frac{n!}{(n - k + 1)!}\right)^2 \|\omega\|_{\Omega^k_p(\Delta)}.
$$
Two adjustments are required:

1. **Contravariant pullback order (line 1308)**: Since $\varphi : \Delta \to B(R)$ and
   $\varphi^{-1} : B(R) \to \Delta$, pullback is contravariant: $(\varphi^{-1})^*$ maps
   forms on $\Delta$ to forms on $B(R)$, and $\varphi^*$ maps forms on $B(R)$ back to
   forms on $\Delta$. Thus the well-typed composition on $\Delta$ is
   $\mathscr{S} = \varphi^* \circ S \circ (\varphi^{-1})^*$.
2. **Omitted circumradius factor $R$ (lines 1304 and 1322)**: Theorem 4.1 is stated for an
   arbitrary open regular $n$-simplex $\Delta$ without fixing its size, while applying
   Theorem 2.2 on the unit ball $B(1)$ (which corresponds to circumradius $R = 1$). Under
   dilation $\Delta_R = R \cdot \Delta_1$, the radial homotopy operator scales linearly in
   $R$: on any constant $(m+1)$-form $\omega_0$,
   $\|\mathscr{S}_{\Delta_R} \omega_0\|_p / \|\omega_0\|_p = R \cdot \|\mathscr{S}_{\Delta_1} \omega_0\|_p / \|\omega_0\|_p$.
   Consequently, no $R$-independent constant — and in particular not the literal constant
   of line 1322 — holds across all circumradii $R > 0$.

#### Formalized counterexamples and repair

* **Counterexamples** (`Papers.arxiv_2507_05851.RegularSimplex`):
  * `norm_simplexHomotopyOp_const_scale`: exact scaling law
    $\|\mathscr{S}_{\Delta_R} v_0\|_p = R \cdot R^{n/p} \|\mathscr{S}_{\Delta_1} v_0\|_p$;
  * `counterexample_main_op_missing_circumradius`: for every $K \in \mathbb{R}$, at
    $n = 2, k = 2, p = 2$, there exist $R > 0$, a regular $2$-simplex $\Delta_R$, and a
    nonzero exact $2$-form $\omega \in B^2_2(\Delta_R)$ with $K\|\omega\|_2 < \|\mathscr{S}\omega\|_2$;
  * `counterexample_main_op_literal_L1322`: direct violation of the literal line 1322
    inequality at $n = 2, k = 2, p = 2$.
* **Amended statements** (`Papers.arxiv_2507_05851.RegularSimplex`):
  * `simplexHomotopyOp` and `simplexHomotopyOpOfTwoLe`: defined with the contravariant
    order $\varphi^* \circ S \circ (\varphi^{-1})^*$ and proved to be a distributional
    right inverse of $d$ (`hasDistributionalExtDerivOn_simplexHomotopyOp`,
    `exactFormLp_eq_closedFormLp_simplex`).
  * `norm_simplexHomotopyOp_le` and `norm_simplexHomotopyOpOfTwoLe_le`: full Theorem 4.1
    bound for arbitrary circumradius $R > 0$ with the explicit factor $R$ (plus the
    sharper `norm_simplexHomotopyOp_le_sharp` without $\sqrt{\binom{n}{k}}$).
  * `norm_simplexHomotopyOp_unit_le` and `norm_simplexHomotopyOpOfTwoLe_unit_le`: the
    paper's literal line 1322 bound holds verbatim when the circumradius is $R = 1$.

## Source & Attribution

* **Title**: *Some Poincaré--Sobolev inequalities for differential forms*
* **Authors**: Vladimir Gol'dshtein, Yaroslav Kopylov, Roman Panenko
* **Identifier**: `arXiv:2507.05851v2` (2025-11-29 snapshot; <https://arxiv.org/abs/2507.05851>)
* **Copyright**: Original paper copyright (c) 2025 the author(s).
* **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>). The original work is provided
  without warranties (see Section 5 of the CC BY 4.0 legal code).
* **Formalization license**: The Lean 4 formalization code in this directory is licensed under
  the Apache License, Version 2.0 (`Apache-2.0`).
* **Adaptation notice**: This directory and [Papers/arxiv_2507_05851/](Papers/arxiv_2507_05851/)
  contain an adapted Lean 4 formalization of the mathematical definitions, statements,
  and proofs of the original paper, together with explicit counterexamples and repaired
  formulations for the items recorded in `## Formalization Notes`. No endorsement by the
  original authors is implied.
