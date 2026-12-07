# On the Localization of the Poles of the Best Möbius Approximations of $f$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the localization of the poles of the best Möbius approximations of $f$*
by Hugo Arbeláez, Martin Chuaqui, Rodrigo Hernández, and Willy Sierra (`arXiv:2510.20065v1`, source
file `BMA-Polos_1.tex`).

## Formalization Notes

The notes below record the mathematical and typographical discrepancies identified during the
formalization of Hugo Arbeláez, Martin Chuaqui, Rodrigo Hernández, and Willy Sierra, *On the
localization of the poles of the best Möbius approximations of $f$* (`arXiv:2510.20065v1`, compiled
source `BMA-Polos_1.tex`). For each item, a compiling counterexample
on locally univalent holomorphic functions on the open unit disk `Metric.ball (0 : ℂ) 1` and a
sharp amended theorem are verified under standard Lean axioms.

1. **Section 2, Remark 2.2 (`BMA-Polos_1.tex`, `arXiv:2510.20065v1`, lines 214–217): Radial
   dilations of concave mappings**
   - **Printed statement**: Claims that if $f$ is concave on $\mathbb{D}$, then Theorem A and
     Proposition 2.1(iii) yield $|P_{f_r}(z)| \le \frac{1}{r} |rz| \le 1$ for $f_r(z) = f(rz)$ and
     $r \in (0, 1)$, so $f_r$ is also concave.
   - **Formalization note**: Concavity on $\mathbb{D}$ characterizes $|P_f(w)| < 1$ rather than
     $|P_f(w)| \le |w|$ (indeed $|P_f(0)|$ can be nonzero), so $(1/r)|P_f(rz)|$ may exceed $1$.
   - **Counterexample (`remark_2_2_counterexample` in
     [LinearInvariantOrders.lean](Papers/arxiv_2510_20065/LinearInvariantOrders.lean))**: The power-Cayley mapping
     $f(z) = ((1 + z)/(1 - z))^2$ (`powerCayley 2`) is concave on $\mathbb{D}$ (`IsConcaveOnDisc`),
     yet $|P_f(0)| = 1/2 > 0$, and for every $r \in (0, 1)$ at $z_0 = (1 + r)/2 \in \mathbb{D}$, the
     dilation $f_r$ is locally univalent with $f_r''(z_0) \ne 0$ and $|P_{f_r}(z_0)| > 1$, so $f_r$
     is not concave on $\mathbb{D}$.
   - **Valid local criterion (`norm_bmaPole_dilation_lt_one_of_curv_nonpos` in
     [Basic.lean](Papers/arxiv_2510_20065/Basic.lean))**: Whenever $\mathrm{Re}\{1 + rz(f''/f')(rz)\} < 0$ (or
     $|P_f(rz)| < r$), Theorem A gives $|P_f(rz)| < |rz| < r$ and hence $|P_{f_r}(z)| < 1$.

2. **Section 3, Theorem 3.1 (lines 244–250) and Example 3.2 (line 265)
   (`BMA-Polos_1.tex`, `arXiv:2510.20065v1`): Lower linear-invariant order threshold $\mu_f \ge 1$**
   - **Printed statement**: Assumes $\mu_f > 0$ and concludes
     $|P_f(z)| \le (1 + \mu_f |z|) / (|z| + \mu_f)$ for all $z \in \mathbb{D}$; Example 3.2 applies
     the bound to $f_a(z) = ((1+z)/(1-z))^a$ with $0 < |a| < 1$.
   - **Formalization note**: The estimate in the proof (lines 254–256) requires $1 - \mu_f^{-2} \ge 0$,
     i.e., $1 \le \mu_f$. When $0 < \mu_f < 1$, the factor $1 - \mu_f^{-2}$ is negative and the
     inequality in line 256 reverses; in fact Example 3.2 observes on line 262 that $P_{f_a}(z)$ is
     unbounded for $0 < |a| < 1$ (line 262 writes $\mathbb{C} \setminus \mathbb{D}$, while the exact
     image $P_{f_a}(\mathbb{D} \setminus \{-a\})$ is $\mathbb{C} \setminus \overline{\mathbb{D}}$).
   - **Counterexample (`theorem_3_1_counterexample` in
     [LinearInvariantOrders.lean](Papers/arxiv_2510_20065/LinearInvariantOrders.lean))**: Taking $f_{1/2}(z) =
     ((1 + z)/(1 - z))^{1/2}$ (`powerCayley (1 / 2)`), $f_{1/2}$ is locally univalent on
     $\mathbb{D}$ with $\mu_{f_{1/2}} = 1/2 > 0$, yet at $z = -1/4 \in \mathbb{D}$,
     $f_{1/2}''(-1/4) \ne 0$ and $|P_{f_{1/2}}(-1/4)| = 7/2 > 3/2 =
     (1 + \mu_{f_{1/2}}|-1/4|)/(|-1/4| + \mu_{f_{1/2}})$.
   - **Amended statement (`theorem_3_1_repaired`, `norm_bmaPole_le_one_of_isConcaveOnDisc`, and
     `theorem_3_1_sharp` in [LinearInvariantOrders.lean](Papers/arxiv_2510_20065/LinearInvariantOrders.lean))**: Under the
     hypothesis $1 \le \mu_f$, the inequality $|P_f(z)| \le (1 + \mu_f|z|)/(|z| + \mu_f)$ holds for
     all $z \in \mathbb{D}$ and is sharp for $f(z) = (1 + z)/(1 - z)$.

3. **Section 4, proof of Theorem 4.8 (`BMA-Polos_1.tex`, `arXiv:2510.20065v1`, lines 452–456):
   Exponent sign in the Robertson extremal function**
   - **Printed statement**: To show sharpness of `(Rob1)` for $S_\alpha$ ($|\alpha| < \pi/2$), the
     proof defines $f(z) = \lambda^{-1}[(1 - z)^{-\lambda} - 1]$ with $\lambda = e^{2i\alpha}$.
   - **Formalization note**: For $f(z) = \lambda^{-1}[(1 - z)^{-\lambda} - 1]$, one has
     $1 + z(f''/f')(z) = (1 + \lambda z)/(1 - z)$, which matches the subordination target
     $e^{-i\alpha}(e^{i\alpha} + e^{-i\alpha}z)/(1 - z)$ in `(Rob)` precisely when
     $\lambda = e^{-2i\alpha}$, rather than $\lambda = e^{2i\alpha}$.
   - **Counterexample (`robertsonPrintedExtremalFun_counterexample` in
     [RobertsonClass.lean](Papers/arxiv_2510_20065/RobertsonClass.lean))**: For $\alpha = \pi/4$, the printed function with
     $\lambda = e^{2i\alpha} = i$ satisfies $\mathrm{Re}(e^{i\pi/4}(1 + z_0 f''(z_0)/f'(z_0))) =
     -\sqrt{2}/2 < 0$ at $z_0 = (1 + i)/2 \in \mathbb{D}$, so it does not belong to $S_{\pi/4}$.
   - **Repaired sharpness (`theorem_4_8_robertson_sharp` in
     [RobertsonClass.lean](Papers/arxiv_2510_20065/RobertsonClass.lean))**: Using `robertsonExtremalFun α` with
     $\lambda = e^{-2i\alpha}$, one has $f \in S_\alpha$ for every $|\alpha| < \pi/2$, and equality
     in `theorem_4_8_robertson` holds at every radius $r \in [0, 1)$.

4. **Section 4, Example 4.11 (`BMA-Polos_1.tex`, `arXiv:2510.20065v1`, lines 497–506): Cross-domain
   derivative typography**
   - **Printed statement**: Line 499 writes $f'(z) = \frac{1}{(1 - z)^4 \sqrt{1 + z^4}}$ and
     computes $P_f(z) = \frac{1 + z^4 + 2z^8}{z^3 + 3z^7}$.
   - **Formalization note**: Line 499 prints $(1 - z)^4$ in place of $(1 - z^4)$ in the
     Schwarz–Christoffel derivative for the symmetric cross domain.
   - **Counterexample (`example_4_11_typo_counterexample` in
     [PolygonalMappings.lean](Papers/arxiv_2510_20065/PolygonalMappings.lean))**: For $f_{\mathrm{typo}}'(z) =
     ((1 - z)^4 \sqrt{1 + z^4})^{-1}$, one obtains $(f_{\mathrm{typo}}''/f_{\mathrm{typo}}')(z) =
     4/(1 - z) - 2z^3/(1 + z^4)$, hence $f_{\mathrm{typo}}''(0) \ne 0$, $P_{f_{\mathrm{typo}}}(0)
     = 1/2 \ne \infty$, and $P_{f_{\mathrm{typo}}}(1/2) = 25/33$, differing from
     $(1 + z^4 + 2z^8)/(z^3 + 3z^7)$.
   - **Amended statement (`example_4_11_cross_repaired`, `example_4_11_cross_surjective`, and
     `example_4_11_cross_bmaPole_surjective` in [PolygonalMappings.lean](Papers/arxiv_2510_20065/PolygonalMappings.lean))**:
     With $f'(z) = ((1 - z^4)\sqrt{1 + z^4})^{-1}$, $P_f(z) = (1 + z^4 + 2z^8)/(z^3 + 3z^7)$ holds
     wherever $z^3 + 3z^7 \ne 0$, and $P_f$ maps $\mathbb{D} \setminus \{f'' = 0\}$ onto
     $\mathbb{C}$.

5. **Section 5, Lemma 5.1 (`BMA-Polos_1.tex`, `arXiv:2510.20065v1`, lines 606–609): Equality
   characterization up to rotation**
   - **Printed statement**: States that for $f, F \in N_0$ with $F(x) \in \mathbb{R}$ on $(-1, 1)$
     and $|Sf(z)| \le SF(|z|)$, equality $|(f''/f')(z_0)| = (F''/F')(|z_0|)$ holds for any
     $z_0 \ne 0$ if and only if $f = F$.
   - **Formalization note**: Both hypotheses and the inequality are invariant under normalized
     rotations $z \mapsto u^{-1} F(uz)$ ($|u| = 1$), so equality at $z_0 \in \mathbb{D} \setminus
     \{0\}$ characterizes $f$ up to the rotation $f(z) = u^{-1} F(uz)$ with $u = |z_0|/z_0$.
   - **Counterexample (`lemma_5_1_counterexample` in
     [SchwarzianComparison.lean](Papers/arxiv_2510_20065/SchwarzianComparison.lean))**: Taking
     $F(z) = \frac{1}{2}\log\frac{1 + z}{1 - z}$ and $f(z) = -i F(iz)$ at $z_0 = i/2 \in \mathbb{D}
     \setminus \{0\}$, both $f$ and $F$ lie in $N_0$, $F$ is real on $(-1, 1)$,
     $|Sf(z)| \le SF(|z|) = 2/(1 - |z|^2)^2$ on $\mathbb{D}$, and
     $|(f''/f')(i/2)| = (F''/F')(1/2) = 4/3$, while $(f''/f')(1/2) = -4/5 \ne 4/3 = (F''/F')(1/2)$
     and hence $f \ne F$ on $\mathbb{D}$.
   - **Amended statement (`lemma_5_1_ineq`, `lemma_5_1`, and `lemma_5_1_eq_iff` in
     [SchwarzianComparison.lean](Papers/arxiv_2510_20065/SchwarzianComparison.lean))**: Equality holds at
     $z_0 \in \mathbb{D} \setminus \{0\}$ if and only if $f(z) = u^{-1} F(uz)$ on $\mathbb{D}$ for
     $u = |z_0|/z_0$.

6. **Section 5, Proposition 5.5 (`BMA-Polos_1.tex`, `arXiv:2510.20065v1`, lines 653–662): Reversed
   radial inequality $|z| \le 1 / (1 + t)$**
   - **Printed statement**: Claims that if $f$ is locally univalent on $\mathbb{D}$ with $f''(0) = 0$
     and $(1 - |z|^2)^2 |Sf(z)| \le 2t$ ($0 < t \le 1$), then $P_f(z)$ lies outside $\mathbb{D}$
     when $|z| \ge 1/(1 + t)$ (line 661 writes that $(1 - |z|^2)/(t|z|) - |z| \ge 1$ holds if
     $|z| \ge 1/(1 + t)$).
   - **Formalization note**: For $r = |z| \in (0, 1)$, $(1 - r^2)/(tr) - r \ge 1$ rearranges to
     $(1 + r)(1 - (1 + t)r) \ge 0$, which holds if and only if $|z| \le 1/(1 + t)$.
   - **Counterexample (`prop_5_5_counterexample` in
     [SchwarzianCriteria.lean](Papers/arxiv_2510_20065/SchwarzianCriteria.lean))**: For $t = 1$ and $f(z) = \tanh z$, $f$ is
     locally univalent on $\mathbb{D}$ with $f''(0) = 0$ and $Sf(z) = -2$, so
     $(1 - |z|^2)^2 |Sf(z)| \le 2$ throughout $\mathbb{D}$; at $z_0 = 4/5 \in \mathbb{D}$ (which
     satisfies $|z_0| \ge 1/(1 + 1) = 1/2$), $f''(4/5) \ne 0$ and
     $|P_f(4/5)| = |4/5 - 1/\tanh(4/5)| < 1$.
   - **Amended statement (`prop_5_5_repaired` in
     [SchwarzianCriteria.lean](Papers/arxiv_2510_20065/SchwarzianCriteria.lean))**: Under the same hypotheses,
     $P_f(z)$ lies outside $\mathbb{D}$ (`1 ≤ ‖bmaPole f z‖` when $f''(z) \ne 0$, and
     `bmaPoleSphere f z ∉ ((↑) '' Metric.ball (0 : ℂ) 1)` in all cases) whenever $|z| \le 1/(1 + t)$.

## Source & Attribution

- **Title**: *On the localization of the poles of the best Mobius approximations of f*
- **Author(s)**: Hugo Arbelaez, Martin Chuaqui, Rodrigo Hernandez, Willy Sierra
- **Copyright**: Copyright © 2025 Hugo Arbelaez, Martin Chuaqui, Rodrigo Hernandez, Willy Sierra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.20065 (`arXiv:2510.20065v1`); arXiv math.CV (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace & axioms**: Every declaration in `Papers/arxiv-2510.20065/` resides inside
  `namespace Papers.arxiv_2510_20065` and is proved strictly under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.
- **Mathematical scope**: Every compiled definition, lemma, proposition, theorem, corollary,
  example, and remark across Sections 1–5 of `arXiv:2510.20065v1` is formalized on canonical
  complex-analytic and univalent-function carriers (`Metric.ball (0 : ℂ) 1`, `OnePoint ℂ`,
  `Complex.UnitDisc`, `TauCeti.schwarzian`, `TauCeti.IsJordanDomain`, `TauCeti.IsJordanCurve`,
  `IsSimplyConnected`, `Complex.IsSchlicht`, `Complex.IsConvexOfOrder`, `Complex.IsConvexAnalytic`,
  `Complex.IsStarlikeOfOrder`, `Complex.IsNoshiroWarschawski`, `Complex.IsSubordinate`,
  `Complex.IsSchwarzMap`, `Complex.rotatedKoebeFun`, and `Complex.blaschkeProduct`).
- **Polygonal conformal mappings (Section 4)**: Theorems 4.12, Remark 4.13, and Theorem 4.14 are
  proved directly for conformal bijections onto bounded polygonal Jordan domains
  (`theorem_4_12_boundedPolygon`), unbounded polygonal Jordan domains with a sector at infinity
  (`theorem_4_12_unboundedPolygon`), unbounded simply connected polygonal domains with polygonal
  ends (`theorem_4_12_polygonalEnds`), and exteriors of bounded polygonal Jordan domains normalized
  by $f(0) = \infty$ (`theorem_4_14_exteriorPolygon`), deriving the Chuaqui–Duren–Osgood (2012,
  2014) finite Blaschke pre-Schwarzian representations (16)–(17), convex/concave vertex counts, and
  multiplicity-weighted Rouché value counts under standard Lean axioms.
- **Discrepancies and repairs**: Six statement or typographical discrepancies found in
  `arXiv:2510.20065v1` are documented with compiling counterexamples and amended statements in
  `## Formalization Notes`.

## Module Inventory

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| [Papers/arxiv-2510.20065.lean](Papers/arxiv_2510_20065/) | Sections 1–5 | Root barrel re-exporting all 16 formalization modules |
| [Basic.lean](Papers/arxiv_2510_20065/Basic.lean) | Sections 1–2 | $M_f(z, \zeta)$, $P_f(\zeta)$ (`bmaPole`, `bmaPoleSphere`), Theorem A, geometric disk characterization, $A_f, \alpha_f, \mu_f$, Prop 2.1, Remark 2.2 (local criterion), Lemma 2.3, Remark 2.4 |
| [LinearInvariantOrders.lean](Papers/arxiv_2510_20065/LinearInvariantOrders.lean) | Sections 1.1, 2, 3 | $1 \le \alpha_f$, Remark 2.2 counterexample, Theorem 3.1 (repaired + counterexample), Example 3.2 (`powerCayley`), Prop 3.3, Theorem 3.4, Remark 3.5 (incl. $\mathcal{S}$) |
| [ConvexSubclasses.lean](Papers/arxiv_2510_20065/ConvexSubclasses.lean) | Section 4 (4.1–4.5) | Bridges to `Complex.IsConvexOfOrder`, Theorem 4.1, Example 4.2, Theorem 4.3, Corollary 4.4, Remark 4.5 (Ozaki & Umezawa subclasses) |
| [JanowskiConvex.lean](Papers/arxiv_2510_20065/JanowskiConvex.lean) | Section 4 (4.6–4.7) | `IsJanowskiConvex`, `janowskiExtremalFun`, Theorem 4.6 (sharpness), Remark 4.7 |
| [RobertsonClass.lean](Papers/arxiv_2510_20065/RobertsonClass.lean) | Section 4 (4.8–4.9) | `IsRobertson` ($S_\alpha$), Theorem 4.8 (sharpness + printed-exponent counterexample), Remark 4.9 |
| [StarlikeMappings.lean](Papers/arxiv_2510_20065/StarlikeMappings.lean) | Section 4 (4.10, 4.15) | Sharp pole-distance bounds and rotation rigidity for `Complex.IsStarlikeOfOrder 0` (Prop 4.10) and `1/2` (Prop 4.15) |
| [NoshiroWarschawski.lean](Papers/arxiv_2510_20065/NoshiroWarschawski.lean) | Section 4 (4.16) | Sharp pole-distance bound and rigidity for `Complex.IsNoshiroWarschawski` (Prop 4.16) |
| [PolygonalBlaschke.lean](Papers/arxiv_2510_20065/PolygonalBlaschke.lean) | Section 4 (4.12–4.14) | Chuaqui–Duren–Osgood (2012) finite Blaschke quotient factorizations for interior (16) and exterior (17) Schwarz–Christoffel pre-Schwarzians |
| [PolygonalWinding.lean](Papers/arxiv_2510_20065/PolygonalWinding.lean) | Section 4 (4.12–4.14) | Chuaqui–Duren–Osgood (2014) circle-phase monotonicity and convex/concave vertex counts ($k + 1$, $k + 2$, and $m$) |
| [ExteriorBoundary.lean](Papers/arxiv_2510_20065/ExteriorBoundary.lean) | Section 4 (4.13–4.14) | Meromorphic extensions `bmaPoleExt` / `bmaPoleSphereExt` across $0$, removable-singularity boundary extension, and local Cayley geometry |
| [ExteriorPolygonal.lean](Papers/arxiv_2510_20065/ExteriorPolygonal.lean) | Section 4 (4.13–4.14) | Exterior Schwarz–Christoffel pre-Schwarzian sum and residue formula (`exists_exterior_polygonal_preSchwarzian`) |
| [PolygonalTransport.lean](Papers/arxiv_2510_20065/PolygonalTransport.lean) | Section 4 (4.12) | Disc automorphism pre-Schwarzian transport for bounded, unbounded-sector, and polygonal-end conformal mappings |
| [PolygonalCounting.lean](Papers/arxiv_2510_20065/PolygonalCounting.lean) | Section 4 (4.12, 4.14) | Finite Blaschke analytic-order / Rouché counts (`theorem_4_12_i`, `theorem_4_12_ii`, `theorem_4_14_i`, `theorem_4_14_ii`) and `interior_polygonal_bridge` |
| [PolygonalMappings.lean](Papers/arxiv_2510_20065/PolygonalMappings.lean) | Section 4 (4.11–4.14) | Example 4.11 (repaired cross domain + typo counterexample), Theorems 4.12 (`theorem_4_12_boundedPolygon`, `theorem_4_12_unboundedPolygon`, `theorem_4_12_polygonalEnds`), Remark 4.13, and Theorem 4.14 (`theorem_4_14_exteriorPolygon`) |
| [SchwarzianComparison.lean](Papers/arxiv_2510_20065/SchwarzianComparison.lean) | Section 5 (5.1) | Nehari classes $N$ and $N_0$, Lemma 5.1 (Riccati comparison, rotation-equivalence equality criterion, counterexample) |
| [SchwarzianConvexity.lean](Papers/arxiv_2510_20065/SchwarzianConvexity.lean) | Section 5 (5.2–5.4) | Unique root $a \in (0, \pi/2)$ of $2a \tan a = 1$, Theorem 5.2(i)–(ii), Remark 5.3, Corollary 5.4 |
| [SchwarzianCriteria.lean](Papers/arxiv_2510_20065/SchwarzianCriteria.lean) | Section 5 (5.5–5.6) | Proposition 5.5 (repaired + `Complex.tanh` counterexample), sharp $N_0$ pre-Schwarzian bound, Proposition 5.6 |

## Building

```bash
lake build
```
