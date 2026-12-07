# Formalization of *A Continuous Analogue for Young Diagrams* (`arXiv:2507.14460v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Rafael Díaz, *A Continuous Analogue for Young Diagrams* (`arXiv:2507.14460v1`, `cafd.tex`). Each item below has a formal Lean 4 counterexample under the paper's standing assumptions alongside the corrected formalization.

1. **Example 7 (`cafd.tex`, line 212): recursion formula for $U_{k,n}$**
   - **Source statement**: For $k \ge 1$ and $n \ge k + 1$, the paper defines
     $$U_{k,n} = \sum_{0 < n_1 < \dots < n_k < n} n_1 (n_2 - n_1) \cdots (n_k - n_{k-1})(n - n_k)$$
     and writes the recurrence $U_{k+1, n} = \sum_{i=k+1}^{n-1} (n - i) T_{k, i}$ using $T_{k, i} = \sum_{0 < n_1 < \dots < n_k < i} n_1 \cdots n_k$.
   - **Note**: The inner factor in the recurrence is $U_{k, i}$, not $T_{k, i}$ (matching the continuous recurrence $V_{k+1}(x) = \int_0^x (x - t) V_k(t)\,dt$ in the next display).
   - **Formal counterexample and repair**: `erratum_example7_recursion_counterexample` in [`ZVolume.lean`](Papers/arxiv_2507_14460/ZVolume.lean) proves `discreteU 2 4 ≠ ∑ i ∈ Finset.Icc 2 3, (4 - i) * discreteT 1 i` (specifically $U_{2, 4} = 6 \ne 5 = 2 \cdot 1 + 1 \cdot 3$). The true recurrence $U_{k+1, n} = \sum_{i=k+1}^{n-1} (n - i) U_{k, i}$ is proved in `discreteU_succ` in [`SimplexIntegrals.lean`](Papers/arxiv_2507_14460/SimplexIntegrals.lean).

2. **Proposition 13 (`cafd.tex`, lines 552–559): codomains of concatenation maps**
   - **Source statement**: For $r \in \mathrm{D}_l(w, x)$ and $q \in \mathrm{D}_m(y, z)$, the paper states that the concatenation maps $(\ ) \ast q : \mathrm{D}_n(x, y) \to \mathrm{D}_{n+m}(x, z)$ and $r \ast (\ ) : \mathrm{D}_n(x, y) \to \mathrm{D}_{l+n}(w, y)$ are order preserving.
   - **Note**: By Proposition 11(b)–(c) (`cafd.tex`, lines 481–485), concatenation adds both widths and heights: $\ast : \mathrm{D}_n(x, y) \times \mathrm{D}_m(w', z) \to \mathrm{D}_{n+m}(x + w', y + z)$. Thus for $q \in \mathrm{D}_m(y, z)$ and $r \in \mathrm{D}_l(w, x)$, the codomains of $(\ )\ast q$ and $r \ast (\ )$ are $\mathrm{D}_{n+m}(x + y, y + z)$ and $\mathrm{D}_{l+n}(w + x, x + y)$, respectively (and more generally $\mathrm{D}_{n+m}(x + w', y + z)$ and $\mathrm{D}_{l+n}(w + x, z' + y)$ for $q \in \mathrm{D}_m(w', z)$ and $r \in \mathrm{D}_l(w, z')$).
   - **Formal counterexample and repair**: `erratum_prop13_codomain_counterexample` in [`DiagramAlgebraAndArea.lean`](Papers/arxiv_2507_14460/DiagramAlgebraAndArea.lean) constructs explicit 1-block directed paths $p \in \mathrm{P}_1(2, 1)$, $q \in \mathrm{P}_1(1, 3)$, and $r \in \mathrm{P}_1(1, 2)$ and proves that $p \ast q$ has dimensions $(3, 4) \ne (2, 3)$ and $r \ast p$ has dimensions $(3, 3) \ne (1, 1)$. Order preservation with the exact additive codomains is formalized in `diagramLe_concat_right`, `diagramLe_concat_left`, `diagramLe_concat_right_graded`, `diagramLe_concat_left_graded`, `continuousDiagram_concat_mono_right`, and `continuousDiagram_concat_mono_left` in [`DiagramAlgebraAndArea.lean`](Papers/arxiv_2507_14460/DiagramAlgebraAndArea.lean).

3. **Theorem 17(d) (`cafd.tex`, lines 703 & 724–727): convergence domain of the reciprocal series**
   - **Source statement**: For all $x > 0$ and $y > 0$, the theorem asserts
     $$\frac{1}{\mathrm{vol}(\mathrm{D}(x, y))} = 1 + \sum_{n=1}^{\infty} \left(\sum_{\substack{n_1 + \dots + n_k = n \\ k \ge 1,\; n_i \ge 1}} (-1)^k \binom{n}{n_1, \dots, n_k}^2 \right) \frac{x^n y^n}{n!\, n!}.$$
   - **Note**: While the right-hand coefficients form the exact multiplicative inverse in the formal power series ring $\mathbb{R}\llbracket X \rrbracket$ ($X = x y$), the analytic function $\sum_{n=0}^{\infty} \frac{(-t)^n}{(n!)^2} = J_0(2\sqrt{t})$ has a first real zero at $t_0 = j_{0,1}^2 / 4 \approx 1.4458 \in (0, 2)$. Consequently, the reciprocal power series has finite radius of convergence $t_0 < 4$ and diverges for real $(x, y)$ with $x y \ge t_0$.
   - **Formal counterexample and repair**: `erratum_thm17d_divergence_counterexample` in [`DiagramVolumeAnalysis.lean`](Papers/arxiv_2507_14460/DiagramVolumeAnalysis.lean) proves `¬ Summable (fun n ↦ PowerSeries.coeff n invVolPowerSeries * (2 * 2 : ℝ) ^ n)` at $(x, y) = (2, 2)$ by bounding $g(2) < 0 < g(0) = 1$ for $g(t) = \sum_{n=0}^{\infty} (-t)^n / (n!)^2$, applying the intermediate value theorem, and deriving a contradiction with the Cauchy product identity. The formal algebraic inverse identity is proved unconditionally in `volPowerSeries_mul_invVolPowerSeries` in [`DiagramVolumeAnalysis.lean`](Papers/arxiv_2507_14460/DiagramVolumeAnalysis.lean).

4. **Section 8 (`cafd.tex`, lines 985–986): area at the unique critical point**
   - **Source statement**: After proving in Proposition 25 (`cafd.tex`, lines 963–979) that $(x, \dots, x; 0, \dots, 0)$ is the unique critical point of $\mathrm{area} : \mathrm{D}_n(x, y) \to \mathbb{R}_{\ge 0}$ for $x > 0, y > 0, n \ge 2$, the text states that this critical point lies in $\mathrm{area}^{-1}(0)$.
   - **Note**: Setting $x_1 = \dots = x_n = x$ and $y_0 = \dots = y_{n-1} = 0$, $y_n = y$ in $\mathrm{area} = \sum_{i=1}^n x_i (y_i - y_{i-1})$ gives $\mathrm{area}(x, \dots, x; 0, \dots, 0) = x (y - 0) = x y \ne 0$ whenever $x > 0$ and $y > 0$, so the unique critical point lies in $\mathrm{area}^{-1}(x y)$ (specifically in the boundary piece $\mathrm{area}_1^{-1}(x y)$) rather than $\mathrm{area}^{-1}(0)$.
   - **Formal counterexample and repair**: `erratum_sec8_critPt_not_in_areaZero` in [`AreaCriticalAndSublevel.lean`](Papers/arxiv_2507_14460/AreaCriticalAndSublevel.lean) proves that for all $n \ge 2$ and $x, y > 0$, `(fun _ ↦ x, fun _ ↦ 0)` lies in `diagramCoordPolytope n x y` with `coordDiagramArea x y ... ≠ 0` (since `coordDiagramArea_critPt_eq_mul` gives $x y$). Fiber regularity `no_critical_point_of_area_lt` holds for every level $a < x y$ (including $0 < a < x y$).

## Source & Attribution

- **Title**: *A Continuous Analogue for Young Diagrams*
- **Author(s)**: Rafael Díaz
- **Copyright**: Copyright © 2025 Rafael Díaz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.14460 (`arXiv:2507.14460v1`); arXiv math.CO (2025), source file `cafd.tex`.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. Mathematical statements and proofs are translated and formalized in Lean 4, with four statement discrepancies documented in `## Formalization Notes`. No endorsement by or affiliation with the original author or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2507_14460/` live inside `namespace Papers.arxiv_2507_14460` and compile with zero `sorry`s strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no open-conjecture assumptions.

The formalization covers all numbered mathematical results, examples, remarks, and constructions across Sections 2–8 of `arXiv:2507.14460v1` (`cafd.tex`, lines 73–1010):

- **Section 2**: Ordered $k$-simplex $\Delta^k_x$, affine coordinate bijection, integer compositions of length $k+1$ via Mathlib's `Composition n`, volume $x^k / k!$, $\kappa(x) = e^x - 1$, and exponential generating function.
- **Section 3**: Monomial and divided-power integrals on $\Delta^k_x$ (Lemma 1, Lemma 5), series integration theorems (Theorem 3, Theorem 6), $k$-fold antiderivatives (Example 4), and discrete/continuous analogues $T_{k,n}, U_{k,n}, V_k(x)$ (Example 2, Example 7).
- **Section 4**: Discrete Young diagrams $\mathrm{Y}(m, n)$ and $\mathrm{Y}(m, n, a)$ via Mathlib's `YoungDiagram`, conjugation symmetry, east-north lattice paths $\mathrm{L}(m, n)$ and bijections with $\mathrm{Y}(m, n)$ and $\mathrm{Y}(m, n, a)$, continuous east-north directed paths $\mathrm{P}_n(x, y)$, Remark 8, and coordinate polytope volume and recursive integrals.
- **Section 5**: Horizontal and vertical rectangular tessellations, stair diagrams $D_p^s$, smooth volume-preserving duality involution $(\ )^t$ with Jacobian determinant $(-1)^{(n-1)^2}$ (Theorem 9), Example 10, graded convex monoid and geometric quotient monoid `ContinuousDiagram` with area cocycle (Proposition 11), geometric partial order (Proposition 12), and order-preserving concatenation (Proposition 13), plus an explicit $n=2, 3$ non-vacuity witness.
- **Section 6**: Slice and total diagram volumes $\mathrm{vol}(\mathrm{D}_n(x, y))$ and $\mathrm{vol}(\mathrm{D}(x, y))$, monotonicity beyond $\sqrt{x y}$, modified Bessel identities via `TauCeti`'s `Real.besselI`, PDEs and iterated simplex integrals (Theorems 14–15), boundary-relaxed spaces $\mathrm{D}^1, \mathrm{D}^2, \mathrm{D}^3$ (Theorem 16), large-argument asymptotics and Parseval integral representations via `PaperLib.Analysis.SpecialFunctions.ModifiedBessel.{Asymptotics,Integral}` (Theorem 17(a)–(b)), power-series and analytic powers (Theorem 17(c)), formal multiplicative inverse in `PowerSeries ℝ` (Theorem 17(d)), continuous binomial coefficients ${x \brace s}$ (Theorem 18), and the non-homogeneous linear ODE (Corollary 19).
- **Section 7**: Weighted, $q$-, and $z$-cardinalities, inversion $q$-factorial via `TauCeti`'s `Finset.inversions` and `PaperLib`'s `QAnalogue`, infinite geometric quotients, power-sum EGFs, Example 20 ($|\mathrm{Y}(m, n)|_q$ recursion and $|\mathrm{Y}(m, n)|_z$), compact-domain $z$-volumes, rational coefficients $d_{n, l}$ (Lemma 21), $\mathrm{vol}_z(\mathrm{D}_n(x, y))$ and $\mathrm{vol}_z(\mathrm{D}(x, y))$ (Theorems 22–23), and Bessel bounds (Corollary 24).
- **Section 8**: Unique critical point $(x, \dots, x; 0, \dots, 0)$ of `area` (Proposition 25), zero-area and maximum-area boundary fibers $\mathrm{area}_l^{-1}(0)$ and $\mathrm{area}_l^{-1}(xy)$, regularity on open-interior fibers $0 < a < xy$, sublevel sets $\widehat{\mathrm{D}}_n(x, y, w)$ and convergent total sublevel volume bounded by $I_0(2\sqrt{x y})$, and an $n = 2$ non-vacuity witness. (In Section 8, the paper leaves convergence of $\sum_{n=1}^\infty \mathrm{vol}(\mathrm{D}_n(x, y, a))$ and detailed study of these sublevel/level volumes as open future problems.)

Four statement discrepancies in `arXiv:2507.14460v1` are resolved with explicit counterexample theorems and corrected formulations; see `## Formalization Notes`.

## Module Map

| Module | Source Section(s) | Key Formalized Content |
|:--- |:--- |:--- |
| [`Papers/arxiv_2507_14460.lean`](Papers/arxiv_2507_14460/) | Sections 2–8 | Umbrella export of all 10 formalization modules |
| [`CompositionsAndSimplex.lean`](Papers/arxiv_2507_14460/CompositionsAndSimplex.lean) | Section 2 | `orderedSimplex`, `affineSimplex`, `compositionsOfLength`, `volume_real_orderedSimplex`, `kappa_eq_exp_sub_one`, `hasSum_totalCompositions_egf_eq_kappa` |
| [`SimplexIntegrals.lean`](Papers/arxiv_2507_14460/SimplexIntegrals.lean) | Section 3 | `integral_orderedSimplex_monomial`, `integral_orderedSimplex_divPow`, `discreteT`, `hasSum_integral_orderedSimplex_series`, `iterate_intervalIntegral_eq_integral_orderedSimplex`, `integral_orderedSimplex_stepDiff_monomial`, `discreteU`, `continuousV` |
| [`LatticeAndDirectedPaths.lean`](Papers/arxiv_2507_14460/LatticeAndDirectedPaths.lean) | Section 4 | `youngDiagramsOfShape`, `EastNorthLatticePath`, `youngDiagramLatticePathEquiv`, `youngDiagramLatticePathAreaEquiv`, `DirectedPath`, `remark8DirectedPath`, `diagramCoordPolytope`, `directedPathCoordEquiv` |
| [`ContinuousDiagrams.lean`](Papers/arxiv_2507_14460/ContinuousDiagrams.lean) | Section 5 (Part 1) | `diagramRegion`, `diagramArea`, `diagramArea_eq_sum_vert`, `stairDiagramArea_eq`, `dualDirectedPath`, `contDiff_dualCoordMap`, `measurePreserving_dualCoordMap_polytope`, `det_fderiv_dualCoordMap`, `example10Path` |
| [`DiagramAlgebraAndArea.lean`](Papers/arxiv_2507_14460/DiagramAlgebraAndArea.lean) | Section 5 (Part 2) | `GradedDiagram`, `ContinuousDiagram`, `instMonoidContinuousDiagram`, `instPartialOrderContinuousDiagram`, `continuousDiagramArea_mul`, `continuousDiagram_concat_mono_right`, `erratum_prop13_codomain_counterexample`, `nonvacuity_continuousDiagram_monoid_and_area` |
| [`DiagramVolume.lean`](Papers/arxiv_2507_14460/DiagramVolume.lean) | Section 6 (Theorems 14–16) | `diagramSliceVolume`, `diagramTotalVolume`, `diagramTotalVolume_eq_besselI_zero`, `diagramTotalVolume_wave_pde`, `iteratedDeriv_x_diagramTotalVolume_eq_besselI`, `diagramVolumeType1_eq_sqrt_mul_besselI`, `diagramVolumeType3_eq_sub_one` |
| [`DiagramVolumeAnalysis.lean`](Papers/arxiv_2507_14460/DiagramVolumeAnalysis.lean) | Section 6 (Theorems 17–18, Cor. 19) | `tendsto_iteratedDeriv_x_diagramTotalVolume_asymp`, `iteratedDeriv_x_diagramTotalVolume_eq_integral`, `diagramTotalVolume_pow_eq_tsum`, `volPowerSeries_mul_invVolPowerSeries`, `contBinom`, `diagramTotalVolume_contBinom_ode`, `erratum_thm17d_divergence_counterexample` |
| [`QGeneratingFunctions.lean`](Papers/arxiv_2507_14460/QGeneratingFunctions.lean) | Section 7 (Part 1) | `weightedCard`, `qCard`, `qCard_perm_inversions`, `infiniteQCardMulNat_div_infiniteQCardNat`, `zCard`, `ydQCard_succ`, `domainZVolume`, `dCoeff`, `dCoeff_le_choose` |
| [`ZVolume.lean`](Papers/arxiv_2507_14460/ZVolume.lean) | Section 7 (Part 2) | `sliceZVolume`, `sliceZVolume_eq_domainZVolume`, `hasSum_sliceZVolume`, `totalZVolume_eq_tsum_antidiag`, `totalZVolume_eq_tsum_egf_z`, `totalZVolume_le_besselI_zero`, `erratum_example7_recursion_counterexample` |
| [`AreaCriticalAndSublevel.lean`](Papers/arxiv_2507_14460/AreaCriticalAndSublevel.lean) | Section 8 | `fderiv_coordDiagramArea_eq_zero_iff`, `areaZeroPiece`, `mem_areaZeroPiece_iff`, `areaMaxPiece`, `mem_areaMaxPiece_iff`, `sublevelDiagramPolytope`, `tsum_volume_sublevelDiagramPolytope_le_besselI`, `erratum_sec8_critPt_not_in_areaZero`, `nonvacuity_sublevel_and_critical_point` |

## Upstream Carriers Reused

- `Mathlib.Combinatorics.Enumerative.Composition` (`Composition n`) and `Mathlib.Combinatorics.Young.YoungDiagram` (`YoungDiagram`) for discrete compositions and Young diagrams.
- `Mathlib.Algebra.Order.Antidiag.Pi` (`Finset.piAntidiag`), `Mathlib.Data.Nat.Choose.Multinomial` (`Nat.multinomial`), and `Mathlib.RingTheory.PowerSeries.{Basic,Inverse}` (`PowerSeries ℝ`).
- `TauCeti.Analysis.SpecialFunctions.BesselI` (`Real.besselI`, `Real.hasSum_besselI_natCast`) and `TauCeti.Data.Finset.Inversions` (`Finset.inversions`).
- `PaperLib.RingTheory.HabiroRing.QAnalogue` (`QAnalogue.qInt`, `QAnalogue.qFactorial`, `QAnalogue.one_sub_mul_qInt`) and `PaperLib.Analysis.SpecialFunctions.ModifiedBessel.{Asymptotics,Integral}` (`Real.tendsto_sqrt_mul_exp_neg_mul_besselI`, `Real.besselI_int_eq_integral`).

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2507_14460'
lake exe axioms --module 'Papers.arxiv_2507_14460'
```
