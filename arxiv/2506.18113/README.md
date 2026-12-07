# Large Grid Subsets Without Many Cospherical Points (`arXiv:2506.18113v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Large grid subsets without many cospherical points* by Zichao Dong and
Zijian Xu (`arXiv:2506.18113v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with no external axioms or open-conjecture hypotheses.

## Formalization Notes

All formalization notes below refer to the compiled source
`ex_plane_sphere.tex` of Zichao Dong and Zijian Xu, *Large grid
subsets without many cospherical points* (`arXiv:2506.18113v1`), and are accompanied by compiling
counterexamples under standard Lean axioms. Neither discrepancy affects the statements of the
paper's main theorems (Theorem 2, Theorem 3, and Theorem 4).

### 1. Auxiliary condition $g(0) = 0$ at $d = 2$ in the proof of Theorem 4 (`ex_plane_sphere.tex`, lines 313–331)

- **Source passage**: In Section 2 (lines 313–331), to modify an unperturbed
  system $(f_1, \dots, f_d, g, h)$ so that $f_1, \dots, f_d, h \in \mathbb{F}_p[t]$ are nice
  (`coeff 1 = 0`), the proof chooses $g \in \{g_2, \dots, g_d\}$ satisfying $g(0) = 0$, sets
  $\widetilde{f}_1 = f_1 + (\mu_1 + \nu t) g$, $\widetilde{f}_i = f_i + \mu_i g$ ($i \ge 2$), and
  $\widetilde{h} = (\widetilde{f}_1^2 + \dots + \widetilde{f}_d^2) / g$, and asserts that the
  identity, degree, and linear-independence conditions remain intact while a unique $\nu \in
  \mathbb{F}_p$ yields $[t]\widetilde{h} = 0$.
- **Note**: When $d = 2$, $\deg g = 1$ gives $\deg(\nu t g) = 2 = \deg f_1$, so the $\nu t g$
  perturbation alters the quadratic leading term of $f_1$. For any prime $p > 2$ — and in
  particular under all standing hypotheses of Theorem 4 ($d = 2$, $p \equiv 1 \pmod 4$,
  $p > (2 + 1)! = 6$, e.g. $p = 13$) — if $g$ has degree $1$ with $g(0) = 0$ and $f_1, f_2, h$ are
  nice with $f_1^2 + f_2^2 = g h$ and $\deg h = 3$, comparing coefficients of $t^0$, $t^2$, and
  $t^4$ forces $([t^2]f_1 \cdot [t^0]f_2 - [t^2]f_2 \cdot [t^0]f_1)^2 = 0$, making $f_1$ and $f_2$
  linearly dependent over $\mathbb{F}_p$.
- **Compiling counterexamples**:
  - `Papers.arxiv_2506_18113.not_exists_nice_polynomials_two_eval_zero` (for every prime $p > 2$).
  - `Papers.arxiv_2506_18113.not_exists_nice_polynomials_two_thirteen_eval_zero` (specialized to
    $(d, p) = (2, 13)$, verifying `Nat.Prime 13`, `13 % 4 = 1`, and `(2 + 1).factorial < 13`).
- **Resolution**: Theorem 4 itself holds verbatim for all $d \ge 2$ without
  any added hypothesis (`Papers.arxiv_2506_18113.exists_nice_polynomials`): at $d = 2$ one drops
  the auxiliary condition $g(0) = 0$ by taking $g(t) = t - 1$, and for $d \ge 3$ one uses Euclidean
  division by a monic degree-$(d - 1)$ non-nice polynomial. The paper's unperturbed Lagrange
  system of lines 232–314 is also formalized directly in
  `Papers.arxiv_2506_18113.exists_lagrange_polynomials`.

### 2. Coprimality hypothesis and upper integration limit in Theorem 9 (`ex_plane_sphere.tex`, lines 338–344)

- **Source passage**: In Section 3 (lines 338–344), Theorem 9 (the Prime
  Number Theorem for arithmetic progressions) states that for $\pi(N; k, \ell) = |\{p \le N: p
  \text{ prime},\, p \equiv k \pmod{\ell}\}|$,
  $$\biggl|\pi(N; k, \ell) - \frac{1}{\phi(\ell)} \int_2^x \frac{dt}{\log t}\biggr|
    = O\biggl(\frac{N}{\exp(c\sqrt{\log N})}\biggr) \qquad \text{as } N \to \infty,$$
  without stating $\gcd(k, \ell) = 1$ (for positive modulus $\ell \ge 1$) and writing $x$ for the
  upper limit of integration $N$.
- **Note**: For any positive modulus $\ell \ge 1$ and residue $k$ with $\gcd(k, \ell) > 1$,
  at most one prime satisfies $p \equiv k \pmod{\ell}$ (`primeCountingMod_le_one_of_not_coprime`),
  whereas $\frac{1}{\phi(\ell)} \int_2^N \frac{dt}{\log t} \asymp \frac{N}{\phi(\ell)\log N}$
  dominates $N / \exp(c\sqrt{\log N})$ as $N \to \infty$ for every $c > 0$. In particular, at the
  positive modulus $\ell = 4$ ($\phi(4) = 2$) with $k = 2$, $\pi(N; 2, 4) = 1$ for all $N \ge 2$
  (`primeCountingMod_two_four`), violating the stated $O$-bound for every $c > 0$.
- **Compiling counterexamples**:
  - `Papers.arxiv_2506_18113.not_primeCountingMod_sub_logIntegral_isBigO_two_four` (concrete
    progression $(k, \ell) = (2, 4)$ for every $c > 0$).
  - `Papers.arxiv_2506_18113.not_primeCountingMod_sub_logIntegral_isBigO_of_not_coprime` (for
    every $\ell \ge 1$, $\neg \mathrm{Coprime}\,k\,\ell$, and $c > 0$).
- **Resolution**: `Papers.arxiv_2506_18113.exists_abs_const_primeCountingMod_sub_logIntegral_isBigO`
  (and `exists_const_primeCountingMod_sub_logIntegral_isBigO`) integrates over $[2, N]$ and includes
  `1 ≤ ℓ` (positivity of the modulus) and `Nat.Coprime k ℓ`. Corollary 10
  (`exists_const_nextPrimeModFourOne_sub_isBigO`, `nextPrimeModFourOne_sub_isLittleO`) and Theorems
  2 and 3 invoke Theorem 9 solely at $(k, \ell) =
  (1, 4)$, where $\gcd(1, 4) = 1$, so all downstream statements hold unchanged.

## Source & Attribution

- **Title**: *Large grid subsets without many cospherical points*
- **Author(s)**: Zichao Dong, Zijian Xu
- **Copyright**: Copyright © 2025 Zichao Dong, Zijian Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.18113 (`arXiv:2506.18113v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, claims, corollaries, theorems, and proofs of
`arXiv:2506.18113v1` (`ex_plane_sphere.tex`) under standard Lean
axioms:

1. **Grid extremal functions and geometric reductions** (`Papers/arxiv-2506.18113/Defs.lean`):
   - Embedding of the lattice cube $[n]^d = \{1, \dots, n\}^d$ (`gridCube`) into
     `EuclideanSpace ℝ (Fin d)`.
   - $(d-1)$-dimensional affine hyperplanes (`IsHyperplane`, `LiesInHyperplane`) with equivalences
     to nonzero affine linear equations (`liesInHyperplane_iff_exists_linear_eq`), `Collinear ℝ`
     ($d = 2$), and `Coplanar ℝ` ($d = 3$).
   - $(d-1)$-dimensional spheres via `EuclideanGeometry.Cospherical` with equivalences to
     positive-radius `Metric.sphere`s (`cospherical_iff_exists_pos_radius_sphere`) and quadratic
     equations (`cospherical_iff_exists_quad_eq`).
   - Extremal functions `exPlaneSphere`, `exSphere`, `exPlane`, and `exSphereOnly`, attainment,
     monotonicity, $\infty$-cutoff identities, coordinate-slice upper bounds (`exPlane_le_mul`,
     `exPlane_two_le_mul`, `exSphere_le_add_one_mul`), and the finite-field kernel reduction and
     first-moment translation bound (`exists_mulVec_zmod_eq_zero_of_real`,
     `le_exPlaneSphere_of_modSet`, `le_exSphere_of_modSet`).
2. **Lagrange interpolation and cyclic-bidiagonal polynomial systems**
   (`Papers/arxiv-2506.18113/LagrangeSystem.lean`):
   - Nice polynomials (`IsNicePoly`, vanishing linear coefficient) and Vieta's reciprocal-root sum
     identity (`IsNicePoly.sum_inv_eq_zero_of_eval_eq_zero`).
   - Lagrange node polynomials (`lagrangeNodePoly`), monic degree-$d$ interpolants
     (`interpDegPoly`), the cyclic-bidiagonal evaluation matrix (`bidiagRootMatrix`), Claims
     5, 6, 7, and 8, non-niceness of node polynomials for $p > (d + 1)!$, and the unperturbed
     Lagrange polynomial system (`exists_lagrange_polynomials`).
3. **Nice polynomial systems over $\mathbb{F}_p[t]$**
   (`Papers/arxiv-2506.18113/Polynomials.lean`):
   - Theorem 4 (`exists_nice_polynomials`): for every $d \ge 2$ and prime
     $p \equiv 1 \pmod 4$ with $p > (d + 1)!$, existence of linearly independent polynomials
     $f_1, \dots, f_d, g, h \in \mathbb{F}_p[t]$ of degrees $(d, \dots, d, d - 1, d + 1)$
     satisfying $f_1^2 + \dots + f_d^2 = g h$ with $f_1, \dots, f_d, h$ nice, together with the
     $d = 2$, $g(0) = 0$ obstruction (`not_exists_nice_polynomials_two_eval_zero`).
4. **Primes in arithmetic progressions and prime gap asymptotics**
   (`Papers/arxiv-2506.18113/PrimeProgression.lean`):
   - Prime counting in arithmetic progressions (`primeCountingMod`, bridged to
     `Nat.primeCountingMod`), the Prime Number Theorem for coprime arithmetic progressions with
     de la Vallée Poussin error term (`exists_abs_const_primeCountingMod_sub_logIntegral_isBigO`,
     `exists_const_primeCountingMod_sub_logIntegral_isBigO`), the $(2, 4)$ non-coprime sharpness
     counterexample (`not_primeCountingMod_sub_logIntegral_isBigO_two_four`), and Corollary
     10 (`exists_const_nextPrimeModFourOne_sub_isBigO`,
     `nextPrimeModFourOne_sub_isLittleO`) for the least prime $p \ge n$ with $p \equiv 1 \pmod 4$.
5. **Parametric rational curves and main grid lower bounds**
   (`Papers/arxiv-2506.18113/MainResults.lean`):
   - Parametric rational curves $\gamma$ (`rationalCurveImage`) and $\widetilde{\gamma}$
     (`restrictedCurveImage`), modular hyperplane/sphere intersection bounds, the at-most-one
     self-intersection bound (`card_le_card_image_rationalCurvePoint_add_one`), and Vieta
     hyperplane avoidance (`avoidsModHyperplane_restrictedCurveImage`).
   - Theorem 2 (`max_zero_sub_exSphere_isLittleO`,
     `exists_isLittleO_sub_le_exSphere`, `eventually_one_sub_mul_le_exSphere`):
     $\mathrm{ex}_{\mathrm{sphere}}([n]^d; d+2) \ge n - o(n)$ for every $d \ge 2$.
   - Theorem 3 (`max_zero_div_sub_exPlaneSphere_isLittleO`,
     `exists_isLittleO_div_sub_le_exPlaneSphere`, `eventually_inv_sub_mul_le_exPlaneSphere`):
     $\mathrm{ex}([n]^d; (d+1)_{\mathrm{plane}}, (d+2)_{\mathrm{sphere}}) \ge \frac{n}{d+1} - o(n)$
     for every $d \ge 2$.
   - Concrete intended-domain witnesses at $(d, p) = (2, 13)$ and $(3, 29)$ and small-grid
     benchmarks (`exSphere 2 2 4 = 3`, `gridDiamond`).

## Module Map

- `Papers/arxiv-2506.18113.lean`: top-level umbrella module re-exporting all modules below.
- `Papers/arxiv-2506.18113/Defs.lean`: Euclidean lattice cube, hyperplanes, spheres, extremal
  functions, slice upper bounds, and modular translation reduction.
- `Papers/arxiv-2506.18113/LagrangeSystem.lean`: nice polynomials, Lagrange interpolation Claims
  5–8, cyclic-bidiagonal matrix, and `exists_lagrange_polynomials`.
- `Papers/arxiv-2506.18113/Polynomials.lean`: $d = 2$, $g(0) = 0$ perturbation obstruction and
  Theorem 4 (`exists_nice_polynomials`).
- `Papers/arxiv-2506.18113/PrimeProgression.lean`: Prime Number Theorem in arithmetic progressions
  and prime gap bounds (Corollary 10).
- `Papers/arxiv-2506.18113/MainResults.lean`: rational curves $\gamma$ and $\widetilde{\gamma}$,
  Theorems 2 and 3, and intended-domain benchmarks.
- `## Formalization Notes`: formalization notes and statement discrepancies with
  compiling counterexamples.
