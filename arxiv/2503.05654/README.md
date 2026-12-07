# Formalization of `arXiv:2503.05654v1` — *p-adic Delsarte-Goethals-Seidel-Kabatianskii-Levenshtein-Pfender Bound*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of K. Mahesh Krishna's paper
*p-adic Delsarte-Goethals-Seidel-Kabatianskii-Levenshtein-Pfender Bound* (`arXiv:2503.05654v1`).

## Formalization Notes

Source: `CODES.tex`
(K. Mahesh Krishna, *p-adic Delsarte-Goethals-Seidel-Kabatianskii-Levenshtein-Pfender Bound*,
[`arXiv:2503.05654v1`](https://arxiv.org/abs/2503.05654), 2025).

All main theorems and corollaries of `arXiv:2503.05654v1` (Theorem 1.2, Theorem 1.3, Theorem 2.4,
Corollary 2.5, and Theorem 2.6) hold under standard mathematical conventions for nonempty finite
codes ($\mathbb{N} = \{1, 2, \dots\}$, and $n \ge 2$ for Gegenbauer polynomials) and depend only
on standard Lean axioms. Below we record minor display and boundary-domain notes together with
formalization notes on tacit index bounds, each backed by compiling Lean 4 checks on canonical
carriers.

---

### 1. Unit-Norm Domain Restriction in the Euclidean Polarization Display (Section 1, line 100)

1. **Source location**: `arXiv:2503.05654v1`, `CODES.tex`, Section 1,
   unnumbered display on line 100:
   $$\langle \tau, \omega \rangle = \frac{2 - \|\tau - \omega\|^2}{2}, \quad \forall \tau, \omega \in \mathbb{R}^d.$$
2. **Mathematical explanation**:
   Because $\|\tau - \omega\|^2 = \|\tau\|^2 + \|\omega\|^2 - 2\langle \tau, \omega \rangle$, the
   general Euclidean polarization identity is
   $\langle \tau, \omega \rangle = \frac{\|\tau\|^2 + \|\omega\|^2 - \|\tau - \omega\|^2}{2}$, which
   simplifies to $\frac{2 - \|\tau - \omega\|^2}{2}$ precisely when $\|\tau\|^2 + \|\omega\|^2 = 2$
   (in particular, on the unit sphere $S^{d-1} \subset \mathbb{R}^d$). Quantifying over all
   $\tau, \omega \in \mathbb{R}^d$ fails off the sphere: for $\tau = \omega = 0 \in \mathbb{R}^1$
   one has $\langle 0, 0 \rangle = 0 \ne 1 = (2 - 0)/2$, and for the nonzero vector
   $\tau = \omega = 2 e_0 \in \mathbb{R}^d$ ($d \ge 1$) one has $\langle \tau, \tau \rangle = 4 \ne 1$.
   The subsequent rewrite of Eq. (1) on line 104 applies the identity only to unit codewords
   $\tau_j, \tau_k$ of a $(d, n, \theta)$-spherical code, so the equivalence between Eq. (1) and
   the unnumbered chordal-distance display on line 104 is unaffected.
3. **Compiled Lean witnesses and amended identity** ([`EuclideanCodes.lean`](Papers/arxiv_2503_05654/EuclideanCodes.lean), [`Witnesses.lean`](Papers/arxiv_2503_05654/Witnesses.lean)):
   - Disproofs of unrestricted quantification:
     `Papers.arxiv_2503_05654.not_forall_euclidean_inner_eq_two_sub_norm_sub_sq_div_two` ($d = 1$ at
     $\tau = \omega = 0$) and
     `Papers.arxiv_2503_05654.not_forall_inner_eq_two_sub_norm_sub_sq_div_two` (all $d \ge 1$ at
     $\tau = \omega = 2 e_0$).
   - Unit-sphere identity and spherical-code equivalence:
     `Papers.arxiv_2503_05654.euclidean_inner_eq_two_sub_norm_sub_sq_div_two` and
     `Papers.arxiv_2503_05654.isSphericalCode_euclidean_iff_norm_sub`.

---

### 2. Angle Domain $\theta \in (0, 2\pi)$ for Boundedness in Problem 1.1 (Section 1, lines 94 and 107–109)

1. **Source location**: `arXiv:2503.05654v1`, `CODES.tex`, Section 1, line 94 and Problem 1.1
   (lines 107–109).
2. **Mathematical explanation**:
   Line 94 introduces $(d, n, \theta)$-spherical codes for $\theta \in [0, 2\pi)$, and Problem 1.1
   asks for the maximum $n$ such that a $(d, n, \theta)$-spherical code exists in $\mathbb{R}^d$.
   At the endpoint $\theta = 0$, one has $\cos 0 = 1$, so the inner-product condition
   $\langle \tau_j, \tau_k \rangle \le 1$ holds automatically for every pair of unit vectors; hence
   for $d \ge 1$ the admissible cardinalities $n$ are unbounded (and for $d \ge 2$ there exist
   injective $(d, n, 0)$-spherical codes of every finite cardinality $n$). Restricting to the open
   interval $\theta \in (0, 2\pi)$ ensures $\cos \theta < 1$, so compactness of $S^{d-1}$ yields a
   finite maximum attained by an optimal code.
3. **Compiled Lean theorems** ([`EuclideanCodes.lean`](Papers/arxiv_2503_05654/EuclideanCodes.lean)):
   - Attainment and maximality on $(0, 2\pi)$:
     `Papers.arxiv_2503_05654.exists_isSphericalCode_sphericalCodeMax_and_forall_le`.
   - Exact boundedness characterization on $[0, 2\pi)$ and $\theta = 0$ injective witness:
     `Papers.arxiv_2503_05654.bddAbove_admitsSphericalCode_iff_ne_zero` and
     `Papers.arxiv_2503_05654.exists_injective_isSphericalCode_zero`.

---

### 3. Parameter Bound `n ≥ 2` and Ambient-Dimension Indexing for Gegenbauer Polynomials (Section 1, lines 113–136)

1. **Source location**: `arXiv:2503.05654v1`, `CODES.tex`, Section 1,
   lines 113–123 and Theorem 1.2 (lines 124–142).
2. **Mathematical explanation**:
   Lines 113–123 fix $n \in \mathbb{N}$ and define $G_0^{(n)}(r) = 1$, $G_1^{(n)}(r) = r$, and for
   $k \ge 2$,
   $$G_k^{(n)}(r) = \frac{(2k + n - 4) r G_{k-1}^{(n)}(r) - (k - 1) G_{k-2}^{(n)}(r)}{k + n - 3}, \qquad \rho(r) = (1 - r^2)^{(n - 3)/2}.$$
   At $n = 1$ and $k = 2$, the denominator $k + n - 3$ vanishes ($2 + 1 - 3 = 0$) while at $r = 0$
   the numerator equals $-G_0^{(1)}(0) = -1 \ne 0$, so no real-valued function $G_2^{(1)}$ satisfies
   the cleared-denominator recurrence; moreover, at $n = 1$ the weight
   $\rho(r) = (1 - r^2)^{-1}$ diverges non-integrably at $r = \pm 1$. Thus the Gegenbauer family and
   its $[-1, 1]$ weight orthogonality require $n \ge 2$.

   In addition, Theorem 1.2 (lines 125 and 131) uses the same symbol $n$ for both the cardinality
   of the spherical code $\{\tau_j\}_{j=1}^n \subset \mathbb{R}^d$ and the superscript of
   $G_k^{(n)}$ (whereas the cited Delsarte–Goethals–Seidel bound indexes Gegenbauer polynomials by
   the ambient Euclidean dimension $d \ge 2$). Remarkably, for every $n \ge 2$ the literal
   statement with $G_k^{(n)}$ is also mathematically true for all $d \in \mathbb{N}$, because
   $\mathrm{span}_{\mathbb{R}}\{\tau_1, \dots, \tau_n\}$ has dimension at most $n$ and therefore
   embeds linearly and isometrically into $\mathbb{R}^n$, where Schoenberg positivity holds for
   $G_k^{(n)}$. Both the ambient-dimension form ($d \ge 2$, all $n \in \mathbb{N}$) and the literal
   $G_k^{(n)}$ form ($n \ge 2$, all $d \in \mathbb{N}$) are formalized.
3. **Compiled Lean witnesses and theorems** ([`EuclideanCodes.lean`](Papers/arxiv_2503_05654/EuclideanCodes.lean), [`Witnesses.lean`](Papers/arxiv_2503_05654/Witnesses.lean)):
   - Parameter $n = 1$ boundary checks:
     `Papers.arxiv_2503_05654.sphericalGegenbauer_denom_eq_zero_at_one_two`,
     `Papers.arxiv_2503_05654.not_exists_gegenbauer_step_dim_one`,
     `Papers.arxiv_2503_05654.not_exists_recurrence_solution_sphericalGegenbauerPoly_dim_one_two`,
     `Papers.arxiv_2503_05654.not_intervalIntegrable_gegenbauerWeight_dim_one`, and
     `Papers.arxiv_2503_05654.not_intervalIntegrable_sphericalGegenbauerPoly_zero_one_dim_one`.
   - Orthogonality and Delsarte LP bounds:
     `Papers.arxiv_2503_05654.eval_sphericalGegenbauerPoly_rec_on_Icc_of_two_le`,
     `Papers.arxiv_2503_05654.integral_Icc_sphericalGegenbauerPoly_mul_eq_zero`,
     `Papers.arxiv_2503_05654.delsarte_goethals_seidel_bound_ambient` ($d \ge 2$), and
     `Papers.arxiv_2503_05654.delsarte_goethals_seidel_bound` ($n \ge 2$).

---

### 4. Typographical Composition Slip in the Proof of Theorem 2.4 (Section 2, line 234) and Nonempty-Code Convention

1. **Source location**: `arXiv:2503.05654v1`, `CODES.tex`, Section 2,
   proof of Theorem 2.4, line 234 (and Section 1, Theorem 1.3, line 155):
   $$\sum_{1 \le j, k \le n} \psi\bigl(\phi(|2 - 2\langle \tau_j, \tau_k \rangle|)\bigr) = \sum_{1 \le j, k \le n} \bigl(\phi(|2 - 2\langle \tau_j, \tau_k \rangle|) + c\bigr).$$
2. **Mathematical explanation**:
   On line 225, $\psi \colon [0, \infty) \to \mathbb{R}$ is defined by $\psi(r) = \phi(r) + c$.
   For distinct codewords $\tau_j \ne \tau_k$, hypothesis (ii) gives
   $\phi(|2 - 2\langle \tau_j, \tau_k \rangle|) \le -c < 0$, which lies outside the domain
   $[0, \infty)$ of $\psi$ (and even for real-extended $\phi$, composing $\psi \circ \phi$ yields
   $36 \ne 6$ on the tight $6$-point $3$-adic cross-polytope witness). The left-hand side of
   line 234 is a typographical slip for the uncomposed sum
   $\sum_{1 \le j, k \le n} \psi(|2 - 2\langle \tau_j, \tau_k \rangle|)$ already bounded on
   lines 227–230, so Theorem 2.4 itself holds cleanly.

   Finally, under Lean's convention $0 \in \mathbb{N}$, the quadratic inequality
   $c n^2 \le n(\phi(0) + c)$ (line 238) and the normalized corollary $n \le 1/c$ when
   $\phi(1) + c \le 1$ or $\phi(0) + c \le 1$ (lines 157, 222, 251, 268) hold for all
   $n \in \mathbb{N}$ including $n = 0$, whereas dividing by $n$ to obtain
   $n \le (\phi(1) + c)/c$ (Theorem 1.3) or $n \le (\phi(0) + c)/c$ (Theorem 2.4, Corollary 2.5,
   Theorem 2.6) and evaluating $\phi(0)$ on the discrete distance set of Theorem 2.6 use the
   standard nonempty-code convention $n \ge 1$ implicit in $\{\tau_j\}_{j=1}^n$.
3. **Compiled Lean witnesses and theorems** ([`EuclideanCodes.lean`](Papers/arxiv_2503_05654/EuclideanCodes.lean), [`PadicCodes.lean`](Papers/arxiv_2503_05654/PadicCodes.lean), [`Witnesses.lean`](Papers/arxiv_2503_05654/Witnesses.lean)):
   - Proof-display and $n = 0$ boundary checks:
     `Papers.arxiv_2503_05654.not_eq_comp_psi_phi_witness` and
     `Papers.arxiv_2503_05654.not_pfender_spherical_code_bound_zero`.
   - Theorem 1.3, Theorem 2.4, Corollary 2.5, and Theorem 2.6:
     `Papers.arxiv_2503_05654.pfender_spherical_code_bound`,
     `Papers.arxiv_2503_05654.pfender_spherical_code_bound_inv`,
     `Papers.arxiv_2503_05654.IsPadicSphericalCode.pfender_quad_bound`,
     `Papers.arxiv_2503_05654.IsPadicSphericalCode.pfender_bound`,
     `Papers.arxiv_2503_05654.IsPadicSphericalCode.pfender_bound_inv`,
     `Papers.arxiv_2503_05654.IsPadicSphericalCode.kissing_pfender_bound`,
     `Papers.arxiv_2503_05654.IsPadicSphericalCode.discrete_pfender_bound`, and
     `Papers.arxiv_2503_05654.IsGenPadicSphericalCode.pfender_bound`.

## Source & Attribution

- **Title**: *p-adic Delsarte-Goethals-Seidel-Kabatianskii-Levenshtein-Pfender Bound*
- **Author**: K. Mahesh Krishna (School of Mathematics and Natural Sciences, Chanakya University
  Global Campus, Bengaluru Rural District, Karnataka, India)
- **Copyright**: Copyright © 2025 K. Mahesh Krishna (retained by the author under the Creative
  Commons Attribution 4.0 International license)
- **Source**: [`arXiv:2503.05654v1`](https://arxiv.org/abs/2503.05654)
  (`https://arxiv.org/abs/2503.05654`; staged verbatim in
  `CODES.tex`;
  arXiv `math.NT`, 2025-02-22; no journal DOI supplied)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  canonical URL [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/),
  legal code [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)),
  the source work and this adapted formalization are provided "as-is" without warranties or
  representations of any kind.
- **Modifications / Adaptation & Non-Endorsement Notice**: The Lean 4 modules
  ([`Papers/arxiv_2503_05654.lean`](Papers/arxiv_2503_05654/) and `Papers/arxiv_2503_05654/*.lean`),
  and this `README.md` are an AI-generated formalization adapted from the
  source preprint (distributed under the Apache-2.0 license), translating every definition,
  example, theorem, corollary, and remark into Lean 4 and documenting minor display and boundary
  notes in `## Formalization Notes`. No endorsement by or affiliation with K. Mahesh Krishna is
  implied.

---

## Scope

- **Scope**: Formalizes all compiled definitions, examples, inline inequalities, theorems,
  corollaries, and remarks in `arXiv:2503.05654v1`
  (`CODES.tex`):
  - **Section 1 (Introduction)**: Euclidean $(d, n, \theta)$-spherical codes in $\mathbb{R}^d$,
    unit-sphere polarization and chordal-distance reformulation, extremal spherical code sizes and
    Newton–Gregory kissing numbers (including exact proofs of $K(1) = 2$ and $K(2) = 6$),
    normalized Gegenbauer polynomials and their $[-1, 1]$ weight orthogonality, the
    Delsarte–Goethals–Seidel–Kabatianskii–Levenshtein linear programming bound (proved via
    Schoenberg positivity both for ambient dimension $d \ge 2$ and for the literal $G_k^{(n)}$
    superscript $n \ge 2$), and Pfender's Euclidean upper bound.
  - **Section 2 ($p$-adic Spherical Codes)**: non-Archimedean ($p$-adic) Hilbert spaces over
    complete ultrametric normed fields, Kalisch's coordinate space $\mathbb{Q}_p^d$ under the
    supremum norm and dot-product pairing (as well as infinite-dimensional $c_0(I, \mathbb{K})$),
    $p$-adic $(d, n, \theta)$-spherical codes and the $p$-adic kissing number problem (including
    compactness boundedness on $\mathbb{Q}_p^d$), the chordal norm separation bound Eq. (3) and
    concrete counterexamples showing Eq. (3) does not imply Eq. (2), relaxed norm-distance and
    diagonal variants, the $p$-adic Pfender spherical codes bound (Theorem 2.4), the $p$-adic
    kissing number bound (Corollary 2.5), the discrete-domain Pfender generalization (Theorem 2.6),
    and extension to arbitrary $p$-adic Hilbert spaces, accompanied by sharp $2d$-point odd-prime
    cross-polytope kissing configurations attaining $(2d : \mathbb{R}) = 1/c$.
- **Shared mathematical foundations**:
  - [`PaperLib/Geometry/Sphere/SphericalCode.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Sphere/SphericalCode.lean):
    general real-inner-product spherical codes, extremal code sizes and kissing numbers, Gegenbauer
    orthogonality, Pfender's bound, the Delsarte LP bound, and Euclidean cross-polytope tightness.
  - [`PaperLib/Analysis/NormedSpace/PadicHilbert.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/NormedSpace/PadicHilbert.lean):
    Kalisch–Diagana non-Archimedean inner products and $p$-adic Hilbert spaces, continuous Riesz
    representation, finite-dimensional $\mathbb{K}^d$ / $\mathbb{Q}_p^d$ and infinite-dimensional
    $c_0(I, \mathbb{K})$ / $c_0(\mathbb{N}, \mathbb{Q}_p)$ models, and Archimedean / isotropic
    benchmarks.

## Module Architecture

| Module | Lines | Mathematical Role |
|:--- | ---: |:--- |
| [`PaperLib/Geometry/Sphere/SphericalCode.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Sphere/SphericalCode.lean) | 745 | Reusable spherical codes, Gegenbauer weight orthogonality, Pfender and Delsarte LP bounds, cross-polytope sharpness |
| [`PaperLib/Analysis/NormedSpace/PadicHilbert.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/NormedSpace/PadicHilbert.lean) | 909 | Reusable non-Archimedean inner products, $p$-adic Hilbert spaces, Kalisch $\mathbb{Q}_p^d$ and $c_0(I, \mathbb{K})$ models |
| [`EuclideanCodes.lean`](Papers/arxiv_2503_05654/EuclideanCodes.lean) | 665 | Section 1: Euclidean $(d, n, \theta)$-spherical codes, $K(1)=2$, $K(2)=6$, Gegenbauer orthogonality, Theorem 1.2, Theorem 1.3 |
| [`PadicCodes.lean`](Papers/arxiv_2503_05654/PadicCodes.lean) | 1,468 | Section 2: $p$-adic spherical codes in $\mathbb{Q}_p^d$ and general $p$-adic Hilbert spaces, Eq. (3), Theorem 2.4, Corollary 2.5, Theorem 2.6 |
| [`Witnesses.lean`](Papers/arxiv_2503_05654/Witnesses.lean) | 826 | Odd-prime $2d$-point cross-polytope kissing codes, tight Pfender saturation, $c_0(\mathbb{N}, \mathbb{Q}_p)$ codes, Eq. (3) vs. Eq. (2) separation, display benchmarks |
| [`../arxiv_2503_05654.lean`](Papers/arxiv_2503_05654/) | 127 | Top-level umbrella module `Papers.arxiv_2503_05654` |

## Source Correspondence

All line numbers refer to `CODES.tex` (`arXiv:2503.05654v1`).

| Source Item (`CODES.tex`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| $(d, n, \theta)$-spherical code Eq. (1), polarization (line 100), and chordal rewrite (unnumbered display, line 104) | `InnerProductGeometry.IsSphericalCode`, `Papers.arxiv_2503_05654.euclidean_inner_eq_two_sub_norm_sub_sq_div_two`, `Papers.arxiv_2503_05654.isSphericalCode_euclidean_iff_norm_sub` | `SphericalCode`, `EuclideanCodes` |
| Problem 1.1 & kissing numbers $K(1)=2, K(2)=6$ (lines 107–111) | `InnerProductGeometry.sphericalCodeMax`, `InnerProductGeometry.kissingNumber`, `Papers.arxiv_2503_05654.exists_isSphericalCode_sphericalCodeMax_and_forall_le`, `Papers.arxiv_2503_05654.kissingNumber_dim_one`, `Papers.arxiv_2503_05654.kissingNumber_two` | `SphericalCode`, `EuclideanCodes` |
| Gegenbauer polynomials $G_k^{(n)}$ & $[-1, 1]$ weight orthogonality (lines 113–123) | `Polynomial.sphericalGegenbauerPoly`, `Papers.arxiv_2503_05654.eval_sphericalGegenbauerPoly_zero_on_Icc`, `Papers.arxiv_2503_05654.eval_sphericalGegenbauerPoly_one_on_Icc`, `Papers.arxiv_2503_05654.eval_sphericalGegenbauerPoly_rec_on_Icc_of_two_le`, `Papers.arxiv_2503_05654.integral_Icc_sphericalGegenbauerPoly_mul_eq_zero` | `SphericalCode`, `EuclideanCodes` |
| **Theorem 1.2** (Delsarte LP bound, lines 124–142) | `Papers.arxiv_2503_05654.delsarte_goethals_seidel_bound_ambient` ($d \ge 2$), `Papers.arxiv_2503_05654.delsarte_goethals_seidel_bound` ($n \ge 2$), `Papers.arxiv_2503_05654.sphericalCodeMax_le_of_delsarte_ambient` | `EuclideanCodes` |
| **Theorem 1.3** (Euclidean Pfender bound, lines 144–158) | `Papers.arxiv_2503_05654.pfender_spherical_code_bound`, `Papers.arxiv_2503_05654.pfender_spherical_code_bound_inv`, `Papers.arxiv_2503_05654.pfender_spherical_code_bound_real`, `Papers.arxiv_2503_05654.pfender_spherical_code_bound_inv_real` | `EuclideanCodes` |
| **Definition 2.1** ($p$-adic Hilbert space, lines 168–176) | `NormedSpace.IsPadicInnerProduct`, `NormedSpace.IsPadicHilbertSpace`, `NormedSpace.PadicInnerProductSpace` | `PadicHilbert` |
| **Example 2.2** (Kalisch space $\mathbb{Q}_p^d$, lines 178–187) | `NormedSpace.piPadicInner`, `NormedSpace.norm_pi_fin_eq_sup'`, `NormedSpace.isPadicInnerProduct_padicPi`, `NormedSpace.isPadicHilbertSpace_padicPi` | `PadicHilbert` |
| **Definition 2.3** (Eq. (2), $p$-adic spherical codes & kissing problem, lines 189–200) | `Papers.arxiv_2503_05654.IsPadicSphericalCode`, `Papers.arxiv_2503_05654.IsGenPadicSphericalCode`, `Papers.arxiv_2503_05654.padicSphericalCodeMax`, `Papers.arxiv_2503_05654.padicKissingNumber`, `Papers.arxiv_2503_05654.bddAbove_admitsPadicSphericalCode_of_cos_lt_one` | `PadicCodes` |
| Chordal separation Eq. (3), non-implication Eq. (3) $\not\Rightarrow$ Eq. (2), & relaxed variants (lines 201–210) | `Papers.arxiv_2503_05654.IsPadicSphericalCode.sqrt_two_mul_one_sub_cos_le_norm_sub`, `Papers.arxiv_2503_05654.IsNormPadicSphericalCode`, `Papers.arxiv_2503_05654.IsDiagPadicSphericalCode`, `Papers.arxiv_2503_05654.IsUnitNormPadicSphericalCode`, `Papers.arxiv_2503_05654.exists_isNormPadicSphericalCode_not_isPadicSphericalCode`, `Papers.arxiv_2503_05654.exists_padic_norm_sep_not_inner_sep_five` | `PadicCodes`, `Witnesses` |
| **Theorem 2.4** ($p$-adic Pfender bound, lines 212–240) | `Papers.arxiv_2503_05654.IsPadicSphericalCode.pfender_quad_bound`, `Papers.arxiv_2503_05654.IsPadicSphericalCode.pfender_bound`, `Papers.arxiv_2503_05654.IsPadicSphericalCode.pfender_bound_inv`, `Papers.arxiv_2503_05654.IsGenPadicSphericalCode.pfender_bound` | `PadicCodes` |
| **Corollary 2.5** ($p$-adic kissing number bound at $\theta = \pi/3$, lines 241–252) | `Papers.arxiv_2503_05654.IsPadicSphericalCode.kissing_pfender_bound`, `Papers.arxiv_2503_05654.IsPadicSphericalCode.kissing_pfender_bound_inv`, `Papers.arxiv_2503_05654.padicKissingNumber_le_pfender`, `Papers.arxiv_2503_05654.padicCrossPolytope_pfender_tight` | `PadicCodes`, `Witnesses` |
| **Theorem 2.6** & general $p$-adic Hilbert space remark (lines 254–270) | `Papers.arxiv_2503_05654.padicCodeDistSet`, `Papers.arxiv_2503_05654.padicCodeOffDiagDistSet`, `Papers.arxiv_2503_05654.IsPadicSphericalCode.discrete_pfender_bound`, `Papers.arxiv_2503_05654.IsPadicSphericalCode.discrete_pfender_bound_inv`, `Papers.arxiv_2503_05654.IsGenPadicSphericalCode.discrete_pfender_bound`, `Papers.arxiv_2503_05654.c0BasisCode_kissing_code` | `PadicCodes`, `Witnesses` |

## Verification

Run from the repository root:

```bash
lake build --no-ansi -q PaperLib.Geometry.Sphere.SphericalCode PaperLib.Analysis.NormedSpace.PadicHilbert Papers.arxiv_2503_05654
lake exe runLinter --no-build PaperLib.Geometry.Sphere.SphericalCode PaperLib.Analysis.NormedSpace.PadicHilbert Papers.arxiv_2503_05654
lake exe module-system PaperLib Papers
lake exe axioms --module PaperLib.Geometry.Sphere.SphericalCode
lake exe axioms --module PaperLib.Analysis.NormedSpace.PadicHilbert
lake exe axioms --module Papers.arxiv_2503_05654
```
