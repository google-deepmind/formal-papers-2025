# Formalization of `arXiv:2507.18414v1`: Real Non-Attractive Fixed Point Conjecture for Complex Harmonic Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of Mohd. Vaseem's paper *Real
non-attractive fixed point conjecture for complex harmonic functions* (`arXiv:2507.18414v1`).

## Formalization Notes

Statement discrepancies and formalization notes observed in
`RNFP.tex`
(Mohd. Vaseem, *Real non-attractive fixed point conjecture for complex harmonic functions*,
[`arXiv:2507.18414v1`](https://arxiv.org/abs/2507.18414)) are documented below with exact source
locations, mathematical explanations, compiling Lean 4 counterexamples on genuine rational and
polynomial harmonic carriers, and the corresponding amended theorems.

*(Numbering note: in compiled `amsart` numbering, the five theorem environments in `RNFP.tex` are
Theorem 1 on line 144, Theorem 2 on line 162, Theorem 3 on line 222, Theorem 4 on line 290, and
Theorem 5 on line 350; the source reuses the internal label of Theorem 2 on Theorem 3, so all
references below use compiled theorem numbers.)*

---

### 1. Typographical Evaluation Point in Lemma 4 (`RNFP.tex`, Section 1, line 139)

1. **Source location**: `arXiv:2507.18414v1`, `RNFP.tex`, Section 1,
   Lemma 4 (lines 137–140), line 139.
2. **Explanation**:
   For conformally conjugate rational functions $S = g \circ R \circ g^{-1}$ and a fixed point
   $\hat{z}$ of $R$, line 139 notes that $g(\hat{z})$ is a fixed point of $S$ and writes
   $\imath(R, \hat{z}) = \imath(S, \hat{z})$ instead of $\imath(R, \hat{z}) = \imath(S, g(\hat{z}))$.
   When $g(\hat{z}) \neq \hat{z}$ and $\hat{z}$ is not fixed by $S$ (for instance $R(z) = z^2$,
   $g(z) = z + 1$, $S(z) = (z - 1)^2 + 1$, and $\hat{z} = 0$), $\imath(R, 0) = 1$ whereas
   $\imath(S, 0) = 0 \neq 1$, while at the shifted fixed point $g(0) = 1$ one has
   $\imath(S, 1) = 1 = \imath(R, 0)$.
3. **Compiling Lean counterexample** ([`Examples.lean`](Papers/arxiv_2507_18414/Examples.lean)):
   - `Papers.arxiv_2507_18414.mobiusConjugate_residueFixedPtIndex_same_point_counterexample`
4. **Amended theorems**
   ([`PaperLib/Dynamics/RationalParameterTeichmuller/ResidueIndex.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/RationalParameterTeichmuller/ResidueIndex.lean)):
   - `Dynamics.RatMap.residueFixedPtIndex_gl_smul`
   - `Dynamics.RatMap.residueFixedPtIndex_smul`
   - `Dynamics.IsMobiusConjugate.exists_pgl_residueFixedPtIndex_eq`

---

### 2. Conjugation of Right-Component Induced $\mathfrak{h}$-Fixed Points (`RNFP.tex`, Section 1, line 176)

1. **Source location**: `arXiv:2507.18414v1`, `RNFP.tex`, Section 1,
   paragraph following Definition 5, line 176.
2. **Explanation**:
   In the discussion of induced $\mathfrak{h}$-fixed points ($\zeta = \mu + \overline{\omega}$ with
   $h(\mu) = \mu$ and $g(\omega) = \omega$), line 176 states that if $h(0) = 0$ then each fixed
   point $\omega$ of $g$ is an $\mathfrak{h}$-fixed point of $f = h + \overline{g}$. Setting
   $\mu = 0$ yields $\zeta = 0 + \overline{\omega} = \overline{\omega}$, which differs from $\omega$
   whenever $\omega \notin \mathbb{R}$. For the degree-$2$ polynomials $h(z) = z^2$ ($h(0) = 0$) and
   $g(z) = iz + z^2$ (Example 1 of the paper), $\omega = 1 - i$ is a fixed point of $g$, and the
   set of induced $\mathfrak{h}$-fixed points of $h + \overline{g}$ is $\{0, 1, 1 + i, 2\}$, which
   contains $\overline{\omega} = 1 + i$ rather than $\omega = 1 - i$.
3. **Compiling Lean counterexample** ([`Examples.lean`](Papers/arxiv_2507_18414/Examples.lean)):
   - `Papers.arxiv_2507_18414.not_isInducedHFixedPt_self_of_map_zero_counterexample`
4. **Amended theorem** ([`Defs.lean`](Papers/arxiv_2507_18414/Defs.lean)):
   - `Papers.arxiv_2507_18414.isInducedHFixedPt_conj_of_isFixedPt_right_of_map_zero`

---

### 3. Co-Analytic Multiplier Point and Infinite $\mathfrak{h}$-Fixed Points in Theorems 3 and 4 (`RNFP.tex`, Section 1, lines 222–266 and 290–298)

1. **Source location**: `arXiv:2507.18414v1`, `RNFP.tex`, Section 1,
   Theorem 3 (lines 222–227) with proof (lines 261, 265) and Theorem 4 (lines 290–292).
2. **Explanation**:
   - **Co-analytic multiplier evaluation point**: Although the Abstract (line 36) and the multiplier
     remark (line 190) define the multipliers of $f = h + \overline{g}$ at $\zeta = \mu +
     \overline{\omega}$ as $\lambda = \partial_z h(\mu)$ and $\theta = \partial_z g(\omega)$,
     Theorem 3 (line 225), its proof (lines 261, 265), and Theorem 4 (line 291) write
     $\mathrm{Re}(\theta = \partial_z g(\mu)) \ge 1$ (evaluating $g'$ at $\mu$ instead of $\omega$).
     For $h(z) = z^2$ and $g(z) = (z - 2)^2 + 2 = z^2 - 4z + 6$ ($\deg h = \deg g = 2$), the unique
     fixed point $\mu$ of $h$ with $\mathrm{Re}(h'(\mu)) \ge 1$ is $\mu = 1$ ($h'(1) = 2$), at which
     $g'(1) = -2 < 1$, whereas at the fixed point $\omega = 3$ of $g$ one has $g'(\omega) = 2 \ge 1$.
   - **Extended ($\mathbb{P}^1(\mathbb{C})$) vs. affine ($\mathbb{C}$) fixed points in Theorem 3**:
     The proof of Theorem 3 applies the Rational Fixed-Point Theorem on the Riemann sphere
     $\widehat{\mathbb{C}}$ to obtain fixed points $\mu$ of $h$ and $\omega$ of $g$ whose multipliers
     have real part at least $1$, and then writes $\zeta = \mu + \overline{\omega}$ in affine
     notation. For rational functions (unlike polynomials of degree $\ge 2$, whose fixed point at
     $\infty$ has multiplier $0 < 1$), the unique fixed point on $\widehat{\mathbb{C}}$ with
     multiplier real part at least $1$ can be $\infty$: for $h(z) = g(z) = \frac{z^2}{2z + 1}$
     (Möbius conjugate to $z^2$, of degree $2$ with finite super-attracting fixed points at $0$ and
     $-1$), every affine fixed point in $\mathbb{C}$ has multiplier $0 < 1$, and the unique fixed
     point with multiplier real part $\ge 1$ is $\infty$ (multiplier $2$), yielding the infinite
     $\mathfrak{h}$-fixed point $\infty + \overline{\infty}$ introduced on lines 181–186.
3. **Compiling Lean counterexamples** ([`Examples.lean`](Papers/arxiv_2507_18414/Examples.lean)):
   - `Papers.arxiv_2507_18414.not_exists_isInducedHFixedPair_same_point_hMultiplierRight`
   - `Papers.arxiv_2507_18414.allAffineSuperattractingRat_counterexample`
4. **Amended theorems** ([`HarmonicRNFP.lean`](Papers/arxiv_2507_18414/HarmonicRNFP.lean)):
   - `Papers.arxiv_2507_18414.exists_ne_superattracting_isExtendedHFixedPair_one_le_re` and
     `Papers.arxiv_2507_18414.exists_isExtendedHFixedPair_one_le_re_projMultiplier` (extended
     projective $\mathfrak{h}$-fixed pair with $\mathrm{Re}(\lambda(h, \mu)) \ge 1$ and
     $\mathrm{Re}(\lambda(g, \omega)) \ge 1$ for all rational harmonic maps of degrees $\ge 2$ with
     super-attracting fixed points).
   - `Papers.arxiv_2507_18414.exists_finite_inducedHFixed_one_le_re` and
     `Papers.arxiv_2507_18414.exists_finite_inducedHFixed_one_le_re_of_infty_notMem` (finite
     affine induced $\mathfrak{h}$-fixed point whenever $\infty$ is not a fixed point with
     multiplier real part $\ge 1$).
   - `Papers.arxiv_2507_18414.exists_isInducedHFixedPair_one_le_re_hMultiplier` and
     `Papers.arxiv_2507_18414.exists_isFiniteHFixedPt_one_le_re_hMultiplier` (unconditional finite
     induced $\mathfrak{h}$-fixed point for all polynomial harmonic maps of degrees $\ge 2$).

---

### 4. Induced vs. Unrestricted $\mathfrak{h}$-Fixed Points, Cardinalities, and Real Parameter Domain in Theorem 5 (`RNFP.tex`, Section 1.1, lines 350–368)

1. **Source location**: `arXiv:2507.18414v1`, `RNFP.tex`, Section 1.1,
   Theorem 5 (lines 350–353) and proof (lines 354–368).
2. **Explanation**:
   For the quadratic harmonic family $P_c(z) = f_c(z) + \overline{f_c(z)}$ with $f_c(z) = z^2 + c$,
   Theorem 5 states that if $c = \frac{1}{4}$ then $P_c$ has a single $\mathfrak{h}$-fixed point with
   multipliers $1$, if $c \neq \frac{1}{4}$ then $P_c$ has two simple $\mathfrak{h}$-fixed points,
   and every $\mathfrak{h}$-fixed point of $P_c$ has multipliers with real part $1$ if and only if
   $c \ge \frac{1}{4}$. Three refinements are needed to match the proof (lines 355–367), which solves
   the single-component fixed-point equation $f_c(z) = z$:
   - **Unrestricted vs. induced $\mathfrak{h}$-fixed points**: Under the general equation
     $\mu + \overline{\omega} = f_c(\mu) + \overline{f_c(\omega)}$ (Definition 5, line 170), at
     $c = \frac{1}{4}$ the relation $(\mu - \frac{1}{2})^2 + (\overline{\omega} - \frac{1}{2})^2 = 0$
     is satisfied along $\overline{\omega} - \frac{1}{2} = i(\mu - \frac{1}{2})$, realizing every
     $\zeta \in \mathbb{C}$ as a finite $\mathfrak{h}$-fixed point and giving e.g.
     $(\mu, \omega) = (\frac{3}{2}, \frac{1}{2} - i)$ with $\mathrm{Re}(f_{1/4}'(\mu)) = 3 \neq 1$.
     Similarly, at $c = \frac{7}{4} > \frac{1}{4}$, $(\mu, \omega) = (\frac{3}{2}, \frac{1}{2} - 2i)$
     satisfies $\mu + \overline{\omega} = f_{7/4}(\mu) + \overline{f_{7/4}(\omega)}$ with
     $\mathrm{Re}(f_{7/4}'(\mu)) = 3 \neq 1$.
   - **Cardinality for $c \neq \frac{1}{4}$**: Even among induced $\mathfrak{h}$-fixed points
     ($f_c(\mu) = \mu$ and $f_c(\omega) = \omega$), when $c \neq \frac{1}{4}$ the polynomial $f_c$
     has $2$ distinct fixed points $z_{1,2} = \frac{1 \pm w}{2}$ ($w^2 = 1 - 4c \neq 0$), yielding
     $4$ induced pairs $(\mu, \omega) \in \{z_1, z_2\}^2$. Their sums
     $\zeta = \mu + \overline{\omega} \in \{1 \pm \mathrm{Re}(w),\, 1 \pm i\,\mathrm{Im}(w)\}$ form
     a set of cardinality $3$ when $c \in \mathbb{R} \setminus \{\frac{1}{4}\}$ (e.g. $\{0, 1, 2\}$
     at $c = 0$, and $\{1, 1 + 2i, 1 - 2i\}$ at $c = \frac{5}{4}$) and cardinality $4$ when
     $c \in \mathbb{C} \setminus \mathbb{R}$ (e.g. at $c = i$), rather than $2$ (which counts the
     fixed points of $f_c$ itself, or the diagonal pairs $\mu = \omega$).
   - **Real parameter condition**: Over $c \in \mathbb{C}$, both multipliers $1 \pm w$ ($w^2 = 1 -
     4c$) have real part $1$ if and only if $\mathrm{Re}(w) = 0$, which holds if and only if
     $1 - 4c \in (-\infty, 0]$, i.e., $c \in \mathbb{R}$ and $c \ge \frac{1}{4}$.
3. **Compiling Lean counterexamples** ([`QuadraticFamily.lean`](Papers/arxiv_2507_18414/QuadraticFamily.lean)):
   - `Papers.arxiv_2507_18414.isFiniteHFixedPt_quadraticPoly_quarter_all`
   - `Papers.arxiv_2507_18414.isFiniteHFixedPair_quadraticPoly_quarter_counterexample`
   - `Papers.arxiv_2507_18414.isFiniteHFixedPair_quadraticPoly_seven_quarters_counterexample`
   - `Papers.arxiv_2507_18414.not_forall_isFiniteHFixedPair_re_hMultiplierLeft_eq_one`
   - `Papers.arxiv_2507_18414.setOf_isInducedHFixedPt_quadraticPoly_zero`,
     `Papers.arxiv_2507_18414.setOf_isInducedHFixedPt_quadraticPoly_five_quarters`,
     `Papers.arxiv_2507_18414.ncard_isInducedHFixedPt_quadraticPoly_I`, and
     `Papers.arxiv_2507_18414.ncard_isInducedHFixedPt_quadraticPoly_ne_two`
4. **Amended theorems** ([`QuadraticFamily.lean`](Papers/arxiv_2507_18414/QuadraticFamily.lean)):
   - `Papers.arxiv_2507_18414.setOf_isInducedHFixedPair_quadraticPoly_quarter`,
     `Papers.arxiv_2507_18414.setOf_isInducedHFixedPt_quadraticPoly_quarter`, and
     `Papers.arxiv_2507_18414.existsUnique_isInducedHFixedPt_quadraticPoly_iff`
   - `Papers.arxiv_2507_18414.ncard_isFixedPt_quadraticPoly_of_ne`,
     `Papers.arxiv_2507_18414.ncard_isInducedHFixedPair_quadraticPoly_of_ne`,
     `Papers.arxiv_2507_18414.ncard_isInducedHFixedPt_quadraticPoly_of_im_eq_zero`, and
     `Papers.arxiv_2507_18414.ncard_isInducedHFixedPt_quadraticPoly_of_im_ne_zero`
   - `Papers.arxiv_2507_18414.forall_isInducedHFixedPair_re_hMultiplier_eq_one_iff_of_ne`,
     `Papers.arxiv_2507_18414.forall_isInducedHFixedPair_re_hMultiplier_eq_one_iff`,
     `Papers.arxiv_2507_18414.forall_isInducedHFixedPair_re_hMultiplier_ofReal_eq_one_iff_of_ne`,
     and `Papers.arxiv_2507_18414.forall_isInducedHFixedPair_re_hMultiplier_ofReal_eq_one_iff`

---

### 5. Complex Finite $\mathfrak{h}$-Fixed Points of $f(z) = e^z + \overline{z^2}$ (`RNFP.tex`, Section 2, line 372)

1. **Source location**: `arXiv:2507.18414v1`, `RNFP.tex`, Section 2
   (*Problems*), line 372.
2. **Explanation**:
   Line 372 states: *"For $f(z) = e^z + \overline{z^2}$, no finite h-fixed points exist."* On the
   real line, $e^x > x$ for all $x \in \mathbb{R}$, so no real induced fixed-point pair exists. Over
   $\mathbb{C}$, however, finite $\mathfrak{h}$-fixed points exist under both definitions (and even
   satisfy the real non-attractive multiplier bound):
   - **Non-induced finite $\mathfrak{h}$-fixed point**: Taking $\mu = 0$ and
     $\omega = \frac{1 + i\sqrt{3}}{2}$ gives $e^0 + \overline{\omega^2} = 1 + (\overline{\omega} -
     1) = 0 + \overline{\omega}$, so $\zeta = \frac{1 - i\sqrt{3}}{2}$ is a finite $\mathfrak{h}$-fixed
     point with multipliers $h'(0) = 1$ and $g'(\omega) = 1 + i\sqrt{3}$ (both of real part $1$).
   - **Induced finite $\mathfrak{h}$-fixed point**: On $y \in [\frac{13\pi}{6}, \frac{5\pi}{2}]$, the
     Intermediate Value Theorem produces a solution $y_0$ to $y \cot y = \ln(y / \sin y)$, giving a
     complex fixed point $\mu_0 = y_0 \cot y_0 + i y_0$ of $e^z$ with $\mathrm{Re}(\mu_0) > 1$;
     pairing $\mu_0$ with $\omega_0 = 1$ ($1^2 = 1$, $g'(1) = 2 > 1$) yields an induced finite
     $\mathfrak{h}$-fixed point $\zeta = \mu_0 + 1$ whose multipliers both have real part strictly
     greater than $1$.
3. **Compiling Lean counterexamples and real-line contrast**
   ([`Transcendental.lean`](Papers/arxiv_2507_18414/Transcendental.lean)):
   - `Papers.arxiv_2507_18414.isFiniteHFixedPair_exp_sq_zero_omega`,
     `Papers.arxiv_2507_18414.isFiniteHFixedPt_exp_sq_conj_omega`,
     `Papers.arxiv_2507_18414.exists_isFiniteHFixedPt_exp_sq`, and
     `Papers.arxiv_2507_18414.re_hMultiplier_exp_sq_zero_omega`
   - `Papers.arxiv_2507_18414.exists_isFixedPt_exp_and_one_lt_re`,
     `Papers.arxiv_2507_18414.exists_isInducedHFixedPair_exp_sq_and_one_lt_re`, and
     `Papers.arxiv_2507_18414.exists_isInducedHFixedPt_exp_sq`
   - `Papers.arxiv_2507_18414.real_exp_ne_self` and
     `Papers.arxiv_2507_18414.not_exists_real_isInducedHFixedPair_exp_sq`

## Source & Attribution

- **Title**: *Real non-attractive fixed point conjecture for complex harmonic functions*
- **Author**: Mohd Vaseem (`Mohd. Vaseem`, Department of Mathematics, University of Delhi, India)
- **Copyright**: Copyright © 2025 Mohd Vaseem (retained under CC BY 4.0)
- **Source**: [`arXiv:2507.18414v1`](https://arxiv.org/abs/2507.18414)
  (`https://arxiv.org/abs/2507.18414`; staged verbatim in
  `RNFP.tex`;
  arXiv `math.CV`, 2025-07-24; no journal DOI supplied)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  canonical URL `https://creativecommons.org/licenses/by/4.0/`, legal code
  `https://creativecommons.org/licenses/by/4.0/legalcode`
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see `https://creativecommons.org/licenses/by/4.0/legalcode`).
- **Modifications / Adaptation & Non-Endorsement Notice**: The Lean 4 modules
  ([`Papers/arxiv_2507_18414.lean`](Papers/arxiv_2507_18414/) and
  `Papers/arxiv_2507_18414/*.lean`) and this `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint, translating the
  definitions, theorem statements, examples, and proofs into Lean 4 and documenting statement
  discrepancies and formalization notes in `## Formalization Notes`. No endorsement by or
  affiliation with the original author or copyright holder is implied.

## Scope

- **Scope**: Formalizes the compiled definitions, lemmas, theorems, remarks, and examples in
  `arXiv:2507.18414v1` (`RNFP.tex`), including:
  - projective fixed-point multiplicity, weakly repelling and super-attracting fixed points, the
    reciprocal-chart multiplier at $\infty$, the residue fixed-point index on
    $\mathbb{P}^1(\mathbb{C})$ (across simple and multiple fixed points), Möbius conjugacy
    invariance, Milnor's Rational Holomorphic Fixed-Point Formula (Theorem 1), and the
    Coelho–Kalantari and Kumar–Nayak real non-attractive fixed-point theorem for rational maps and
    polynomials (Theorem 2; Section 1, lines 46–164);
  - planar complex harmonic decompositions $f = h + \overline{g}$ bridged to `HarmonicOnNhd` and
    Wirtinger derivatives, finite, induced, and infinite $\mathfrak{h}$-fixed points, harmonic
    multipliers, the rational and polynomial harmonic real non-attractive fixed-point theorems
    (Theorem 3 and Theorem 4), the real-part and imaginary-part multiplier balance remarks,
    and all five explicit polynomial and rational examples (Section 1, lines 165–340; Note: the
    caption-only plot files `f11.png`, `f22`, and `f33.png` are non-theorem illustrations);
  - quadratic conformal conjugacy to `Complex.quadraticPoly c` ($z^2 + c$), the repaired
    classification of induced $\mathfrak{h}$-fixed points and real-part-$1$ multipliers for
    $P_c(z) = z^2 + c + \overline{z^2 + c}$ (Theorem 5, Section 1.1, lines 342–368), and the
    analysis of finite and induced $\mathfrak{h}$-fixed points for the transcendental harmonic map
    $f(z) = e^z + \overline{z^2}$ (Section 2, lines 369–374).
- **Shared library foundations**: General projective rational fixed-point multiplicity, residue
  fixed-point index, and rational/polynomial non-attractive fixed-point theorems live in
  [`PaperLib/Dynamics/RationalParameterTeichmuller/FixedPointMultiplicity.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/RationalParameterTeichmuller/FixedPointMultiplicity.lean)
  and
  [`PaperLib/Dynamics/RationalParameterTeichmuller/ResidueIndex.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/RationalParameterTeichmuller/ResidueIndex.lean),
  building on
  [`PaperLib/Dynamics/RationalParameterTeichmuller/ProjectiveMultiplier.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/RationalParameterTeichmuller/ProjectiveMultiplier.lean),
  [`PaperLib/Dynamics/LocalHolomorphicDynamics/HolomorphicIndex.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/LocalHolomorphicDynamics/HolomorphicIndex.lean),
  [`PaperLib/Dynamics/Complex/MandelbrotSet.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/Complex/MandelbrotSet.lean),
  and [`PaperLib/Analysis/HarmonicMapping/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/HarmonicMapping/Basic.lean).
- **Source discrepancies**: Statement discrepancies in `arXiv:2507.18414v1` (Lemma 4 unshifted
  evaluation point, right-component conjugation at $h(0) = 0$, co-analytic multiplier argument
  $\partial_z g(\omega)$ vs. $\partial_z g(\mu)$ and extended $\mathbb{P}^1(\mathbb{C})$ fixed
  points in Theorem 3, induced vs. unrestricted $\mathfrak{h}$-fixed points and cardinalities in
  Theorem 5, and complex finite $\mathfrak{h}$-fixed points of $e^z + \overline{z^2}$ in Section 2)
  are verified via compiling counterexamples and repaired cleanly; see `## Formalization Notes`.

## Module Architecture

| Module | Mathematical Role |
|:--- |:--- |
| [`PaperLib/Dynamics/RationalParameterTeichmuller/FixedPointMultiplicity.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/RationalParameterTeichmuller/FixedPointMultiplicity.lean) | `Polynomial.toRatMap`, `Dynamics.RatMap.IsNotIdentity`, `Dynamics.RatMap.fixedPtMultiplicity`, `Dynamics.RatMap.IsMultipleFixedPt`, Beardon multiplicity-sum formula $d + 1$, weakly repelling and super-attracting predicates, reciprocal chart at $\infty$, and Example 1 ($iz + z^2$) |
| [`PaperLib/Dynamics/RationalParameterTeichmuller/ResidueIndex.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/RationalParameterTeichmuller/ResidueIndex.lean) | `Dynamics.RatMap.residueFixedPtIndex`, small-circle Cauchy contour representation, $\mathrm{GL}_2(\mathbb{C})$/$\mathrm{PGL}_2(\mathbb{C})$ Möbius invariance, Rational Holomorphic Fixed-Point Formula (Theorem 1), rational/polynomial RNFP theorems (Theorem 2), multiplier balance laws, and $1 / z^{n - 1}$ sharpness |
| [`Defs.lean`](Papers/arxiv_2507_18414/Defs.lean) | `harmonicDecomp`, `polyHarmonicEval`, `ratHarmonicEval`, finite/induced/infinite $\mathfrak{h}$-fixed points, `hMultiplierLeft` / `hMultiplierRight`, and projective-affine multiplier bridges |
| [`Examples.lean`](Papers/arxiv_2507_18414/Examples.lean) | Examples 2 ($z^2 + \overline{z^2}$), 3 ($z^3 + \overline{z^3}$), and 5 ($\frac{cz}{z^2 + z + 1} + \overline{\frac{cz}{z^2 + z + 1}}$), together with compiling Section 1 counterexamples |
| [`HarmonicRNFP.lean`](Papers/arxiv_2507_18414/HarmonicRNFP.lean) | Rational and polynomial harmonic RNFP theorems (Theorem 3 and Theorem 4); multiplier balance remarks; Example 4 ($1 / z^{n - 1}$); and unequal-degree non-polynomial rational harmonic witness |
| [`QuadraticFamily.lean`](Papers/arxiv_2507_18414/QuadraticFamily.lean) | Quadratic normal-form conjugacy to `Complex.quadraticPoly c`, amended Theorem 5 on $z^2 + c + \overline{z^2 + c}$ (`1`, `3`, `4` induced cardinalities and $c \in \mathbb{R}, c \ge 1/4$ characterization), and general vs. induced counterexamples |
| [`Transcendental.lean`](Papers/arxiv_2507_18414/Transcendental.lean) | Section 2 analysis of $f(z) = e^z + \overline{z^2}$, complex non-induced and induced finite $\mathfrak{h}$-fixed points, and real-line non-existence |
| [`../arxiv_2507_18414.lean`](Papers/arxiv_2507_18414/) | Pure-import umbrella module `Papers.arxiv_2507_18414` |
