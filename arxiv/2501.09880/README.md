# A Strengthening of the Harnack Inequality (`arXiv:2501.09880v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marek Svetlik, *"A Strengthening of the Harnack Inequality"*,
`arXiv:2501.09880v1` (January 16, 2025).

## Formalization Notes

Notes recorded during the Lean 4 formalization of Marek Svetlik, *"A Strengthening of the Harnack
Inequality"*, `arXiv:2501.09880v1` (January 16, 2025).

### 1. Omitted Subscript in Theorem 2 (Section 1, Eq. (8))

- **Compiled source location (`arXiv:2501.09880v1`)**: Section 1, Theorem 2, Eq. (8) (`main.tex`,
  lines 164–169).
- **Printed statement**: For a holomorphic function $f : \Omega_1 \to \Omega_2$ between simply
  connected hyperbolic domains in $\mathbb{C}$, Eq. (8) is printed as
  $$
  d_{\Omega_2}(f(z_1), f(z_2)) \leqslant
    \log\Big(\cosh d_{\Omega_1}(z_1, z_2) + |f^h(z)| \sinh d_{\Omega_1}(z_1, z_2)\Big),
  $$
  with $|f^h(z)|$ written at an unsubscripted variable $z$ rather than $|f^h(z_1)|$ or
  $|f^h(z_2)|$.
- **Explanation**: In the cited theorem of A. F. Beardon and T. K. Carne, *"A strengthening of the
  Schwarz–Pick Inequality"*, *Amer. Math. Monthly* **99** (1992), 216–217, the two points are
  denoted $(z, w)$ and the hyperbolic derivative factor is evaluated at $z$ (and, by symmetry of
  hyperbolic distance, equally at $w$). When adapting $(z, w)$ to $(z_1, z_2)$ in Theorem 2, the
  subscript on $z$ inside $|f^h(z)|$ was omitted. In Section 2 (Proof of Theorem 1, Eq. (17),
  `main.tex`, lines 297–300), Theorem 2 is applied with $(z_1, z_2) = (z, 0)$ and the hyperbolic
  derivative evaluated at the endpoint $0$, so the proof of Theorem 1 is unaffected.
- **Lean counterexample for an unbound third point $z \in \Omega_1$**:
  `Papers.arxiv_2501_09880.exists_counterexample_beardonCarne_unbound_point`
  (`Papers/arxiv_2501_09880/BeardonCarne.lean`) shows that $z \in \Omega_1$ cannot be quantified
  independently of $\{z_1, z_2\}$: taking $\Omega_1 = \Omega_2 = \mathbb{U}$, $f(w) = w^2$,
  $z_1 = 1/2$, $z_2 = 3/4$, and $z = 0$ gives $|f^h(0)| = 0$ and
  $$
  \log\big(\cosh d_{\mathbb{U}}(1/2, 3/4) + |f^h(0)| \sinh d_{\mathbb{U}}(1/2, 3/4)\big)
    = \log\frac{29}{21}
    < \log\frac{45}{21}
    = d_{\mathbb{U}}(f(1/2), f(3/4)).
  $$
- **Formalized statements**: `Papers/arxiv_2501_09880/BeardonCarne.lean` proves all three endpoint
  forms across arbitrary simply connected hyperbolic domains $\Omega_1, \Omega_2 \subsetneq \mathbb{C}$:
  - `Papers.arxiv_2501_09880.beardon_carne_left` (with $|f^h(z_1)|$),
  - `Papers.arxiv_2501_09880.beardon_carne_right` (with $|f^h(z_2)|$), and
  - `Papers.arxiv_2501_09880.beardon_carne_min` (with $\min(|f^h(z_1)|, |f^h(z_2)|)$).

## Source & Attribution

- **Title**: *A Strengthening of the Harnack Inequality*
- **Author(s)**: Marek Svetlik
- **Copyright**: Copyright © 2025 Marek Svetlik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.09880 (`arXiv:2501.09880v1`, dated January 16, 2025); arXiv `math.CV` (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint `arXiv:2501.09880v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, example, lemma, proposition, theorem, and remark in `arXiv:2501.09880v1` is
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s and zero external axiomatic assumptions. All declarations reside in
`namespace Papers.arxiv_2501_09880`.

Harmonic functions on open subsets of $\mathbb{C}$ are modeled directly using Mathlib's
`InnerProductSpace.HarmonicOnNhd u Ω` and real Euclidean gradient `gradient u z`, while hyperbolic
densities $\rho_\Omega$ and $C^1$ curve-length distances
$d_\Omega(z_1, z_2) = \inf_\gamma \int_\gamma \rho_\Omega(z)\,|dz|$ on simply connected proper
domains $\Omega \subsetneq \mathbb{C}$ are constructed via the Riemann mapping theorem.

## Mathematical Overview

For a positive harmonic function $u : \mathbb{U} \to (0, +\infty)$ on the open unit disc
$\mathbb{U} = \{z \in \mathbb{C} : |z| < 1\}$, the main theorem
(`strengthened_harnack_inequality`) establishes the sharp two-sided estimate

$$
\left(\frac{1 + |z|^2}{1 - |z|^2} + \frac{|\nabla u(0)|}{u(0)} \frac{|z|}{1 - |z|^2}\right)^{-1}
\le \frac{u(z)}{u(0)}
\le \frac{1 + |z|^2}{1 - |z|^2} + \frac{|\nabla u(0)|}{u(0)} \frac{|z|}{1 - |z|^2}
$$

for every $z \in \mathbb{U}$. Because $|\nabla u(0)| \le 2 u(0)$ by the harmonic Schwarz–Pick
estimate (`norm_gradient_le_two_mul_div_one_sub_norm_sq`), this bound refines the classical Harnack
inequality $(1 - |z|)/(1 + |z|) \le u(z)/u(0) \le (1 + |z|)/(1 - |z|)$ (`harnack_inequality`), with
strict improvement at every nonzero $z \in \mathbb{U}$ whenever $u$ is not the real part of a
conformal isomorphism from $\mathbb{U}$ onto the open right half-plane
$\mathbb{K} = \{z \in \mathbb{C} : \mathrm{Re}\,z > 0\}$
(`strengthened_harnack_upper_lt_classical_iff`).

The proof combines:
1. **The half-plane method**: lifting $u$ uniquely to a holomorphic function
   $f : \mathbb{U} \to \mathbb{K}$ satisfying $\mathrm{Re}\,f = u$, $f(0) = u(0)$, and
   $|f'| = |\nabla u|$ (`associatedHolomorphic`), so $|f^h(0)| = |\nabla u(0)| / (2 u(0)) \in [0, 1]$.
2. **The Beardon–Carne strengthening of Schwarz–Pick**: bounding
   $d_{\mathbb{K}}(f(z), f(0)) \le \log(\cosh d_{\mathbb{U}}(z, 0) + |f^h(0)| \sinh d_{\mathbb{U}}(z, 0))$
   (`beardon_carne_left`, `beardon_carne_right`, `beardon_carne_min`).
3. **Hyperbolic closed-disc geometry on $\mathbb{U}$ and $\mathbb{K}$**: identifying
   $\log(\cosh d_{\mathbb{U}}(z, 0) + c \sinh d_{\mathbb{U}}(z, 0)) = 2\,\mathrm{artanh}(|z|\varphi_c(|z|))$
   (`log_cosh_add_mul_sinh_hyperbolicDist_ball`) and computing the exact Euclidean disc image of
   $\overline{D}_{\mathbb{K}}(b, 2\,\mathrm{artanh}\,r)$
   (`re_mem_Icc_of_mem_hyperbolicClosedDisc_rightHalfPlane`).

## Section-to-Module Mapping

| Module | Source Coverage (`arXiv:2501.09880v1`) | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2501_09880/HyperbolicMetric.lean` | §1 (lines 91–96, 120–154): disc automorphisms $\varphi_c$, hyperbolic domains, $\rho_\Omega$, $C^1$ curve-length distance $d_\Omega$ (Eq. (5)), metric space $(\Omega, d_\Omega)$, Schwarz–Pick lemma (Eqs. (6)–(7)) & conformal isometries | `IsConformalIso`, `discAut`, `rightHalfPlane`, `upperHalfPlaneSet`, `IsSimplyConnectedHyperbolicDomain`, `hyperbolicDensity`, `IsC1CurveIn`, `hyperbolicDist`, `HyperbolicDomainSpace`, `schwarz_pick_density`, `schwarz_pick_dist`, `IsConformalIso.toHyperbolicIsometryEquiv` |
| `Papers/arxiv_2501_09880/ExtremalExamples.lean` | §1 (lines 95–118): boundary degeneration $\varphi_1 \equiv 1$ on $\mathbb{U}$ and Example 1 extremal positive harmonic functions $u_1, u_2$ for $c \in [0, 1]$ | `extremalHolomorphicUpper`, `extremalHolomorphicLower`, `extremalUpper`, `extremalLower`, `harmonicOnNhd_extremalUpper`, `harmonicOnNhd_extremalLower`, `extremalUpper_div_zero_eq`, `extremalLower_div_zero_eq`, `exists_harmonicOnNhd_pos_harnack_upper_eq` |
| `Papers/arxiv_2501_09880/BeardonCarne.lean` | §1 (lines 155–171) & §2 (lines 230–290): hyperbolic derivative $f^h$, Theorem 2 (Eq. (8)), hyperbolic closed discs (Eq. (14)), Lemma 1, and Lemma 2 (Eq. (15)) | `hyperbolicDeriv`, `norm_hyperbolicDeriv_le_one`, `hyperbolicClosedDisc`, `hyperbolicClosedDisc_ball_zero_two_artanh`, `cayleyRightHalfPlaneAt`, `image_closedBall_cayleyRightHalfPlaneAt_eq_closedBall`, `re_mem_Icc_of_mem_hyperbolicClosedDisc_rightHalfPlane`, `log_cosh_add_mul_sinh_hyperbolicDist_ball`, `beardon_carne_left`, `beardon_carne_right`, `beardon_carne_min` |
| `Papers/arxiv_2501_09880/HalfPlaneMethod.lean` | §1 (lines 173–225): half-plane method 1)–5) (Eqs. (9)–(11)), Proposition 1 (Eq. (12)) with both equality rigidity directions, Theorem 3 (Eq. (13)), Remark 1 ($\mathbb{H}$), and Remark 2 (equivalence with Harnack's inequality) | `exists_unique_holomorphic_rightHalfPlane_of_harmonicOnNhd`, `associatedHolomorphic`, `norm_gradient_le_two_mul_div_one_sub_norm_sq`, `norm_gradient_eq_two_mul_div_of_re_isConformalIso`, `exists_isConformalIso_re_eq_of_norm_gradient_eq`, `markovic_hyperbolicDist_le`, `markovic_upperHalfPlaneSet_hyperbolicDist_le`, `forall_markovic_iff_forall_discAut_harnack`, `classical_harnack_of_markovic` |
| `Papers/arxiv_2501_09880/MainTheorem.lean` | §1 (lines 65–90) & §2 (lines 291–314): Theorem 1 (Eq. (2)), proof steps (Eqs. (17)–(18)), comparison bounds (Eqs. (3)–(4)), classical Harnack (Eq. (1)), and extremal sharpness | `norm_hyperbolicDeriv_associatedHolomorphic_zero`, `hyperbolicDist_associatedHolomorphic_zero_le_log`, `mem_Icc_mul_zero_of_harmonicOnNhd`, `strengthened_harnack_inequality`, `strengthened_harnack_upper_le_classical`, `classical_le_strengthened_harnack_lower`, `harnack_inequality`, `strengthened_harnack_upper_lt_classical_iff`, `isGreatest_strengthened_harnack_upper_of_mem_Ico`, `isLeast_strengthened_harnack_lower_of_mem_Ico` |
| `Papers/arxiv_2501_09880.lean` | Umbrella re-export of all paper modules | Exports `Papers.arxiv_2501_09880.*` |

See [Formalization Notes](#formalization-notes) for a note on the omitted subscript in Theorem 2,
Eq. (8) (`main.tex`, line 167).

## Building & Verifying

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2501_09880
```
