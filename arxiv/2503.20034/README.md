# Formalization of `arXiv:2503.20034`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the (Dis)connection Between Growth and Primitive Periodic Points* by
Adi Glücksam and Shira Tanny. All definitions, intermediate constructions, lemmas, observations,
and main theorems are formalized and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with no additional axioms.

## Formalization Notes

Source: Adi Glücksam and Shira Tanny, *On the (Dis)connection Between Growth and Primitive
Periodic Points*, `arXiv:2503.20034` (`P-periodic-points.tex`,
DOI: `https://doi.org/10.1112/blms.70287`).

All headline results of the paper — the Puncture Lemma, the Dispatcher
Lemma, the Symmetrized Cornalba–Shiffman Lemma,
and the main existence theorem in $\mathbb{C}^2$ and $\mathbb{C}^d$ for $d \ge 2$
(`\label{thm:PPP_all_rate}`, answering Question `\label{que:Buh_etal}`) — hold in full generality
and are proved in Lean 4 under standard Lean axioms. Below we record four statement or proof-step
discrepancies in the compiled TeX source (`arXiv:2503.20034`), each accompanied by a formal
counterexample and repair.

---

### 1. Normal-derivative sign convention in the subharmonic gluing claim

- **Location**: `P-periodic-points.tex`, Section 2, Claim
  `\label{clm:glueing}`, lines 107–113.
- **Note**: The gluing inequality on $\partial\Omega_1$ is stated as
  $\frac{\partial f}{\partial n_1} \le \frac{\partial f}{\partial n_2}$, where $n_1$ is the outer
  normal to $\Omega_1$ and $n_2$ is the outer normal to $\Omega \setminus \Omega_1$. Because
  $n_2 = -n_1$, the outer normal derivative to $\Omega \setminus \Omega_1$ has the opposite sign
  from the outward directional derivative across $\partial\Omega_1$ (the paper itself subsequently
  applies the claim on line 116 with both derivatives in the same outward direction
  $\partial v/\partial n_1 \le \partial u/\partial n$). With $n_2 = -n_1$, the stated inequality
  permits a downward kink and fails to guarantee subharmonicity.
- **Formal counterexample**:
  `Papers.arxiv_2503_20034.gluing_claim_wrong_normal_sign_counterexample`
  (`Papers/arxiv_2503_20034/Basic.lean`): for $f(z) = \min(0, -\log|z|)$ on $\Omega = \mathbb{C}$
  and $\Omega_1 = B(0, 1)$, $f$ is continuous on $\mathbb{C}$, harmonic on $B(0, 1)$ and on
  $\mathbb{C} \setminus \overline{B}(0, 1)$, and satisfies
  $\frac{\partial f}{\partial n_1} = 0 \le 1 = \frac{\partial f}{\partial n_2}$ everywhere on
  $\partial B(0, 1)$, yet $f$ is not subharmonic on $\mathbb{C}$.
- **Formalization**: Using the same outward unit normal $n_1$ on both sides (equivalently
  $\frac{\partial f}{\partial n_1} + \frac{\partial f}{\partial n_2} \le 0$ for $n_2 = -n_1$),
  proved for general open domains $\Omega_1 \subseteq \Omega \subseteq \mathbb{C}$ whose boundary
  $\Omega \cap \partial\Omega_1$ is locally cut out by a regular $C^2$ defining function in
  `Complex.isPlurisubharmonicOn_glue_of_normalDeriv_le` and
  `Complex.isPlurisubharmonicOn_glue_of_normalDeriv_add_nonpos` (with a bounded non-circular
  ellipse witness `Complex.isPlurisubharmonicOn_glue_ellipse_witness` and disk specialization
  `Complex.isPlurisubharmonicOn_glue_disk_of_radialDeriv_le` in
  `PaperLib/Analysis/SeveralComplexVariables/SubharmonicGluing.lean`).

---

### 2. Missing non-vanishing first-coordinate hypothesis in the single-period example

- **Location**: `P-periodic-points.tex`, Section 3.2, Example
  `\label{ex:single_period}`, lines 266–276.
- **Note**: The example fixes $p \in \mathbb{N}$ and takes isolated $\Theta_p$-symmetric
  zeros $(z_j, w_j)$ of an order-zero entire map $F : \mathbb{C}^2 \to \mathbb{C}^2$ (also writing
  $\ell = 0, \dots, k - 1$ for $\ell = 0, \dots, p - 1$), claiming that
  $F_p(z, w) = F(z, w) + (\Theta_p(z), w)$ has $m_n$ $p$-primitive periodic points in every ball
  $B(0, 2^n)$. Without requiring $z_j \neq 0$ when $p \ge 2$ (and $p \ge 1$), a symmetric zero with
  $z_j = 0$ is fixed by $\Theta_p$ and yields a $1$-periodic fixed point rather than a $p$-primitive
  periodic point for $p \ge 2$.
- **Formal counterexample**:
  `Papers.arxiv_2503_20034.single_period_example_counterexample_zero`
  (`Papers/arxiv_2503_20034/Basic.lean`): for $p = 2$, $m_n = 1$, and $F = \mathrm{id}$, the point
  $(0, 0) \in B(0, 2^n)$ is an isolated $\Theta_2$-symmetric zero of $F$, yet
  $F_2(z, w) = (0, 2w)$ has zero $2$-primitive periodic points in every ball $B(0, 2^n)$.
- **Formalization**: Adding $p = 1 \lor z_j \neq 0$ (with $1 \le p$ and $\ell < p$), proved in
  `Papers.arxiv_2503_20034.single_period_example` (`Papers/arxiv_2503_20034/Basic.lean`) and
  instantiated concretely via the symmetrized Cornalba–Shiffman map in
  `Papers.arxiv_2503_20034.exists_single_period_orderZero`
  (`Papers/arxiv_2503_20034/CornalbaShiffman.lean`).

---

### 3. Missing exponent in the iterated $w$-derivative in Observation 2

- **Location**: `P-periodic-points.tex`, Section 3.2, Proof of
  Theorem `\label{thm:PPP_all_rate}`, Observation 2, lines 453 and 458–460.
- **Note**: Because $f_2(z, w) = g_2(w) + w = Q(w) + w$ fixes $w = 2^n$, the chain rule for
  the $p_n$-th iterate yields
  $\frac{\partial}{\partial w}(f_2^{\circ p_n})(z, 2^n) = (1 + Q'(2^n))^{p_n}$, rather than
  $1 + Q'(2^n)$ as written on lines 453 and 458. Consequently, nondegeneracy of the $(2, 2)$ entry
  of $dF^{\circ p_n} - \mathrm{Id}$ requires $(1 + Q'(2^n))^{p_n} \neq 1$, which is strictly
  stronger than $Q'(2^n) \neq 0$.
- **Formal counterexample**:
  `Papers.arxiv_2503_20034.deriv_iterate_two_dyadicProd_add_id_ne_one_add_deriv`
  (`Papers/arxiv_2503_20034/InfiniteProduct.lean`): at $n = 1$ and $p = 2$,
  $(f_2^{\circ 2})'(2) = (1 + Q'(2))^2 \neq 1 + Q'(2)$.
- **Formalization**: Direct estimation of the real multiplier $1 + Q'(2^n)$ proves
  $|1 + Q'(2^n)| \neq 1$ for every $n \ge 1$
  (`Papers.arxiv_2503_20034.norm_one_add_deriv_dyadicProd_two_pow_ne_one`), hence
  $(1 + Q'(2^n))^p \neq 1$ for all $n, p \ge 1$
  (`Papers.arxiv_2503_20034.one_add_deriv_dyadicProd_two_pow_pow_ne_one`), closing Observation 2
  in `Papers.arxiv_2503_20034.isIsolatedPeriodicPt_combinedMap_of_mem_symmZeroLayer`.

---

### 4. Sign slip in the cyclotomic product evaluation in Observation 2

- **Location**: `P-periodic-points.tex`, Section 3.2, Proof of
  Theorem `\label{thm:PPP_all_rate}`, Observation 2, line 485.
- **Note**: The product $\prod_{k=0}^{p_n - 1} (1 + a e^{2\pi i k / p_n})$ is rewritten as
  $\prod_{k=0}^{p_n - 1} (1 - a \varphi^k) = 1 - a^{p_n}$, omitting the minus sign on $a$. The
  exact identity is $1 - (-a)^{p_n}$, which disagrees with $1 - a^{p_n}$ whenever $p_n$ is odd and
  $a \neq 0$.
- **Formal counterexample**:
  `Papers.arxiv_2503_20034.prod_one_add_rootOfUnity_sign_erratum_counterexample`
  (`Papers/arxiv_2503_20034/CombinedMap.lean`): at $p = 3$ and $a = 1$,
  $\prod_{\ell=0}^{2}(1 + e^{2\pi i \ell / 3}) = 2 \neq 0 = 1 - 1^3$.
- **Formalization**: `Papers.arxiv_2503_20034.prod_one_add_rootOfUnity_eq` proves
  $\prod_{\ell=0}^{p - 1}(1 + a e^{2\pi i \ell / p}) = 1 - (-a)^p$ for all $p \ge 1$ and
  $a \in \mathbb{C}$, which still satisfies $|(1 - (-a)^p) - 1| = |a|^p > 0$ whenever $a \neq 0$,
  preserving Observation 2 and the main theorem without change.

## Source & Attribution

- **Title**: *On the (Dis)connection between growth and primitive periodic points*
- **Author(s)**: Adi Glücksam, Shira Tanny
- **Copyright**: Copyright © 2026 Adi Glücksam, Shira Tanny (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.20034 (`arXiv:2503.20034v1`); DOI: https://doi.org/10.1112/blms.70287; Bulletin of the London Mathematical Society
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

All compiled mathematical statements in `P-periodic-points.tex`
(`arXiv:2503.20034`) are formalized under standard Lean axioms:

- **Main Theorem in $\mathbb{C}^2$ and $\mathbb{C}^d$ ($d \ge 2$)**
  (`Papers.arxiv_2503_20034.exists_holomorphic_ppp_c2`,
  `Papers.arxiv_2503_20034.exists_holomorphic_ppp`): there exists a uniform constant $C > 0$
  such that for every dimension $d \ge 2$, every sequence of positive periods $(p_n)$, and every
  rate sequence $(m_n)$, there is a transcendental order-zero entire map
  $F : \mathbb{C}^d \to \mathbb{C}^d$ having at least $m_n$ isolated $p_n$-primitive periodic
  points in $B(0, 2^n)$ for every $n \in \mathbb{N}$ and satisfying
  $\log M_F(r) \le C \log^2 r$ for all $r \ge 2$ (answering the question of
  Buhovsky–Polterovich–Polterovich–Shelukhin–Stojisavljević).
- **The Puncture Lemma & Planar Subharmonic Gluing**
  (`Complex.exists_isPlurisubharmonicOn_puncture`,
  `Complex.isPlurisubharmonicOn_glue_of_normalDeriv_le`,
  `Complex.isPlurisubharmonicOn_glue_of_normalDeriv_add_nonpos`,
  `Complex.isPlurisubharmonicOn_glue_disk_of_radialDeriv_le`): general countable-family disk
  puncturing with explicit uniform constant $c = 1/4$ and repaired general $C^2$-boundary and
  radial-derivative disk gluing criteria in `PaperLib`.
- **Hörmander's 1D Weighted $L^2$ $\bar\partial$-Existence for Singular Subharmonic Weights**
  (`Complex.exists_hasWeakDelBar1D_hormander_l2_subharmonic`,
  `Complex.exists_contDiff_hormander_l2_subharmonic`): proved from smooth radial mollification,
  weak $L^2$ compactness, monotone convergence, and $C^\infty$ hypoellipticity in `PaperLib`.
- **Dispatcher Existence Lemma** (`Papers.arxiv_2503_20034.exists_dispatcher_function`,
  `Papers.arxiv_2503_20034.exists_singleton_dispatcher`): uniform $O(\log^2 r)$ entire
  interpolating functions on $\{2^n : n \ge 2\}$.
- **Symmetrized Cornalba–Shiffman Lemma & Single-Period Example**
  (`Papers.arxiv_2503_20034.exists_symmetrized_cornalbaShiffman`,
  `Papers.arxiv_2503_20034.single_period_example`,
  `Papers.arxiv_2503_20034.exists_single_period_orderZero`).

Four statement or proof-step discrepancies found in the compiled TeX source are documented with
formal counterexamples and repairs in `## Formalization Notes`.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2503_20034.lean` | Umbrella re-exporting all paper modules |
| `Papers/arxiv_2503_20034/Basic.lean` | Primitive/isolated periodic points, counting functions, IFT isolation, maximum modulus, order zero, `planeRot`, single-period example and counterexamples |
| `Papers/arxiv_2503_20034/InfiniteProduct.lean` | Dyadic infinite products `Q`, `Q_n`, symmetrized polynomials `P_n`, bivariate map `G`, growth bounds, and iterated multiplier nondegeneracy `(1 + Q'(2^n))^p ≠ 1` |
| `Papers/arxiv_2503_20034/Dispatcher.lean` | Subharmonic weight puncturing, smooth cutoffs, Hörmander $\bar\partial$-solution, and uniform dispatcher existence |
| `Papers/arxiv_2503_20034/CornalbaShiffman.lean` | Isolated zeros, symmetric zero layers `Z_n`, packaged symmetrized Cornalba–Shiffman lemma, and single-period instantiation |
| `Papers/arxiv_2503_20034/CombinedMap.lean` | Dispatcher rotation sum, combined bivariate entire map, Observations 1–3, cyclotomic identity, `8 * ·` scaling conjugacy, and transcendence |
| `Papers/arxiv_2503_20034/MainTheorem.lean` | Isometric lift `ℂ² → ℂ^d` (`d ≥ 2`) and unconditional main theorems `exists_holomorphic_ppp_c2` and `exists_holomorphic_ppp` |

Reusable several-complex-variables prerequisites proved under standard Lean axioms are placed in:

- `PaperLib/Analysis/SeveralComplexVariables/SubharmonicGluing.lean`
- `PaperLib/Analysis/SeveralComplexVariables/SubharmonicPuncture.lean`
- `PaperLib/Analysis/SeveralComplexVariablesDbar/SubharmonicMollification.lean`
- `PaperLib/Analysis/SeveralComplexVariablesDbar/SingularHormander.lean`
