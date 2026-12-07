# On the surjectivity of the conditional expectation given a real random variable

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the surjectivity of the conditional expectation given a real random variable*
- **Author(s)**: Julien Guyon, Thibault Jeannin, Benjamin Jourdain
- **Copyright**: Copyright © 2025 Julien Guyon, Thibault Jeannin, Benjamin Jourdain (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.02416 (`arXiv:2508.02416v2`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of every compiled definition, lemma, proposition,
theorem, corollary, example, and mathematical remark in `arXiv:2508.02416v2` (Sections 1–3),
proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no
extra axioms or external postulates.

The paper investigates when a probability measure $\pi$ on $\mathbb{R} \times \mathcal{Y}$
(with $\mathcal{Y}$ a separable Banach space; formalized in the natural generality of a nonempty
`StandardBorelSpace`, which automatically covers every separable real Banach space) satisfies the
positive representation property $(\mathcal{R}_+)$ — every non-negative $f \in L^1(\mu)$ is of the
form $f(x) = \int_{\mathcal{Y}} g(y)\,\pi_{X=x}(dy)$ $\mu$-a.e. for a non-negative measurable
$g \in L^1(\nu)$ — and the sign-unconstrained surjectivity property $(\mathcal{R})$ of the
conditional expectation operator $T : L^1(\nu) \to L^1(\mu)$.

Three minor statement/formula discrepancies in `arXiv:2508.02416v2` (an omitted integrability
hypothesis in Lemma `final`, a normalization factor and endpoint index in equation
`eq:pi-conditional`, and a factor-of-2 weight normalization in the proof of Corollary `cor2`(ii))
are documented with compiling counterexamples and repaired statements in
[Formalization Notes](#formalization-notes).

## Module Map

All declarations live inside `namespace Papers.arxiv_2508_02416` and are exported via
`Papers/arxiv_2508_02416.lean`:

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Regular conditional kernels `condX`/`condY`, disintegration formulas, Borel measurability of `D`, `C`, `D_ε`, `diracCenter`, `IsDiscreteMeasure`, and properties `(D)`, `(R_+)`, `(R)`. |
| `Operators.lean` | Bounded linear operators `condExpOp` ($T : L^1(\nu) \to L^1(\mu)$) and `condExpAdj` ($T^* : L^\infty(\mu) \to L^\infty(\nu)$), contractivity, positivity, and `Lp` characterizations of `(R_+)` and `(R)`. |
| `Preliminary.lean` | Finite-support characterization (Section 1), sufficiency of `(D)` (`propcs`), Remarks `remnud1` and non-uniqueness, atomic and small-support obstructions (`propcndisc`, `defC`, `propcneps`, `Depsilon`), necessary condition `propcn`, countable-partition criterion `dec`, and indicator-function reduction `inidcatrice`. |
| `Mixing.lean` | Strictly increasing CDF reduction (`croisssur`), mixing sequences for diffuse laws (`independetsequence_0`), repaired integral-reduction lemma (`final`) with `lemma_final_counterexample`, and absolute-continuity reduction (`singlar`). |
| `Accumulation.lean` | Accumulation and one-sided accumulation points (Definition `13`), gap-interval partition (`lemdisj`, `rrrrrrr`), and countable-closure reduction (`hhhhhhh`). |
| `MainTheorem.lean` | Main obstruction theorem (`mainsuffisant`), Lebesgue-density corollary (`Lebesguedensity`), equivalence corollaries (`coreq`, `nudisc`), pushforward equivalence (`munudiscrete`), and Section 3 diffuse-subset remark. |
| `CounterexampleDefs.lean` | Construction of `conterLaw` on $\mathbb{R}^2$ with marginals $\mu, \nu \ll \lambda$ and $\nu(D) = 0$, marginal density `eq:fmu-density`, repaired conditional kernel `condX`, and `eq_pi_conditional_printed_mass_ne_one`. |
| `Counterexample.lean` | Involution pairing (`soussolution`), Lebesgue-density + Vitali-covering step (`mainlemma`), and Theorem `conter` (`exists_measure_hasRepPlus_of_snd_diracSet_eq_zero`). |
| `FunctionalAnalysis.lean` | Banach adjoint uniqueness (`definition6`), Rudin Theorem 4.13 (`corollary1`, including sharp open-ball preimage), `L¹`/`L∞` duality for $T$ and $T^*$ (`proposition14`), density of simple functions in $L^\infty$ (`lemma_simple_functions_dense`), surjectivity TFAE (`corollary2`), essential-supremum criterion (`kkk`), open/closed unit ball characterizations (`corball` and closed-ball proposition), and uniform-integrability obstruction. |
| `SurjectivityExamples.lean` | Bernoulli-mixture example (`remark24`), non-necessity of $\xi > 1/2$, surjective laws with joint Lebesgue density or discrete second marginal (`cor2`, with `cor2_printed_weights_sum_eq_two`), and separation of $T(\mathring{B}) = \mathring{B}$ from $T(\overline{B}) = \overline{B}$. |

## Formalization Notes

The following notes record three minor statement or formula discrepancies encountered in the
compiled source of `arXiv:2508.02416v2` (*On the surjectivity of the conditional expectation given
a real random variable*, Julien Guyon, Thibault Jeannin, Benjamin Jourdain), together with their
formal counterexamples and repaired formulations. All main theorems of the paper remain valid.

### 1. Omitted integrability hypothesis in Lemma `final` (Section 2.4, lines 724–737)

**Printed statement (`arXiv:2508.02416v2`, `main6__6_.tex`, lines 724–737).**
Lemma `final` assumes that $\eta$ is a diffuse probability measure on $\mathbb{R}$, that
$(f_y)_{y \in \mathcal{Y}}$ is a family of non-negative measurable functions $\mathbb{R} \to \mathbb{R}$
with $(x, y) \mapsto f_y(x)$ measurable and $\int_{\mathbb{R}} f_y(x)\,\eta(dx) > 0$
$\nu(dy)$-a.e., and concludes that for every Borel $\widehat{A}$ with $\eta(\widehat{A}) > 0$
there exists a Borel $A \subset \widehat{A}$ with $\eta(A) > 0$ such that
$\int_A f_y(x)\,\eta(dx) < \int_{\mathbb{R}} f_y(x)\,\eta(dx)$ $\nu(dy)$-a.e.

**Discrepancy.**
Without assuming $\int_{\mathbb{R}} f_y(x)\,\eta(dx) < \infty$ ($\nu$-a.e.), the equivalence
$\int_{A_m^n} f_y\,d\eta = \int_{\mathbb{R}} f_y\,d\eta \iff \eta(\{f_y > 0\} \setminus A_m^n) = 0$
used in the proof (lines 833–842) does not hold, and the conclusion fails. Specifically, taking
$\mathcal{Y} = \mathbb{R}$, $\eta = \nu = \mathbf{1}_{[0,1]}\lambda$, $\widehat{A} = [0, 1]$, and
$$f_y(x) = \mathbf{1}_{\{x \neq y\}} |x - y|^{-1},$$
every hypothesis of the printed lemma is satisfied (with $\int_{\mathbb{R}} f_y\,d\eta = +\infty$
for all $y \in [0, 1]$), yet for every Borel $A \subset [0, 1]$ with $\eta(A) > 0$, every Lebesgue
density point $y \in A$ satisfies $\int_A f_y(x)\,\eta(dx) = +\infty = \int_{\mathbb{R}} f_y(x)\,\eta(dx)$,
so the strict inequality fails on a set of $\nu$-measure at least $\eta(A) > 0$.

**Formal counterexample & repair.**
- Counterexample: `Papers.arxiv_2508_02416.lemma_final_counterexample` in
  `Papers/arxiv_2508_02416/Mixing.lean`.
- Repaired theorem: `Papers.arxiv_2508_02416.exists_subset_integral_lt` in
  `Papers/arxiv_2508_02416/Mixing.lean`, which adds the natural integrability hypothesis
  `∀ᵐ y ∂ν, Integrable (f y) η` (automatically satisfied in the paper's application in
  Proposition `singlar`, where each $f_y$ is a probability density).

### 2. Missing normalization factor and interval endpoints in equation `eq:pi-conditional` (Section 2.6, lines 989–995)

**Printed formula (`arXiv:2508.02416v2`, `main6__6_.tex`, lines 989–995).**
For the counterexample law $\pi$ of Theorem `conter` with
$\nu(dy) = 15\,\mathbf{1}_{\bigcup_{m \in \mathbb{N}^*} J_m}(y)\,dy$ and
$\pi_{Y=y} = \frac{1}{2}\delta_{a(y)} + \frac{1}{2}\delta_{b(y)}$, equation `eq:pi-conditional`
displays
$$\pi_{X=x}(dy) = \frac{1}{f_\mu(x)} \sum_{m \in \mathbb{N}^*} 4^{-(m+1)}
  \left(\frac{1}{2}\mathbf{1}_{[0, 1 - 4^{-(m+1)}]}(x)\,\delta_{a_m^{-1}(x)}(dy)
  + \frac{1}{2}\mathbf{1}_{[4^{-(m+1)}, 1]}(x)\,\delta_{b_m^{-1}(x)}(dy)\right).$$

**Discrepancy.**
Two typographical slips appear in the displayed right-hand side:
1. The factor $15$ from $\nu(dy)$ is omitted before the sum, so for every $x \in (1/4, 3/4)$
   (an interval of $\mu$-measure $5/8 > 0$, on which $f_\mu(x) = 5/4$) the displayed measure has
   total mass $\frac{4}{5}\sum_{m=1}^\infty 4^{-(m+1)} = \frac{1}{15} \neq 1$, refuting the
   printed $\mu$-a.e. identity.
2. Because $a_m(J_m) = [0, 1 - 4^{-m}]$ and $b_m(J_m) = [4^{-m}, 1]$, the indicator intervals
   should be $[0, 1 - 4^{-m}]$ and $[4^{-m}, 1]$ rather than $[0, 1 - 4^{-(m+1)}]$ and
   $[4^{-(m+1)}, 1]$.

With the factor $15$ restored and the endpoints $4^{-m}$, the formula integrates to $1$ and
satisfies the disintegration identity $\mu(dx)\pi_{X=x}(dy) = \nu(dy)\pi_{Y=y}(dx)$, leaving all
downstream arguments in Lemma `soussolution`, Lemma `mainlemma`, and Theorem `conter` intact.

**Formal counterexample & repair.**
- Counterexample: `Papers.arxiv_2508_02416.eq_pi_conditional_printed_mass_ne_one` in
  `Papers/arxiv_2508_02416/CounterexampleDefs.lean` (proving that for every $x \in (1/4, 3/4)$
  the printed formula has total mass $1/15 \neq 1$ and is not a probability measure, that
  $\mu((1/4, 3/4)) = 5/8$, and that the printed $\mu$-a.e. identity for $\pi_{X=x}$ fails).
- Repaired kernel & disintegration: `Papers.arxiv_2508_02416.conterKernelX` and
  `Papers.arxiv_2508_02416.condX_conterLaw_ae` in
  `Papers/arxiv_2508_02416/CounterexampleDefs.lean`.

### 3. Weight normalization in the proof of Corollary `cor2`(ii) (Section 3, line 1592)

**Printed formula (`arXiv:2508.02416v2`, `main6__6_.tex`, line 1592).**
To construct a discrete probability measure $\nu$ on $\mathbb{R}_+$ charging every positive-length
interval, the proof sets $\nu = \sum_{m \in \mathbb{N}} 2^{-m}\,\delta_{q_m}$ for an enumeration
$(q_m)_{m \in \mathbb{N}}$ of $\mathbb{Q}_+$.

**Discrepancy.**
Under the paper's convention $\mathbb{N} = \{0, 1, 2, \dots\}$ (explicitly distinguished from
$\mathbb{N}^* = \mathbb{N} \setminus \{0\}$ at line 372), the weights sum to
$\sum_{m=0}^\infty 2^{-m} = 2$ rather than $1$. Replacing $2^{-m}$ with $2^{-(m+1)}$ (or summing
over $m \in \mathbb{N}^*$) yields a probability measure without changing any step of the proof.

**Formal check & repair.**
- Check: `Papers.arxiv_2508_02416.cor2_printed_weights_sum_eq_two` in
  `Papers/arxiv_2508_02416/SurjectivityExamples.lean`.
- Proof of Corollary `cor2`(ii): `Papers.arxiv_2508_02416.cor2_part_ii` in
  `Papers/arxiv_2508_02416/SurjectivityExamples.lean`, using weights $2^{-(m+1)}$.
