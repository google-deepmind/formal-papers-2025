# Möbius Transformation and the Integral Representation of Endofunctions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tomohiro Hayashi and Shigeru Yamagami, *"Möbius transformation and the integral representation of endofunctions"* (`arXiv:2504.07617`), compiled from `endofunction.tex` (lines 1–1347 up to `\end{document}`). All declarations are placed in `namespace Papers.arxiv_2504_07617` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [`Papers/arxiv_2504_07617.lean`](Papers/arxiv_2504_07617/) — Umbrella module re-exporting all submodules below.
- [`Papers/arxiv_2504_07617/Basic.lean`](Papers/arxiv_2504_07617/Basic.lean) — Endofunctions $\mathrm{End}(\mathbb{C}_+)$ and autofunctions $\mathrm{Aut}(\mathbb{C}_+)$, the Cayley correspondence $\overline{\mathbb{R}} \simeq \mathbb{T}$, atomic kernels $\phi_s(z) = (1 + sz)/(s - z)$, the Herglotz–Riesz and Herglotz–Nevanlinna integral representations, uniqueness of representing Radon measures on $\overline{\mathbb{R}}$, and Example 1.1(i)–(ii).
- [`Papers/arxiv_2504_07617/Stoltz.lean`](Papers/arxiv_2504_07617/Stoltz.lean) — Appendix A: Stoltz sectors $V_\phi$, signed Herglotz–Nevanlinna integrals on $\mathbb{C} \setminus \mathbb{R}$, sectorial boundedness and angular limits (Proposition A.1), and vertical ray recovery of atomic masses at $\infty$ and finite points $c \in \mathbb{R}$ (Corollary A.2).
- [`Papers/arxiv_2504_07617/MoebiusGeometry.lean`](Papers/arxiv_2504_07617/MoebiusGeometry.lean) — Section 2: endomatrices $\mathrm{GL}_+(2, \mathbb{C})$ and $\mathrm{SL}_+(2, \mathbb{C})$, the Schwarz classification of $\mathrm{Aut}(\mathbb{C}_+)$, the double cover $\mathrm{SL}(2, \mathbb{R}) \to \mathrm{Aut}(\mathbb{C}_+)$, the automatrix subgroup $\mathbb{C}^\times \cdot \mathrm{GL}_+(2, \mathbb{R})$, the affine subgroup $\mathbb{R} \rtimes \mathbb{R}_+$, extreme points of normalized endofunctions, and boundary measure transformation under $\mathrm{GL}_+(2, \mathbb{R})$ (Theorem 2.1 and Remark 1).
- [`Papers/arxiv_2504_07617/ContactDegree.lean`](Papers/arxiv_2504_07617/ContactDegree.lean) — Section 2: boundary circlines $M.\overline{\mathbb{R}} \subset \overline{\mathbb{C}}$, the contact degree invariant $\kappa(M) \in (0, 1]$, closed determinant-Hermitian formulas, bi-invariance under $\mathrm{GL}_+(2, \mathbb{R})$, and Lemma 2.2 characterizing unbounded Möbius endofunctions and atomic representing measures.
- [`Papers/arxiv_2504_07617/ContactBiorbits.lean`](Papers/arxiv_2504_07617/ContactBiorbits.lean) — Section 2: biorbit completeness of $\kappa(M)$ on non-automatrix endomatrices modulo $\mathbb{C}^\times$ and on $\mathrm{SL}_+(2, \mathbb{C}) \setminus \mathrm{SL}(2, \mathbb{R})$, counterexample to bare $\mathrm{GL}_+(2, \mathbb{R})$-biorbit completeness, and semigroup generators of $\mathrm{SL}(2, \mathbb{R})$ and $\mathrm{SL}_+(2, \mathbb{C})$ (Remark 2).
- [`Papers/arxiv_2504_07617/BoundaryPositivity.lean`](Papers/arxiv_2504_07617/BoundaryPositivity.lean) — Sections 1 & 3: Schwarz-symmetric real holomorphic extensions, boundary support $[\varphi] \subseteq \overline{\mathbb{R}}$, equality $\mathrm{supp}\,\lambda = [\varphi]$, unit-disc boundary support correspondence, global boundary positivity, and localized boundary positivity near $[\varphi]$ (Theorem 3.1).
- [`Papers/arxiv_2504_07617/OperatorMonotonicity.lean`](Papers/arxiv_2504_07617/OperatorMonotonicity.lean) — Section 1: integral representation on $\mathbb{R} \setminus [\varphi]$ and operator monotonicity of $\mathrm{Re}\,\varphi_I$ on open intervals $I \subseteq \mathbb{R} \setminus [\varphi]$ in unital $C^*$-algebras and Hermitian matrices.
- [`Papers/arxiv_2504_07617/RationalEndofunctions.lean`](Papers/arxiv_2504_07617/RationalEndofunctions.lean) — Section 3: structural classification, partial fraction decomposition, and explicit representing Radon measures on $\overline{\mathbb{R}}$ for real and non-real rational endofunctions (Example 3.2).
- [`Papers/arxiv_2504_07617/MeasureContinuity.lean`](Papers/arxiv_2504_07617/MeasureContinuity.lean) — Section 2: totality of atomic kernels in $C(\overline{\mathbb{R}})$, weak\*-continuity of $M \mapsto \mu_M$ on $\mathrm{GL}_+(2, \mathbb{C})$, explicit Lebesgue density and norm-continuity on the open locus of bounded-image endomatrices, and discontinuity in dual norm at every unbounded-image endomatrix (Theorem 2.3 and Remark 3).
- [`Papers/arxiv_2504_07617/MarkovOperator.lean`](Papers/arxiv_2504_07617/MarkovOperator.lean) — Section 2: left-translated endomatrices ${}_s M$ ($s \in \overline{\mathbb{R}}$), positive operators $\Lambda_M$ on $C(\overline{\mathbb{R}})$, the Markov criterion $\Lambda_M(1) = 1 \iff M.i = i$, transformed measures $\lambda^M$, composition law $\varphi(M.z)$ (Theorem 2.4), multiplicativity $\Lambda_{MN} = \Lambda_M \Lambda_N$ (Corollary 2.5), and support formula for $\lambda^M$ (Remark 4).
- [`Papers/arxiv_2504_07617/ParametrizedMeasures.lean`](Papers/arxiv_2504_07617/ParametrizedMeasures.lean) — Section 2: explicit three-case decomposition of $\mu_{{}_s M}$ (automatrix case, non-contact case $0 < \kappa(M) < 1$, and contact case $\kappa(M) = 1$ away from and at the contact point), Example 2.6, and joint non-vacuity checks on non-degenerate endomatrices.

## Scope

- Every compiled definition, lemma, proposition, theorem, corollary, and example in Sections 1–3 and Appendix A of `endofunction.tex` (up to `\end{document}`) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- In Section 1 (line 378), the converse direction of Löwner's characterization of operator monotone functions is cited as classical background and is not formalized; the paper's forward deduction of operator monotonicity of $\varphi_I$ on $I \subseteq \mathbb{R} \setminus [\varphi]$ is formalized in [`OperatorMonotonicity.lean`](Papers/arxiv_2504_07617/OperatorMonotonicity.lean).
- Three minor mathematical slips in the preprint are documented with compiling counterexamples and amended formulations in `## Formalization Notes`.

## Formalization Notes

The notes below record mathematical statements in `endofunction.tex` (`arXiv:2504.07617`, compiled lines 1–1347) that require refinement as written, together with Lean counterexamples and amended formulations.

### 1. Automatrix Subgroup and $\mathrm{GL}_+(2, \mathbb{R})$-Biorbit Completeness of $\kappa(M)$ (Section 2, lines 579–581, 601, 610, 918)

- **Source statement**: Section 2 identifies the subgroup of matrices in $\mathrm{GL}_+(2, \mathbb{C})$ inducing autofunctions of $\mathbb{C}_+$ with $\mathrm{GL}_+(2, \mathbb{R})$ and states that the contact degree $\kappa(M)$ is a complete invariant for the orbits of the biaction of $\mathrm{GL}_+(2, \mathbb{R})$ on $\mathrm{GL}_+(2, \mathbb{C}) \setminus \mathrm{GL}_+(2, \mathbb{R})$.
- **Issue**: Nonzero complex scalar matrices $u I_2$ ($u \in \mathbb{C}^\times$) belong to $\mathrm{GL}_+(2, \mathbb{C})$, induce the identity autofunction on $\mathbb{C}_+$, and leave $\kappa(M)$ unchanged, while multiplying $\det M$ by $u^2 \in \mathbb{C}^\times$. Hence an automatrix in $\mathrm{GL}_+(2, \mathbb{C})$ need not have real entries (or positive real determinant), and two non-automatrix endomatrices with the same contact degree need not lie in the same bare $\mathrm{GL}_+(2, \mathbb{R})$-biorbit.
- **Counterexample and formalization**:
  - [`MoebiusGeometry.lean`](Papers/arxiv_2504_07617/MoebiusGeometry.lean): `automatrix_not_mem_glPlusReal_counterexample` exhibits $i I_2 \in \mathrm{GL}_+(2, \mathbb{C})$ inducing an autofunction of $\mathbb{C}_+$ outside $\mathrm{GL}_+(2, \mathbb{R})$, and `isAutomatrix_iff_exists_scalar_glPlusReal` characterizes the automatrix group as $\mathbb{C}^\times \cdot \mathrm{GL}_+(2, \mathbb{R})$.
  - [`ContactBiorbits.lean`](Papers/arxiv_2504_07617/ContactBiorbits.lean): `contactDegree_eq_not_glPlusReal_biorbit_counterexample` exhibits two non-automatrix endomatrices with equal contact degree not related by bare $\mathrm{GL}_+(2, \mathbb{R})$-biaction; `contactDegree_eq_iff_exists_scalar_glPlusReal_biorbit` establishes biorbit completeness modulo $\mathbb{C}^\times$, and `contactDegree_eq_iff_exists_sl2Real_biorbit` establishes exact $\mathrm{SL}(2, \mathbb{R})$-biorbit completeness on $\mathrm{SL}_+(2, \mathbb{C}) \setminus \mathrm{SL}(2, \mathbb{R})$.

### 2. Contact Point of ${}_s M(\sigma).\mathbb{C}_+$ in Example 2.6 for $s \neq \sigma$ (Section 2, line 1029)

- **Source statement**: In Example 2.6, after computing ${}_s M(\sigma) = \frac{s - \sigma}{\sqrt{1 + s^2}} M\bigl(\frac{1 + s\sigma}{s - \sigma}\bigr)$ for $s \neq \sigma$, line 1029 states that ${}_s M(\sigma).\mathbb{C}_+$ is a bounded open disk contacting $\mathbb{R}$ at $s$.
- **Issue**: Since $M(\sigma').\mathbb{C}_+$ contacts $\mathbb{R}$ uniquely at $\sigma'$, the disk ${}_s M(\sigma).\mathbb{C}_+ = M\bigl(\frac{1 + s\sigma}{s - \sigma}\bigr).\mathbb{C}_+$ contacts $\mathbb{R}$ uniquely at $\sigma' = \frac{1 + s\sigma}{s - \sigma}$, which differs from $s$ in general (for instance, at $\sigma = 0$ and $s = 2$, $\sigma' = \frac{1}{2} \neq 2$).
- **Counterexample and formalization**:
  - [`ParametrizedMeasures.lean`](Papers/arxiv_2504_07617/ParametrizedMeasures.lean): `leftTranslate_example27_of_ne` establishes the exact image disk and unique contact point $\sigma' = \frac{1 + s\sigma}{s - \sigma}$, and `example27_contactPoint_ne_s_counterexample` verifies that for $\sigma = \tau = 0$, $p = r = 1$, and $s = 2$, the boundary circline intersects $\mathbb{R}$ uniquely at $\frac{1}{2}$ and does not contain $2$.

### 3. Atomic Weights, Real Constant Term, and Domain $\overline{\mathbb{R}}$ in Example 3.2 (Section 3, lines 1156–1160 & 1180)

- **Source statement**: For a real rational endofunction $f(z) = a z + b + \sum_j \frac{c_j}{s_j - z}$ ($a \ge 0$, $c_j > 0$), lines 1156–1160 state that the representing measure has atomic part $\sum_j c_j \delta_{s_j}$ with real constant term $b$, and line 1180 states the representing measure on $\mathbb{R}$ when $a > 0$.
- **Issue**: Because the Herglotz–Nevanlinna atomic kernel is $\phi_s(z) = \frac{1 + s z}{s - z}$ rather than $\frac{1}{s - z}$, partial-fraction matching uses the identity
  $$\frac{c_j}{s_j - z} = \frac{c_j s_j}{1 + s_j^2} + \frac{c_j}{1 + s_j^2}\,\phi_{s_j}(z).$$
  Consequently, the finite representing Radon measure on $\overline{\mathbb{R}} = \mathbb{R} \sqcup \{\infty\}$ is $a\,\delta_\infty + \sum_j \frac{c_j}{1 + s_j^2}\,\delta_{s_j}$ (carrying an atom of mass $a$ at $\infty$ when $a > 0$), and the real constant term is $\mathrm{Re}\,f(i) = b + \sum_j \frac{c_j s_j}{1 + s_j^2}$.
- **Counterexample and formalization**:
  - [`RationalEndofunctions.lean`](Papers/arxiv_2504_07617/RationalEndofunctions.lean): `isEndofunction_and_representingMeasure_real_rational` establishes the exact representing measure $a\,\delta_\infty + \sum_{s \in S} \frac{c_s}{1 + s^2}\delta_s$ and constant term $b + \sum_{s \in S} \frac{c_s s}{1 + s^2}$, and `real_rational_unscaled_measure_counterexample` exhibits $f(z) = \frac{1}{1 - z}$ (where $\lambda = \frac{1}{2}\delta_1 \neq \delta_1$ and $\mathrm{Re}\,f(i) = \frac{1}{2} \neq 0$).

## Source & Attribution

- **Title**: Möbius transformation and the integral representation of endofunctions
- **Authors**: Tomohiro Hayashi, Shigeru Yamagami
- **Copyright**: Copyright © 2025 Tomohiro Hayashi and Shigeru Yamagami
- **arXiv E-print**: `arXiv:2504.07617v2` (<https://arxiv.org/abs/2504.07617v2>)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical URL <https://creativecommons.org/licenses/by/4.0/>, legal code <https://creativecommons.org/licenses/by/4.0/legalcode>
- **Warranty Disclaimer**: Provided as-is without warranties of any kind in accordance with CC BY 4.0 Section 5 (Disclaimer of Warranties and Limitation of Liability).
- **Adaptation & Modification Notice**: This directory contains an AI-generated Lean 4 formalization and accompanying documentation adapted from the original LaTeX preprint (`endofunction.tex`). Mathematical definitions, theorem statements, and proofs were translated into Lean 4, and minor mathematical inaccuracies identified during formalization are documented and repaired in `## Formalization Notes`.
- **Non-Endorsement**: No endorsement by the original authors or by Creative Commons is implied.
