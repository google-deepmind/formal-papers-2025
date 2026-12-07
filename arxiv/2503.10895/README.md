# Formalization of `arXiv:2503.10895` — Expansion in Distance Matrices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of John Byrne, Jacob Johnston, Carl Schildkraut, and Michael Tait,
*Expansion in Distance Matrices* (`arXiv:2503.10895`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

## Scope

Every definition, lemma, theorem, corollary, and conjecture statement in the compiled source (`latex.tex`) is formalized on canonical `Mathlib` and `PaperLib` carriers (`SimpleGraph`, `completeBipartiteGraph`, `SimpleGraph.addCayley`, `SimpleGraph.mulCayley`, `SimpleGraph.normDistLapMatrix`, `SimpleGraph.normDistLapEigenvalue`, `MetricSpace`, `AddChar`, and `Matrix.IsHermitian.eigenvaluesInc`):

- **Cheeger constant of $\mathcal{D}^{\mathcal{L}}$**: Lemmas 3.1–3.2, Theorems 3.3–3.4, Theorem 1.1, and Corollary 3.5 (`h_G > 1/3`, with exact even/odd lower bounds and equality characterizations).
- **Preliminaries**: Lemma 2.1 (Courant–Fischer variational characterization for finite metric spaces and connected graphs), Theorem 2.2 and Eq. (1) (both directions of Cheeger's inequality $h_G^2 / 2 \le \partial_2 \le 2 h_G$), Eq. (2) (volume decomposition), Lemma 2.4 (spectrum of abelian circulant matrices), and Eq. (3) (spectrum of translation-invariant metrics on finite abelian groups).
- **General spectral gap**: Lemmas 4.1–4.2, Theorem 1.2, and Theorem 5.1 ($\partial_2 \ge \frac{9 - 4\sqrt{2}}{7}$ for all connected finite graphs and finite metric spaces, plus the $1/18$ bound via Cheeger's inequality).
- **Abelian Cayley graphs and translation-invariant metrics**: Lemmas 4.3–4.4, Theorem 1.4, and Theorem 5.2 ($\partial_2 \ge 2/3$, sharpening to $\partial_2 > 0.718$ for odd-order abelian groups), together with the formal statement of Conjecture 1.3 (`TwoThirdsConjecture : Prop`).
- **Source discrepancies**: Two minor literal-statement discrepancies in intermediate statements (Lemma 2.4's sign for non-even $f$, and Theorem 3.4's edge threshold $2m + 1$ vs. $2m = n - 1$) are formally documented with counterexamples and sharp repairs in [Formalization Notes](#formalization-notes). All headline theorems hold verbatim.

## Module Map

| Module | Contents |
|---|---|
| `Papers/arxiv_2503_10895.lean` | Public root export module |
| `Papers/arxiv_2503_10895/Defs.lean` | Distance volume, conductance, Cheeger constant, Eq. (2), finite-metric normalized distance Laplacian, graph–metric bridge, abelian circulant matrix, and `TwoThirdsConjecture` |
| `Papers/arxiv_2503_10895/CourantFischer.lean` | Spectral bounds (`[0, 2]`, `∂_1 = 0`, `∂_2 > 0`) and Lemma 2.1 (Courant–Fischer for metric spaces and graphs) |
| `Papers/arxiv_2503_10895/CheegerInequality.lean` | Theorem 2.2 and Eq. (1) (`h_G^2 / 2 ≤ ∂_2 ≤ 2 h_G`) |
| `Papers/arxiv_2503_10895/AbelianCirculant.lean` | Lemma 2.4 (counterexample + repaired sharp eigenbasis and spectrum) and Eq. (3) for translation-invariant metrics |
| `Papers/arxiv_2503_10895/Cheeger.lean` | Lemmas 3.1–3.2, Theorems 3.3–3.4 (counterexample + sharp repair), Theorem 1.1, and Corollary 3.5 |
| `Papers/arxiv_2503_10895/SpectralGapGeneral.lean` | Lemmas 4.1–4.2, Theorem 1.2, Theorem 5.1, numerical bounds, and the `1/18` Cheeger corollary |
| `Papers/arxiv_2503_10895/SpectralGapCayley.lean` | Constant `C₁`, Eq. (5), Lemma 4.4, Lemma 4.3, Theorem 5.2, Theorem 1.4 (additive and multiplicative Cayley graphs), and non-vacuity witnesses |

## Main Declaration Index

| Paper Item (`latex.tex`) | Lean Declaration (`Papers.arxiv_2503_10895.*`) |
|---|---|
| Theorem 1.1 (`cheeger constant theorem`, L113) | `cheeger_constant_theorem` |
| Eq. (1) (`cheeger inequality`, L127) | `cheeger_inequality_lower`, `cheeger_inequality_upper` |
| Theorem 1.2 (`spectral gap theorem`, L132) | `spectral_gap_theorem` |
| Conjecture 1.3 (`2/3 conjecture`, L141) | `TwoThirdsConjecture` |
| Theorem 1.4 (`2/3 theorem`, L150) | `two_thirds_theorem_addCayley`, `two_thirds_theorem_mulCayley` |
| Lemma 2.1 (`Courant-Fischer`, L174) | `metricSpectralGap_eq_sInf_orthog`, `metricSpectralGap_eq_sSup_sInf`, `graph_courant_fischer` |
| Theorem 2.2 (`Cheeger inequality`, L193) | `cheeger_inequality_lower` |
| Eq. (2) (`volume equality`, L199) | `distVol_eq_distSum_add_cut` |
| Lemma 2.4 (`Cayley spectrum`, L209) | `cayley_spectrum_literal_sign_counterexample`, `abelianCirculantMatrix_mulVec_addChar`, `abelianCirculantMatrix_mulVec_addChar_neg`, `abelianCirculantMatrix_mulVec_addChar_of_even`, `abelianCirculantMatrix_eigenbasis`, `addChar_orthogonality`, `hasEigenvalue_abelianCirculantMatrix_iff` |
| Lemma 3.1 (`triangle inequality`, L220) | `distSum_le_triangle_bound`, `distSum_eq_triangle_bound_iff` |
| Lemma 3.2 (`equality case of triangle inequality`, L232) | `equality_case_of_triangle_inequality` |
| Theorem 3.3 (`minimum Cheeger constant even`, L285) | `minimum_cheeger_constant_even_le`, `minimum_cheeger_constant_even_eq_iff` |
| Theorem 3.4 (`minimum Cheeger constant odd`, L310) | `minimum_cheeger_constant_odd_le`, `minimum_cheeger_constant_odd_eq_iff`, `minimum_cheeger_odd_literal_counterexample` |
| Corollary 3.5 (`1/3 lower bound`, L341) | `cheeger_gt_one_third`, `cheeger_ge_one_third` |
| Lemma 4.1 (`semidefinite inequalities`, L361) | `semidefinite_inequality_graph`, `semidefinite_inequality_metric` |
| Lemma 4.2 (`lin comb`, L379) | `lin_comb_graph`, `lin_comb_metric` |
| Eq. (3) (`Cayley eigs`, L434) | `metricNormDistLap_eigenvalueSet_translation_invariant`, `metricNormDistLap_eigenvalue_translation_invariant` |
| Lemma 4.3 (`Cayley optimization`, L438) | `cayley_optimization_order_two`, `cayley_optimization_order_gt_two` |
| Lemma 4.4 (`g computation`, L484) | `g_computation` |
| Theorem 5.1 (`spectral gap theorem metric spaces`, L526) | `spectral_gap_theorem_metric_spaces` |
| Theorem 5.2 (`2/3 theorem metric spaces`, L529) | `two_thirds_theorem_metric_spaces` |

## Source & Attribution

- **Title**: *Expansion in Distance Matrices*
- **Author(s)**: John Byrne, Jacob Johnston, Carl Schildkraut, Michael Tait
- **Copyright**: Copyright © 2025 John Byrne, Jacob Johnston, Carl Schildkraut, Michael Tait (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.10895 (`arXiv:2503.10895v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

*Expansion in Distance Matrices* — John Byrne, Jacob Johnston, Carl Schildkraut, Michael Tait (`arXiv:2503.10895`).

Two minor discrepancies between literal statements in the compiled source (`latex.tex`) and the mathematical facts proved in the paper were identified and resolved with formal counterexamples and sharp repairs under standard Lean axioms. All main theorems of the paper (Theorems 1.1, 1.2, 1.4, 2.2, 3.3, 5.1, 5.2, and Corollary 3.5) hold verbatim.

### 1. Lemma 2.4 (`\label{Cayley spectrum}`, `latex.tex:209-211`)

- **Compiled statement**: For an additive abelian group $\Gamma$, an arbitrary function $f : \Gamma \to \mathbb{C}$, the $\Gamma$-circulant matrix $(M_f)_{u,v} = f(u - v)$, and a character $\chi : \Gamma \to \mathbb{C}^\times$, Lemma 2.4 states that the vector $(\chi(v))_v$ is an eigenvector of $M_f$ with eigenvalue $\sum_{v \in \Gamma} f(v)\chi(v)$.
- **Discrepancy**: Substituting $w = u - v$ in $(M_f \chi)_u = \sum_{v \in \Gamma} f(u - v)\chi(v)$ yields
  $$\sum_{w \in \Gamma} f(w)\chi(u - w) = \left(\sum_{w \in \Gamma} f(w)\chi(-w)\right)\chi(u).$$
  When $f$ is not even ($f(-v) \neq f(v)$), the eigenvalue associated to $(\chi(v))_v$ is $\sum_{v \in \Gamma} f(v)\chi(-v)$ rather than $\sum_{v \in \Gamma} f(v)\chi(v)$ (whereas $(\chi(-v))_v$ is an eigenvector with eigenvalue $\sum_{v \in \Gamma} f(v)\chi(v)$).
- **Formal counterexample**: `Papers.arxiv_2503_10895.cayley_spectrum_literal_sign_counterexample` (`Papers/arxiv_2503_10895/AbelianCirculant.lean`) exhibits $\Gamma = \mathbb{Z}/3\mathbb{Z}$, $f = \mathbf{1}_{\{1\}}$, and $\chi = \mathrm{ZMod.stdAddChar}$, for which $M_f \chi \neq (\sum_v f(v)\chi(v))\,\chi$.
- **Sharp repair and downstream impact**:
  - `Papers.arxiv_2503_10895.abelianCirculantMatrix_mulVec_addChar`: $M_f \chi = (\sum_v f(v)\chi(-v))\,\chi$ for arbitrary $f$.
  - `Papers.arxiv_2503_10895.abelianCirculantMatrix_mulVec_addChar_neg`: $M_f (\chi \circ \mathrm{neg}) = (\sum_v f(v)\chi(v))\,(\chi \circ \mathrm{neg})$ for arbitrary $f$.
  - `Papers.arxiv_2503_10895.abelianCirculantMatrix_mulVec_addChar_of_even`: for even $f$ ($f(-v) = f(v)$), the literal eigenvalue formula holds on $(\chi(v))_v$.
  - `Papers.arxiv_2503_10895.abelianCirculantMatrix_eigenbasis` and `Papers.arxiv_2503_10895.addChar_orthogonality`: the additive characters `AddChar.complexBasis Γ` form an orthogonal $\mathbb{C}$-eigenbasis of $M_f$ in $\mathbb{C}^\Gamma$ with the repaired eigenvalue formula (reducing to the literal formula for even $f$).
  - `Papers.arxiv_2503_10895.hasEigenvalue_abelianCirculantMatrix_iff`: the set of eigenvalues of $M_f$ is $\{\sum_v f(v)\chi(v) : \chi \in \widehat{\Gamma}\}$.
  - Because the normalized distance Laplacian of a translation-invariant metric is even ($d(0, -v) = d(0, v)$), Equation (3) (`latex.tex:433-435`) and Theorems 1.4 and 5.2 hold verbatim without modification.

### 2. Theorem 3.4 (`\label{minimum Cheeger constant odd}`, `latex.tex:310-312`)

- **Compiled statement**: For a connected graph $G$ on $n = 2m + 1$ vertices with $n \neq 5$, Theorem 3.4 states that $h_G = \frac{n+1}{3n-5}$ if and only if $G$ is obtained from $K_{m,m+1}$ by embedding at most $2m + 1$ edges in the larger part.
- **Discrepancy**: Both Theorem 1.1(ii) (`latex.tex:118`, "at most $n - 1$ edges") and the proof of Theorem 3.4 itself (`latex.tex:325, 336`, "$e(\overline{S}) \le 2m$" and "$e(S) = 2m$") give the sharp edge bound $2m = n - 1$, not $2m + 1$. When $2m + 1$ edges are embedded in the larger part (for $m \ge 4$, where $\binom{m+1}{2} \ge 2m + 1$), the larger part has strictly smaller volume than the smaller part and the Cheeger constant strictly exceeds $\frac{n+1}{3n-5}$.
- **Formal counterexample**: `Papers.arxiv_2503_10895.minimum_cheeger_odd_literal_counterexample` (`Papers/arxiv_2503_10895/Cheeger.lean`) constructs the 9-vertex graph ($m = 4$) obtained from $K_{4,5}$ by adding $9 = 2m + 1$ edges inside the 5-vertex part ($K_5$ minus one edge) and proves $\frac{10}{22} < h_G$.
- **Sharp repair and downstream impact**:
  - `Papers.arxiv_2503_10895.minimum_cheeger_constant_odd_eq_iff` proves the sharp equality characterization with at most $2m = n - 1$ edges in the larger part for all odd $n = 2m + 1 \neq 5$.
  - Theorem 1.1 (`Papers.arxiv_2503_10895.cheeger_constant_theorem`) and Corollary 3.5 (`Papers.arxiv_2503_10895.cheeger_ge_one_third`) hold verbatim.
