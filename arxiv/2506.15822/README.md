# Dynamics for Affine Composition Operators on Weighted Bergman Spaces of a Half-Plane (`arXiv:2506.15822v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Artur Blois and Osmar R. Severiano, *Dynamics for affine composition
operators on weighted Bergman space of a half plane* (`arXiv:2506.15822v1`), proved strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external
megatheorems. Note that the literal equivalence in Proposition 3.6 (`main.tex:329-339`) is
formally refuted (`Papers.arxiv_2506_15822.not_prop36_literal`, with sharp repaired
characterizations proved and no affected downstream dependencies) and Theorem 2.1(ii)
(`main.tex:189`) is repaired with a formal counterexample (`## Formalization Notes`), while every other result
in the paper is proved as stated.

## Scope & Summary

Every sound definition, lemma, proposition, theorem, and corollary of `arXiv:2506.15822v1` is
formalized on the canonical right half-plane weighted Bergman Hilbert space
`Complex.HalfPlaneWeightedBergmanSpace α` ($\alpha > -1$), together with the Paley–Wiener Laplace
isometric equivalence, reproducing kernels, and $L^2(\mathbb{R})$ logarithmic conjugation proved
from first principles.

Two mathematical discrepancies were identified in the compiled source (`main.tex`):

1. **Theorem 2.1(ii) (`main.tex:189`)** states $\sigma(C_{w+b}) = \{e^{i b t} : t \ge 0\} \cup \{0\}$
   (omitting $b \in \mathbb{C}_+$), which is false on the right half-plane $\mathbb{C}_+$. We prove
   a counterexample (`Papers.arxiv_2506_15822.not_spectrum_parabolic_literal_ii`) and the sharp
   repaired spectrum $\{e^{-b t} : t \ge 0\} \cup \{0\}$ for $\mathrm{Re}(b) > 0$
   (`Papers.arxiv_2506_15822.spectrum_parabolic_pos_re`).
2. **Proposition 3.6 (`main.tex:329-339`)** claims that uniform positive expansivity, positive
   expansivity, and $a \in (0, 1)$ are equivalent for all $a > 0$ and $\mathrm{Re}(b) \ge 0$.
   This equivalence is false whenever $a \in (0, 1)$ and $\mathrm{Re}(b) > 0$. We formally refute
   the literal statement under all standing hypotheses and prove the sharp repaired
   characterizations for both positive expansivity and uniform positive expansivity.

See [Formalization Notes](#formalization-notes) for full details.

## Module Structure

- `Papers/arxiv_2506_15822.lean`: Public umbrella re-exporting all paper modules.
- `Papers/arxiv_2506_15822/Defs.lean`: Affine symbols $\phi(w) = a w + b$, iterates (eq. (2.4)),
  `laplaceAffineOp`, `affineCompOp`, `affineCompEquiv`, `realLineAffineOp`, Proposition 3.1 norm
  estimates, and linear dynamics definitions (Definitions 2.3–2.7, canonical pseudo-orbit eq. (2.5)).
- `Papers/arxiv_2506_15822/SpectrumAndNormality.lean`: Theorem 2.1 (i, literal counterexample,
  repaired ii), Theorem 2.2 (i, ii), invertibility and hyperbolicity criteria, Proposition 3.7
  (normality and unitarity).
- `Papers/arxiv_2506_15822/DynamicsAndShadowing.lean`: Lemma 3.2, Proposition 3.3, Corollary 3.4,
  Proposition 3.5, Proposition 3.6 (refutation, non-vacuity, and adjusted formulations), Lemma 3.8,
  Theorem 3.9 (direct proof of positive shadowing characterization), Proposition 3.10.

Supporting paper-independent library modules added in `PaperLib`:

- `PaperLib/Analysis/Complex/HalfPlaneSpace/WeightedBergman.lean`: Weighted Bergman Hilbert
  space $\mathcal{A}^2_{\alpha}(\mathbb{C}_+)$, pointwise and vertical-slice bounds, completeness,
  and bounded composition operators.
- `PaperLib/Analysis/Complex/HalfPlaneSpace/WeightedBergmanLaplace.lean`: Weighted Laplace
  measure $\mu_{\alpha}$, Paley–Wiener isometric equivalence, reproducing kernels $k_w^{\alpha}$,
  adjoint action on reproducing kernels, and logarithmic $L^2(\mathbb{R})$ unitary equivalence.

## Result Correspondence

| Paper Item | Lean Declaration (`Papers.arxiv_2506_15822.*`) | Notes |
| --- | --- | --- |
| Eq. (2.4) | `affineSymbol_iterate_eq_one`, `affineSymbol_iterate_ne_one`, `affineCompOp_pow` | Exact |
| Invertibility (`main.tex:184`) | `isUnit_affineCompOp_iff` | Exact |
| Theorem 2.1(i) | `spectrum_parabolic_imag` | Exact |
| Theorem 2.1(ii) | `not_spectrum_parabolic_literal_ii`, `spectrum_parabolic_pos_re` | Literal counterexample + adjusted formulation (`## Formalization Notes`) |
| Theorem 2.2(i)–(ii) | `spectrum_hyperbolic_imag`, `spectrum_hyperbolic_pos_re` | Exact |
| Definitions 2.3–2.7 | `IsIrregularVector`, `IsLiYorkeChaotic`, `IsExpansive`, `IsUniformlyExpansive`, `IsPositivelyExpansive`, `IsUniformlyPositivelyExpansive`, `IsPositivePseudoOrbit`, `canonicalPseudoOrbit`, `HasPositiveShadowing`, `IsAbsolutelyCesaroBounded` | Exact |
| Proposition 3.1(i)–(ii) | `norm_affineCompOp_of_re_eq_zero`, `norm_affineCompOp_le` | Exact |
| Lemma 3.2 | `exists_lower_bound_affineCompOp_pow` | Exact |
| Proposition 3.3 | `not_isIrregularVector_affineCompOp` | Exact |
| Corollary 3.4 | `not_isLiYorkeChaotic_affineCompOp` | Exact |
| Proposition 3.5 | `isUniformlyExpansive_affineCompEquiv_tfae` | Exact |
| Proposition 3.6 | `not_prop36_literal`, `exists_prop36_standing_hypotheses`, `isPositivelyExpansive_affineCompOp_iff`, `isUniformlyPositivelyExpansive_affineCompOp_iff` | Literal statement refuted + adjusted formulations (`## Formalization Notes`) |
| Proposition 3.7 | `isNormal_affineCompOp_iff`, `isStarNormal_affineCompOp_iff` | Exact |
| Lemma 3.8 | `not_hasPositiveShadowing_of_fixed_point` | Exact |
| Theorem 3.9 | `hasPositiveShadowing_affineCompOp_iff` | Exact (proved directly under standard Lean axioms) |
| Proposition 3.10 | `isAbsolutelyCesaroBounded_affineCompOp_iff` | Exact |

## Formalization Notes

This file documents mathematical discrepancies discovered in compiled statements of Artur Blois and
Osmar R. Severiano, *Dynamics for affine composition operators on weighted Bergman space of a half
plane* (`arXiv:2506.15822v1`, `main.tex`).

### 1. Theorem 2.1(ii) (`main.tex:189`, `arXiv:2506.15822v1`) — Exponent Sign and Domain Omission (Repaired)

- **Compiled statement**: For $\phi(w) = w + b$ with $\mathrm{Re}(b) \ge 0$ and $b \ne 0$, item (ii)
  states
  \[
    \sigma(C_{\phi}) = \{e^{i b t}: t \in [0, +\infty)\} \cup \{0\},
  \]
  omitting the domain condition $b \in \mathbb{C}_+$ ($\mathrm{Re}(b) > 0$) and writing $e^{i b t}$
  in place of $e^{-b t}$.
- **Counterexample**: On the open right half-plane $\mathbb{C}_+$, the Laplace transform conjugates
  $C_{w + b}$ on $\mathcal{A}^2_{\alpha}(\mathbb{C}_+)$ to the multiplication operator
  $(M F)(t) = e^{-b t} F(t)$ on $L^2((0, \infty), \mu_{\alpha})$. At $b = 1 \in \mathbb{C}_+$,
  the literal formula yields $\{e^{i t} : t \ge 0\} \cup \{0\} = \mathbb{T} \cup \{0\}$, which
  contains $-1 = e^{i \pi}$, whereas the actual spectrum of $C_{w + 1}$ is $[0, 1] \subset
  \{z \in \mathbb{C}: \mathrm{Re}(z) \ge 0\}$. This counterexample is formally proved for every
  $\alpha > -1$ in `Papers.arxiv_2506_15822.not_spectrum_parabolic_literal_ii` (under standard
  Lean axioms).
- **Formalization**: For every $\alpha > -1$ and $b \in \mathbb{C}$ with $\mathrm{Re}(b) > 0$,
  \[
    \sigma(C_{w + b}) = \{e^{-b t}: t \in [0, +\infty)\} \cup \{0\},
  \]
  proved in `Papers.arxiv_2506_15822.spectrum_parabolic_pos_re`. All downstream arguments in
  Section 3 (notably Theorem 3.9, which only uses $1 \in \sigma(C_{w + b}) \cap \mathbb{T}$) remain
  valid under the repaired spectrum.

### 2. Proposition 3.6 (`main.tex:329-339`, `arXiv:2506.15822v1`) — Uniform Positive Expansivity False for $\mathrm{Re}(b) > 0$ (Refuted and Amended)

- **Compiled statement**: For $\phi(w) = a w + b$ with $a > 0$ and $\mathrm{Re}(b) \ge 0$,
  Proposition 3.6 claims that the following three conditions are equivalent:
  (i) $C_{\phi}$ is uniformly positively expansive on $\mathcal{A}^2_{\alpha}(\mathbb{C}_+)$;
  (ii) $C_{\phi}$ is positively expansive on $\mathcal{A}^2_{\alpha}(\mathbb{C}_+)$;
  (iii) $a \in (0, 1)$.
- **Source of the discrepancy**: The proof of (iii) $\Rightarrow$ (i) (`main.tex:338`) negates
  uniform positive expansivity as: "there exists $f \in \mathcal{A}^2_{\alpha}(\mathbb{C}_+)$ with
  $\|f\| = 1$ such that $\|C_{\phi}^n f\| < 2$ for all $n \in \mathbb{N}$", inverting the
  quantifiers of $\exists n \in \mathbb{N},\; \forall f\; (\|f\| = 1 \Rightarrow \|C_{\phi}^n f\|
  \ge 2)$ (whose actual negation allows $f$ to depend on $n$).
- **Counterexample and formalization**: For every $\alpha > -1$, every $a > 0$, and every $b \in \mathbb{C}$ with
  $\mathrm{Re}(b) > 0$, the operator $C_{\phi}$ is **not** uniformly positively expansive. Indeed,
  for any fixed $n \ge 1$, the Laplace-side norm identity gives
  \[
    \|C_{\phi}^n (\mathcal{L} F)\|^2
    = a^{-(\alpha + 2) n} \int_0^{\infty} e^{-2 \mathrm{Re}(b_n) t} |F(t)|^2\,d\mu_{\alpha}(t),
    \qquad b_n = \frac{1 - a^n}{1 - a} b \text{ (or } n b \text{ if } a = 1\text{)},
  \]
  with $\mathrm{Re}(b_n) > 0$. Choosing unit vectors $F \in L^2((0, \infty), \mu_{\alpha})$
  supported on $(R, R + 1)$ with $R \to \infty$ yields $\inf_{\|f\| = 1} \|C_{\phi}^n f\| = 0$.
  Hence whenever $a \in (0, 1)$ and $\mathrm{Re}(b) > 0$, $C_{\phi}$ is positively expansive yet
  not uniformly positively expansive.
  - Standing-hypothesis non-vacuity: `Papers.arxiv_2506_15822.exists_prop36_standing_hypotheses`
  - Refutation of literal Proposition 3.6: `Papers.arxiv_2506_15822.not_prop36_literal`
  - General non-uniformity for $\mathrm{Re}(b) > 0$:
    `Papers.arxiv_2506_15822.not_isUniformlyPositivelyExpansive_of_re_pos`
  - Explicit separation on $a \in (0, 1), \mathrm{Re}(b) > 0$:
    `Papers.arxiv_2506_15822.isPositivelyExpansive_and_not_uniformly_of_lt_one_re_pos`
- **Adjusted formulations**:
  - Positive expansivity (`(ii) ↔ (iii)`): $C_{\phi}$ is positively expansive if and only if
    $a \in (0, 1)$ (`Papers.arxiv_2506_15822.isPositivelyExpansive_affineCompOp_iff`).
  - Uniform positive expansivity: $C_{\phi}$ is uniformly positively expansive if and only if
    $a \in (0, 1)$ and $\mathrm{Re}(b) = 0$
    (`Papers.arxiv_2506_15822.isUniformlyPositivelyExpansive_affineCompOp_iff`).
- **Downstream impact**: None. No subsequent result in Section 3 (Proposition 3.7, Lemma 3.8,
  Theorem 3.9, Proposition 3.10) depends on Proposition 3.6.

## Source & Attribution

- **Title**: *Dynamics for affine composition operators on weighted Bergman space of a half plane*
- **Author(s)**: Artur Blois, Osmar R. Severiano
- **Copyright**: Copyright © 2025 Artur Blois, Osmar R. Severiano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.15822 (`arXiv:2506.15822v1`); DOI: https://doi.org/10.1007/s00574-025-00491-2; Published on Bulletin of the Brazilian Mathematical Society, 2026 (Rank #176)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
