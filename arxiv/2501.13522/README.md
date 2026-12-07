# Fractional Divisibility of Spheres with Partially Generic Sets of Rotations

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jan Grebík, Christian Ikenmeyer, and Oleg Pikhurko, *Fractional divisibility of spheres with partially generic sets of rotations* (`arXiv:2501.13522v2`; published in *Fundamenta Mathematicae*, 2026).

## Formalization Notes

Source: `IMPAN_paper.tex` (*Fractional divisibility of spheres with partially generic sets of rotations*, Jan Grebík, Christian Ikenmeyer, and Oleg Pikhurko, `arXiv:2501.13522v2`; published in *Fundamenta Mathematicae*, 2026, `https://doi.org/10.4064/fm250401-28-4`).

### 1. Proof of Proposition 1.3: Polar-Angle Sector and Comparison with Earlier Draft Formula

- **Bundled source (`arXiv:2501.13522v2`, `IMPAN_paper.tex`)**: In Section 3 (Proof of Proposition 1.3), for arbitrary $d, r \ge 2$ and planar rotations $\gamma_1, \dots, \gamma_r \in \mathrm{SO}(d)$ of the $(x_1, x_2)$-plane by angles $\frac{2\pi m}{r}$ ($m \in \{0, \dots, r - 1\}$), the paper defines $f : \mathbb{S}^{d-1} \to \{0, 1\}$ by setting $f(\mathbf{x}) := 1$ if there are $\rho > 0$ and $\theta \in [0, 2\pi / r)$ such that $(x_1, x_2) = (\rho \cos \theta, \rho \sin \theta)$, and $f(\mathbf{x}) := 0$ otherwise. This Borel polar-angle sector is formalized directly as `Papers.arxiv_2501_13522.repairedLowerBoundSet` in [LowerBounds.lean](Papers/arxiv_2501_13522/LowerBounds.lean); its rotated translates under `Papers.arxiv_2501_13522.sourceLowerBoundRotations` partition $\mathbb{S}^{d-1} \setminus \{x_1 = x_2 = 0\}$ everywhere (and partition $\mathbb{S}^1$ everywhere when $d = 2$), yielding `isFractionallyDivisible_sourceLowerBoundRotations`, `isMeasurablyDivisible_sourceLowerBoundRotations_fin_two`, and Proposition 1.3 (`one_le_ftop`, `one_le_fmeas`).
- **Earlier draft comparison (`arXiv:2501.13522v1` / `main.tex`)**: An earlier draft of the preprint defined the indicator using the condition $x_1 \ne 0$ and $\arctan(x_2 / x_1) \in [0, 1/r)$ instead of polar coordinates with $\theta \in [0, 2\pi / r)$. Because $\arctan(x_2 / x_1)$ is $\pi$-periodic on $(-\pi/2, \pi/2)$ and the upper endpoint $1/r$ omits the factor $2\pi$, every shifted copy of that earlier indicator vanishes on the nonempty positive-measure open sector
  $$U := \left\{\mathbf{x} \in \mathbb{S}^{d-1} \;\middle|\; x_1 > 0,\ x_2 > 0,\ \arctan(x_2 / x_1) \in \left(\frac{1}{r}, \frac{\pi}{r}\right)\right\}.$$
  This earlier draft formula was already updated to polar coordinates in `arXiv:2501.13522v2` (`IMPAN_paper.tex`). For completeness, [LowerBounds.lean](Papers/arxiv_2501_13522/LowerBounds.lean) retains a formal analysis of the earlier $\arctan$ expression (`Papers.arxiv_2501_13522.sourceLowerBoundFun`, `not_ae_sum_rotActFun_sourceLowerBoundFun_eq_one`, and `not_sum_rotActLp_sourceLowerBoundFun_eq_one`), confirming why the polar-angle formulation in `arXiv:2501.13522v2` is needed.

### 2. Zero Loci on $\mathrm{SO}(d)^\ell$ via Cayley Charts

In Section 3 (Proof of Theorem 1.2), the source proves that the polynomial zero locus $Z_n \subsetneq \mathrm{SO}(d)^\ell$ is Haar-null and meagre via semialgebraic stratification and differential-form Haar integration. In [CayleyZeroLocus.lean](Papers/arxiv_2501_13522/CayleyZeroLocus.lean), we give a self-contained Lean 4 proof of the same statement using translated orthogonal Cayley charts on $\mathrm{SO}(d)^\ell$, denominator-cleared polynomial pullbacks, and the $\ell \binom{d}{2}$-dimensional Hausdorff measure on the Frobenius embedding.

## Source & Attribution

- **Title**: *Fractional divisibility of spheres with partially generic sets of rotations*
- **Author(s)**: Jan Grebík, Christian Ikenmeyer, Oleg Pikhurko
- **Copyright**: Copyright © 2025–2026 Jan Grebík, Christian Ikenmeyer, Oleg Pikhurko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.13522v2 (`arXiv:2501.13522v2`); DOI: https://doi.org/10.4064/fm250401-28-4; *Fundamenta Mathematicae* (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every compiled definition, lemma, proposition, theorem, remark, corollary, and exact genericity-threshold identity in `IMPAN_paper.tex` (`arXiv:2501.13522v2`):

- **Definitions & Preliminaries (Section 1 & Section 2)**: spherical surface measure $\mu$ on $\mathbb{S}^{d-1}$, shift actions on functions and $L^2(\mathbb{S}^{d-1}, \mu)$, fractional divisibility $\mathcal{D}_{d,r}$, measurable divisibility and its implication to fractional divisibility, tuple-concatenation sections $\mathcal{D}_{d,r}(\gamma')$, and genericity threshold functions $f^{\mathrm{top}}(d,r)$ and $f^{\mathrm{Haar}}(d,r)$.
- **Spherical Harmonics (Lemma 2.1)**: coordinate-axis pushforward density $\rho(t) = \sigma_{d-1}(1 - t^2)^{(d-3)/2}$ (equation (2.1)), normalized Gegenbauer polynomials $P_n$ and their Gram–Schmidt uniqueness, and all six parts (i)–(vi) of Lemma 2.1.
- **Characterization & Measurability (Lemma 3.1, Remark 3.2)**: non-invertibility of the harmonic shift operator $\mathbf{L}_n$ (Lemma 3.1), everywhere-positive bounded polynomial witnesses (Remark 3.2), shift Gram matrix determinant criterion, Borel/$F_\sigma$ measurability of $\mathcal{D}_{d,r}$, and Kuratowski–Ulam / Fubini–Tonelli section monotonicity.
- **Zero Loci on $\mathrm{SO}(d)^\ell$**: unconditional proof that proper real polynomial zero loci on $\mathrm{SO}(d)^\ell$ are closed, nowhere dense (hence meagre), and product Haar null using translated orthogonal Cayley charts and $\ell \binom{d}{2}$-dimensional Hausdorff measure on the Frobenius embedding.
- **Main Results (Theorem 1.2, Corollary 1.1)**: general upper bound $\lfloor r / 2 \rfloor$ and planar finite-$Z_n$ / countable-section bound $1$ (Theorem 1.2), together with Baire meagerness and Haar nullity of $\mathcal{D}_{d,r}$ (Corollary 1.1).
- **Lower Bounds & Exact Values (Proposition 1.3)**: general lower bound $1 \le f^{\mathrm{top}}(d,r), f^{\mathrm{Haar}}(d,r)$, odd-dimension $r = 4$ lower bound $2 \le f^{\mathrm{top}}(d,4), f^{\mathrm{Haar}}(d,4)$ (Proposition 1.3), exact equalities for $d = 2$, $r = 3$, and $(d\text{ odd}, r = 4)$, and a formal comparison against the earlier draft $\arctan$ formula (see `## Formalization Notes`).

All declarations are proved unconditionally in Lean 4 using **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only, with no extra axioms and no `sorry`.

## Module Map

- [Papers/arxiv_2501_13522.lean](Papers/arxiv_2501_13522/) — top-level umbrella re-exporting all paper modules.
- [Defs.lean](Papers/arxiv_2501_13522/Defs.lean) — spherical measure $\mu$, product Haar probability measure on $\mathrm{SO}(d)^r$, shift actions, fractional/measurable divisibility, sections, $f^{\mathrm{top}}$/$f^{\mathrm{Haar}}$, axis density $\rho$, and harmonic dimensions $N_n$.
- [CayleyZeroLocus.lean](Papers/arxiv_2501_13522/CayleyZeroLocus.lean) — translated Cayley charts on $\mathrm{SO}(d)^\ell$ and meagerness / Haar nullity of proper multivariate polynomial zero loci.
- [Harmonics.lean](Papers/arxiv_2501_13522/Harmonics.lean) — pushforward density (equation (2.1)), normalized Gegenbauer polynomials $P_n$, Gram–Schmidt characterization, and Lemma 2.1 (i)–(vi).
- [Characterization.lean](Papers/arxiv_2501_13522/Characterization.lean) — Lemma 3.1, Remark 3.2, shift Gram matrix `shiftGramMatrix`, Borel measurability of $\mathcal{D}_{d,r}$, and Kuratowski–Ulam / Fubini–Tonelli section monotonicity.
- [MainTheorem.lean](Papers/arxiv_2501_13522/MainTheorem.lean) — polynomial determinant `shiftGramPoly`, $\lfloor r/2 \rfloor$ section theorem (`isMeagre_and_null_divisibilitySection_half`), planar finite-$Z_n$ and countable-section analysis for $d = 2$ (`isMeagre_and_null_divisibilitySection_fin_two`), Theorem 1.2, and Corollary 1.1.
- [LowerBounds.lean](Papers/arxiv_2501_13522/LowerBounds.lean) — Proposition 1.3, exact threshold identities, and formal analysis of the earlier draft $\arctan$ indicator formula.
