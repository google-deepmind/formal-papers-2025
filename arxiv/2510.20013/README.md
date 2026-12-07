# Counterexample to majority optimality in NICD with erasures

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Paata Ivanisvili and Xinyuan Xie, *Counterexample to majority optimality in NICD with erasures* (`arXiv:2510.20013v1`, source file `Version4-3.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Literal uniqueness clause in Section 4 Theorem (`Version4-3.tex:188-193`)

- **Source location**: `Version4-3.tex` (`arXiv:2510.20013v1`), Section 4 Theorem (lines 188–193) and its proof (line 201).
- **Note**: The compiled theorem states that for fixed odd $n$, there exists $p_0(n) > 0$ such that for all $p \in (0, p_0)$,
  $$\Phi_p(\mathrm{Maj}_n) > \Phi_p(f) \qquad \text{for all unbiased } f \neq \mathrm{Maj}_n.$$
  As noted in the proof itself (line 201), both unbiasedness and $\Phi_p$ are invariant under flipping signs of individual coordinates ($x \mapsto (\varepsilon_1 x_1, \dots, \varepsilon_n x_n)$ for $\varepsilon \in \{-1, 1\}^n$) as well as global negation ($f \mapsto -f$, which agrees with flipping all $n$ coordinates of $\mathrm{Maj}_n$ when $n$ is odd). Consequently, for every odd $n$, the function $f = -\mathrm{Maj}_n$ (and more generally any signed majority $x \mapsto \mathrm{Maj}_n(\varepsilon_1 x_1, \dots, \varepsilon_n x_n)$ with $\varepsilon \neq (1, \dots, 1)$) is $\{\pm 1\}$-valued and unbiased, satisfies $f \neq \mathrm{Maj}_n$, and attains $\Phi_p(f) = \Phi_p(\mathrm{Maj}_n)$ for every $p \in \mathbb{R}$.
- **Counterexample in Lean**:
  - `Papers.arxiv_2510_20013.neg_majorityBool_counterexample` proves for all odd $n$ and all $p \in \mathbb{R}$ that $-\mathrm{Maj}_n$ is Boolean-valued (`IsBoolValued`), unbiased (`isUnbiased`), distinct from $\mathrm{Maj}_n$, and satisfies $\Phi_p(-\mathrm{Maj}_n) = \Phi_p(\mathrm{Maj}_n)$.
  - `Papers.arxiv_2510_20013.not_strict_unique_literal` provides a counterexample to the literal existential uniqueness statement under all standing hypotheses (`Odd n`, `IsBoolValued f`, `isUnbiased f`, `f ≠ majorityBool n`).
- **Formalized statement**:
  - `Papers.arxiv_2510_20013.exists_threshold_majorityBool_optimal` and `Papers.arxiv_2510_20013.exists_threshold_majorityBool_eq_iff` formalize the exact small-$p$ optimality theorem: for fixed odd $n$, there exists $p_0 > 0$ such that for all $p \in (0, p_0)$ and every unbiased Boolean function $f$, $\Phi_p(f) \le \Phi_p(\mathrm{Maj}_n)$, with equality if and only if $f$ is a signed majority function (`isSignedMajorityBool n f`) and strict inequality $\Phi_p(f) < \Phi_p(\mathrm{Maj}_n)$ otherwise.

## Source & Attribution

- **Title**: *Counterexample to majority optimality in NICD with erasures*
- **Author(s)**: Paata Ivanisvili, Xinyuan Xie
- **Copyright**: Copyright © 2025 Paata Ivanisvili, Xinyuan Xie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.20013 (`arXiv:2510.20013v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Results

All compiled mathematical definitions, lemmas, theorems, and explicit Appendix A calculations from Sections 1–4 and Appendix A of `Version4-3.tex` (`arXiv:2510.20013v1`) are formalized in `namespace Papers.arxiv_2510_20013` under standard Lean axioms (including a direct proof of O'Donnell's level-1 Fourier maximization theorem, Lemma 2). A minor uniqueness discrepancy in the statement of the Section 4 theorem—where coordinate sign flips and global negation such as $-\mathrm{Maj}_n$ attain the same objective $\Phi_p$ as $\mathrm{Maj}_n$—is documented with a counterexample and amended statement in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2510_20013.lean`](Papers/arxiv_2510_20013/): top-level module importing all paper submodules.
- [`Papers/arxiv_2510_20013/Defs.lean`](Papers/arxiv_2510_20013/Defs.lean):
  - `isUnbiased`, `isUnbiased_of_antipodal_neg`: unbiased Boolean functions ($\mathbb{E}[f] = 0$) and oddness sufficiency.
  - `multilinearExt`, `multilinearExt_boolSign`, `multilinearExt_unique`, `multilinearExt_eq_cubeExpect_prod`, `abs_multilinearExt_le_one_of_isBoolValued`: multilinear polynomial extension on $[-1, 1]^n$.
  - `erasureCoordWeight`, `erasureWeight`, `erasurePMF`: independent ternary erasure distribution with $\Pr[z_i = \pm 1] = p/2$ and $\Pr[z_i = 0] = 1 - p$.
  - `erasureObj`, `erasureObj_eq_pmf_expect`, `erasureObj_neg`, `erasureObj_xorVec`, `erasureNoiseStab_eq_noiseStab`: NICD erasure objective $\Phi_p(f) = \mathbb{E}_z[|f(z)|]$, sign-flip invariance, and $\mathbb{E}_z[f(z)^2] = \mathrm{Stab}_p(f)$.
  - `majorityBool`, `signedMajorityBool`, `isSignedMajorityBool`: majority functions $\mathrm{Maj}_n$ and their coordinate sign-flipped variants.
- [`Papers/arxiv_2510_20013/Counterexample.lean`](Papers/arxiv_2510_20013/Counterexample.lean):
  - `erasureObj_le_sqrt_noiseStab`: Section 3 Cauchy–Schwarz inequality $\Phi_p(f) \le \sqrt{\mathrm{Stab}_p(f)}$.
  - `counterexampleFn`: the $5$-bit linear threshold function $f(x) = \mathrm{sgn}(x_1 - 3x_2 + x_3 - x_4 + 3x_5)$, proven Boolean-valued, odd, and unbiased.
  - `multilinearExt_majorityBool_three`, `multilinearExt_majorityBool_five`, `counterexampleFn_eq_composed_majorityBool_three`, `multilinearExt_counterexampleFn`: Appendix A multilinear expansions and composed-majority factorization.
  - `jainCounterexampleFn`, `exists_perm_xorVec_jainCounterexampleFn_eq_counterexampleFn`: Section 3 permutation and sign-flip equivalence with $\mathrm{sgn}(2y_1 + 2y_2 + y_3 + y_4 + y_5)$.
  - `erasureObj_majorityBool_five`, `erasureObj_counterexampleFn`: exact degree-$5$ polynomials for $\Phi_p(\mathrm{Maj}_5)$ and $\Phi_p(f)$.
  - `theorem_counterexample_at_two_fifths`, `not_majorityBool_optimal_five_two_fifths`, `not_signedMajorityBool_optimal_five_two_fifths`: proof of Section 2 Theorem establishing $\Phi_{0.40}(f) = 2689/6250 > 5363/12500 = \Phi_{0.40}(\mathrm{Maj}_5)$.
- [`Papers/arxiv_2510_20013/SmallErasureOptimality.lean`](Papers/arxiv_2510_20013/SmallErasureOptimality.lean):
  - `abs_erasureObj_sub_firstOrder_le`: Section 4 Lemma 1 ($\bigl|\Phi_p(f) - p \sum_{i=1}^n |\widehat{f}(\{i\})|\bigr| \le ((n - 1)\sqrt{n} + \binom{n}{2})p^2$).
  - `sum_levelOne_fourierCoeff_le_majorityBool`, `sum_levelOne_fourierCoeff_eq_majorityBool_iff`, `sum_levelOne_fourierCoeff_lt_majorityBool`: Section 4 Lemma 2 (O'Donnell Theorem 2.33) and signed-majority corollaries.
  - `neg_majorityBool_counterexample`, `not_strict_unique_literal`: counterexample $-\mathrm{Maj}_n$ showing strict inequality fails for literal $f \neq \mathrm{Maj}_n$.
  - `exists_threshold_majorityBool_optimal`, `exists_threshold_majorityBool_eq_iff`, `nonvacuity_smallErasureOptimality`: repaired Section 4 optimality theorem up to coordinate sign flips (`isSignedMajorityBool`).

## Verification

Verified under Lean `v4.36.0` (`warningAsError = true`, standard Lean axioms only):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2510_20013
lake exe axioms --module Papers.arxiv_2510_20013
```
