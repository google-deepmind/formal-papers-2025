# Variational Principles Using a Non-Symmetric Non-Triangular Distance (`arXiv:2504.20575v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Variational principles using a non-symmetric non-triangular distance* by Natthaya Boonyam, Parin Chaipunya, and Poom Kumam (`arXiv:2504.20575v1`). All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2504_20575` and exported via `Papers/arxiv_2504_20575.lean`.

## Formalization Notes

All items below are checked against the compiled LaTeX source `main.tex` (`arXiv:2504.20575v1`).

### 1. Missing Properness Condition in Weak Borwein–Preiss Principle (Section 3, Theorem 3.2)

- **Source location**: `main.tex`, Section 3, Theorem 3.2 (`\label{thm: bpvp weak form}`, lines 527–534).
- **Note**: Theorem 3.2 states that for any right sequentially $d$-lower semicontinuous function $f \colon X \to \mathbb{R} \cup \{+\infty\}$ bounded from below and any sequence $(\delta_i)_{i=0}^\infty$ of positive reals, there exists a sequence $(z_i)_{i=0}^\infty$ right $d$-convergent to $\bar{z} \in X$ such that $f(\cdot) + \sum_{k=0}^\infty \delta_k d(\cdot, z_k)$ has a *unique* minimizer $\bar{z}$. When $f \equiv +\infty$ on a space $X$ with at least two points (so the implicit properness assumption $f \not\equiv +\infty$ of Theorem 3.1's hypothesis $f(z_0) < \inf_X f + \varepsilon$ is violated), the perturbed functional equals $+\infty$ identically on $X$, so every point is a global minimizer and no unique minimizer exists.
- **Counterexample and formalization**: `Papers.arxiv_2504_20575.not_borwein_preiss_weak_const_top` establishes this on $(\mathbb{R}, D_4)$ with $f \equiv +\infty$. Adding the standard properness condition $\exists x \in X,\, f(x) \ne \top$ yields `Papers.arxiv_2504_20575.borwein_preiss_weak`.

### 2. Omitted Local Triangle Inequality in Ekeland Variational Principles (Section 4, Theorems 4.1 & 4.2)

- **Source location**: `main.tex`, Section 4, Theorem 4.1 (`\label{thm: evp}`, lines 547–606, especially lines 578, 585, 587, 592) and Theorem 4.2 (`\label{thm: evp weak}`, lines 609–617).
- **Note**: The proof of Theorem 4.1 defines $S_i := \{z \in X \mid f(z) + \varepsilon d(z, z_i) \le f(z_i)\}$ and invokes nestedness $S_j \subseteq S_{j-1}$ (`main.tex` lines 578, 587, 592), which in the classical Ekeland proof relies on $d(z, z_{i-1}) \le d(z, z_i) + d(z_i, z_{i-1})$. Without any triangle-type bound on $d$, nestedness fails and both Theorems 4.1 and 4.2 are false even on the smooth Bregman spaces explicitly highlighted in Section 2 (`main.tex` line 310).
- **Counterexample and formalization**: On $(\mathbb{R}, D_4)$ equipped with the quartic Bregman divergence $D_4(x, y) = \frac{1}{4} x^4 - \frac{1}{4} y^4 - y^3(x - y)$ (which is right complete, right Hausdorff, and jointly right sequentially continuous) and $f(x) = e^{-x}$ with $\varepsilon = 1$, $D_4(\bar{z} + h, \bar{z}) = O(h^2)$ as $h \downarrow 0$ while $(e^{-x})'(\bar{z}) = -e^{-\bar{z}} < 0$, so no $\bar{z} \in \mathbb{R}$ satisfies $f(\bar{z}) \le f(z) + D_4(z, \bar{z})$ for all $z \in \mathbb{R}$ (`Papers.arxiv_2504_20575.not_ekeland_and_not_ekeland_weak_realQuarticBregman`). `Papers.arxiv_2504_20575.ekeland_iff_isLocallyTriangular_one` proves that the unit-threshold local triangle inequality `IsLocallyTriangular d 1` ($d(x, y) + d(y, z) < 1 \implies d(x, z) \le d(x, y) + d(y, z)$) is both necessary and sufficient for Theorem 4.1, and `IsLocallyTriangular d r` for some $r > 0$ suffices for Theorem 4.2 (`ekeland_weak`, `ekeland_weak_swapped`), while admitting genuinely non-symmetric, globally non-triangular distances such as $d_{\mathrm{loc}}(x, y) = |x - y| + \max(0, x - y - 1)$ (`ekeland_asymLocalDist_witness`).

### 3. Directional Completeness, Local Triangularity, Properness, and Endpoint Inclusion in Caristi's Theorem (Section 5, Theorem 5.1)

- **Source location**: `main.tex`, Section 5, Theorem 5.1 (lines 627–664).
- **Discrepancies**:
  1. **Left vs. right completeness and continuity**: The product distance $\rho((x, y), (x', y')) := d(x', x) + d(y', y)$ (`main.tex` line 636) reverses the argument order of $d$, so right $\rho$-convergence $\lim_{i \to \infty} \rho((\bar{x}, \bar{y}), (x_i, y_i)) = 0$ and right $\rho$-Cauchyness in $X \times X$ are equivalent to *left* $d$-convergence and *left* $d$-Cauchyness in $X$, not right $d$-convergence/Cauchyness (`main.tex` line 628). On $\mathbb{N}$ with $d(m, n) = 0$ ($m = n$), $2^{-m}$ ($m < n$), $1$ ($m > n$), $d$ is right complete, right Hausdorff, and jointly right sequentially continuous, $\varphi(n) = 2^{1 - n}$, and $T(n) = \{n + 1\}$ has closed graph in $(X \times X, \rho)$ and satisfies $\varphi(n + 1) = \varphi(n) - d(n, n + 1)$, yet $\mathrm{fix}(T) = \emptyset$ (`Papers.arxiv_2504_20575.not_caristi_of_not_leftComplete`).
  2. **Local triangularity**: Because the proof applies Theorem 4.2 to $(X \times X, \rho)$, a local triangle threshold `IsLocallyTriangular d r` ($r > 0$) is required; on $(\mathbb{R}, D_4)$ with $\varphi(x) = e^{-x}$ and $T(x) = \{x + e^{-x}/(5(x^2 + 1))\}$, all stated assumptions of Theorem 5.1 hold yet $\mathrm{fix}(T) = \emptyset$ (`Papers.arxiv_2504_20575.not_caristi_realQuarticBregman`).
  3. **Nonempty values and properness**: If $T(x) = \emptyset$ for some $x$ or $\varphi \equiv +\infty$ on the domain of $T$, the Caristi inequality holds vacuously while $\mathrm{fix}(T) = \emptyset$ (`Papers.arxiv_2504_20575.not_caristi_empty_or_top`).
  4. **Endpoints vs. fixed points ($\mathrm{end}(T) \ne \emptyset$ vs. $\mathrm{fix}(T) = \mathrm{end}(T)$)**: The variational proof shows that the specific point $\bar{y}$ produced by Ekeland's principle satisfies $T(\bar{y}) = \{\bar{y}\}$, i.e., $\mathrm{end}(T) \ne \emptyset$ (hence $\mathrm{fix}(T) \ne \emptyset$), rather than $\mathrm{fix}(T) = \mathrm{end}(T)$. On a two-point discrete metric space $\{0, 1\}$ with $\varphi(0) = 1$, $\varphi(1) = 0$, $T(0) = \{0, 1\}$, and $T(1) = \{1\}$, all hypotheses hold yet $0 \in \mathrm{fix}(T) \setminus \mathrm{end}(T)$ (`Papers.arxiv_2504_20575.not_fix_eq_end_caristi`).
- **Formalization**: `Papers.arxiv_2504_20575.caristi_fixed_point` states and proves the sharp set-valued Caristi theorem under left completeness, left Hausdorffness, joint left sequential continuity, `IsLocallyTriangular d r` ($r > 0$), properness of $\varphi$, and nonempty-valuedness of $T$, concluding `(endPoints T).Nonempty ∧ (fixedPoints T).Nonempty`.

### 4. Minor Typographical Notes

- **Section 2, Definition 2.2 (`main.tex` lines 319 and 321)**: The displayed limits write $d(x, x_i)$ and $d(x_i, x)$ in place of the declared limit symbol $\bar{x}$; subsequent definitions and proofs evaluate at $\bar{x}$.
- **Section 4, Theorem 4.1 proof (`main.tex` line 572)**: Writes $\delta_0 / 2$ for $\varepsilon / 2$.
- **Section 6, Theorem 6.1 proof (`main.tex` line 692)**: Writes $-\varepsilon d(y, x_i)$ for $-\varepsilon_i d(y, x_i)$.

## Source & Attribution

- **Title**: *Variational principles using a non-symmetric non-triangular distance*
- **Author(s)**: Natthaya Boonyam, Parin Chaipunya, Poom Kumam
- **Copyright**: Copyright © 2025 Natthaya Boonyam, Parin Chaipunya, Poom Kumam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.20575 (`arXiv:2504.20575v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The formalization covers all definitions, preliminary lemmas, variational principles, fixed-point and equilibrium applications, and symmetrization remarks of `arXiv:2504.20575v1`:

1. **Synthetic directional distance theory (`Defs.lean`, Section 2 & concluding remark)**:
   - Point-separating nonnegative distance functions $d \colon X \times X \to [0, \infty)$ ($d(x, y) = 0 \iff x = y$), without symmetry or the triangle inequality (`IsDistanceFunction`).
   - Right and left $d$-convergence, $d$-Cauchy sequences, $d$-Hausdorffness, and $d$-completeness (`RightConvergesTo`, `LeftConvergesTo`, `IsRightCauchySeq`, `IsLeftCauchySeq`, `IsRightHausdorff`, `IsLeftHausdorff`, `IsRightComplete`, `IsLeftComplete`).
   - Directional sequential continuity, lower semicontinuity, and upper semicontinuity for extended-real functions $f \colon X \to \mathbb{R} \cup \{+\infty\}$ (`WithTop ℝ`), separate and joint sequential continuity/semicontinuity of $d$, right sequential closedness and compactness, closedness of sublevel sets (Lemma 2.6), right $d$-balls, the generalized Cantor intersection lemma (Lemma 2.7), additive symmetrization $\tilde{d}(x, y) = d(x, y) + d(y, x)$, and the non-symmetric non-triangular quartic Bregman divergence $D_4(x, y) = \frac{1}{4} x^4 - \frac{1}{4} y^4 - y^3 (x - y)$ on $\mathbb{R}$.
2. **Borwein–Preiss variational principles (`BorweinPreiss.lean`, Section 3)**:
   - Strong Borwein–Preiss variational principle (`borwein_preiss`, Theorem 3.1) for right complete, right Hausdorff, separately right sequentially $d$-lower semicontinuous distance spaces.
   - Weak Borwein–Preiss variational principle (`borwein_preiss_weak`, Theorem 3.2) for proper ($f \not\equiv +\infty$) bounded-below right sequentially $d$-lower semicontinuous functions, paired with a counterexample when properness is omitted (`not_borwein_preiss_weak_const_top`) and an intended-domain witness on $(\mathbb{R}, D_4)$ (`borwein_preiss_realQuarticBregman_witness`).
3. **Ekeland variational principles (`Ekeland.lean`, Section 4)**:
   - Local oriented triangle inequality `IsLocallyTriangular d r` ($d(x, y) + d(y, z) < r \implies d(x, z) \le d(x, y) + d(y, z)$).
   - Repaired strong Ekeland variational principle (`ekeland`, Theorem 4.1) under `IsLocallyTriangular d 1`, together with a proof that `IsLocallyTriangular d 1` is both necessary and sufficient (`ekeland_iff_isLocallyTriangular_one`).
   - Repaired weak Ekeland variational principles (`ekeland_weak` and `ekeland_weak_swapped`, Theorem 4.2) under `IsLocallyTriangular d r` for any $r > 0$.
   - Genuine counterexample (`not_ekeland_and_not_ekeland_weak_realQuarticBregman`) on $(\mathbb{R}, D_4)$ with $f(x) = e^{-x}$ and $\varepsilon = 1$, plus an intended-domain witness on the genuinely non-symmetric, globally non-triangular distance $d_{\mathrm{loc}}(x, y) = |x - y| + \max(0, x - y - 1)$ (`ekeland_asymLocalDist_witness`).
4. **Set-valued Caristi fixed point theorem (`Caristi.lean`, Section 5)**:
   - Swapped product distance $\rho((x, y), (x', y')) = d(x', x) + d(y', y)$ on $X \times X$ (`swapProdDist`), fixed-point set $\mathrm{fix}(T)$, and endpoint set $\mathrm{end}(T)$.
   - Repaired set-valued Caristi fixed point theorem (`caristi_fixed_point`, Theorem 5.1) proving $\mathrm{end}(T) \ne \emptyset$ and $\mathrm{fix}(T) \ne \emptyset$, accompanied by counterexamples (`not_caristi_realQuarticBregman`, `not_caristi_of_not_leftComplete`, `not_fix_eq_end_caristi`) and a non-singleton set-valued witness on $(\mathbb{R}, d_{\mathrm{loc}})$ (`caristi_asymLocalDist_witness`).
5. **Equilibrium problems (`Equilibrium.lean`, Section 6)**:
   - Equilibrium solution set $\mathrm{ep}(F, C) = \{x \in C \mid \forall y \in C,\, 0 \le F(x, y)\}$ (`equilibriumSet`).
   - Existence of equilibria (`equilibrium_existence`, Theorem 6.1) proved unconditionally on any nonempty right sequentially $d$-compact space satisfying the lower potential estimate $F(x, y) \ge \varphi(y) - \varphi(x)$, alongside the Ekeland-sequence approximation proof (`equilibrium_existence_via_ekeland`) when `IsLocallyTriangular d r` holds and a compact Bregman witness on $([0, 1], D_4)$ (`equilibrium_realQuarticBregman_witness`).

## Module Map

| Source section | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 2 & concluding remark | `Papers/arxiv_2504_20575/Defs.lean` | `IsDistanceFunction`, `RightConvergesTo`, `LeftConvergesTo`, `IsRightHausdorff`, `IsRightComplete`, `IsRightSeqLSC`, `IsRightSeqClosed`, `IsRightSeqCompact`, `isRightSeqClosed_sublevelSet`, `cantor_intersection`, `symmetrizeDist`, `realQuarticBregman` |
| Section 3 (Theorems 3.1–3.2) | `Papers/arxiv_2504_20575/BorweinPreiss.lean` | `bpPerturbation`, `borwein_preiss`, `borwein_preiss_weak`, `not_borwein_preiss_weak_const_top`, `borwein_preiss_realQuarticBregman_witness` |
| Section 4 (Theorems 4.1–4.2) | `Papers/arxiv_2504_20575/Ekeland.lean` | `IsLocallyTriangular`, `ekeland`, `ekeland_iff_isLocallyTriangular_one`, `ekeland_weak`, `ekeland_weak_swapped`, `not_ekeland_and_not_ekeland_weak_realQuarticBregman`, `asymLocalDist`, `ekeland_asymLocalDist_witness` |
| Section 5 (Theorem 5.1) | `Papers/arxiv_2504_20575/Caristi.lean` | `swapProdDist`, `fixedPoints`, `endPoints`, `caristi_fixed_point`, `not_caristi_realQuarticBregman`, `not_caristi_of_not_leftComplete`, `not_fix_eq_end_caristi`, `caristi_asymLocalDist_witness` |
| Section 6 (Theorem 6.1) | `Papers/arxiv_2504_20575/Equilibrium.lean` | `equilibriumSet`, `equilibrium_existence`, `equilibrium_existence_via_ekeland`, `equilibrium_realQuarticBregman_witness` |
| Barrel export | `Papers/arxiv_2504_20575.lean` | Re-exports `Defs`, `BorweinPreiss`, `Ekeland`, `Caristi`, and `Equilibrium` |

See `## Formalization Notes` for detailed formalization notes and statement refinements.
