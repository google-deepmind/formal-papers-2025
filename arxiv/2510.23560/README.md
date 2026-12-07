# Formalization of `arXiv:2510.23560v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Asena Çetinkaya and Şahsene Altınkaya, *"Briot-Bouquet differential
subordinations of analytic functions involving the Mittag-Leffler function defined in Cardioid
domain"* (`arXiv:2510.23560v1`), proved entirely under **standard Lean axioms** (zero custom axioms
or megatheorems).

## Source & Attribution

- **Title**: *Briot-Bouquet differential subordinations of analytic functions involving the
  Mittag-Leffler function defined in Cardioid domain*
- **Author(s)**: Asena Çetinkaya (Asena Cetinkaya), Şahsene Altınkaya (Sahsene Altinkaya)
- **Copyright**: Copyright © 2025 Asena Çetinkaya (Asena Cetinkaya), Şahsene Altınkaya (Sahsene Altinkaya) (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.23560 (`arXiv:2510.23560v1`); arXiv math.CV
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes)
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

Every definition, cited foundational lemma, and numbered theorem in `arXiv:2510.23560v1` is
formalized faithfully on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Foundational differential subordination lemmas (Section 1, Lemmas 1.2 and 1.3)** are proved in
  full generality in `PaperLib.Analysis.UnivalentFunctions`:
  - `PaperLib.Analysis.UnivalentFunctions.DifferentialSubordinationExtra`: Study's sub-disc convexity
    criterion and converse, Miller–Mocanu Fundamental Lemma, and general convex-image ODE
    subordination.
  - `PaperLib.Analysis.UnivalentFunctions.HallenbeckRuscheweyh`: Lemma 1.2 (Hallenbeck–Ruscheweyh
    linear differential subordination, convexity preservation, Euler integral form, and best
    dominance).
  - `PaperLib.Analysis.UnivalentFunctions.BriotBouquetExt`: Lemma 1.3 (Miller–Mocanu Briot–Bouquet
    differential subordination, exponential kernel, closed-form integral solution, uniqueness, and
    best dominance).
- **Section 1 definitions and Section 2–3 operators** (`Cardioid.lean`, `Operators.lean`): Ma–Minda
  and Janowski starlike classes, the cardioid map $h_c(z) = 1 + \frac{4}{3}z + \frac{2}{3}z^2$, its
  univalence, starlikeness with respect to $1$, boundary equation, non-convexity on $\mathbb{D}$,
  half-disc convexity of $h_c(z/2)$, the normalized Prabhakar kernel $\mathbb{E}^\gamma_{\alpha,\beta}$,
  the Raducanu Mittag-Leffler operator $\mathcal{E}^\gamma_{\alpha,\beta}$, the cardioid class
  $\mathcal{S}^\gamma_{\alpha,\beta}(h_c)$ (Definition 1.1), the Bernardi–Libera–Livingston
  operator $\mathcal{L}_\sigma$, and all contiguous differential and intertwining identities.
- **Section 2 linear differential subordinations** (`LinearSubordination.lean`): Theorems 2.1, 2.2,
  and 2.3 are proved in their sharp repaired form on the convexity disc $|z| < 1/2$ together with
  sharpness witnesses ($x \to (-1/2)^+$), global full-disc lower bounds on $\mathbb{D}$, and
  universal full-disc counterexamples refuting the stated bound on $\mathbb{D}$.
- **Section 3 Briot–Bouquet differential subordinations** (`BriotBouquet.lean`,
  `LiteralCounterexample.lean`, `HallenbeckCounterexample.lean`,
  `BriotBouquetCounterexamples.lean`): Theorems 3.1 (with hypothesis repaired to
  $\mathcal{S}^{\gamma+1}_{\alpha,\beta}(h_c)$), 3.2, and 3.3 are proved on the convexity disc
  $|z| < 1/2$ with exact integral best dominants and Noshiro–Warschawski univalence, alongside
  genuine-carrier counterexamples refuting the literal Theorem 3.1 hypothesis, unconvex
  Hallenbeck–Ruscheweyh subordination for $h_c$, and the full-unit-disc statements of Theorems 3.1
  (repaired), 3.2, and 3.3. See [Formalization Notes](#formalization-notes) for exact compiled locations and details.

## Module Map

All declarations in `Papers/arxiv-2510.23560/` live strictly inside `namespace Papers.arxiv_2510_23560`
and are re-exported by [`Papers/arxiv-2510.23560.lean`](Papers/arxiv_2510_23560/):

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv-2510.23560/Cardioid.lean` | Ma–Minda and Janowski starlike classes, cardioid map $h_c$, geometry, non-convexity on $\mathbb{D}$, radial bounds, and convexity of $h_c(z/2)$ |
| `Papers/arxiv-2510.23560/Operators.lean` | Prabhakar kernel, Raducanu operator $\mathcal{E}^\gamma_{\alpha,\beta}$, class $\mathcal{S}^\gamma_{\alpha,\beta}(h_c)$ (Def. 1.1), Bernardi operator $\mathcal{L}_\sigma$, contiguous recurrences, and polynomial preimages |
| `Papers/arxiv-2510.23560/LinearSubordination.lean` | Theorems 2.1, 2.2, and 2.3 (sharp half-disc bounds, sharpness as $x \to (-1/2)^+$, global $\mathbb{D}$ bounds, and universal $\mathbb{D}$ counterexamples) |
| `Papers/arxiv-2510.23560/BriotBouquet.lean` | Cardioid Briot–Bouquet solutions $q_c(z/2)$, Noshiro–Warschawski univalence, repaired Theorems 3.1, 3.2, and 3.3 on $|z| < 1/2$, and joint non-identity inhabitation witness |
| `Papers/arxiv-2510.23560/LiteralCounterexample.lean` | Taylor polynomial truncation preserving cardioid starlikeness and counterexample to the literal Theorem 3.1 hypothesis |
| `Papers/arxiv-2510.23560/HallenbeckCounterexample.lean` | Asymptotic Laplace kernel, rational Schwarz map, and counterexample to unconvex Hallenbeck–Ruscheweyh subordination for $h_c$ on $\mathbb{D}$ |
| `Papers/arxiv-2510.23560/BriotBouquetCounterexamples.lean` | Full-unit-disc counterexamples to Theorems 3.3, 3.2, and repaired Theorem 3.1 |
| `Papers/arxiv-2510.23560.lean` | Top-level umbrella importing all modules of the formalization |

## Companion `PaperLib` Modules

- `PaperLib/Analysis/UnivalentFunctions/DifferentialSubordinationExtra.lean`
- `PaperLib/Analysis/UnivalentFunctions/HallenbeckRuscheweyh.lean`
- `PaperLib/Analysis/UnivalentFunctions/BriotBouquetExt.lean`

## Formalization Notes

This document records mathematical discrepancies identified during the Lean 4 formalization of
Asena Çetinkaya and Şahsene Altınkaya, *"Briot-Bouquet differential subordinations of analytic
functions involving the Mittag-Leffler function defined in Cardioid domain"*, `arXiv:2510.23560v1`
(`tex.tex`). Every item below concerns a compiled claim that is
false under the paper's standing assumptions (`α, β, γ > 0`, `σ > -1`), together with a verified
counterexample on the full unit disc $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$ and a sharp
repaired statement proved under standard Lean axioms.

---

### 1. Non-convexity of $h_c(\mathbb{D})$ and failure of unconvex Hallenbeck–Ruscheweyh subordination

- **Compiled locations**: `arXiv:2510.23560v1`, Section 2 (proofs of Theorems 2.1–2.3 applying
  Lemma 1.2 to $h_c$ on $\mathbb{D}$) and Section 3 (proofs of Theorems 3.1, 3.2, and 3.3, asserting
  that $h_c(z) = 1 + \frac{4}{3}z + \frac{2}{3}z^2$ is convex univalent in $\mathbb{D}$, and in
  Theorem 3.1 that $P(z) = \frac{4}{3}z + \frac{2}{3}z^2 + \gamma$ and $1/P(z)$ are convex).
- **Issue**: The cardioid image $h_c(\mathbb{D})$ is starlike with respect to $1$ but is **not**
  convex on the full unit disc $\mathbb{D}$ (its boundary has a cusp at $h_c(-1) = 1/3$). Because
  Lemma 1.2 (Hallenbeck–Ruscheweyh) and Lemma 1.3 (Miller–Mocanu) require $h$ to be convex
  univalent on $\mathbb{D}$, neither lemma applies directly to $h_c$ on $\mathbb{D}$. Moreover, the
  conclusion of Hallenbeck–Ruscheweyh subordination itself fails for $h_c$ on $\mathbb{D}$.
- **Verified counterexamples**:
  - `Papers.arxiv_2510_23560.not_convex_image_cardioidMap_ball` (`Cardioid.lean`): proves
    `¬ Convex ℝ (cardioidMap '' Metric.ball (0 : ℂ) 1)`.
  - `Papers.arxiv_2510_23560.hallenbeckRuscheweyh_cardioid_counterexample`
    (`HallenbeckCounterexample.lean`): exhibits a real parameter $c \ge 1$ and a holomorphic
    function $\phi$ on $\mathbb{D}$ with $\phi(0) = 1$ such that
    $\phi(z) + c^{-1} z \phi'(z) \prec h_c(z)$, yet $\phi(\mathbb{D}) \not\subseteq h_c(\mathbb{D})$
    and hence $\phi \not\prec h_c$.
- **Sharp repair**: The radius of convexity of $h_c$ is $1/2$: the rescaled map
  `cardioidHalfMap z = cardioidMap (z / 2)` is convex univalent on $\mathbb{D}$
  (`convex_image_cardioidHalfMap_ball` in `Cardioid.lean`).

---

### 2. Section 2 (Theorems 2.1, 2.2, and 2.3): full-disc failure, half-disc repair, and sharpness limit

- **Compiled locations**: `arXiv:2510.23560v1`, Section 2:
  - Theorem 2.1 (equations (2.1), (2.2), (2.4), and sharpness display),
  - Theorem 2.2 (equations (2.5), (2.6), (2.7), and sharpness display),
  - Theorem 2.3 (equations (2.10), (2.11)).
- **Issue**:
  1. The proofs invoke the radial real-part minimum
     $\min_{|z|=r}\operatorname{Re}(h_c(z)) = h_c(-r) = 1 - \frac{4}{3}r + \frac{2}{3}r^2$, which
     holds only for $0 \le r \le 1/2$ (for every $r \in (1/2, 1)$, $\operatorname{Re}(h_c(z))$
     attains strictly smaller values on $|z| = r$, verified in `re_cardioidMap_lt_at_half_circle`),
     and pass to the limit $r \to (1/2)^-$ while asserting that the resulting lower bound
     $\bigl(I(c)\bigr)^{1/\zeta}$ holds on the full unit disc $\mathbb{D}$.
  2. For every admissible real parameter tuple ($\alpha, \beta, \gamma, \lambda > 0$, $\sigma > -1$,
     $\zeta \ge 1$, with $0 < \lambda < 1$ in Theorem 2.3), the extremal cubic polynomial
     $f \in \mathcal{A}$ satisfies the subordination hypothesis identically on $\mathbb{D}$ yet
     achieves equality at $z = -1/2 \in \mathbb{D}$ and strictly violates the stated lower bound at
     $z = -3/4 \in \mathbb{D}$.
  3. In the sharpness arguments of Theorems 2.1 and 2.2, the limit is written as $z \to (1/2)^-$,
     whereas the infimal value is approached along the negative real axis as $x \to (-1/2)^+$.
- **Verified counterexamples** (`LinearSubordination.lean`):
  - `Papers.arxiv_2510_23560.theorem_2_1_unitDisc_counterexample`
  - `Papers.arxiv_2510_23560.theorem_2_2_unitDisc_counterexample`
  - `Papers.arxiv_2510_23560.theorem_2_3_unitDisc_counterexample`
- **Sharp repairs** (`LinearSubordination.lean`):
  - **On the convexity disc $|z| < 1/2$**: the exact stated lower bounds hold strictly and are sharp
    as $x \to (-1/2)^+$ (`theorem_2_1_halfDisc`, `theorem_2_1_sharp`, `theorem_2_2_halfDisc`,
    `theorem_2_2_sharp`, `theorem_2_3_halfDisc`, `theorem_2_3_sharp`).
  - **On the full unit disc $\mathbb{D}$**: the weaker global lower bound
    $\bigl(\frac{4}{3(c + 2)}\bigr)^{1/\zeta}$ holds for all $z \in \mathbb{D}$
    (`theorem_2_1_globalBound`, `theorem_2_2_globalBound`, `theorem_2_3_globalBound`, with
    $c = \gamma/\lambda$, $\beta/(\lambda\alpha)$, and $(\sigma+1)/(1-\lambda)$ respectively).

---

### 3. Section 3, Theorem 3.1: index mismatch in the hypothesis ($\gamma$ vs. $\gamma + 1$)

- **Compiled location**: `arXiv:2510.23560v1`, Section 3, Theorem 3.1 vs. equation (3.3).
- **Issue**: The theorem statement assumes $f \in \mathcal{S}^\gamma_{\alpha,\beta}(h_c)$, whereas
  the proof step (3.3) uses
  $z(\mathcal{E}^{\gamma+1}_{\alpha,\beta}f(z))'/\mathcal{E}^{\gamma+1}_{\alpha,\beta}f(z) \prec h_c(z)$,
  which is the defining condition of $\mathcal{S}^{\gamma+1}_{\alpha,\beta}(h_c)$. Under the literal
  hypothesis $f \in \mathcal{S}^\gamma_{\alpha,\beta}(h_c)$, the conclusion
  $z(\mathcal{E}^\gamma_{\alpha,\beta}f(z))'/\mathcal{E}^\gamma_{\alpha,\beta}f(z) \prec q(z)$ is
  false for every real $\alpha, \beta > 0$ and $\gamma \ge 1$ (since $|q'(0)| = \frac{4\gamma}{3(\gamma+1)} < \frac{4}{3} = |h_c'(0)|$, whereas elements of $\mathcal{S}^\gamma_{\alpha,\beta}(h_c)$ can have derivative modulus arbitrarily close to $4/3$ at $0$).
  (Separately, the concluding display on line 514 omits the factor $2$ in the quadratic term of
  $h_c$, printing $1 + 4z/3 + z^2/3$ instead of $1 + 4z/3 + 2z^2/3$.)
- **Verified counterexample**:
  - `Papers.arxiv_2510_23560.theorem_3_1_literal_counterexample` (`LiteralCounterexample.lean`):
    constructs, for every real $\alpha, \beta > 0$ and $\gamma \ge 1$, a polynomial
    $f \in \mathcal{S}^\gamma_{\alpha,\beta}(h_c)$ satisfying all stated conditions of Theorem 3.1
    whose normalized logarithmic derivative is not subordinate to $q$.

---

### 4. Section 3 (Theorems 3.1 repaired, 3.2, and 3.3): full-unit-disc failure and half-disc repair

- **Compiled locations**: `arXiv:2510.23560v1`, Section 3:
  - Theorem 3.1 (equations (3.1), (3.2), even with hypothesis repaired to
    $f \in \mathcal{S}^{\gamma+1}_{\alpha,\beta}(h_c)$),
  - Theorem 3.2 (equations (3.5), (3.6)),
  - Theorem 3.3 (equations (3.9), (3.10)).
- **Issue**: Even after correcting the hypothesis of Theorem 3.1 to
  $f \in \mathcal{S}^{\gamma+1}_{\alpha,\beta}(h_c)$, none of Theorems 3.1, 3.2, or 3.3 holds on
  the full unit disc $\mathbb{D}$: because $h_c(\mathbb{D})$ is non-convex, the Bernardi integral
  operator does not preserve $\mathcal{S}^\ast(h_c)$ on $\mathbb{D}$ for large parameter values, so
  the target normalized logarithmic derivative fails to be subordinate even to $h_c$ (and hence to
  the proposed dominant $q$, $q_1$, or $q_2$).
- **Verified counterexamples** (`BriotBouquetCounterexamples.lean`):
  - `Papers.arxiv_2510_23560.theorem_3_3_unitDisc_counterexample`: for every $\alpha, \beta, \gamma > 0$,
    exhibits $\sigma \ge 0$ and $f \in \mathcal{S}^\gamma_{\alpha,\beta}(h_c)$ satisfying all
    hypotheses of Theorem 3.3 with $\mathcal{L}_\sigma f \notin \mathcal{S}^\gamma_{\alpha,\beta}(h_c)$.
  - `Papers.arxiv_2510_23560.theorem_3_2_unitDisc_counterexample`: for every $\alpha, \gamma > 0$,
    exhibits $\beta > 0$ with $\beta/\alpha \ge 1$ and $f \in \mathcal{S}^\gamma_{\alpha,\beta}(h_c)$
    satisfying all hypotheses of Theorem 3.2 whose $\mathcal{E}^\gamma_{\alpha,\beta+1} f$
    normalized logarithmic derivative is not subordinate to $h_c$.
  - `Papers.arxiv_2510_23560.theorem_3_1_repaired_unitDisc_counterexample`: for every
    $\alpha, \beta > 0$, exhibits $\gamma \ge 1$ and $f \in \mathcal{S}^{\gamma+1}_{\alpha,\beta}(h_c)$
    satisfying all repaired hypotheses of Theorem 3.1 whose $\mathcal{E}^\gamma_{\alpha,\beta} f$
    normalized logarithmic derivative is not subordinate to $h_c$.
- **Sharp repairs** (`BriotBouquet.lean`):
  - Passing to the radius-$1/2$ convexity disc ($z \mapsto \phi(z/2)$ and $h_c(z/2)$), the
    rescaled Briot–Bouquet solution `cardioidBriotBouquetHalf c z = cardioidBriotBouquet c (z / 2)`
    is holomorphic and univalent on $\mathbb{D}$ for every real $c \ge 1$ via the Noshiro–Warschawski
    criterion (`re_deriv_cardioidBriotBouquetHalf_pos`, `injOn_cardioidBriotBouquetHalf_ball`),
    matches the exact Miller–Mocanu integral formula (`cardioidBriotBouquetHalf_eq_briotBouquetSolution`,
    `cardioidBriotBouquet_ofReal_pos`), and yields the repaired subordination chains and best-dominant
    properties in `theorem_3_1_repaired_halfDisc`, `theorem_3_2_repaired_halfDisc`, and
    `theorem_3_3_repaired_halfDisc`, with joint non-identity inhabitation established in
    `exists_ne_id_theorem_3_3_hypotheses`.
