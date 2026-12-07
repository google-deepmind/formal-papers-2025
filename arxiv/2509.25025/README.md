# Formalization of `arXiv:2509.25025`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Title:** *Note on a conjecture of Sárközy on special sequences*  
**Authors:** Yuchen Ding, Huixi Li, and Zihan Zhang (2025)  
**Source:** [arXiv:2509.25025](https://arxiv.org/abs/2509.25025) (`arXiv:2509.25025v2`, dated `2025-12-09`)  
**Umbrella module:** `Papers.arxiv_2509_25025` (`Papers/arxiv-2509.25025.lean`)

## Formalization Notes

Paper: Yuchen Ding, Huixi Li, and Zihan Zhang, *"Note on a conjecture of Sárközy on special
sequences"*, [arXiv:2509.25025](https://arxiv.org/abs/2509.25025) (`arXiv:2509.25025v2`,
dated `2025-12-09`; submitted `2025-12-06`).

---

### Formalization Note 1: Nonconstant Polynomial Hypothesis in Weyl's Lemma (`Lemma 1`)

### Statement Context (`arXiv:2509.25025`)

* **Lemma 1 (Weyl's equidistribution lemma, `Sarkozy-conjecture-DLZ.tex:149-155`):**
  > Let $f(x) \in \mathbb{Z}[x]$ and $\rho$ be an irrational number. Let $J \subseteq (0,1)$ be a
  > finite union of intervals. Then the asymptotic density of the set
  > $H = \{n \in \mathbb{N} : \{\rho f(n)\} \in J\}$ exists and $d(H) = \mu(J)$.

### Mathematical Analysis

If $f(x) = c \in \mathbb{Z}$ is a constant polynomial ($\deg f = 0$), then $\{\rho f(n)\} = \{\rho c\}$
is independent of $n \in \mathbb{N}$. Hence $H$ is either all of $\mathbb{N}$ (asymptotic density
$1$) or empty (asymptotic density $0$), whereas $\mu(J)$ can take any value in $[0, 1]$. For
instance, at $f(x) = 1$, $\rho = \sqrt{2}$, and $J = (0, 1 / 2)$, we have $1 < \sqrt{2} < 3 / 2$, so
$\{\sqrt{2}\} = \sqrt{2} - 1 \in (0, 1 / 2)$ for every $n \in \mathbb{N}$, giving $H = \mathbb{N}$
and $d(H) = 1 \ne 1 / 2 = \mu(J)$.

### Compiling Lean Counterexample and Amended Theorem

* **Counterexample** (`Papers/arxiv-2509.25025/ErrataWitnesses.lean`):
  `Papers.arxiv_2509_25025.weyl_const_poly_counterexample` proves that $f = 1$, $\rho = \sqrt{2}$, and
  $J = (0, 1 / 2) \subseteq (0, 1)$ satisfy `Irrational (√2 : ℝ)`, order-connectedness, and
  $\mu(J) = 1 / 2$, yet the visit set equals `Set.univ`, has asymptotic density $1$, and does not
  have asymptotic density `volume.real J`.
* **Sharp Amended Theorem** (`Papers/arxiv-2509.25025/Hegyvari.lean`):
  `Papers.arxiv_2509_25025.weyl_equidist_interval_union` and `Papers.arxiv_2509_25025.weyl_equidist_pos_interval_union`
  add the hypothesis `1 ≤ f.natDegree` (and derive it from `Real.hasAsymptoticDensity_fract_mul_intPolynomial_eval_biUnion_Ioo`).

---

### Formalization Note 2: Nonconstant and Nonnegative-Coefficient Hypotheses on $f$ (`Equation (1)`, `Equation (2)`, `Theorem 1`, `Corollary 1`)

### Statement Context (`arXiv:2509.25025`)

* **Hegyvári's existence and optimality statements (Equation (1), Equation (2), Theorem 1, Corollary 1, `Sarkozy-conjecture-DLZ.tex:126-145`):**
  > Let $\alpha > 1$ be an irrational number and $k \ge 2$ a positive integer. Let $f(x)$ be a
  > polynomial with positive integer coefficients.

### Mathematical Analysis

Reading "a polynomial with positive integer coefficients" literally presents two boundary issues:

1. **Constant polynomials are not excluded**: a nonzero constant polynomial such as $f(x) = 1$
   satisfies $\deg f = 0$ and $f_i > 0$ for every $0 \le i \le \deg f$ (and also every nonzero
   coefficient is positive). Yet for $f(x) = 1$, $k = 2$, and $\alpha = \sqrt{2}$, we have
   $\lfloor 2\sqrt{2} \rfloor = 2 = f(a_1) + f(a_2)$ for every $a_1, a_2$. Thus **no** nonempty set
   $A \subseteq \mathbb{N}$ can have its $2$-fold sumset disjoint from
   $\{\lfloor n\sqrt{2} \rfloor : n \in \mathbb{N}\}$, and $A = \mathbb{N}_{>0}$ has upper natural
   density $1 > \frac{1}{2} - \frac{1}{2\sqrt{2}}$ while meeting the Beatty sequence in the finite
   singleton $\{2\}$.
2. **Pure powers such as $f(x) = x^2$**: the paper cites Hegyvári's construction as refuting part 2
   of Conjecture 1 ($a^2 + b^2 = \lfloor n\alpha \rfloor$), which uses $f(x) = x^2$ whose constant
   and linear coefficients are $0$. Thus the intended class is nonconstant polynomials in
   $\mathbb{Z}[X]$ with **nonnegative** coefficients (`1 ≤ f.natDegree` and `∀ i, 0 ≤ f.coeff i`,
   which guarantees positive leading coefficient, $a \le f(a)$ for $a > 0$, and $f(x) = x^2$ as a
   valid instance).

### Compiling Lean Counterexamples and Amended Theorems

* **Counterexamples** (`Papers/arxiv-2509.25025/ErrataWitnesses.lean`):
  * `Papers.arxiv_2509_25025.floor_two_mul_sqrt_two`: proves $\lfloor 2\sqrt{2} \rfloor = 2$.
  * `Papers.arxiv_2509_25025.hegyvari_const_poly_counterexample`: proves that at $f = 1 \in \mathbb{Z}[X]$,
    $k = 2$, and $\alpha = \sqrt{2}$, every coefficient $f_i$ ($0 \le i \le \deg f$) is strictly
    positive and every coefficient is nonnegative, yet no nonempty $A \subseteq \mathbb{N}$ has
    $2$-fold sumset disjoint from $\{\lfloor n\sqrt{2} \rfloor \mid n \in \mathbb{N}\}$.
  * `Papers.arxiv_2509_25025.thm1_const_poly_counterexample`: proves that $A = \mathbb{N}_{>0}$ is infinite
    with $\overline{d}(A) = 1 > \frac{1}{2} - \frac{1}{2\sqrt{2}}$, yet at $f = 1$, $k = 2$,
    $\alpha = \sqrt{2}$ the intersection of its $2$-fold value set with the Beatty sequence is
    finite.
* **Sharp Amended Theorems** (`Papers/arxiv-2509.25025/Hegyvari.lean`, `MainTheorem.lean`):
  `Papers.arxiv_2509_25025.hegyvari_exists_avoiding_beatty`, `Papers.arxiv_2509_25025.infinitely_many_poly_sum_eq_beatty`,
  `Papers.arxiv_2509_25025.hegyvari_k_two`, `Papers.arxiv_2509_25025.isGreatest_density_avoiding_beatty`, and
  `Papers.arxiv_2509_25025.isGreatest_upperNaturalDensity_avoiding_beatty` all assume `1 ≤ f.natDegree` and
  `∀ i, 0 ≤ f.coeff i`.

---

### Formalization Note 3: Finite vs. Countable Open-Interval Covers in Outer Measure (`Proof of Theorem 1`)

### Statement Context (`arXiv:2509.25025`)

* **Proof of Theorem 1 (finite open-interval cover step, `Sarkozy-conjecture-DLZ.tex:259-262`):**
  > Now, by $\mu^*(A_\alpha) \le \frac{1}{k} - \frac{1}{k\alpha}$ and the definition of Lebesgue
  > outer measure, for any $\varepsilon > 0$ there exist finitely many open intervals $I_j$, where
  > $1 \le j \le J$, such that
  > $$A_\alpha \subset \bigcup_{1 \le j \le J} I_j \quad \text{and} \quad \mu\Big(\bigcup_{1 \le j \le J} I_j\Big) < \frac{1}{k} - \frac{1}{k\alpha} + \varepsilon.$$

### Mathematical Analysis

The definition of Lebesgue outer measure $\mu^*(E)$ yields a **countable** cover of $E$ by open
intervals of total length strictly below $\mu^*(E) + \varepsilon$, not in general a **finite** one.
Indeed, the dense countable set $E = (0, 1) \cap \mathbb{Q} \subseteq (0, 1)$ satisfies
$\mu^*(E) = \mu(E) = 0$, whereas every finite cover $S$ of $E$ by open intervals $(a_j, b_j)$ must
also have $\bigcup_{I \in S} \overline{I} \supseteq \overline{E} = [0, 1]$ and therefore satisfies
$\mu\bigl(\bigcup_{I \in S} I\bigr) \ge 1$.

In the setting of Theorem 1, the step is recovered validly by passing to the compact closure
$K := \overline{\mathcal{A}_\alpha} \subseteq \mathbb{T} = \mathbb{R} / \mathbb{Z}$ (where
$\mathcal{A}_\alpha$ is the image of $A' \subseteq A$ modulo $1$). By continuity of $k$-fold
addition on $\mathbb{T}^k$ and closedness of $\mathcal{B}^c$, no $k$-tuple in $K$ sums into
$\mathcal{B} = (1 - 1/\alpha, 1) \bmod 1$, so Ruzsa's sumset lemma gives
$\mu(K) \le \frac{1}{k} - \frac{1}{k\alpha}$. Outer regularity of Haar measure then yields an open
superset $U \supseteq K$ of measure $< \frac{1}{k} - \frac{1}{k\alpha} + \varepsilon$, and
compactness of $K$ extracts a **finite** union $V \subseteq U$ of short open arcs covering
$K \supseteq \mathcal{A}_\alpha$, whose pullback to $(0, 1)$ is a finite union of open intervals
to which Weyl's equidistribution theorem applies.

### Compiling Lean Counterexample and Validated Proof

* **Counterexample** (`Papers/arxiv-2509.25025/ErrataWitnesses.lean`):
  `Papers.arxiv_2509_25025.outerMeasure_finite_open_cover_counterexample` proves that
  $E = (0, 1) \cap \mathbb{Q}$ satisfies `E ⊆ Set.Ioo 0 1` and `MeasureTheory.volume E = 0`, while
  every finite set $S$ of open intervals covering $E$ has `1 ≤ volume (⋃ I ∈ S, I)` and
  `1 ≤ volume.real (⋃ I ∈ S, I)`.
* **Repaired Proof** (`Papers/arxiv-2509.25025/MainTheorem.lean`):
  `Papers.arxiv_2509_25025.infinitely_many_poly_sum_eq_beatty` implements the compact-closure outer-regularity
  and finite open-arc pullback argument unconditionally.

---

### Formalization Note 4: Implicit Nonemptiness Convention in Raikov's Inequality (`Proposition 1`)

### Statement Context (`arXiv:2509.25025`)

* **Proposition 1 (Raikov's sumset inequality, `Sarkozy-conjecture-DLZ.tex:159-164`):**
  > Let $\mathbb{R}$ be the set of real numbers and $\mathbb{T} = \mathbb{R}/\mathbb{Z}$. Then for any
  > $\mathcal{A}, \mathcal{B} \subset \mathbb{T}$ we have
  > $$\mu^*(\mathcal{A} + \mathcal{B}) \ge \min\{\mu^*(\mathcal{A}) + \mu_*(\mathcal{B}), 1\}.$$

### Mathematical Analysis

Raikov's inequality requires $\mathcal{A}$ and $\mathcal{B}$ to be nonempty: if $\mathcal{A} = \mathbb{T}$
and $\mathcal{B} = \emptyset$, then $\mathcal{A} + \mathcal{B} = \emptyset$ has outer measure $0$,
whereas $\min\{\mu^*(\mathbb{T}) + \mu_*(\emptyset), 1\} = \min\{1 + 0, 1\} = 1$. Following standard
additive-combinatorics convention, nonemptiness is implicit in Proposition 1 and is made explicit as
`𝒜.Nonempty` and `ℬ.Nonempty` in `Papers.arxiv_2509_25025.raikov_sumset_measure` and
`Papers.arxiv_2509_25025.raikov_sumset_measure_real` (`Papers/arxiv_2509_25025/RuzsaSumset.lean`).

## Source & Attribution

- **Title**: *Note on a conjecture of Sárközy on special sequences*
- **Author(s)**: Yuchen Ding, Huixi Li, and Zihan Zhang
- **Source**: [https://arxiv.org/abs/2509.25025](https://arxiv.org/abs/2509.25025) (`arXiv:2509.25025v2`, dated `2025-12-09`; submitted `2025-12-06`)
- **Copyright**: Copyright © 2025 Yuchen Ding, Huixi Li, and Zihan Zhang (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2509.25025.lean` and `Papers/arxiv-2509.25025/**/*.lean`) and accompanying [Formalization Notes](#formalization-notes) files are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (and statement discrepancies documented in `## Formalization Notes`). Original paper source files are not redistributed here. Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of `arXiv:2509.25025` in
standard Lean axioms (`[propext, Classical.choice, Quot.sound]`). Every formalizable claim
of the paper is proved unconditionally from `Mathlib`, `TauCeti`, and the supporting modules
listed below:

1. **Raikov's sumset measure inequality on the unit circle (`UnitAddCircle = ℝ ⧸ ℤ`)**: proved
   in `PaperLib.MeasureTheory.Group.Raikov` via outer open regularization, inner compact
   approximation, topological erosion, dyadic cell discretization, and averaging Cauchy–Davenport
   along prime torsion cosets `ZMod p`.
2. **Weyl equidistribution on finite interval unions**: proved in
   `PaperLib.NumberTheory.Equidistribution.IntervalDensity` for irrational multiples of
   nonconstant integer polynomials and arbitrary finite unions of order-connected subsets of
   $(0, 1)$.
3. **Sárközy's Conjecture 47 and Hegyvári's construction**: formalized in
   `Papers/arxiv-2509.25025/Hegyvari.lean`, including the small-slope surjectivity regime
   $0 < \alpha < 1$, Hegyvári's positive-density Beatty-avoiding set of asymptotic density
   $\frac{1}{k} - \frac{1}{k\alpha}$ for all $k \ge 2$ and irrational $\alpha > 1$, and the
   unconditional refutation of Conjecture 47 via $\alpha = \sqrt{2}$, $k = 2$, $f(X) = X^2$, and
   $B = A$.
4. **Ruzsa's multi-fold sumset lemma and general density optimality**: formalized in
   `Papers/arxiv-2509.25025/RuzsaSumset.lean` and `Papers/arxiv-2509.25025/MainTheorem.lean`,
   proving the `k`-fold intersection theorem whenever
   `upperNaturalDensity A > 1 / k - 1 / (k * α)`, the `k = 2` Hegyvári specialization, and
   `IsGreatest` optimality for both asymptotic and upper natural densities.
5. **Counterexamples and formalization notes**: formalized in
   `Papers/arxiv-2509.25025/ErrataWitnesses.lean` and documented in
   `## Formalization Notes`.

## Build

```bash
lake build
```

## Module Layout

| File | Scope |
|:--- |:--- |
| `PaperLib/MeasureTheory/Group/Raikov.lean` | Raikov's sumset measure inequality on `UnitAddCircle` in outer/inner, measurable, and `volume.real` forms, plus positive attainment and nonemptiness-sharpness witnesses. |
| `PaperLib/NumberTheory/Equidistribution/IntervalDensity.lean` | Single-interval and finite-interval-union asymptotic natural density for sequences equidistributed modulo one and nonconstant integer polynomials $\rho f(n)$. |
| `Papers/arxiv-2509.25025/Hegyvari.lean` | `SarkozyConjecture47`, triple-to-value-set equivalences, $0 < \alpha < 1$ Beatty surjectivity, Weyl interval-union density, Hegyvári's construction `hegyvari_exists_avoiding_beatty`, and `not_sarkozyConjecture47`. |
| `Papers/arxiv-2509.25025/RuzsaSumset.lean` | 1-to-1 recalls of Proposition 1 (Raikov) on `UnitAddCircle`, Ruzsa's $k$-fold sumset lemma on `UnitAddCircle` and $(0, 1)$ with a concrete instantiation witness, plus finite open-arc cover and interval-pullback utilities. |
| `Papers/arxiv-2509.25025/MainTheorem.lean` | Compact-closure finite arc-cover proof of `infinitely_many_poly_sum_eq_beatty`, `hegyvari_k_two`, `IsGreatest` density optimality, and a concrete instantiation witness. |
| `Papers/arxiv-2509.25025/ErrataWitnesses.lean` | Compiling witnesses for constant polynomials in Weyl's lemma and Hegyvári/Theorem 1, and the countable-vs-finite open cover discrepancy at $(0, 1) \cap \mathbb{Q}$. |
| `Papers/arxiv-2509.25025.lean` | Umbrella module re-exporting all formalization and witness modules. |

## Paper-to-Lean Correspondence

| Paper item (`arXiv:2509.25025`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| Conjecture 1 (Sárközy, Conjecture 47) | `Papers.arxiv_2509_25025.SarkozyConjecture47`, `Papers.arxiv_2509_25025.sarkozyConjecture47_iff`, `Papers.arxiv_2509_25025.sarkozyConjecture47_mul_eq_iff`, `Papers.arxiv_2509_25025.sarkozyConjecture47_add_sq_eq_iff`, `Papers.arxiv_2509_25025.sarkozyConjecture47_iff_inter_infinite`, `Papers.arxiv_2509_25025.not_sarkozyConjecture47` | Standing positivity assumption $0 < \alpha$ (explicitly indicated by the $0 < \alpha < 1$ remark) is made explicit; refuted via $\alpha = \sqrt{2}$, $k = 2$, $f(X) = X^2$, $B = A$. |
| Remark on $0 < \alpha < 1$ Beatty surjectivity | `Papers.arxiv_2509_25025.exists_int_floor_mul_eq_natCast_of_lt_one`, `Papers.arxiv_2509_25025.beatty_range_eq_univ_of_lt_one`, `Papers.arxiv_2509_25025.sarkozyConjecture47_of_lt_one` | Establishes $\{\lfloor n\alpha \rfloor_+ \mid n \in \mathbb{N}\} = \mathbb{N}$ and trivial validity of both equations for infinite $A, B \subseteq \mathbb{N}$. |
| Hegyvári's construction (Equation 1) | `Papers.arxiv_2509_25025.hegyvari_exists_avoiding_beatty` | Repaired polynomial hypothesis `1 ≤ f.natDegree` and `∀ i, 0 ≤ f.coeff i` (excluding degree-$0$ constants while admitting $f(X) = X^2$). |
| Hegyvári's $k = 2$ optimality (Equation 2) | `Papers.arxiv_2509_25025.hegyvari_k_two`, `Papers.arxiv_2509_25025.infinitely_many_poly_sum_eq_beatty_witness` | Specializes the main intersection theorem to $k = 2$; omits redundant `A.Infinite` since positive upper natural density entails infinitude. |
| Theorem 1 | `Papers.arxiv_2509_25025.infinitely_many_poly_sum_eq_beatty`, `Papers.arxiv_2509_25025.infinitely_many_poly_sum_eq_beatty_witness` | Uses compact closure $K = \overline{\mathcal{A}_\alpha} \subseteq \mathbb{T}$ and outer regularity in place of direct finite open-interval covers from outer measure; includes `1 ≤ f.natDegree` and `∀ i, 0 ≤ f.coeff i`, and omits redundant `A.Infinite` (forced by `upperNaturalDensity A > 1/k - 1/(kα) > 0`). |
| Corollary 1 | `Papers.arxiv_2509_25025.isGreatest_density_avoiding_beatty`, `Papers.arxiv_2509_25025.isGreatest_upperNaturalDensity_avoiding_beatty` | Expressed directly as `IsGreatest` for both asymptotic natural density and upper natural density. |
| Lemma 1 (Weyl) | `Papers.arxiv_2509_25025.weyl_equidist_interval_union`, `Papers.arxiv_2509_25025.weyl_equidist_pos_interval_union` | Requires nonconstant polynomial hypothesis `1 ≤ f.natDegree`; backed by `Real.hasAsymptoticDensity_fract_mul_intPolynomial_eval_biUnion_Ioo`. |
| Proposition 1 (Raikov) | `Papers.arxiv_2509_25025.raikov_sumset_measure`, `Papers.arxiv_2509_25025.raikov_sumset_measure_real` | 1-to-1 recalls of `MeasureTheory.min_add_innerMeasure_le_volume_add` and `MeasureTheory.min_real_add_innerMeasure_le_volume_real_add` on `UnitAddCircle` for nonempty subsets $\mathcal{A}, \mathcal{B} \subseteq \mathbb{T}$. |
| Lemma 2 (Ruzsa's multi-fold sumset lemma) | `Papers.arxiv_2509_25025.exists_fin_sum_mem_unitAddCircle_of_isOpen`, `Papers.arxiv_2509_25025.exists_fin_sum_fract_mem_of_isOpen`, `Papers.arxiv_2509_25025.exists_fin_sum_fract_mem_of_isOpen_witness` | Formalized in both `UnitAddCircle` and $(0, 1)$ fractional-part forms for $k \ge 2$ and $0 < \beta < 1$. |
