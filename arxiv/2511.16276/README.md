# Formalization of *On the Detection of Non-Roots of D'Arcais Polynomials* (`arXiv:2511.16276v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 (`v4.36.0`) formalization of the paper *On the Detection of
Non-Roots of D'Arcais Polynomials* by Bernhard Heim and Johann Stumpenhusen (`arXiv:2511.16276v1`).

## Source & Attribution

- **Title**: *On the Detection of Non-Roots of D'Arcais Polynomials*
- **Authors / Creators**: Bernhard Heim and Johann Stumpenhusen
- **Source**: [https://arxiv.org/abs/2511.16276](https://arxiv.org/abs/2511.16276), exact version
  `arXiv:2511.16276v1` (DOI: [https://doi.org/10.1007/s40993-026-00705-6](https://doi.org/10.1007/s40993-026-00705-6))
- **Copyright**: Copyright © 2025 Bernhard Heim and Johann Stumpenhusen, retained under the source
  license below.
- **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The source work is provided under `CC BY 4.0` without warranties of
  any kind, as set forth in Section 5 (*Disclaimer of Warranties and Limitation of Liability*) of
  `CC BY 4.0`.
- **Adaptation / Modification Notice**: The Lean 4 modules in `Papers/arxiv_2511_16276.lean` and
  `Papers/arxiv_2511_16276/*.lean`, together with `README.md`, are an AI-generated formalization
  adapted and translated into Lean 4 from the source preprint `arXiv:2511.16276v1`.
- **Non-Endorsement Notice**: Nothing in this formalization constitutes or implies endorsement by
  the original authors or licensors.

## Mathematical Scope

Every formalizable definition, lemma, proposition, theorem, corollary, and concrete example in the
compiled LaTeX source (`paper.tex`) is formalized inside
`namespace Papers.arxiv_2511_16276` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero additional axioms or unproved assumptions. Both the paper's new results
(Theorems 1.4, 1.5, and 1.6, Proposition 3.1, Corollary 3.2, and Lemma 3.3) and all cited
background theorems stated in Sections 1.2 and 2 (Theorems 1.1, 1.2, 1.3, and 2.1, and Lemmas 2.2
and 2.3) are proved in full. For Theorem 1.2 (Żmija),
`Papers.arxiv_2511_16276.dArcaisPoly_aeval_zeta_ne_zero_of_intValued` proves the strictly stronger
conclusion without requiring the three auxiliary local conditions modulo $5$, $7$, and $11$, while
those three local conditions and their propagation lemmas are also formalized and witnessed.

Classical D'Arcais polynomials $P_n^\sigma(X)$, Hurwitz stability, and stretched unit circles
$\mathbb{U}_a$ reuse canonical shared carriers (`Polynomial.dArcais` from
`PaperLib.Combinatorics.Enumerative.DArcais`, `Polynomial.IsComplexHurwitzStable` from
`PaperLib.Analysis.Complex.FrankRouthHurwitz.Basic`, and `Metric.sphere` from Mathlib).

Four minor statement discrepancies in `arXiv:2511.16276v1` — most notably an omitted $p \nmid a$
condition in item (2) of Theorem 1.6 (which is used in the opening line of its proof) and the
$a \neq 0$ condition in Lemma 3.3 — are documented with compiling Lean counterexamples and sharp
repaired statements under [`## Formalization Notes`](#formalization-notes) below.

## Module Overview

- [`Papers/arxiv_2511_16276.lean`](Papers/arxiv_2511_16276/): Root umbrella re-exporting all four
  modules below.
- [`DArcaisPolynomials.lean`](Papers/arxiv_2511_16276/DArcaisPolynomials.lean) (Sections 1.1, 2.3, 3.1, and 4):
  - Sum-of-divisors function $\sigma(n) = \sum_{d \mid n} d$ (`Papers.arxiv_2511_16276.sigmaOneZ`)
    and rescaled Möbius convolution $f_g(n) = \frac{1}{n}\sum_{d \mid n}\mu(d)g(n/d)$
    (`Papers.arxiv_2511_16276.rescaledMoebiusConv`) with $f_\sigma(n) = 1$
    (`Papers.arxiv_2511_16276.rescaledMoebiusConv_sigmaOneZ`).
  - Generalized D'Arcais polynomials $P_n^g(X) \in \mathbb{Q}[X]$
    (`Papers.arxiv_2511_16276.dArcaisPoly`), bridged to canonical `Polynomial.dArcais ℚ n` via
    `Papers.arxiv_2511_16276.dArcaisPoly_sigmaOneZ_eq_dArcais`, and scaled integer polynomials
    $A_n^g(X) = n! P_n^g(X) \in \mathbb{Z}[X]$ (`Papers.arxiv_2511_16276.scaledDArcaisPoly`),
    their factorial recurrence (`Papers.arxiv_2511_16276.scaledDArcaisPoly_eq_sum_factorial_div`),
    formal exponential generating series (`Papers.arxiv_2511_16276.dArcaisGenSeries_eq_subst_exp`),
    Euler-product expansion (`Papers.arxiv_2511_16276.coeff_prod_dArcaisEulerFactor_eq`), and
    partition coefficient formula
    (`Papers.arxiv_2511_16276.coeff_scaledDArcaisPoly_eq_sum_partitions`).
  - Proposition 3.1 (`Papers.arxiv_2511_16276.map_scaledDArcaisPoly_prime`:
    $A_p^g(X) \equiv X(X^{p-1} - g(p)) \pmod p$), Corollary 3.2
    (`Papers.arxiv_2511_16276.splits_map_scaledDArcaisPoly_prime_iff`), Lemma 2.3
    (`Papers.arxiv_2511_16276.map_scaledDArcaisPoly_mul_add` and
    `Papers.arxiv_2511_16276.map_scaledDArcaisPoly_prime_of_intValued`), the identity-function
    example $P_2^{\mathrm{id}}(1) = 3/2$ (`Papers.arxiv_2511_16276.eval_dArcaisPoly_id_two_one`),
    explicit factorizations of $A_0^\sigma(X)$ through $A_6^\sigma(X)$ and irreducibility of their
    factors, and Section 4 positivity of $H_n^\sigma(x) = P_n^\sigma(x)/x$ on $[0, \infty)$ together
    with stretched unit circles $\mathbb{U}_a$ (`Papers.arxiv_2511_16276.stretchedUnitCircle`,
    abbreviating `Metric.sphere 0 a`) and Hurwitz stability
    (`Papers.arxiv_2511_16276.IsHurwitzPoly`, abbreviating `Polynomial.IsComplexHurwitzStable`).
- [`DedekindKummerSuborders.lean`](Papers/arxiv_2511_16276/DedekindKummerSuborders.lean) (Sections 2.1, 2.2, and 3.2):
  - Lemma 2.2 (`Papers.arxiv_2511_16276.exists_matrix_det_natAbs_eq_index`:
    $|\det(M)| = [A : B]$ for full-rank submodules of finite free $\mathbb{Z}$-modules).
  - Suborder index $\kappa_\alpha = [\mathcal{O}_{\mathbb{Q}(\alpha)} : \mathbb{Z}[\alpha]]$
    (`Papers.arxiv_2511_16276.algIntIndex`) and Theorem 2.1, the Dedekind--Kummer theorem
    (`Papers.arxiv_2511_16276.dedekindKummerSuborderEquiv`,
    `Papers.arxiv_2511_16276.dedekindKummerSuborderEquiv_symm_apply_eq_span`,
    `Papers.arxiv_2511_16276.span_natCast_eq_prod_primesOver_pow_ramificationIdx`,
    `Papers.arxiv_2511_16276.ramificationIdx_eq_multiplicity_dedekindKummerSuborderEquiv`, and
    `Papers.arxiv_2511_16276.inertiaDeg_eq_degree_dedekindKummerSuborderEquiv`).
  - Cyclotomic ring of integers $\mathcal{O}_{\mathbb{Q}(\zeta_m)} = \mathbb{Z}[\zeta_m]$, inertia
    degree order characterization, sharp ramification criterion, quadratic generator $\omega_D$,
    Lemma 3.3 (`Papers.arxiv_2511_16276.algIntIndex_mul_zeta_add` and
    `Papers.arxiv_2511_16276.algIntIndex_mul_quadraticOmega_add`), and the Section 3.2 remark
    $p \nmid \kappa_{\zeta_m + \mu\alpha}$
    (`Papers.arxiv_2511_16276.not_dvd_algIntIndex_zeta_add_mul` and
    `Papers.arxiv_2511_16276.not_dvd_exponent_zeta_add_mul`).
- [`ParallelLinesAndRamification.lean`](Papers/arxiv_2511_16276/ParallelLinesAndRamification.lean) (Sections 1.2, 1.3, and 3.2):
  - Dedekind--Kummer local splitting-obstruction theorems for roots of $P_n^g(X)$.
  - Theorem 1.5 (`Papers.arxiv_2511_16276.dArcaisPoly_aeval_mul_zeta_add_ne_zero_of_odd_prime_dvd`,
    `Papers.arxiv_2511_16276.dArcaisPoly_aeval_mul_zeta_add_ne_zero_of_prime_gt_three_or_four_dvd`,
    `Papers.arxiv_2511_16276.dArcaisPoly_aeval_mul_quadraticOmega_add_ne_zero_of_mod_eight_eq_five`,
    and
    `Papers.arxiv_2511_16276.dArcaisPoly_aeval_mul_quadraticOmega_add_ne_zero_of_mod_three_eq_two`).
  - Theorem 1.6
    (`Papers.arxiv_2511_16276.dArcaisPoly_aeval_mul_quadraticOmega_add_ne_zero_of_modEq_zero`,
    `Papers.arxiv_2511_16276.dArcaisPoly_aeval_mul_quadraticOmega_add_ne_zero_of_legendreSym_eq_neg_one`,
    and `Papers.arxiv_2511_16276.dArcaisPoly_aeval_mul_quadraticOmega_add_ne_zero_of_exists_prime`)
    together with `Papers.arxiv_2511_16276.notRamifiedThm_item2_counterexample`.
  - Background Theorems 1.1 (`Papers.arxiv_2511_16276.not_cyclotomic_dvd_dArcais` on canonical
    `Polynomial.dArcais ℚ n` and `Papers.arxiv_2511_16276.not_cyclotomic_dvd_dArcaisPoly_sigmaOneZ`),
    1.2 (`Papers.arxiv_2511_16276.dArcaisPoly_aeval_zeta_ne_zero_of_intValued`, modulo $5, 7, 11$
    propagation lemmas, and witnesses `zmijaLocalModFive_sigmaOneZ`, `zmijaLocalModSeven_sigmaOneZ`),
    and 1.3 (`Papers.arxiv_2511_16276.dArcaisPoly_aeval_zeta_add_two_mul_ne_zero` and
    `Papers.arxiv_2511_16276.dArcaisPoly_aeval_zeta_add_three_mul_ne_zero`).
- [`GaussianIntegersNonRoots.lean`](Papers/arxiv_2511_16276/GaussianIntegersNonRoots.lean) (Sections 1.3 and 3.2):
  - Theorem 1.4 on canonical `Polynomial.dArcais ℚ n`
    (`Papers.arxiv_2511_16276.dArcais_mul_I_add_ne_zero_of_mod_seven_ne_five` and
    `Papers.arxiv_2511_16276.dArcais_mul_I_add_ne_zero_of_mod_seven_eq_five`), characterizing
    non-roots of $P_n^\sigma(ai + b)$ on the Gaussian integers modulo $3$ and $7$.
  - Imaginary-axis non-roots $P_n^\sigma((3k \pm 1)i) \neq 0$ and $P_n^\sigma(\pm 3i) \neq 0$,
    positive real ray non-vanishing, and non-vanishing across the entire Figure 1 Gaussian-integer
    grid (`Papers.arxiv_2511_16276.dArcais_mul_I_add_ne_zero_of_natAbs_Icc`).

## Formalization Notes

The four minor statement discrepancies below were observed while formalizing `arXiv:2511.16276v1`
(`paper.tex`). Each is accompanied by compiling Lean 4
counterexamples on canonical carriers (under standard Lean axioms) and sharp repaired statements.

### 1. Omitted $p \nmid a$ condition in Theorem 1.6(2) (`paper.tex:288–294`)

- **Compiled source location (`arXiv:2511.16276v1`)**: Section 1.3, Theorem 1.6
  (`paper.tex:288–294`): for $a, b \in \mathbb{Z}$,
  $g : \mathbb{N} \to \mathbb{Z}$ with $g(1) = 1$, square-free $D \in \mathbb{Z} \setminus \{0, 1\}$,
  and rational prime $p$, item (1) assumes $g(p) \equiv 0 \pmod p$ and $p \nmid 2aD$, whereas
  item (2) states only $g(p) \equiv 1 \pmod p$ and $\left(\frac{D}{p}\right) = -1$ (omitting
  $p \nmid a$), concluding $P_n^g(a\omega_D + b) \neq 0$ for all $n \equiv 0, 1 \pmod p$.
- **Explanation**: In the proof of Theorem 1.6 (`paper.tex:480`), the opening sentence explicitly
  invokes $p \nmid a$ together with Lemma 3.3 ($\kappa_{a\omega_D + b} = |a|$) before treating
  either item, in order to apply the Dedekind--Kummer theorem at $p$. In item (2),
  $\left(\frac{D}{p}\right) = -1$ ensures $p \neq 2$ and $p \nmid D$, so $p \nmid 2D$ is automatic,
  but $p \nmid a$ is still needed: when $p \mid a$ (even with $a \neq 0$, so
  $a\omega_D + b \notin \mathbb{Q}$ generates $\mathbb{Q}(\omega_D)$), $p$ divides
  $\kappa_{a\omega_D + b}$ and $m_{a\omega_D + b}(X) \equiv (X - b)^2 \pmod p$ splits over
  $\mathbb{F}_p$. At $p = 3$, $D = -1$ ($\omega_{-1} = i$, $\left(\frac{-1}{3}\right) = -1$),
  $a = 6 \neq 0$, $b = -5$, $n = 6 \equiv 0 \pmod 3$, and $g(1) = 1, g(2) = -5, g(3) = -2 \equiv 1
  \pmod 3, g(4) = -1, g(5) = -194, g(6) = -7076$, all standing and local hypotheses of item (2)
  hold on the non-real Gaussian integer $6i - 5$, yet $P_6^g(6i - 5) = 0$.
- **Compiling Lean counterexample & disproof**:
  `Papers.arxiv_2511_16276.notRamifiedThm_item2_counterexample` and
  `Papers.arxiv_2511_16276.not_notRamifiedThm_item2_without_not_dvd`
  (`Papers/arxiv_2511_16276/ParallelLinesAndRamification.lean`).
- **Repaired Lean statements**:
  `Papers.arxiv_2511_16276.dArcaisPoly_aeval_mul_quadraticOmega_add_ne_zero_of_legendreSym_eq_neg_one`
  and `Papers.arxiv_2511_16276.dArcaisPoly_aeval_mul_quadraticOmega_add_ne_zero_of_exists_prime`
  (`Papers/arxiv_2511_16276/ParallelLinesAndRamification.lean`), adding `¬ (p : ℤ) ∣ a` in
  branch (2) while keeping branch (1)
  (`Papers.arxiv_2511_16276.dArcaisPoly_aeval_mul_quadraticOmega_add_ne_zero_of_modEq_zero`)
  verbatim.

### 2. Nonzero scaling $a \neq 0$ in Lemma 3.3 (`paper.tex:440–453`)

- **Compiled source location (`arXiv:2511.16276v1`)**: Section 3.2, Lemma 3.3
  (`paper.tex:440–453`): for $a, b \in \mathbb{Z}$,
  item (1) states $\kappa_{a\zeta_m + b} = |a|^{\varphi(m)(\varphi(m) - 1)/2}$ for $m \ge 3$, and
  item (2) states $\kappa_{a\omega_D + b} = |a|$ for square-free $D \in \mathbb{Z}$ (where
  $\omega_D$ is introduced on `paper.tex:267–271` for square-free
  $D \in \mathbb{Z} \setminus \{0, 1\}$).
- **Explanation**: By definition (`paper.tex:319`),
  $\kappa_\alpha := [\mathcal{O}_{\mathbb{Q}(\alpha)} : \mathbb{Z}[\alpha]] \ge 1$ for every
  algebraic integer $\alpha$. When $a = 0$, $a\zeta_m + b = b \in \mathbb{Z}$ and
  $a\omega_D + b = b \in \mathbb{Z}$ generate $\mathbb{Q}(b) = \mathbb{Q}$, giving
  $\kappa_b = [\mathbb{Z} : \mathbb{Z}] = 1$, whereas $|0|^{\varphi(m)(\varphi(m)-1)/2} = 0$ for
  $m \ge 3$ and $|0| = 0$. In all downstream applications in the paper (Theorems 1.4, 1.5, and
  1.6), non-divisibility hypotheses ($21 \nmid a$, $2 \nmid a$, $3 \nmid a$, $p \nmid a$)
  automatically imply $a \neq 0$.
- **Compiling Lean counterexamples**:
  `Papers.arxiv_2511_16276.algIntIndex_zero_mul_zeta_ne` ($m = 3, a = 0, b = 0$) and
  `Papers.arxiv_2511_16276.algIntIndex_zero_mul_quadraticOmega_ne` ($D = -1, a = 0, b = 0$) in
  `Papers/arxiv_2511_16276/DedekindKummerSuborders.lean`.
- **Repaired Lean statements**:
  `Papers.arxiv_2511_16276.algIntIndex_mul_zeta_add` and
  `Papers.arxiv_2511_16276.algIntIndex_mul_quadraticOmega_add` (with explicit `ha : a ≠ 0`, and
  standing `D ≠ 0`, `D ≠ 1` on $\omega_D$), together with the unconditional piecewise formulas
  `Papers.arxiv_2511_16276.algIntIndex_mul_zeta_add_ite` and
  `Papers.arxiv_2511_16276.algIntIndex_mul_quadraticOmega_add_ite` valid for all
  $a, b \in \mathbb{Z}$ (`Papers/arxiv_2511_16276/DedekindKummerSuborders.lean`).

### 3. Cyclotomic ramification at $p = 2$, $m \equiv 2 \pmod 4$ (Section 2.1, `paper.tex:336`)

- **Compiled source location (`arXiv:2511.16276v1`)**: Section 2.1, `paper.tex:336`: *"Furthermore,
  $p$ ramifies if and only if $p \mid m$."*
- **Explanation**: For odd primes $p$, or when $m \not\equiv 2 \pmod 4$, $p$ ramifies in
  $\mathbb{Q}(\zeta_m)$ if and only if $p \mid m$. When $p = 2$ and $m \equiv 2 \pmod 4$ (e.g.,
  $m = 6$, where $\mathbb{Q}(\zeta_6) = \mathbb{Q}(\zeta_3)$), $2 \mid m$ yet the ramification
  index of $2$ in $\mathcal{O}_{\mathbb{Q}(\zeta_m)}$ is $2^{1 - 1}(2 - 1) = 1$, so $2$ is
  unramified. None of the paper's theorems depend on the $p = 2, m \equiv 2 \pmod 4$ converse
  direction.
- **Compiling Lean counterexample**:
  `Papers.arxiv_2511_16276.ramificationIdxIn_two_cyclotomicField_six`
  (`Papers/arxiv_2511_16276/DedekindKummerSuborders.lean`).
- **Repaired Lean statements**:
  `Papers.arxiv_2511_16276.one_lt_ramificationIdxIn_cyclotomicField_iff`
  (`p ∣ m ∧ (p = 2 → 4 ∣ m)`) and
  `Papers.arxiv_2511_16276.one_lt_ramificationIdxIn_cyclotomicField_iff_of_ne_two`
  (`Papers/arxiv_2511_16276/DedekindKummerSuborders.lean`).

### 4. Omitted imaginary unit in Remark after Theorem 1.4 (`paper.tex:157`)

- **Compiled source location (`arXiv:2511.16276v1`)**: Section 1.3, Remark following Theorem 1.4
  (`paper.tex:157`): *"Note that $P_n^\sigma(3k \pm 1) \neq 0$ for $k \in \mathbb{Z}$ as well as
  $P_n^\sigma(\pm 3i) \neq 0$ was already proven by Neuhauser and the first author."*
- **Explanation**: As shown both in Figure 1 (`paper.tex:195–200`, which marks $(0, \pm 1)$,
  $(0, \pm 2)$, $(0, \pm 3)$ on the imaginary axis $i\mathbb{Z}$ and only the positive real ray on
  $\mathbb{R}$) and in the cited preprint of Heim and Neuhauser (`arXiv:2509.06123`), the intended
  statement is on the imaginary axis, $P_n^\sigma((3k \pm 1)i) \neq 0$. On the negative real axis,
  $A_3^\sigma(X) = X(X + 8)(X + 1)$ (`paper.tex:494`) vanishes at $-1 = 3 \cdot 0 - 1$ and at
  $-8 = 3 \cdot (-3) + 1$.
- **Compiling Lean counterexamples**:
  `Papers.arxiv_2511_16276.eval_dArcais_three_neg_one` ($P_3^\sigma(-1) = 0$) and
  `Papers.arxiv_2511_16276.eval_dArcais_three_neg_eight` ($P_3^\sigma(-8) = 0$) in
  `Papers/arxiv_2511_16276/GaussianIntegersNonRoots.lean`.
- **Repaired Lean statements**:
  `Papers.arxiv_2511_16276.dArcais_three_mul_add_one_I_ne_zero` and
  `Papers.arxiv_2511_16276.dArcais_three_mul_sub_one_I_ne_zero`
  (`Papers/arxiv_2511_16276/GaussianIntegersNonRoots.lean`).
