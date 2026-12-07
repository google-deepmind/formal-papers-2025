# Formalization of *The Exponential Congruence Symbol* (`arXiv:2510.00017v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Exponential Congruence Symbol*
- **Author(s)**: Es-said En-naoui
- **Copyright**: Copyright © 2025 Es-said En-naoui (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.00017 (`arXiv:2510.00017v1`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Mathematical Scope

This Lean 4 library formalizes all definitions, propositions, theorems, corollaries, examples, and
the open zeta-type conjecture in Es-said En-naoui, *The Exponential Congruence Symbol*
(`arXiv:2510.00017v1`, compiled source `New_symbol.tex`), proved **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib` number-theoretic, algebraic,
and analytic carriers (`ZMod n`, `(ZMod n)ˣ`, `legendreSym`, `jacobiSym`, `orderOf`,
`IsPrimitiveRoot`, `Subgroup`, `Subgroup.index`, `Polynomial.SplittingField`,
`FiniteField.frobeniusAlgEquivOfAlgebraic`, `DirichletCharacter`, `LSeries`, `ZMod.LFunction`,
`ZMod.completedLFunction`, `Meromorphic`, `Complex.Gamma`, and `Real.pi`).

### Scope and Formalization Notes

- **Unconditional results under standard Lean axioms**: Every theorem, proposition, and corollary in
  Sections 2–6 of the preprint is proved without extra axioms or `sorry`.
- **Boundary-condition and hypothesis refinements**: Ten statement notes in the preprint omit boundary
  hypotheses at small moduli (`n = 2`), composite moduli with nontrivial square roots of `1`
  (`n = 8`, `n = 15`), even prime-power exponents (`n = 9`), divisibility by `p`
  (`a ≡ 0 (mod p)` or `p ∣ k`), empty coset `R_{-1}`, or elements outside the `k`-sign subgroup
  `A_{n,k}` (plus the literal `2d ∣ 2k ∧ d ∤ k` typo in Theorems 3.2 and 4.2). Each item is
  verified with a machine-checked theorem in [Formalization Notes](#formalization-notes) and
  [`Counterexamples.lean`](Papers/arxiv_2510_00017/Counterexamples.lean).
- **Conjecture 6.6 (`Zeta-Type Relation`)**: Formalized as an explicit `Prop` predicate
  `Papers.arxiv_2510_00017.ZetaTypeFunctionalEquation` in [`AnalyticAspects.lean`](Papers/arxiv_2510_00017/AnalyticAspects.lean)
  requiring `Meromorphic Λ` on `ℂ` (ruling out discontinuous piecewise reflection across
  `Re(s) = 1/2`), with non-vacuity witness `zetaTypeFunctionalEquation_one_one` alongside the
  unconditional analytic continuation `ZMod.LFunction (chiKC n k)` and even-`k` functional equation
  `ZMod_completedLFunction_chiKC_one_sub`.

## Module Structure

- [`Basic.lean`](Papers/arxiv_2510_00017/Basic.lean): Definition 2.1 (`expCongSym` and `unitExpCongSym`), residue-class
  invariance (`Theorem 2.3`), invertibility necessity (`Theorem 2.4`), prime-modulus counting over
  both `(ZMod p)ˣ` and `ZMod p` (`Example 2.5` and `Corollary 2.1`), composite CRT examples
  (`Example 2.6`), power compatibility (`Proposition 2.7`), order periodicity (`Proposition 2.8`),
  modular inversion (`Proposition 2.9`), the `k`-sign subgroup `A_{n,k}` and homomorphism
  (`Proposition 2.10` and `Corollary 2.2`), and CRT decomposition (`Proposition 2.11`).
- [`ResidueSymbols.lean`](Papers/arxiv_2510_00017/ResidueSymbols.lean): Specialization to the Legendre symbol
  (`Theorem 3.1` / `Theorem 4.4`), relations with the Jacobi symbol (`Corollary 3.1`),
  multiplicative-order criteria (`Theorem 3.2` and `Theorem 4.2`), restricted multiplicativity
  (`Theorem 3.3`), negation symmetry (`Theorem 3.4`), congruence solvability (`Theorem 4.1` and
  `Corollary 4.1`), residue-class partition `R_1 ⊔ R_{-1} ⊔ R_0` (`Theorem 4.3`), and `m`-th power
  residue testing (`Theorem 4.5` and `Corollary 4.2`).
- [`GroupAndGalois.lean`](Papers/arxiv_2510_00017/GroupAndGalois.lean): Primitive-root formula (`Theorem 5.1`), coset
  distribution (`Corollary 5.1`), subgroup membership criterion (`Theorem 5.2`), index-two subgroup
  results (`Corollary 5.2`), splitting-field and unit-order characterizations via `X ^ k - 1`
  (`Theorem 5.3`), and Frobenius Galois action on primitive `k`-th roots of unity in
  `SplittingField (X ^ k - 1)` (`Theorem 5.4`).
- [`AnalyticAspects.lean`](Papers/arxiv_2510_00017/AnalyticAspects.lean): Generalized character properties (`Theorem 6.1`),
  Dirichlet character specializations (`Corollary 6.1` and `dirichletCharOfKSign`), orthogonality
  relation (`Theorem 6.2`), weighted exponential sums (`Theorem 6.3`) and norm bounds
  (`Theorem 6.4`), Dirichlet series representation, Euler product, and analytic continuation via
  `ZMod.LFunction` (`Theorem 6.5`), and Conjecture 6.6 (`ZetaTypeFunctionalEquation`).
- [`Counterexamples.lean`](Papers/arxiv_2510_00017/Counterexamples.lean): Machine-checked counterexamples verifying every
  boundary-condition note in [Formalization Notes](#formalization-notes).

## Formalization Notes

This document records boundary-condition discrepancies encountered while formalizing Es-said
En-naoui, *The Exponential Congruence Symbol* (`arXiv:2510.00017v1`, compiled source
`New_symbol.tex`). Every item below is accompanied by a machine-checked counterexample in
[`Counterexamples.lean`](Papers/arxiv_2510_00017/Counterexamples.lean).

### 1. Proposition 2.11 (`prop:CRT`, `New_symbol.tex`, lines 260–266): Coprime Factor `m_i = 2`

- **Source statement**: For pairwise coprime factors $n = \prod_{i=1}^t n_i$, $(a/n)_k = s \in
  \{\pm 1\}$ if and only if the same sign $s$ occurs for each modulus $n_i$, and $0$ otherwise.
- **Discrepancy**: When one of the factors equals $n_i = 2$ (which happens whenever $n \equiv 2
  \pmod 4$), $1 \equiv -1 \pmod 2$, so Definition 2.1 assigns $(a/2)_k = 1$ whenever $a$ is odd.
  Taking $n = 6 = 2 \cdot 3$, $a = 5$, and $k = 1$ yields $(5/6)_1 = -1$ and $(5/3)_1 = -1$, but
  $(5/2)_1 = 1 \neq -1$ (`counterexample_crt_mod_two`).
- **Formalized statement**: `expCongSym_prod_coprime` in [`Basic.lean`](Papers/arxiv_2510_00017/Basic.lean) includes the
  hypothesis `∀ i ∈ s, 3 ≤ m i` (which holds automatically when $n$ is odd or $4 \mid n$), while
  `pow_modEq_one_iff_prod_coprime` and `pow_modEq_neg_one_iff_prod_coprime` hold for all pairwise
  coprime moduli.

### 2. Corollary 3.1 (`Jacobi Relation`, `New_symbol.tex`, lines 320–327): Composite Odd Moduli

- **Source statement**: For odd $n = \prod p_i^{e_i}$ and $k = \varphi(n)/2$, $(a/n)_k \in
  \{-1, 0, 1\}$ is compatible with the Jacobi symbol $(a/n)$ whenever $\gcd(a, n) = 1$.
- **Discrepancy**: Both symbols take values in $\{\pm 1\}$ for $\gcd(a, n) = 1$ and agree when
  $n = p$ is an odd prime or $n = p^e$ with $e$ odd, but for composite odd $n$ or even prime-power
  exponents $e$ they need not be equal. For $n = 15 = 3 \cdot 5$ ($\varphi(15)/2 = 4$) and
  $a = 7$, $7^4 \equiv 1 \pmod{15}$ gives $(7/15)_4 = 1$, whereas $J(7 \mid 15) = J(7 \mid 3)
  J(7 \mid 5) = 1 \cdot (-1) = -1$ (`counterexample_jacobi_composite`); likewise for
  $n = 3^2 = 9$ and $a = 2$, $(2/9)_3 = -1$ whereas $J(2 \mid 9) = (-1)^2 = 1$
  (`counterexample_jacobi_even_primePow`).
- **Formalized statement**: [`ResidueSymbols.lean`](Papers/arxiv_2510_00017/ResidueSymbols.lean) proves the general value
  membership (`expCongSym_phi_div_two_mem`), unit value membership in $\{\pm 1\}$ for odd $n \ge 3$
  and $\gcd(a, n) = 1$ (`expCongSym_phi_div_two_mem_pm_one`), exact equality with `jacobiSym a p`
  for odd primes (`expCongSym_phi_div_two_prime`), exact equality with `legendreSym p a` for odd
  prime powers (`expCongSym_phi_div_two_primePow`), and exact equality with `jacobiSym a (p ^ e)`
  for odd prime powers with odd exponent (`expCongSym_phi_div_two_primePow_odd`).

### 3. Theorems 3.2 and 4.2 (`New_symbol.tex`, lines 338–348 and 427–437): Multiplicative Order Condition for `-1`

- **Source statement**: Both theorems write the condition for $(a/n)_k = -1$ using "$2d \mid 2k$"
  (with $d \nmid k$ in Theorem 4.2), where $d = \operatorname{ord}_n(a)$.
- **Discrepancy**: First, $2d \mid 2k$ is equivalent to $d \mid k$, making "$2d \mid 2k$ and
  $d \nmid k$" unsatisfiable (`not_two_mul_dvd_two_mul_and_not_dvd`); the intended divisibility is
  $d \mid 2k$ and $d \nmid k$. Second, even with $d \mid 2k$ and $d \nmid k$, composite moduli
  possessing nontrivial square roots of $1$ can have $a^k \not\equiv -1 \pmod n$: for $n = 8$,
  $a = 3$, and $k = 1$, $d = \operatorname{ord}_8(3) = 2$ satisfies $d \mid 2k$ and $d \nmid k$, yet
  $3^1 \equiv 3 \not\equiv -1 \pmod 8$, so $(3/8)_1 = 0$ (`counterexample_order_composite`).
- **Formalized statement**: [`ResidueSymbols.lean`](Papers/arxiv_2510_00017/ResidueSymbols.lean) proves the necessary
  condition `orderOf (a : ZMod n) ∣ 2 * k ∧ ¬ orderOf (a : ZMod n) ∣ k` for general `3 ≤ n`
  (`orderOf_dvd_two_mul_and_not_dvd_of_expCongSym_eq_neg_one`), the full piecewise Theorem 3.2
  (`expCongSym_orderOf_cases`), and the full equivalence and piecewise classification for odd prime
  powers `n = p ^ e` (`expCongSym_eq_neg_one_iff_orderOf_primePow`,
  `expCongSym_orderOf_primePow_cases`).

### 4. Theorem 3.3 (`Multiplicativity in a`, `New_symbol.tex`, lines 359–364) and Theorem 6.1 (`New_symbol.tex`, lines 609–626): Restriction to `A_{n,k}`

- **Source statement**: Theorem 3.3 states $(ab/n)_k = (a/n)_k (b/n)_k$ for all integers $a, b$
  satisfying $\gcd(a, n) = \gcd(b, n) = 1$, and Theorem 6.1 claims $\chi_k$ is multiplicative on
  all of $(\mathbb{Z}/n\mathbb{Z})^\times$.
- **Discrepancy**: Multiplicativity fails when both $a$ and $b$ lie outside the `k`-sign subgroup
  $A_{n,k}$ (whereas Corollary 2.2 correctly restricts to $A_{n,k}$). For $n = 7$, $k = 2$, $a = 3$,
  and $b = 5$, $\gcd(3, 7) = \gcd(5, 7) = 1$ and $(3/7)_2 = (5/7)_2 = 0$, whereas
  $(3 \cdot 5 / 7)_2 = (1/7)_2 = 1 \neq 0 \cdot 0$ (`counterexample_mul_outside_kSign`).
- **Formalized statement**: `expCongSym_mul_of_kSign_left` and `expCongSym_mul_of_kSign_right` in
  [`ResidueSymbols.lean`](Papers/arxiv_2510_00017/ResidueSymbols.lean) (and `chiK_mul_of_mem_kSignSubgroup`,
  `chiK_mul_of_mem_kSignSubgroup_left`, `chiK_mul_of_mem_kSignSubgroup_right` in
  [`AnalyticAspects.lean`](Papers/arxiv_2510_00017/AnalyticAspects.lean)) hold whenever at least one factor satisfies
  `a ^ k ≡ ±1 (mod n)` (for every modulus `n`, including `n = 2`).

### 5. Theorem 3.4 (`Symmetry Property`, `New_symbol.tex`, lines 371–380): Modulus `n = 2`

- **Source statement**: States $(-a/n)_k = -(a/n)_k$ for odd $k$ and any modulus $n \ge 2$.
- **Discrepancy**: At $n = 2$, $1 \equiv -1 \pmod 2$, so for $k = 1$ and $a = 1$ we have
  $(-1/2)_1 = 1 \neq -1 = -(1/2)_1$ (`counterexample_neg_mod_two`).
- **Formalized statement**: `expCongSym_neg` in [`ResidueSymbols.lean`](Papers/arxiv_2510_00017/ResidueSymbols.lean)
  includes `3 ≤ n`.

### 6. Theorem 4.5 (`Cubic and Higher Residues`, `New_symbol.tex`, lines 483–489): Exclusion of `p ∣ a`

- **Source statement**: For a prime $p \equiv 1 \pmod m$ ($m \ge 3$) and $k = (p - 1)/m$, states
  $(a/p)_k = 1$ if and only if $a$ is an $m$-th power residue modulo $p$.
- **Discrepancy**: For $a \equiv 0 \pmod p$, $0 \equiv 0^m \pmod p$ is a trivial $m$-th power
  residue while $0^k \equiv 0 \not\equiv 1 \pmod p$ (since $k \ge 1$), giving $(0/p)_k = 0 \neq 1$.
  Concretely, for $p = 7, m = 3, k = 2, a = 0$, $(0/7)_2 = 0$ (`counterexample_higher_residue_zero`).
- **Formalized statement**: `expCongSym_eq_one_iff_isNthPower_prime` and
  `expCongSym_eq_one_iff_isNthPower_prime_modEq` in [`ResidueSymbols.lean`](Papers/arxiv_2510_00017/ResidueSymbols.lean)
  include `¬ ((p : ℤ) ∣ a)`.

### 7. Corollary 5.2 (`Index-Two Subgroup`, `New_symbol.tex`, lines 563–565), Theorem 6.1 (`Symbol as a Generalized Character`, lines 609–626), and Theorem 6.5 (`Dirichlet Series Representation`, lines 681–688)

- **Source statements**:
  1. Corollary 5.2 states that if there exists $g \in G = (\mathbb{Z}/n\mathbb{Z})^\times$ with
     $g^k \equiv -1 \pmod n$, then $H = \{x \in G : x^k \equiv 1 \pmod n\}$ has index $2$ in $G$.
  2. Theorem 6.1 states that $\chi_k(a) = (a/n)_k$ is multiplicative on $(\mathbb{Z}/n\mathbb{Z})^\times$,
     and Theorem 6.5 states in its proof that $L(s, \chi_k)$ admits an Euler product over primes in
     general.
- **Discrepancies**:
  1. In general $G = H \sqcup gH \sqcup R_0 = A_{n,k} \sqcup R_0$, so $[A_{n,k} : H] = 2$, while
     $[G : H] = 2$ holds if and only if $A_{n,k} = G$ (i.e., $R_0 = \emptyset$). For $n = 7$ and
     $k = 1$, $6^1 \equiv -1 \pmod 7$ yet $[(\mathbb{Z}/7\mathbb{Z})^\times : H] = 6 \neq 2$
     (`counterexample_index_not_two`).
  2. On $(\mathbb{Z}/n\mathbb{Z})^\times$, $\chi_k$ is multiplicative on $A_{n,k}$ (and when at
     least one factor lies in $A_{n,k}$), not on all of $(\mathbb{Z}/n\mathbb{Z})^\times$ in
     general; correspondingly, an Euler product over all primes holds when $\chi_k$ is completely
     multiplicative on integers (whenever $A_{n,k} = (\mathbb{Z}/n\mathbb{Z})^\times$, including
     the Legendre specialization $n = p, k = (p - 1)/2$), whereas for $n = 7, k = 2$,
     $\chi_2(3) = \chi_2(5) = 0$ while $\chi_2(3 \cdot 5) = 1$
     (`counterexample_chiK_not_completely_multiplicative`).
- **Formalized statements**: [`GroupAndGalois.lean`](Papers/arxiv_2510_00017/GroupAndGalois.lean) proves both
  `relindex_resPosSubgroup_kSignSubgroup_eq_two` (`[A_{n,k} : H] = 2`) and
  `index_resPosSubgroup_eq_two` (`[G : H] = 2` under `kSignSubgroup n k = ⊤`).
  [`AnalyticAspects.lean`](Papers/arxiv_2510_00017/AnalyticAspects.lean) proves restricted multiplicativity of `chiK` in
  Theorem 6.1 (`chiK_mul_of_mem_kSignSubgroup`, `chiK_mul_of_mem_kSignSubgroup_left`,
  `chiK_mul_of_mem_kSignSubgroup_right`) and constructs `dirichletCharOfKSign` for any `[NeZero n]`
  when `kSignSubgroup n k = ⊤`, proves absolute convergence `LSeriesSummable_chiKC` and global
  analytic continuation via `ZMod.LFunction` for all `(n, k)`, and proves the Euler product
  `chiKLSeries_eulerProduct_of_kSign_top` / `chiKLSeries_legendre_eulerProduct` whenever
  `kSignSubgroup n k = ⊤`.

### 8. Theorem 4.1 (`Symbol and Solvability of a^k ≡ ±1`, `New_symbol.tex`, lines 397–405) and Corollary 5.1 (`Distribution in Cyclic Groups`, lines 536–539)

- **Source statements**:
  1. Theorem 4.1(2) states for $n \ge 2$ and $\gcd(a, n) = 1$ that $a^k \equiv -1 \pmod n$ holds if
     and only if $(a/n)_k = -1$.
  2. Corollary 5.1 states for fixed $k$ that the residues with symbol value $-1$ form a coset of
     $H = \{u \in (\mathbb{Z}/p\mathbb{Z})^\times : u^k = 1\}$.
- **Discrepancies**:
  1. At $n = 2$, $1 \equiv -1 \pmod 2$, so $1^1 \equiv -1 \pmod 2$ holds while $(1/2)_1 = 1 \neq -1$
     (`counterexample_solvability_mod_two`).
  2. When $\gcd(k, p - 1) \nmid (p - 1)/2$ (e.g. $p = 7, k = 2$), $R_{-1} = \emptyset$, which is
     empty rather than a coset of $H$ (`counterexample_coset_empty`).
- **Formalized statements**: `expCongSym_solvability_iff` in [`ResidueSymbols.lean`](Papers/arxiv_2510_00017/ResidueSymbols.lean)
  includes `3 ≤ n`, and `resNeg_coe_eq_leftCoset_prime` in [`GroupAndGalois.lean`](Papers/arxiv_2510_00017/GroupAndGalois.lean)
  includes `Nat.gcd k (p - 1) ∣ (p - 1) / 2`.

### 9. Theorem 5.4 (`Galois Interpretation`, `New_symbol.tex`, lines 586–599)

- **Source statement**: Considers $L = \mathbb{F}_p(\zeta_k)$ obtained by adjoining a primitive $k$-th
  root of unity and describes the Frobenius action $\sigma(\zeta_k) = \zeta_k^p$.
- **Discrepancy**: In characteristic $p$, $X^k - 1$ is separable (and a primitive $k$-th root of
  unity exists in an extension of $\mathbb{F}_p$) if and only if $p \nmid k$: for $p = 3, k = 3$,
  $\zeta^3 = 1 \implies (\zeta - 1)^3 = 0 \implies \zeta = 1$, so no extension of $\mathbb{F}_3$
  contains a primitive $3$-rd root of unity. Moreover, $\sigma(\zeta_k) = \zeta_k^p$ depends only
  on $p \bmod k$ rather than $a$: for $p = 5, k = 3$, $(1/5)_3 = 1$ and $(4/5)_3 = -1$ share the
  same nontrivial Frobenius action (`counterexample_char_three_no_primitive_root`).
- **Formalized statements**: [`GroupAndGalois.lean`](Papers/arxiv_2510_00017/GroupAndGalois.lean) proves
  `frobenius_primitiveRoot_apply`, `expCongSym_galois_fixed_iff`, and (for `Nat.Coprime p k`)
  `exists_primitiveRoot_splittingField`.

### 10. Theorem 5.2 (`Membership Criterion`, `New_symbol.tex`, lines 544–555) and Proposition 2.10 (`New_symbol.tex`, lines 235–248): `1 ≢ -1 (mod n)` Separation Convention

- **Source statements**: Proposition 2.10 defines $\varphi : A_{n,k} \to \{\pm 1\}$ by
  $a \mapsto a^k$, and Theorem 5.2 characterizes `unitExpCongSym u k = -1` as `u ∈ g • H` for some
  `g` with `g^k ≡ -1 (mod n)` without explicitly excluding `n = 2`.
- **Discrepancy**: At `n = 2`, `1 ≡ -1 (mod 2)`, so `unitExpCongSym 1 1 = 1 ≠ -1` even though
  `1 ∈ 1 • H` with `1^1 = -1` in `(ZMod 2)ˣ`, breaking the `-1` iff branch of Theorem 5.2
  (`counterexample_membership_mod_two`) and making the sign assignment `a ↦ a^k ∈ {±1}` in
  Proposition 2.10 ambiguous unless `3 ≤ n` separates `1` and `-1`. By contrast, Corollary 2.2
  (`unitExpCongSym_mul_of_mem_kSignSubgroup`), Theorem 3.3, Theorem 6.1, and Theorem 6.2
  (`sum_expCongSym_eq_zero`, where `(resNeg n k).Nonempty` already forces `3 ≤ n`) hold without an
  extra `3 ≤ n` hypothesis.
- **Formalized statements**: `unitExpCongSym_membership_criterion` in
  [`GroupAndGalois.lean`](Papers/arxiv_2510_00017/GroupAndGalois.lean) and `kSignHom` in
  [`Basic.lean`](Papers/arxiv_2510_00017/Basic.lean) include `hn : 3 ≤ n`, while
  `unitExpCongSym_mul_of_mem_kSignSubgroup` (`Basic.lean`) and `sum_expCongSym_eq_zero` /
  `sum_expCongSym_eq_zero_of_nonempty` / `sum_chiKC_eq_zero` (`AnalyticAspects.lean`) hold for
  general moduli without requiring an extra `3 ≤ n` binder.
