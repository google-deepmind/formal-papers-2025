# Formalization of `arXiv:2502.20109`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ronald Orozco López, *New $q$-identities Via $q$-Derivative of Basic
Hypergeometric Series with Respect to Parameters* (`arXiv:2502.20109`, submitted 2025-02-25).

## Formalization Notes

The notes below record statement discrepancies found in the compiled source
`main.tex` (`arXiv:2502.20109`, submitted 2025-02-25) during
formalization, together with their adjusted formulations and genuine-carrier counterexamples in
`namespace Papers.arxiv_2502_20109` (`ErrataWitnesses.lean`, proved under standard Lean axioms).

1. **Identity `(eqn_iden3)` (`main.tex:145`)**:
   - *Printed statement*: $(a q^k; q)_{n - k} = (a; q)_k / (a; q)_i$, with an unbound index $i$
     and index $k$ rather than $n$ in the numerator.
   - *Counterexample*: `Papers.arxiv_2502_20109.erratum_eqn_iden3_counterexample` shows that at
     $n = 2, k = 0, a = 1 / 2, q = 1 / 2$ the left-hand side equals $3 / 8$, whereas for every
     $i \in \mathbb{N}$ the right-hand side is at least $1$.
   - *Adjusted formulation*: `Papers.arxiv_2502_20109.qPochhammer_shift_sub_eq_div` proves
     $(a q^k; q)_{n - k} = (a; q)_n / (a; q)_k$ for $k \le n$ and $(a; q)_k \ne 0$.

2. **Remark after Theorem 4 ($a = b$ vanishing sum, `main.tex:246-249`)**:
   - *Printed statement*: states $\sum_{i=0}^k \qbinom{k}{i}_q q^{\binom{i}{2}} (-1)^i
     \frac{(q^n; q)_{k-i}}{(q; q)_{n-i}} = 0$ for all $n \ge 0$ without requiring $1 \le k$ (or
     $k \le n$ from Theorem 4).
   - *Counterexample*: `Papers.arxiv_2502_20109.erratum_thm4_remark_zero_counterexample` shows
     that at $k = 0, n = 1, q = 1 / 2$ the sum equals $2 \ne 0$.
   - *Adjusted formulation*: `Papers.arxiv_2502_20109.sum_qBinom_mul_qPochhammer_eq_zero_of_one_le`
     proves the identity under $1 \le k \le n$, $q \ne 0$, and $(q; q)_n \ne 0$.

3. **Theorem 6 (`main.tex:278-297`, proof `main.tex:322-333`)**:
   - *Printed statement*: begins with an unused quantifier "For all $n \in \mathbb{N}$" instead of
     $k \ge 1$ (which fails at $k = 0$), prints unshifted denominator parameters
     $c_2, \ldots, c_s$ instead of $c_2 q, \ldots, c_s q$ in ${}_{r+1}\Phi_{s+1}$ (even though the
     proof at `main.tex:323` writes $(c_2 q; q)_n \cdots (c_s q; q)_n$), and writes $(cx; q)_{k+1}$
     in place of $(c_1; q)_{k+1}$ at `main.tex:322, 324`.
   - *Counterexamples*: `Papers.arxiv_2502_20109.erratum_thm6_zero_counterexample` ($k = 0, z = 0$)
     and `Papers.arxiv_2502_20109.erratum_thm6_missing_q_shift_counterexample` ($k = 1$,
     $r = 1$, $s = 2$ with $c_2 = 1 / 3$, where the true derivative is $-138 / 35$ while the
     printed unshifted formula evaluates to $-24 / 7$).
   - *Adjusted formulation*: `Papers.arxiv_2502_20109.qDiffOp_iterate_deformedBasicHypergeom`.

4. **Theorem 7 (`main.tex:337-356`)**:
   - *Printed statement*: carries the unused quantifier "For all $n \in \mathbb{N}$" without
     $k \ge 1$, and leaves an unbound parameter $s$ in the argument $q^{1 + s - r} u z$ of
     ${}_{r+1}\Phi_2$ (`main.tex:353`) instead of specializing $s = 1$ ($q^{2 - r} u z$).
   - *Counterexamples*: `Papers.arxiv_2502_20109.erratum_thm7_zero_counterexample` ($k = 0$, valid
     for every $s \in \mathbb{Z}$) and
     `Papers.arxiv_2502_20109.erratum_thm7_unbound_s_counterexample` ($k = 1, s = 0$).
   - *Adjusted formulation*: `Papers.arxiv_2502_20109.qDiffOp_iterate_deformedBasicHypergeom_one`.

5. **Theorem 13 (`main.tex:566-576`)**:
   - *Printed statement*: on the left-hand side (`main.tex:568-572`), the formula omits $k \ge 1$,
     retains an unbound exponent $n$ in $(1 / (a b))^n$ (instead of $c / (a b)$ at $i = 0$ and
     $(a b)^{-i}$ for $1 \le i \le k$), prints $(1 - c q^{k+1})$ instead of $(1 - c q^k)$, and
     subsumes $1 \le i \le k$ into the $i = 0$ shifted ${}_4\phi_3$ form (dropping the nonzero
     $n = 0$ term for $i \ge 1$ and inserting spurious factors $(1 - a q^i)(1 - b q^i)$ while
     omitting $(q^i; q)_{k - i}$). On the right-hand side (`main.tex:573-574`), the template from
     the $n \to \infty$ limit of Theorem 5 is copied without instantiating $x, d$ or inverting
     $a \mapsto a^{-1}, b \mapsto b^{-1}$ (the intended substitution is
     $x \mapsto c, a \mapsto a^{-1}, b \mapsto b^{-1}, c_{\mathrm{Thm5}} \mapsto 1,
     d_{\mathrm{Thm5}} \mapsto (a b)^{-1}$).
   - *Counterexample*: `Papers.arxiv_2502_20109.erratum_thm13_counterexample` exhibits
     $a = b = 2, c = 1 / 2, q = 1 / 2, k = 1$, where the true $q$-derivative is $2 / 3$, the
     printed left-hand side equals $(16 / 7) \cdot (1 / 4)^n \ne 2 / 3$ for every $n \in \mathbb{N}$,
     and the uninverted template right-hand side at $(a, b, c_{\mathrm{Thm5}}, d_{\mathrm{Thm5}}, x) =
     (2, 2, 1 / 2, 1 / 4, 1 / 4)$ (where all denominators are strictly positive) equals
     $-4599 / 4096 \ne 2 / 3$.
   - *Adjusted formulation*: `Papers.arxiv_2502_20109.qDiffOp_iterate_phi21_qGauss`.

6. **Theorem 14 (`main.tex:619-631`) and the $a = 1$ remark (`main.tex:657-666`)**:
   - *Printed statement*: Theorem 14 omits $1 \le k$ and omits the factor $(1 - q^{-n})(1 - a)$ in
     the denominator on the right-hand side (reflecting an omission when applying Theorem 7 at
     `main.tex:642`, while `main.tex:653` also omits $a^n$). The remark at `main.tex:657-666` sets
     $a = 1$ after dividing by $1 - a = 0$ and claims
     ${}_3\phi_2(q^{-n + 1}, q, q^{k + 1}; c q^{k + 1}, q^2; q, q) = 0$ for all $c \in \mathbb{R}$.
   - *Counterexamples*: `Papers.arxiv_2502_20109.erratum_thm14_zero_counterexample` ($k = 0$),
     `Papers.arxiv_2502_20109.erratum_thm14_missing_prefactor_counterexample` ($k = 1, n = 1,
     a = 3$), and `Papers.arxiv_2502_20109.erratum_thm14_remark_a_one_counterexample`
     ($n = 1, k = 1, a = 1$, where the ${}_3\phi_2$ equals $1 \ne 0$).
   - *Adjusted formulations*: `Papers.arxiv_2502_20109.qDiffOp_iterate_qChuVandermonde_eq` (the
     unisolated equality, valid even at $a = 1$) and
     `Papers.arxiv_2502_20109.phi32_eq_qChuVandermonde_qDiffOp` (isolated ${}_3\phi_2$ form
     under $a \ne 1$).

7. **Theorem 15 (`main.tex:668-686`)**:
   - *Printed statement*: omits the factor $a^n$ on the right-hand side (`main.tex:678`).
   - *Counterexample*: `Papers.arxiv_2502_20109.erratum_thm15_missing_pow_counterexample`
     ($n = 1, a = 2, y = 0, c = 1 / 4, q = 1 / 2, u = 1$, where LHS $= 7 / 3 \ne 7 / 6 =$ RHS).
   - *Adjusted formulation*: `Papers.arxiv_2502_20109.deformedQExpOp_qChuVandermonde`.

8. **Theorem 16 (`main.tex:735-753`)**:
   - *Printed statement*: omits $k \ge 1$; drops $(q; q)_n^{-1}$ in the ${}_2\phi_2$ series at
     `main.tex:782` (introducing spurious factors $(1 - q^{i + 1})$, $(q; q)_i$, and ${}_4\phi_4$
     in place of ${}_3\phi_3$); and applies the $n \mapsto n + 1$ index shift uniformly across all
     $i \ge 0$ instead of separating the $i = 0$ term from $1 \le i \le k$ (where the $n = 0$ term
     is nonzero).
   - *Counterexamples*: `Papers.arxiv_2502_20109.erratum_thm16_zero_counterexample` ($k = 0$) and
     `Papers.arxiv_2502_20109.erratum_thm16_k_one_counterexample` ($k = 1$, with $a = b = 2$,
     $c = 1 / 4$, $q = 1 / 2$, $z = 1 / 4$, where LHS $= 1 \ne 7 / 8 =$ RHS).
   - *Adjusted formulations*: `Papers.arxiv_2502_20109.qDiffOp_iterate_jackson_eq` and
     `Papers.arxiv_2502_20109.phi32_eq_jackson_qDiffOp`.

## Source & Attribution

- **Title**: *New $q$-identities Via $q$-Derivative of Basic Hypergeometric Series with Respect to Parameters*
- **Author(s)**: Ronald Orozco López
- **Copyright**: Copyright © 2025 Ronald Orozco López (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.20109 (`arXiv:2502.20109v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, operator identities, transformations, and Theorems 1–16 of `arXiv:2502.20109`
(Sections 1–5) are formalized and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), stated over canonical `TauCeti` ($q$-Pochhammer symbols),
`QAnalogue` ($q$-binomial coefficients), and `QCalculus` ($q$-derivatives, basic hypergeometric
series, deformed basic hypergeometric series, $q$-Chu–Vandermonde, and $q$-Gauss summation)
carriers. Jackson's transformation (`jackson_phi21_eq_phi22`) is also proved directly from the
$q$-binomial theorem and $q$-Chu–Vandermonde via absolute double-sum rearrangement.

Several identities in the compiled preprint contain missing hypotheses, dropped prefactors,
unshifted parameters, or copy-pasted template terms; each such discrepancy is recorded in
`## Formalization Notes`, refuted on genuine real parameters in `ErrataWitnesses.lean`, and
proved in sharp amended form in the main modules.

## Module Map

- [`Papers/arxiv_2502_20109.lean`](Papers/arxiv_2502_20109/): umbrella module re-exporting the
  formalization.
- [`Operators.lean`](Papers/arxiv_2502_20109/Operators.lean): $q$-differential operator `qDiffOp`, iterated $q$-Leibniz
  rules (`qDiffOp_iterate_mul`, `qDiffOp_iterate_mul_paper`), deformed $q$-exponential operator
  `deformedQExpOp` (including Chen–Liu and Saad et al. specializations), hypergeometric shorthands
  (`phi22`, `phi33`, `phi43`, `phi44`, `deformedPhi11`), $u = q$ reduction, and finite/infinite
  $q$-Pochhammer shift identities.
- [`QDiffIdentities.lean`](Papers/arxiv_2502_20109/QDiffIdentities.lean): Section 2 (monomial and finite/infinite
  $q$-Pochhammer $q$-derivatives, Theorems 1–5, repaired $a = b$ vanishing identity, and the
  $n \to \infty$ ratio identity) and Section 3 (amended Theorems 6–7 and ${}_2\phi_1$ parameter
  $q$-derivative).
- [`DeformedQExp.lean`](Papers/arxiv_2502_20109/DeformedQExp.lean): Section 4 (uniform lower bounds, absolute convergence,
  Theorems 8–12, and the $a = b$ corollary for $\mathrm{T}(y D_q \mid u)$).
- [`GaussAndJackson.lean`](Papers/arxiv_2502_20109/GaussAndJackson.lean): Section 5.1 (amended Theorem 13 differentiating
  the $q$-Gauss sum) and Section 5.3 (Jackson's transformation `jackson_phi21_eq_phi22` and
  amended Theorem 16).
- [`ChuVandermondeApps.lean`](Papers/arxiv_2502_20109/ChuVandermondeApps.lean): Section 5.2 (the $q$-Chu–Vandermonde
  identity `qChuVandermonde_phi21` and amended Theorems 14–15).
- [`ErrataWitnesses.lean`](Papers/arxiv_2502_20109/ErrataWitnesses.lean): real-parameter counterexamples for every
  compiled-source discrepancy and joint non-vacuity witnesses for the main theorems.
