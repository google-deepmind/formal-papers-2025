# Spivey's Type Recurrence Relation for Lah-Bell Polynomials

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the preprint *Spivey's type recurrence relation for Lah-Bell polynomials*
by Taekyun Kim and Dae San Kim (`arXiv:2503.10124v1`).

## Source & Attribution

- **Title**: *Spivey's type recurrence relation for Lah-Bell polynomials*
- **Author(s)**: Taekyun Kim, Dae San Kim
- **Copyright**: Copyright © 2025 Taekyun Kim, Dae San Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.10124 (`arXiv:2503.10124v1`, `arXiv:2503.10124v1`); arXiv math.CA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, intermediate operator and generating-function identities, Dobinski-like series
formulas, and numbered theorems (Theorems 2.1–2.6 and Theorems 3.1–3.4) from Sections 1–3 of
`arXiv:2503.10124v1` are formalized unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no custom axioms or unproved external assumptions.

All paper-specific declarations live in `namespace Papers.arxiv_2503_10124` and build on canonical
polynomial, formal power-series, Weyl-pair, and real-analytic structures:

- **Smooth differential operators ($X$ and $D = \frac{\mathrm{d}}{\mathrm{d}x}$)**: modeled on the
  real subalgebra `smoothFunctions : Subalgebra ℝ (ℝ → ℝ)` of infinitely differentiable functions
  `{f : ℝ → ℝ | ContDiff ℝ ∞ f}` via `mulXOp, derivOp : Module.End ℝ smoothFunctions`, satisfying
  the Weyl commutation relation $DX - XD = 1$ (`derivOp_mul_mulXOp_sub_mulXOp_mul_derivOp`) and
  forming a canonical `IsWeylPair`.
- **Formal and real-analytic generating functions**: exponential generating identities are proved
  both as formal power-series identities in `R⟦X⟧` over commutative $\mathbb{Q}$-algebras (as well
  as bivariate formal power series in `(R⟦X⟧)⟦X⟧` for Section 3) and as convergent real `HasSum` and
  `tsum` identities on their exact open disks of convergence (`|t| < 1` and `|lam * t| < 1`),
  accompanied by boundary divergence witnesses.
- **Degenerate binomial formulas**: Theorem 3.2 is established both for natural-number lower indices
  `k ≤ n` (`degenerateBinom`) and for all `n, k : ℕ` under the standard integer-indexed extension
  vanishing at negative lower indices (`degenerateBinomInt`).

## Section-to-Module Mapping

| Paper Section | Mathematical Content | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| §1 & §2 (eqs. `(1)`–`(21)`, Theorems 2.1–2.2) | Unsigned Lah EGFs, Lah-Bell polynomials $\mathrm{LB}_n(x)$ and numbers $\mathrm{LB}_n$, Dobinski-like formula, operators $X, D, XD$ on $C^\infty(\mathbb{R}, \mathbb{R})$, operational formula $\frac{1}{e^x}\langle XD \rangle_n e^x = \mathrm{LB}_n(x)$, rising-factorial Chu–Vandermonde, and Spivey-type recurrence for $\mathrm{LB}_{n+m}(x)$ | `Papers/arxiv_2503_10124/LahBellOperators.lean` | `lahBellNumber`, `lahBellPoly`, `lahBellPolynomial`, `hasSum_lahBellPoly_div_factorial`, `lahBellPoly_eq_exp_neg_mul_tsum`, `smoothFunctions`, `mulXOp`, `derivOp`, `eulerOp`, `inv_exp_mul_aeval_ascPochhammer_eulerOp_expSmooth`, `aeval_ascPochhammer_eulerOp_add`, `lahBellPoly_add`, `lahBellNumber_add` |
| §2 (eqs. `(22)`–`(41)`, Theorems 2.3–2.6) | $r$-Lah numbers $L^r(n, k)$, falling-factorial basis expansion and closed formulas, $r$-Lah-Bell polynomials $\mathrm{LB}_n^{(r)}(x)$ and numbers $\mathrm{LB}_n^{(r)}$, EGFs, Dobinski-like formula, shifted Euler operators $\langle XD + r \rangle_n$, normal-ordering decomposition, and Spivey-type recurrence for $\mathrm{LB}_{n+m}^{(r)}(x)$ | `Papers/arxiv_2503_10124/RLahBell.lean` | `rLahNumber`, `ascPochhammer_comp_X_add_natCast_eq_sum_rLahNumber`, `factorial_mul_rLahNumber`, `rLahBellNumber`, `rLahBellPoly`, `hasSum_rLahBellPoly_div_factorial`, `rLahBellPoly_eq_exp_neg_mul_tsum`, `inv_exp_mul_aeval_ascPochhammer_eulerOp_add_expSmooth`, `aeval_ascPochhammer_eulerOp_add_add_mul_mulXOp_pow`, `aeval_ascPochhammer_eulerOp_add_natCast_add`, `rLahBellPoly_add`, `rLahBellNumber_add` |
| §3 (eqs. `(42)`–`(53)`, Theorems 3.1–3.4) | Degenerate rising factorials $\langle x \rangle_{n, \lambda}$, degenerate binomial coefficients $\binom{x}{n}_\lambda$, $\lambda$-analogue of $r$-Lah numbers $L_\lambda^r(n, k)$ and $r$-Lah-Bell polynomials $\mathrm{LB}_{n, \lambda}^{(r)}(x)$, formal and real EGFs, Dobinski-like theorem, bivariate EGF identities, and Spivey-type recurrence for $\mathrm{LB}_{n+m, \lambda}^{(r)}(t)$ | `Papers/arxiv_2503_10124/DegenerateRLahBell.lean` | `degenerateAscFactorial`, `degenerateBinom`, `degenerateBinomInt`, `degRLahNumber`, `hasSum_degRLahNumber_shifted_div_factorial`, `degRLahNumber_eq_div_factorial_mul_degenerateBinom`, `degRLahNumber_eq_div_factorial_mul_degenerateBinomInt`, `degRLahBellPoly`, `degRLahBellNumber`, `hasSum_degRLahBellPoly_div_factorial`, `degRLahBellPoly_eq_exp_neg_mul_tsum`, `degRLahBellPoly_add`, `degRLahBellNumber_add` |
| Cross-section specializations | Specialization bridges at $\lambda = 1$ and $r = 0$ connecting `degRLahNumber`/`degRLahBellPoly` to `rLahNumber`/`rLahBellPoly` and `Nat.lahNumber`/`lahBellPoly`, plus joint non-vacuity checks across all three families | `Papers/arxiv_2503_10124/Specializations.lean` | `degRLahNumber_one_left`, `degRLahBellPoly_one_left`, `degRLahBellNumber_one_left`, `degRLahBellPolynomial_one_left`, `exists_lahBell_hierarchy_witness` |
| Umbrella export | Top-level module re-exporting the entire formalization | `Papers/arxiv_2503_10124.lean` | `Papers.arxiv_2503_10124` |
