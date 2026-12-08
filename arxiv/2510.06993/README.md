# Formalization of `arXiv:2510.06993v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Viktor Mirjanić, Daattavya Aggarwal, and Challenger Mishra,
*A remark on weighted average multiplicities in prime factorisation* (`arXiv:2510.06993v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record four mathematical discrepancies observed while formalizing
Viktor Mirjanić, Daattavya Aggarwal, and Challenger Mishra, *A remark on weighted average
multiplicities in prime factorisation* (`arXiv:2510.06993v1`, submitted 2025-10-08). Each entry
includes an explicit formal counterexample inside `namespace Papers.arxiv_2510_06993` and the
amended theorem used in the formalization.

1. **Cyclotomic polynomial degree in $\mathbb{Q}[X]$ (`3_ProofPoly.tex:21-22`, `arXiv:2510.06993v1`)**
   - *Source text*: states $\deg \Phi_p = p$ (and substitutes $p^s$ accordingly when evaluating
     $\mathfrak{W}((1, X^p - 1, X^p), s)$).
   - *Discrepancy*: for prime $p$, the $p$-th cyclotomic polynomial $\Phi_p$ has degree $p - 1$,
     not $p$. Consequently, $\mathfrak{W}((1, X^p - 1, X^p), s) =
     \frac{p + (p - 1)^s + 1}{(p - 1)^s + 2}$ rather than $\frac{p + p^s + 1}{p^s + 2}$.
   - *Formal counterexample*: `Papers.arxiv_2510_06993.erratum1_cyclotomic_degree_counterexample`
     in [DivergencePoly.lean](Papers/arxiv_2510_06993/DivergencePoly.lean) verifies at $p = 3$ and $s = 1$ that
     `(1, X ^ 3 - 1, X ^ 3)` is a valid polynomial ABC triple over $\mathbb{Q}$ with
     `polyWam ((1 : ℚ[X]) * (X ^ 3 - 1) * X ^ 3) 1 = 3 / 2`, whereas substituting $\deg \Phi_3 = 3$
     gives `((3 : ℂ) + (3 : ℂ) ^ (1 : ℂ) + 1) / ((3 : ℂ) ^ (1 : ℂ) + 2) = 7 / 5 ≠ 3 / 2`.
   - *Repair*: exact identity proved in `polyWamNum_rat_prime_triple`,
     `polyWamDenom_rat_prime_triple`, and `polyWam_rat_prime_triple`, yielding full divergence for
     $\Re(s) < 1$ in `wam_divergence_rat_polynomials`.

2. **Degree of the difference quotient $R$ (`3_ProofPoly.tex:55`, `arXiv:2510.06993v1`)**
   - *Source text*: after picking two distinct monic irreducible polynomials $P, Q \in \mathbb{F}_q[X]$
     of degree $n$ sharing their lower $n - k$ coefficients, writes $P(x) - Q(x) = x^{n-k} R(x)$
     with $\deg R = k$.
   - *Discrepancy*: because $P$ and $Q$ are both monic of degree $n$, their leading $x^n$ terms
     also cancel in $P - Q$, so $\deg(P - Q) \le n - 1$ and hence $0 \le \deg R \le k - 1$
     (in particular, $\deg R = k$ is impossible).
   - *Formal counterexample*: `Papers.arxiv_2510_06993.erratum2_remainder_degree_counterexample`
     in [DivergencePoly.lean](Papers/arxiv_2510_06993/DivergencePoly.lean) constructs over $\mathbb{F}_5$ (`n = 2`, `k = 1`)
     the distinct monic irreducibles `P = X ^ 2 + X + 2` and `Q = X ^ 2 + 2`, which satisfy
     `P.coeff 0 = Q.coeff 0`, `5 ^ (2 - 1) < monicIrreducibleCount (ZMod 5) 2`, and
     `P - Q = X ^ (2 - 1) * 1`, where `(1 : (ZMod 5)[X]).natDegree = 0 < 1` and no polynomial
     `R` of degree `1` satisfies `P - Q = X ^ 1 * R`.
   - *Repair*: proved the sharp bound `natDegree_remainder_lt_of_monic_sub` (`R.natDegree < k`)
     and derived `exists_monic_irreducible_pair_same_lower_part` and
     `exists_pigeonhole_polyABCTriple_asymptotics` with error norm bounded by `k - 1`.

3. **Kronecker frequencies $\log p_k$ vs. $\log \log p_k$ (`4_Numerical.tex:144, 196-229`, `arXiv:2510.06993v1`)**
   - *Source text*: chooses $b_t$ via Kronecker approximation for $\{b_t \log p_k \bmod 2\pi\} \to \theta_k$
     and then concludes in Corollary 1 that $\lim_t f(a + i b_t) = \sum (\log p_k)^a e^{i \theta_k}$
     (and uses the same sequence in Proposition 3 of `4_Numerical.tex`).
   - *Discrepancy*: $(\log p_k)^{a + i b_t} = (\log p_k)^a \exp(i b_t \log \log p_k)$ oscillates
     with frequencies $\log \log p_k$, not $\log p_k$; approximating $b_t \log p_k \bmod 2\pi$ does
     not control $\exp(i b_t \log \log p_k)$. This unconditionally refutes Corollary 1 and makes
     the repaired Section 4.3 zero, pole, and critical-line results conditional on
     $\mathbb{Q}$-linear independence of $\{\log \log p_k\}$ (derived from
     `Complex.SchanuelConjecture`).
   - *Formal counterexample*: `Papers.arxiv_2510_06993.erratum3_log_vs_loglog_counterexample` in
     [SchanuelCrit.lean](Papers/arxiv_2510_06993/SchanuelCrit.lean) unconditionally constructs at $n = 60$, $a = 1$, and
     $\theta = 0$ a sequence `b t → +∞` such that `exp (I * b t * log p) → 1` for every prime
     $p \mid 60$, yet `natWamDenom 60 (1 + I * b t)` converges to a limit `L` with
     `L.re ≤ -Real.log 2 + Real.log 3 + Real.log 5` and
     `L ≠ ∑ p ∈ (60 : ℕ).primeFactors, ((Real.log (p : ℝ) : ℂ) ^ (1 : ℂ)) * Complex.exp 0`
     (with exact limit `(-Real.log 2 + Real.log 3 + Real.log 5 : ℂ)` under
     `Complex.SchanuelConjecture` in `erratum3_log_vs_loglog_counterexample_of_schanuel`).
   - *Repair*: proved the Kronecker phase approximation and downstream zero/pole/critical-line
     results (`exists_large_kronecker_log_log`, `picking_phases`,
     `exists_natWamDenom_eq_zero_near_aCrit`, `exists_pole_near_aCrit`, `natWamDenom_aCrit_ne_zero`,
     `unbounded_norm_natWam_on_aCrit`) under `LinearIndependent ℚ (fun p: n.primeFactors ↦
     Real.log (Real.log (p.1: ℝ)))`, and derived that linear independence from
     `Complex.SchanuelConjecture` in `linearIndependent_log_log_of_schanuelConjecture`.

4. **Missing absolute value in derivative triangle inequality (`4_Numerical.tex:179-180`, `arXiv:2510.06993v1`)**
   - *Source text*: writes $|f'(a + i b)| \ge \bigl| |(\log p_m)^s| \log\log p_m - \sum^{m-1} |(\log p_k)^s| \log\log p_k \bigr|$
     and drops the outer absolute value while keeping $\log\log p_k$ unsigned.
   - *Discrepancy*: when $p_1 = 2$, $\log 2 \approx 0.693 < 1$ so $\log\log 2 < 0$, making the
     reverse triangle inequality fail without $|\log\log p_k|$ (and making the unsigned RHS strictly
     larger than $|f'(a)|$ when $2 \mid n$).
   - *Formal counterexample*: `Papers.arxiv_2510_06993.erratum4_unsigned_triangle_counterexample`
     in [CriticalPoles.lean](Papers/arxiv_2510_06993/CriticalPoles.lean) proves at $n = 60$ and `a = aCrit 60` that
     `Real.log (Real.log 2) < 0` and
     `‖deriv (natWamDenom 60) (a : ℂ)‖ < (Real.log 5) ^ a * Real.log (Real.log 5) - ((Real.log 2) ^ a * Real.log (Real.log 2) + (Real.log 3) ^ a * Real.log (Real.log 3))`.
   - *Repair*: proved $|\log \log p| < \log \log p_m$ whenever $3 \le \omega(n)$ and $p < p_m$
     (since then $5 \le p_m$ and $\log 2 \cdot \log 5 > 1$) and used $|\log \log p_k|$ throughout
     `deriv_natWamDenom_norm_ge` to obtain the sharp positive lower bound on
     $(a_{\mathrm{crit}} - \varepsilon, a_{\mathrm{crit}}]$.

## Source & Attribution

- **Title**: *A remark on weighted average multiplicities in prime factorisation*
- **Author(s)**: Viktor Mirjanić, Daattavya Aggarwal, Challenger Mishra
- **Copyright**: Copyright © 2025 Viktor Mirjanić, Daattavya Aggarwal, Challenger Mishra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.06993 (`arXiv:2510.06993v1`, submitted 2025-10-08); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Conditional Hypotheses

All mathematical results in `1_Introduction.tex`, `2_ProofNat.tex`, `3_ProofPoly.tex`, and
`4_Numerical.tex` of `arXiv:2510.06993v1` are formalized inside `namespace Papers.arxiv_2510_06993`
using standard Lean axioms only (`#print axioms`), with the following explicit disclosures:

- **Open conjectures passed as explicit hypotheses**:
  - `TauCeti.AbcConjecture` (`TauCeti.NumberTheory.AbcConjecture`) is passed explicitly to prove
    `wamABCConjecture_of_abcConjecture` and `signedWamABCConjecture_of_abcConjecture`.
  - `Complex.SchanuelConjecture` (`PaperLib.NumberTheory.Transcendental.ExponentialMatrix.Schanuel`)
    is passed explicitly in `linearIndependent_log_and_log_log_of_schanuelConjecture` and the
    critical-line theorems `exists_natWamDenom_eq_zero_near_aCrit_of_schanuel`,
    `exists_pole_near_aCrit_of_schanuel`, `natWamDenom_aCrit_ne_zero_of_schanuel`, and
    `unbounded_norm_natWam_on_aCrit_of_schanuel` (see also unconditional forms assuming
    `LinearIndependent ℚ (fun p : n.primeFactors ↦ Real.log (Real.log (p.1 : ℝ)))`).
- **Formalization notes**: Four mathematical discrepancies in the preprint are documented with
  explicit counterexamples and adjusted formulations in `## Formalization Notes`; in particular,
  Note 3 unconditionally refutes Corollary 1 and makes the repaired Section 4.3 zero, pole, and
  critical-line results conditional on `LinearIndependent ℚ (fun p : n.primeFactors ↦ Real.log (Real.log (p.1 : ℝ)))` / `Complex.SchanuelConjecture`.
- **Numerical plots & heuristic observations**: Figures 1–5 (`4_Numerical.tex`) and the
  empirical observation `a_crit ~ p_m` (`4_Numerical.tex:315`) summarize computational plots on
  ABC triples rather than formal theorems.

## Module Inventory

- [Papers/arxiv_2510_06993.lean](Papers/arxiv_2510_06993/) — Root re-export module for
  `Papers.arxiv_2510_06993`.
- [Defs.lean](Papers/arxiv_2510_06993/Defs.lean) — Integer (`natWam`, `intWam`, `intWamOne`) and polynomial
  (`polyWam`, `polyWamOne`) WAM definitions, evaluations at `s = 0, 1` and `Re(s) → +∞`,
  `e_m ≤ 𝔚(n, 1) ω(n)`, `TauCeti.AbcConjecture → WamABCConjecture`, and the polynomial
  Mason–Stothers bound `polyWamOne_le_three_of_isPolyABCTriple`.
- [DivergenceInt.lean](Papers/arxiv_2510_06993/DivergenceInt.lean) — Mersenne/Fermat ABC triple identities, elementary
  `ω(2^n - 1) = o(n)` bound, real WAM divergence, and unconditional integer ABC divergence for
  `Re(s) < 1` (`wam_divergence_integers`, Theorem 1).
- [DivergencePoly.lean](Papers/arxiv_2510_06993/DivergencePoly.lean) — Polynomial WAM divergence over `ℚ[X]` and `𝔽_q[X]`
  for `Re(s) < 1` (`wam_divergence_polynomials`, Theorem 2), Gauss irreducible counting,
  pigeonhole construction, cyclotomic Lifting-the-Exponent proof, and Formalization notes 1–2.
- [CriticalAbscissa.lean](Papers/arxiv_2510_06993/CriticalAbscissa.lean) — Critical abscissa `aCrit n`, zero-free region
  `natWamDenom_ne_zero_of_aCrit_lt`, hypercube equidistribution, and Kronecker phase
  approximation lemmas (`kronecker_prime_log_nat_approx`, `exists_large_kronecker_log_log`).
- [SchanuelCrit.lean](Papers/arxiv_2510_06993/SchanuelCrit.lean) — Derivation of `ℚ`-linear independence of
  `{log p, log log p}` from `Complex.SchanuelConjecture` and Note 3 counterexamples at `n = 60`.
- [CriticalPoles.lean](Papers/arxiv_2510_06993/CriticalPoles.lean) — Derivative formula and lower bound near `aCrit n`
  (`deriv_natWamDenom_norm_ge`), Note 4 counterexample at `n = 60`, Rouché zero-finding
  (`picking_phases`), and poles arbitrarily close to `Re(s) = aCrit n` (`exists_pole_near_aCrit`).
- [CriticalLineBounds.lean](Papers/arxiv_2510_06993/CriticalLineBounds.lean) — Absence of denominator zeros and
  unboundedness of `‖natWam n‖` along `Re(s) = aCrit n`, plus `wamUpperBound` upper bound,
  strict decrease (`wamUpperBound_strictAntiOn`), and limit `maxPrimeMult n`.
- [UpperBound.lean](Papers/arxiv_2510_06993/UpperBound.lean) — Sector Phragmén–Lindelöf theorem (`phragmenLindelof_sector`),
  shifted-sector bound for `natWam n`, comparison showing `wamUpperBound` is strictly tighter on
  the interior, and boundary holomorphicity obstruction when `s₀.re < aCrit n`.

## Related formalizations

- **Companion Lean formalization (Viktor Mirjanić, Daattavya Aggarwal, Challenger Mishra)** ([https://github.com/mirjanic/wam_lean](https://github.com/mirjanic/wam_lean)) — Original Lean formalization referenced in arXiv:2510.06993; this Lean 4 package is an independent AI-generated formalization from the paper.
