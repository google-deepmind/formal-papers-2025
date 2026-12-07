# Matrix Inversion Polynomials for the Quantum Singular Value Transformation (`arXiv:2507.15537`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Christoph Sünderhauf, Zalán Németh, Adnaan Walayat, Andrew
Patterson, and Bjorn K. Berntson, *Matrix inversion polynomials for the quantum singular value
transformation* (`arXiv:2507.15537`).

## Source & Attribution

- **Title**: *Matrix inversion polynomials for the quantum singular value transformation*
- **Author(s)**: Christoph Sünderhauf, Zalán Németh, Adnaan Walayat, Andrew Patterson, Bjorn K. Berntson
- **Copyright**: Copyright © 2025 Christoph Sünderhauf, Zalán Németh, Adnaan Walayat, Andrew Patterson, Bjorn K. Berntson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.15537 (`arXiv:2507.15537v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This package formalizes all mathematical theorems, propositions, remarks, and closed-form
identities from Section 2.1, Section 3 (amplitude bound), and Appendix A of `arXiv:2507.15537`
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
zero `sorry` and zero custom axioms:

- **Bernstein's weighted Chebyshev extremal theorem** (Appendix A, Theorem 2 `thm:bernstein`,
  repaired with the sharp degree hypothesis `1 ≤ n` and `2n > deg w`, together with compiling
  counterexamples documenting sharpness), Remark (`eq:Pmalt`), and the three-term recurrence
  (Proposition A.2 `prop:recurrence`).
- **Optimal matrix inversion polynomial `P_{2n-1}(x; a)`** (Section 2.1, Theorem 1 `thm:maintext`;
  Appendix A, Propositions A.1 `thm:main`, A.3 `prop:L1L2`, A.4 `prop:ascheby`, and A.5 `cor:Lna`),
  including exact odd degree `2n - 1`, piecewise formula, exact uniform error
  `ε_{2n-1}(a) = (1 - a)^n / (a (1 + a)^{n-1})`, global optimality and uniqueness among all
  polynomials of degree `≤ 2n`, exact degree threshold and asymptotic scaling
  `n ~ (1/2) κ log(κ / ε)` (Section 2.1, Eq. (8)), and the numerically stable scaled recurrence
  `ℒ_n(x; a)` (Section 2.1, Eqs. (9)–(13)).
- **Scope note on empirical sections**: Sections 2.2–2.4 (numerical comparisons against convex
  optimization, Taylor expansion, and Chebyshev iteration from cited literature), the numerical
  sampling experiments and plots in Section 3, and the Python script in Appendix B are
  computational benchmarks rather than proved mathematical theorems and are not formalized
  (the analytical amplitude bound `‖p‖_{∞, S(1/κ)} ≤ κ + ε` in Section 3 is formalized).

## Module Structure

All declarations live in `namespace Papers.arxiv_2507_15537` and are re-exported by
`Papers/arxiv_2507_15537.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2507_15537/Defs.lean` | Target domain `invDomain a = [-1, -a] ∪ [a, 1]` and uniform norm `supNormOn A f` semantic API |
| `Papers/arxiv_2507_15537/Bernstein.lean` | Bernstein weight/Joukowsky setup, `vPlus`/`vMinus`, `bernsteinL`, `bernsteinLAlt`, Remark `eq:Pmalt`, Proposition A.2 `prop:recurrence`, polynomial realization `bernsteinLPoly`, monicity/degree, and equioscillation nodes |
| `Papers/arxiv_2507_15537/BernsteinOptimality.lean` | Lagrange-interpolation optimality and uniqueness for Theorem 2 `thm:bernstein`, pole-normalized optimality `bernstein_pole_optimality`, and counterexamples for omitted `2n > deg w` |
| `Papers/arxiv_2507_15537/OptimalPoly.lean` | `N = 2` specialization, Propositions A.3–A.5 (`prop:L1L2`, `prop:ascheby`, `cor:Lna`), scaled recurrence (Eqs. (9)–(13)), Theorem 1 (`thm:maintext`), Proposition A.1 (`thm:main`), exact degree and asymptotics (Eq. (8)), Section 3 bound, and concrete witnesses |

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2507_15537.*`) |
| :--- | :--- |
| Section 1, Eq. (1) (`main.tex:109`) & Appendix A (`main.tex:384`) | `invDomain`, `supNormOn` |
| Theorem 1 (`thm:maintext`, `main.tex:140–163`) | `optInvPoly`, `chebLPoly`, `optError`, `optInvPoly_eval`, `optInvPoly_comp_neg_X`, `optInvPoly_natDegree`, `optInvPoly_error_eq`, `optInvPoly_min_le`, `optInvPoly_unique`, `optInvPoly_isLeast` |
| Section 2.1, Eq. (8) (`eq: optimal poly degree`, `main.tex:190–194`) | `optDegreeReal`, `optError_le_iff`, `optDegree_ceiling_spec`, `tendsto_optDegree_div_half_kappa_log` |
| Section 2.1, Eqs. (9)–(13) (`eq:L denominator`, `main.tex:198–219`) | `alphaParam`, `scaledLPoly`, `scaledLPoly_recurrence`, `scaledLPoly_one`, `scaledLPoly_two`, `optInvPoly_eval_via_scaledLPoly`, `chebLPoly_eval_pole_eq_alphaParam` |
| Section 3 amplitude bound (`main.tex:326`) | `supNormOn_le_inv_add_error` |
| Theorem 2 (`thm:bernstein`, `main.tex:387–417`) | `BernsteinPair`, `bernsteinWeight`, `vPlus`, `vMinus`, `omegaPlus`, `omegaMinus`, `bernsteinR`, `bernsteinL`, `bernsteinLPoly`, `bernsteinL_eq_eval_bernsteinLPoly`, `bernsteinLPoly_monic_and_natDegree`, `bernsteinL_re_supNorm_eq`, `bernstein_supNorm_eq`, `bernstein_min_le`, `bernstein_eq_iff`, `bernstein_isLeast` |
| Remark (`eq:Pmalt`, `main.tex:420–426`) | `bernsteinLAlt`, `vMinus_eq_inv_vPlus`, `bernsteinL_eq_alt` |
| Proposition A.1 (`thm:main`, `main.tex:439–454`) | `specAlpha`, `specBeta`, `spec_bernsteinPair`, `spec_bernsteinWeight_quadMap`, `optInvPoly_isLeast_odd`, `optInvPoly_error_eq`, `optInvPoly_unique` |
| Proposition A.2 (`prop:recurrence`, `main.tex:484–489`) | `bernsteinL_recurrence`, `bernsteinLPoly_recurrence` |
| Proposition A.3 (`prop:L1L2`, `main.tex:506–512`) | `chebLPoly_one`, `chebLPoly_two`, `spec_bernsteinL_one`, `spec_bernsteinL_two` |
| Proposition A.4 (`prop:ascheby`, `main.tex:534–540`) | `spec_bernsteinLPoly_eq_chebLPoly`, `spec_bernsteinL_eq_chebLPoly` |
| Proposition A.5 (`cor:Lna`, `main.tex:545–550`) | `chebyshev_T_eval_half_add_inv`, `chebLPoly_eval_pole` |
| Concrete non-degenerate witnesses | `optInvPoly_concrete_witness`, `bernstein_concrete_witness` |

## Formalization Notes

1. **Clarified degree hypothesis in Theorem 2 (`thm:bernstein`, `main.tex:387–417`, `arXiv:2507.15537`)**:
   In Appendix A, Theorem 2 (`thm:bernstein`) states Bernstein's weighted Chebyshev extremal
   theorem for general `N, n ∈ ℕ` (with `N` even) without explicitly recording the classical
   degree constraint `1 ≤ n` and `2n > deg w` (where `deg w` is the number of finite poles `α_j`,
   i.e., `2n > N` when `α_N ∈ ℝ \ [-1, 1]` and `2n ≥ N` when `α_N = ∞`). Without this condition,
   the literal statement does not hold:
   - `Papers.arxiv_2507_15537.bernstein_unrestricted_counterexample` exhibits `N = 2` (even),
     `n = 1`, `α₁ = α₂ = 5/4 ∈ ℝ \ [-1, 1]`, and `β₁ = β₂ = 1/2`, satisfying every stated
     hypothesis of Theorem 2 (`main.tex:387–417`), where `R₁ = 5/4`, yet the monic degree-`1`
     polynomial `x - 4/5` achieves weighted uniform norm `1 < 5/4 = R₁`, and `L₁(x) = (5/4)x - 1`
     has leading coefficient `5/4 ≠ 1`.
   - `Papers.arxiv_2507_15537.bernstein_unrestricted_inf_counterexample` exhibits `N = 4` (even),
     `n = 1`, `α₁ = α₂ = α₃ = 5/4`, and `α₄ = ∞` (`β₄ = 0`), satisfying every stated hypothesis
     including `α_N = ∞`, yet `deg L₁ = 2 ≠ 1`.

   Adding the sharp hypothesis `1 ≤ n` and `(Finset.univ.filter (fun j ↦ α j ≠ ⊤)).card < 2 * n`
   repairs Theorem 2 completely (`bernstein_isLeast`, `bernstein_min_le`, `bernstein_eq_iff`, and
   `bernsteinLPoly_monic_and_natDegree`). In the paper's specialization `N = 2`,
   `α₁ = (a² + 1) / (a² - 1)`, `α₂ = ∞`, we have `deg w = 1 < 2n` for every `n ≥ 1`, so all
   downstream results (`thm:main`, `thm:maintext`, `prop:L1L2`, `prop:ascheby`, `cor:Lna`) are
   unaffected and hold verbatim for all `n ≥ 1` and `a ∈ (0, 1)`.
