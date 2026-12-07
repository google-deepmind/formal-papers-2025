# On the Irreducibility of the Cuboid Polynomial $P_{a,u}(t)$

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Valery Asiryan, *On the Irreducibility of the Cuboid Polynomial $P_{a,u}(t)$* (`arXiv:2510.07643v2`), proving that for any coprime positive integers $a \neq u$, the even monic degree-$8$ cuboid (Euler) polynomial

$$P_{a,u}(t) = t^8 + 6\Delta t^6 + (\Delta^2 - 2a^2 u^2) t^4 - 6\Delta a^2 u^2 t^2 + a^4 u^4, \qquad \Delta = u^2 - a^2,$$

is irreducible in $\mathbb{Z}[t]$.

## Scope

Every definition, lemma, proposition, theorem, and corollary in `arXiv:2510.07643v2` is formalized and proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or placeholders. In particular, the Mordell–Weil group computation $E_0(\mathbb{Q}) \simeq \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$ for $E_0 : y^2 = x(x+1)(x+9)$ (Section 3, Proposition 1 and Theorem 4) is proved unconditionally via explicit $2$-descent and infinite descent without external database or rank assumptions. Minor source proof refinements and verified counterexample witnesses are documented in [Formalization Notes](#formalization-notes) below.

## Formalization Notes

- **Proposition 1 (`prop:torsion-E0`, `cuboid_conjecture_1.tex:518`, `arXiv:2510.07643v2`)**: The compiled proposition states that $2(-3, 6) = (-1, 0)$ on $E_0 : y^2 = x(x+1)(x+9)$. Direct computation on $E_0$ shows instead that $2(-3, 6) = (0, 0) \neq (-1, 0)$ (`Papers.arxiv_2510_07643.two_nsmul_pointPm3` in [`EllipticCurveE0.lean`](Papers/arxiv_2510_07643/EllipticCurveE0.lean) and `Papers.arxiv_2510_07643.prop_torsion_E0_doubling_counterexample` in [`Irreducibility.lean`](Papers/arxiv_2510_07643/Irreducibility.lean)), whereas $(3, 12) - (-3, 6) = (-1, 0)$ (`Papers.arxiv_2510_07643.pointP3_sub_pointPm3`). Both $(3, 12)$ and $(-3, 6)$ still have exact order $4$ (`addOrderOf_pointP3`, `addOrderOf_pointPm3`), and the torsion subgroup isomorphism $E_0(\mathbb{Q})_{\mathrm{tors}} \simeq \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$ (`cuboidEllipticCurve_torsion_equiv`) and all downstream results hold intact.
- **Proof-step refinements in Lemma 1 (`lem:types`) and Lemma 2 (`lem:gcd`) (`arXiv:2510.07643v2`)**:
  - *Lemma 1 (`lem:types`, `cuboid_conjecture_1.tex:96–98`)*: For a general reducible even monic degree-$8$ polynomial $P = FG$, invariance under $t \mapsto -t$ need neither fix $F, G$ individually nor swap them (`Papers.arxiv_2510_07643.even_octic_reducible_involution_counterexample` for $F = (t^2 + 1)(t^2 + t + 1)$ and $G = (t^2 + 2)(t^2 - t + 1)$). Excluding linear, quadratic, and cubic divisors first (`no_linear_dvd_cuboidPoly`, `no_quadratic_dvd_cuboidPoly`, `no_cubic_dvd_cuboidPoly`) ensures irreducibility of $F$, from which `monic_quartic_factorization_normal_form` follows directly via `even_monic_octic_normal_form_of_irreducible`.
  - *Key Lemma 2 (`lem:gcd`, `cuboid_conjecture_1.tex:379`, `628–631`, `741–778`)*: At `cuboid_conjecture_1.tex:379` ($p \ge 3$, $d = x$), at most one bracket is divisible by $p$, so $\nu_p(\mathrm{LHS}) = 4x$ can occur (witnessed at $p = 5, X_0 = \Delta_0 = 1$ by `lem_gcd_odd_eq_valuation_counterexample` in [`StarEquation.lean`](Papers/arxiv_2510_07643/StarEquation.lean)), which still exceeds $2x = \nu_p(\mathrm{RHS})$. At `cuboid_conjecture_1.tex:628–631` ($p = 2$, $2x = 2d$), $\nu_2(\mathrm{LHS}) \ge 4d + 3$ can be even (witnessed at $X_0 = 5, \Delta_0 = 1$ by `lem_gcd_p2_eq_valuation_counterexample`), though $\nu_2(\mathrm{LHS}) \ge 4d + 3 > 2d + 2 = \nu_2(\mathrm{RHS})$ still closes the subcase. At `cuboid_conjecture_1.tex:741–778` ($p = 2$, $x < d$, Step 5), $(s - t)(s + t)$ and $(s - 2t)(s + 2t)$ have $\gcd = 3$ whenever $3 \nmid st$ (witnessed at $s = 143, t = 73$ by `lem_gcd_p2_st_gcd3_counterexample`), and $9$ may divide $s - 2t$ instead of $s + 2t$; `no_st_odd_even_factor` in [`StarEquationPrime2Descent.lean`](Papers/arxiv_2510_07643/StarEquationPrime2Descent.lean) closes all $\gcd \in \{1, 3, 9\}$ branches unconditionally via $2$-descent to $E_0$.

## Module Map

| Module | Paper Sections | Key Declarations |
| :--- | :--- | :--- |
| [`Papers/arxiv_2510_07643/Defs.lean`](Papers/arxiv_2510_07643/Defs.lean) | Sections 1–3, 6 | `cuboidDelta`, `cuboidQuartic`, `cuboidPoly`, `starEquation`, `cuboidEllipticCurve` ($E_0$), `cuboidMinimalEllipticCurve` ($E$, `48a3`) |
| [`Papers/arxiv_2510_07643/ArithmeticHelpers.lean`](Papers/arxiv_2510_07643/ArithmeticHelpers.lean) | Sections 2–4 | Modular square lemmas, `int_coprime_mul_eq_sq`, `int_mul_eq_sq_gcd`, `coprime_mul_eq_pm_sq_mul_sq`, `exists_prime_pow_factor`, `dvd_72_of_starEquation` |
| [`Papers/arxiv_2510_07643/QuadraticAndConjugate.lean`](Papers/arxiv_2510_07643/QuadraticAndConjugate.lean) | Sections 2, 6–7 | `no_conjugate_quartic_factorization` (Theorem 2), `X_sq_add_dvd_cuboidPoly_iff` (Lemma 4), `discriminant_A0_not_isSquare` (Proposition 2), `no_int_solution_A0_quadratic` (Corollary 3), `no_even_quadratic_dvd_cuboidPoly`, `no_linear_dvd_cuboidPoly` |
| [`Papers/arxiv_2510_07643/BiquadraticDescent.lean`](Papers/arxiv_2510_07643/BiquadraticDescent.lean) | Section 3 | `no_pos_biquadratic_111`, `no_pos_trivial_coset`, `no_rat_trivial_coset`, `no_pos_coset_110` |
| [`Papers/arxiv_2510_07643/EllipticCurveE0.lean`](Papers/arxiv_2510_07643/EllipticCurveE0.lean) | Section 3 | `cuboidMinimalVariableChange`, `cuboidMinimalPointEquiv`, `addOrderOf_pointT0`..`addOrderOf_pointPm3`, `cuboidEllipticCurve_rat_point_classification`, `cuboidEllipticCurvePointEquiv` (Proposition 1, Theorem 4), `cuboidEllipticCurve_no_square_x` (Corollary 1) |
| [`Papers/arxiv_2510_07643/StarEquationPrime2Descent.lean`](Papers/arxiv_2510_07643/StarEquationPrime2Descent.lean) | Section 3 ($p = 2$) | `ternary_sq_eq_k2_add_eight_n2_param`, `no_st_odd_even_factor` |
| [`Papers/arxiv_2510_07643/StarEquationPrime2.lean`](Papers/arxiv_2510_07643/StarEquationPrime2.lean) | Section 3 ($p = 2$) | `starEquation_not_two_dvd_gcd_delta` |
| [`Papers/arxiv_2510_07643/StarEquationGcd.lean`](Papers/arxiv_2510_07643/StarEquationGcd.lean) | Section 3 | `residual_system_no_nontrivial_sol`, `starEquation_residual_odd_prime_no_sol` (Theorem 5), `starEquation_coprime_delta` (Lemma 2), `starEquation_not_two_dvd`, `starEquation_not_three_dvd` (Corollary 2) |
| [`Papers/arxiv_2510_07643/StarEquation.lean`](Papers/arxiv_2510_07643/StarEquation.lean) | Sections 3–4 | `starEquation_edge_x1_not_sol` (Lemma 3), `starEquation_no_solution_of_three_dvd_au`, `starEquation_no_solution_of_not_three_dvd_au`, `not_starEquation` |
| [`Papers/arxiv_2510_07643/LowDegreeDivisors.lean`](Papers/arxiv_2510_07643/LowDegreeDivisors.lean) | Sections 2, 6, 8 | `even_quartic_factorization_starEquation`, `no_even_quartic_factorization`, `no_quadratic_dvd_cuboidPoly`, `no_two_plus_six_factorization` (Theorem 7), `no_cubic_dvd_cuboidPoly` |
| [`Papers/arxiv_2510_07643/Irreducibility.lean`](Papers/arxiv_2510_07643/Irreducibility.lean) | Sections 1–2, 5, 7–8 | `even_monic_octic_normal_form_of_irreducible`, `monic_quartic_factorization_normal_form` (Lemma 1), `monic_quartic_factorization_implies_starEquation` (Theorem 3), `no_monic_quartic_factorization` (Theorem 1 / Theorem 6), `others_to_two_plus_six` (Proposition 3), `others_impossible` (Corollary 4), `cuboidPoly_irreducible` (Theorem 8) |
| [`Papers/arxiv_2510_07643.lean`](Papers/arxiv_2510_07643/) | All | Root umbrella exporting all modules of the formalization |

## Source & Attribution

- **Title**: *On the Irreducibility of the Cuboid Polynomial $P_{a,u}(t)$*
- **Author(s)**: Valery Asiryan
- **Copyright**: Copyright © 2025 Valery Asiryan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.07643 (`arXiv:2510.07643v2`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
