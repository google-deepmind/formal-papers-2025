# The Dedekind-Hasse Criterion in Quaternion Algebras

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Adriana Cardoso and António Machiavelo, *"The Dedekind-Hasse Criterion
in Quaternion Algebras"* (`arXiv:2506.22651v3`).

## Formalization Notes

The notes below record two minor statement-level omissions observed while formalizing Adriana
Cardoso and António Machiavelo, *"The Dedekind-Hasse Criterion in Quaternion Algebras"*
(`OrdersPID_ArXiv.tex`, `arXiv:2506.22651v3`), together with their sharp amended forms and formal
Lean counterexamples in [`Counterexamples.lean`](Papers/arxiv_2506_22651/Counterexamples.lean).

### 1. Omitted Nonzero Condition $\delta \neq 0$ in the Prime-Denominator Reduction Theorems

- **Source location**: `OrdersPID_ArXiv.tex` (`arXiv:2506.22651v3`), Section 4:
  - Theorem 4 (`Reduction_deltas`, lines 461–466),
  - Theorem 6 (`Reduction_primes`, lines 561–576), and
  - Theorem 7 (`Reduction_alphas`, lines 631–641).
- **Note**: Each of these three equivalences states that an order $H \subset \mathbb{A}$
  is a PID if and only if $\frac{\delta}{p} \in \mathcal{S}_H$ for all primes $p$ (below the
  explicit bound in Theorems 6 and 7) and all $\delta = d_0 + d_1 v_1 + d_2 v_2 + d_3 v_3 \in H$
  satisfying $|d_i| \le \frac{p}{2}$ and $p \mid \mathrm{N}(\delta)$, without requiring
  $\delta \neq 0$. However, $\mathcal{S}_H$ is defined on lines 387–388 as a subset of
  $\mathbb{A} \setminus H$:
  $$\mathcal{S}_H := \{\rho \in \mathbb{A} \setminus H \mid \exists \alpha, \beta \in H : \alpha \rho - \beta \in \mathcal{D}_{\mathbb{A}}\}.$$
  For $\delta = 0$ (i.e. $d_0 = d_1 = d_2 = d_3 = 0$), the conditions $|d_i| \le \frac{p}{2}$ and
  $p \mid \mathrm{N}(0) = 0$ hold trivially, while $\frac{\delta}{p} = 0 \in H$, so
  $\frac{\delta}{p} \notin \mathcal{S}_H$ for every order $H$ (and note that the PARI/GP
  implementation in Section 6, lines 946 and 959, excludes $\delta = 0$ via `N >= p^2`).
- **Lean counterexample**: In [`Counterexamples.lean`](Papers/arxiv_2506_22651/Counterexamples.lean),
  `delta_zero_not_mem_dedekindHasseSet_orderDisc7`,
  `reduction_deltas_unguarded_false_on_orderDisc7`, and
  `reduction_alphas_unguarded_false_on_orderDisc7` verify on the genuine left-PID maximal order
  $\mathcal{H}_{1,7}$ (`orderDisc7`) at $p = 2$ and $d = (0, 0, 0, 0)$ that all stated bounds and
  divisibility hypotheses hold while $0 / 2 \notin \mathcal{S}_{\mathcal{H}_{1,7}}$.
- **Formalized statement**: Adding the condition $\delta \neq 0$ (equivalently
  $(d_0, d_1, d_2, d_3) \neq (0, 0, 0, 0)$) makes all three equivalences hold; see
  `isPrincipalIdealRing_iff_reduction_deltas` in [`FiniteReduction.lean`](Papers/arxiv_2506_22651/FiniteReduction.lean) and
  `isPrincipalIdealRing_iff_reduction_primes` and `isPrincipalIdealRing_iff_reduction_alphas` in
  [`BasisBound.lean`](Papers/arxiv_2506_22651/BasisBound.lean).

### 2. Domain $Q \in \mathbb{R}^+$ vs. $Q \in \mathbb{Z}_{\ge 1}$ in Simultaneous Approximation

- **Source location**: `OrdersPID_ArXiv.tex` (`arXiv:2506.22651v3`), Section 4, Theorem 5
  (`Hardy-Wright-Thm`, lines 526–532).
- **Note**: Theorem 5 states that for any $\xi_1, \dots, \xi_n \in \mathbb{R}$ and any
  $Q \in \mathbb{R}^+$ ($Q > 0$), there exists $u \in \{1, 2, \dots, Q^n\}$ and $k_i \in \mathbb{Z}$
  such that $|u \xi_i - k_i| < \frac{1}{Q}$ for all $i$. When $0 < Q < 1$, we have $Q^n < 1$, so
  no positive integer $u \ge 1$ satisfies $u \le Q^n$. (In Hardy and Wright's Theorem 201, $Q$ is
  assumed to be a positive integer $Q \in \mathbb{Z}_{\ge 1}$, and the proof of Theorem 6 only
  invokes the theorem at $Q = \lceil 2M(1 + \sqrt{1 + 3d}) \rceil \ge 2$.)
- **Lean counterexample**: `hardy_wright_small_Q_counterexample` in
  [`Counterexamples.lean`](Papers/arxiv_2506_22651/Counterexamples.lean) establishes that for $n = 1$, $Q = \frac{1}{2} > 0$,
  and $\xi_1 = 0$, no integer $u \ge 1$ satisfies $u \le Q^1$.
- **Formalized statement**: Restricting to positive integers $Q \in \mathbb{Z}_{\ge 1}$ yields the
  strict bound $|u \xi_i - k_i| < \frac{1}{Q}$ with $1 \le u \le Q^n$ (`hardy_wright_thm_201` in
  [`BasisBound.lean`](Papers/arxiv_2506_22651/BasisBound.lean)), while for real $Q > 1$ Minkowski's linear-forms theorem
  yields the non-strict bound $|u \xi_i - k_i| \le \frac{1}{Q}$ with $1 \le u \le Q^n$
  (`simultaneous_diophantine_approx_real` in [`BasisBound.lean`](Papers/arxiv_2506_22651/BasisBound.lean)).

## Source & Attribution

- **Title**: *The Dedekind-Hasse Criterion in Quaternion Algebras*
- **Author(s)**: Adriana Cardoso, António Machiavelo
- **Copyright**: Copyright © 2026 Adriana Cardoso, António Machiavelo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.22651 (`arXiv:2506.22651v3`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate reductions, main theorems, and concrete order verifications from Sections 1–6 of `OrdersPID_ArXiv.tex` (`arXiv:2506.22651v3`) are formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (`Factorization.lean`)**: arithmetic proof of Pall's divisor existence and uniqueness theorem (`exists_unique_right_divisor_of_dvd_natNorm` and `exists_unique_left_divisor_of_dvd_natNorm`), characterization of prime quaternions in principal ideal orders (`isPrimeQuaternion_iff_prime_natNorm_of_isPrincipalIdealRing`), and existence and uniqueness up to unit-migration of prime quaternion factorizations modeled on a prime factorization of the norm (`exists_prime_factorization_of_prim_of_isPrincipalIdealRing`, `unit_migration_of_prime_factorization`).
- **Section 3 (`DedekindHasse.lean`)**: the left and right Dedekind-Hasse principal ideal domain criteria for orders in definite rational quaternion algebras $\mathbb{A} = \left(\frac{-a,-b}{\mathbb{Q}}\right)$ with $a, b > 0$ (`isPrincipalIdealRing_iff_isLeftDedekindHasse`, `isPrincipalIdealRing_mulOpposite_iff_isRightDedekindHasse`), deduction that norm-Euclidean orders are PIDs (`IsNormEuclidean.isPrincipalIdealRing`), and maximality of PID orders (`isMaximalOrder_of_isPrincipalIdealRing`).
- **Section 4 (`FiniteReduction.lean`, `BasisBound.lean`)**: translation and left-multiplication invariance of $\mathcal{S}_H$ (`mem_dedekindHasseSet_add_iff`, `mem_dedekindHasseSet_of_mul_mem`), coprime-norm prime reduction (`div_prime_mem_dedekindHasseSet_of_not_dvd_intNorm`), reduction to prime denominators $\delta/p$ with bounded coordinates (`isPrincipalIdealRing_iff_reduction_deltas`), modulo-$pH$ invariance of the multiplier $\alpha$ (`exists_mul_sub_mem_unitNormBall_iff_of_sub_mem_prime_mul`), small-coefficient norm bound (`qNorm_div_prime_lt_one_of_bound`), simultaneous Diophantine approximation (`simultaneous_diophantine_approx_real`, `hardy_wright_thm_201`), explicit prime bound $p < \lceil 2M(1 + \sqrt{1 + 3d}) \rceil^3$ (`isPrincipalIdealRing_iff_reduction_primes`), finite $\alpha$-reduction (`isPrincipalIdealRing_iff_reduction_alphas`), and the isometric lattice embedding $\phi : \mathbb{A} \to \mathbb{R}^4$ with Hadamard ratio (`quatToEuclidean`, `inner_quatToEuclidean`, `hadamardRatio`).
- **Sections 5–6 (`DiscriminantSeven.lean`, `DiscriminantThirteen.lean`, `DiscriminantThirteenPID.lean`)**: explicit orders $\mathcal{H}_{1,7} \subset \left(\frac{-1,-7}{\mathbb{Q}}\right)$ and $\mathcal{H}_{7,13} \subset \left(\frac{-7,-13}{\mathbb{Q}}\right)$, their norm forms, $4 \times 4$ integer multiplication matrices $B_7$ and $B_{13}$, tightened prime bounds $p < 16$ and $p < 125$, Hadamard ratios $(7/8)^{1/4}$ and $(13/16)^{1/4}$, proofs that both $\mathcal{H}_{1,7}$ and $\mathcal{H}_{7,13}$ are left and right PIDs and maximal orders (combining direct finite verification on small primes with Minkowski's convex body theorem on index-$p^2$ sublattices for primes $p \ge 7$ in $\mathcal{H}_{7,13}$), and proofs that neither order is norm-Euclidean (`not_isNormEuclidean_orderDisc7`, `not_isNormEuclidean_orderDisc13`).
- **Formalization notes & Non-Vacuity (`Counterexamples.lean`, `## Formalization Notes`)**: formal Lean counterexamples illustrating the minor statement hypotheses omitted in Section 4 ($\delta \neq 0$ in the prime-denominator reduction theorems and $Q \in \mathbb{Z}_{\ge 1}$ in the simultaneous approximation theorem) alongside joint non-vacuity witnesses on $\mathcal{H}_{1,7}$.

## Module Structure

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv-2506.22651.lean`](Papers/arxiv_2506_22651/) | All | Root umbrella exporting all formalization modules |
| [`Basic.lean`](Papers/arxiv_2506_22651/Basic.lean) | Sections 2–3 | Definite rational quaternion algebras, reduced norm integrality, conjugation on orders, primitivity, prime quaternions |
| [`Factorization.lean`](Papers/arxiv_2506_22651/Factorization.lean) | Section 2 | Pall's unique divisor theorem and unique factorization modeled on norm factorizations up to unit-migration |
| [`DedekindHasse.lean`](Papers/arxiv_2506_22651/DedekindHasse.lean) | Section 3 | Left/right Dedekind-Hasse PID criterion, norm-Euclidean implication, maximality of PID orders |
| [`FiniteReduction.lean`](Papers/arxiv_2506_22651/FiniteReduction.lean) | Section 4 (part 1) | Sets $\mathcal{D}_{\mathbb{A}}$ and $\mathcal{S}_H$, congruence invariance, prime-denominator reduction, mod-$pH$ $\alpha$-invariance |
| [`BasisBound.lean`](Papers/arxiv_2506_22651/BasisBound.lean) | Section 4 (part 2) | Small-coefficient norm estimate, simultaneous Diophantine approximation, prime bound $\lceil 2M(1+\sqrt{1+3d})\rceil^3$, $\phi : \mathbb{A} \to \mathbb{R}^4$, Hadamard ratio |
| [`DiscriminantSeven.lean`](Papers/arxiv_2506_22651/DiscriminantSeven.lean) | Sections 5.1, 6 | Order $\mathcal{H}_{1,7}$, matrix $B_7$, $p < 16$ bound, Hadamard ratio $(7/8)^{1/4}$, PID, maximality, non-Euclideanity |
| [`DiscriminantThirteen.lean`](Papers/arxiv_2506_22651/DiscriminantThirteen.lean) | Sections 5.2, 6 | Order $\mathcal{H}_{7,13}$, matrix $B_{13}$, $p < 125$ bound, Hadamard ratio $(13/16)^{1/4}$, small-prime verification ($p \in \{2, 3, 5\}$) |
| [`DiscriminantThirteenPID.lean`](Papers/arxiv_2506_22651/DiscriminantThirteenPID.lean) | Section 5.2 | Minkowski convex body argument for $p \ge 7$, PID, maximality, and non-Euclideanity of $\mathcal{H}_{7,13}$ |
| [`Counterexamples.lean`](Papers/arxiv_2506_22651/Counterexamples.lean) | Sections 4–5 | Counterexamples for `## Formalization Notes` and intended-domain joint non-vacuity checks |
