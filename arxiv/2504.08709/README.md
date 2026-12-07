# Formalization of *On the Cycle Structure of the Metacommutation Map*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled LaTeX source
`MetaCycleStructure_08042025.tex` of `arXiv:2504.08709v1`.

### 1. Theorem 2 (`\label{mainthm}`, Section 2, lines 277–287) and Remark 3 (lines 355–361)

**Source statement.** For an odd prime $p$, a Hurwitz prime $\xi$ of reduced norm $q \neq p$ not
congruent to a rational integer modulo $p$, and $t \in \mathbb{N}$ with $t > 1$, Theorem 2 states
that $\ell_{\xi,p} = t$ if and only if $(f_{\xi,p}(x), \Phi_t(x)) \neq 1$ over $\mathbb{F}_p$.
Remark 3 deduces that $\ell_{\xi,p} = t$ if and only if $R(f_{\xi,p}, \Phi_t) \equiv 0 \pmod{p}$.

**Discrepancy.** In characteristic $p$, the cyclotomic polynomial satisfies
$\Phi_{p^k m}(x) = \Phi_m(x)^{\varphi(p^k)}$ whenever $p \nmid m$. Consequently, a root
$\lambda \in \bar{\mathbb{F}}_p$ of $\Phi_t$ has multiplicative order $t / p^{v_p(t)}$ rather than
$t$ (contrary to the reverse-implication step at lines 339–341). Thus $(f_{\xi,p}, \Phi_t) \neq 1$
and $R(f_{\xi,p}, \Phi_t) = 0$ in $\mathbb{F}_p$ hold not only for $t = \ell_{\xi,p}$, but for
every $t = p^k \ell_{\xi,p}$ with $k \ge 0$.

**Verified counterexamples** (all standing assumptions satisfied, in
`Papers/arxiv_2504_08709/CycleStructure.lean`):

- `Papers.arxiv_2504_08709.counterexample_theorem2_p3_t6`: $p = 3$, $q = 5$, $\xi = 2i + j$,
  $t = 6$. Here $\ell_{\xi,3} = 2 \neq 6$, yet $f_{\xi,3}(x) = \Phi_6(x) = (x + 1)^2$ in
  $\mathbb{F}_3[x]$, so $(f_{\xi,3}, \Phi_6) \neq 1$ and $R(f_{\xi,3}, \Phi_6) = 0$.
- `Papers.arxiv_2504_08709.counterexample_theorem2_p3_t9`: $p = 3$, $q = 7$,
  $\xi = 1 + 2i + j + k$, $t = 9$. Here $\ell_{\xi,3} = 3 \neq 9$, yet $f_{\xi,3}(x) = (x - 1)^2$
  divides $\Phi_9(x) = (x - 1)^6$ in $\mathbb{F}_3[x]$, so $(f_{\xi,3}, \Phi_9) \neq 1$ and
  $R(f_{\xi,3}, \Phi_9) = 0$.

**Sharp formalization.**

- Unconditionally for all $t > 1$, `not_isCoprime_charQuadPoly_cyclotomic_iff` and
  `resultant_charQuadPoly_cyclotomic_eq_zero_iff` prove
  $(f_{\xi,p}, \Phi_t) \neq 1 \iff R(f_{\xi,p}, \Phi_t) = 0 \iff \exists k \in \mathbb{N},\;
  t = p^k \ell_{\xi,p}$.
- Under the sharp side condition $t = p \lor p \nmid t$,
  `nonTrivialCycleLength_eq_iff_not_isCoprime_cyclotomic` and
  `nonTrivialCycleLength_eq_iff_resultant_eq_zero` recover
  $\ell_{\xi,p} = t \iff (f_{\xi,p}, \Phi_t) \neq 1 \iff R(f_{\xi,p}, \Phi_t) = 0$.

### 2. Corollary 5 (Section 2, lines 387–392, length-$6$ criterion)

**Source statement.** Corollary 5 states for an odd prime $p$ that the non-trivial cycles of
$\tau_{\xi,p}$ have length $6$ if and only if $3\mathrm{N}(\xi) \equiv \mathrm{Tr}(\xi)^2 \pmod{p}$.

**Discrepancy.** At $p = 3$, the condition $3\mathrm{N}(\xi) \equiv \mathrm{Tr}(\xi)^2 \pmod{3}$
reduces to $3 \mid \mathrm{Tr}(\xi)$, which characterizes $\ell_{\xi,3} = 2$ (Corollary 4), while
$\ell_{\xi,3} \in \{2, 3, 4\}$ can never equal $6$.

**Verified counterexample** (all standing assumptions satisfied, in
`Papers/arxiv_2504_08709/CycleStructure.lean`):

- `Papers.arxiv_2504_08709.counterexample_corollary5_p3`: $p = 3$, $q = 5$, $\xi = 2i + j$.
  Here $3 \mid 3 \cdot 5 - \mathrm{Tr}(\xi)^2$, yet $\ell_{\xi,3} = 2 \neq 6$.

**Sharp formalization.** `nonTrivialCycleLength_eq_six_iff` proves
$\ell_{\xi,p} = 6 \iff p \mid 3q - \mathrm{Tr}(\xi)^2$ under the sharp hypothesis $p \neq 3$.

### 3. Worked example for $p = 19$, $\Re(\xi) = 1$, and $\ell_{\xi,19} = 5$ (Section 2, lines 420–423)

**Source statement.** Immediately after deriving the length-$5$ condition
$\alpha^2 - \alpha - 1 \equiv 0 \pmod{p}$ (where $\alpha = 2 - \mathrm{Tr}(\xi)^2/\mathrm{N}(\xi)$),
the paper writes: *"For example, for $p = 19$ and requiring that $\Re(\xi) = 1$, by doing some
calculations, our condition is equivalent to $\mathrm{N}(\xi) \equiv 7 \pmod{19}$, and so we
can use, for example, the quaternion $\xi = 1 + 2i + j + k$."*

**Discrepancy.** Over $\mathbb{F}_{19}$, the polynomial $\alpha^2 - \alpha - 1$ has two distinct
roots: $\alpha \equiv 15 \pmod{19}$ (which yields $2 - 4/q \equiv 15 \pmod{19}$, i.e.,
$q \equiv 7 \pmod{19}$) and $\alpha \equiv 5 \pmod{19}$ (which yields
$2 - 4/q \equiv 5 \pmod{19}$, i.e., $q \equiv 5 \pmod{19}$). Thus $\ell_{\xi,19} = 5$ is not
equivalent to $\mathrm{N}(\xi) \equiv 7 \pmod{19}$ alone.

**Verified counterexample** (all standing and local assumptions satisfied, in
`Papers/arxiv_2504_08709/CycleStructure.lean`):

- `Papers.arxiv_2504_08709.counterexample_p19_re_one_q5`: $p = 19$, $q = 5$, $\xi = 1 + 2i$.
  Here $\xi$ is a Hurwitz prime of norm $5 \neq 19$ with $\Re(\xi) = 1$ ($\mathrm{Tr}(\xi) = 2$)
  and $\xi \not\equiv n \pmod{19}$, and $\ell_{\xi,19} = 5$, while
  $\mathrm{N}(\xi) = 5 \not\equiv 7 \pmod{19}$.

**Sharp formalization.**

- `nonTrivialCycleLength_p19_re_one_eq_five_iff` proves for every prime $q \neq 19$ and Hurwitz
  prime $\xi$ of norm $q$ with $\mathrm{Tr}(\xi) = 2$ (not congruent to an integer modulo $19$)
  that $\ell_{\xi,19} = 5 \iff \mathrm{N}(\xi) \equiv 5 \pmod{19} \lor \mathrm{N}(\xi) \equiv 7 \pmod{19}$.
- `example_p19_q7_cycleLength_five` also verifies the paper's positive example
  $\xi = 1 + 2i + j + k$ ($q = 7$).

### Note on Proposition 9's intermediate proof step (Section 3, lines 589–592)

The **statement** of Proposition 9 is completely true as written (including
when $b_0 = \Re(\pi) = 0$), and is proved unconditionally in
`Papers/arxiv_2504_08709/FixedPoints.lean` (`metacommutationPerm_fixed_iff_re_mul_dvd` and
`metacommutationPerm_fixed_iff_two_mul_re_dvd`, illustrated by
`fixedPoint_example_lipschitz_re_zero` and `fixedPoint_example_nonLipschitz_re_zero`).
In the source proof, lines 589–592 assert $p \nmid a_0 b_0$ when $p \mid a_0$, overlooking
that $b_0 = 0$ is possible (for instance $\pi = 2i + j$ at $p = 5$ or $\pi = i + 2j$ at $p = 5$,
where $a_0$ can be divisible by $5$ without $5 \mid \xi$). Replacing this step with direct
dot-product elimination on the cross-identities $a_i' b_j' \equiv a_j' b_i' \pmod{p}$ avoids
the restriction $b_0 \neq 0$ entirely.

## Source & Attribution

- **Title**: *On the Cycle Structure of the Metacommutation Map*
- **Author(s)**: António Leite, António Machiavelo
- **Copyright**: Copyright © 2025 António Leite, António Machiavelo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.08709 (`arXiv:2504.08709v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, theorems, propositions, corollaries, remarks, and worked
examples in `MetaCycleStructure_08042025.tex` (`arXiv:2504.08709v1`),
proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no
external axiomatized theorems or open-conjecture hypotheses.

Three edge-case discrepancies in the compiled source (Theorem 2 / Remark 3 when `p ∣ t` with
`t ≠ p`, Corollary 5 for cycle length `6` at `p = 3`, and the worked-example equivalence
`N(ξ) ≡ 7 (mod 19)` at `p = 19, Re(ξ) = 1` missing `N(ξ) ≡ 5 (mod 19)`) are documented with
verified counterexamples and sharp amended statements in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2504_08709.lean` | Top-level umbrella importing all modules |
| `Papers/arxiv_2504_08709/Basic.lean` | Hurwitz arithmetic on `HurwitzQuaternion`, Lipschitz suborder `ℍ[ℤ]`, scaled coordinates `a_i'`, primitivity, irreducibility iff prime norm, left-associate prime classes `Π_p`, cardinalities (`1` for `p = 2`, `p + 1` for odd `p`), metacommutation factorization, and `τ_{ξ,p}` |
| `Papers/arxiv_2504_08709/ConicReduction.lean` | Reduction `HurwitzQuaternion →+* ℍ[ZMod p]`, bijections `Π_p ≃ ℐ_p ≃ C_p`, conjugation matrix `φ_{ξ,p}`, quadratic factor `f_{ξ,p}`, characteristic polynomial `(X - 1) f_{ξ,p}(X)`, and equivariance with `τ_{ξ,p}` |
| `Papers/arxiv_2504_08709/ProjectiveAction.lean` | Splitting isomorphism `ℍ[ZMod p] ≃+* M₂(ZMod p)`, equivariant identification of `τ_{ξ,p}` with `GL₂(ZMod p)` acting on `ℙ¹(ZMod p)`, and cyclic-group permutation lemmas |
| `Papers/arxiv_2504_08709/ProjectiveSplit.lean` | Identity criterion and parabolic (`Δ = 0`) / split semisimple (`Δ = s² ≠ 0`) spectral classification on `ℙ¹(ZMod p)` |
| `Papers/arxiv_2504_08709/ProjectiveInert.lean` | Inert semisimple (`Δ` nonsquare) spectral classification on `ℙ¹(ZMod p)` |
| `Papers/arxiv_2504_08709/CohnKumar.lean` | Theorem 1: sign `(q / p)`, identity criterion, and fixed-point count `1 + ((Tr(ξ)^2 - 4q) / p)`; uniform non-trivial cycle length `ℓ_{ξ,p}`; divisibility into `p + 1`, `p`, or `p - 1`; root-order bridge to `f_{ξ,p}` |
| `Papers/arxiv_2504_08709/FixedPoints.lean` | Factor sets `L_m(α)` and `R_m(α)`, Theorem 7, Corollary 8, Lipschitz representatives with `b₀ ≠ 0`, and Proposition 9 for both Lipschitz and non-Lipschitz `ξ` (proved unconditionally, including `b₀ = 0`) |
| `Papers/arxiv_2504_08709/CycleStructure.lean` | Theorem 2, Remark 3, Corollaries 4 and 5, counterexamples for `p ∣ t` (`t ≠ p`), `p = 3`, and `p = 19` (`q = 5`), `ℓ = 4` cycle decomposition, `ℓ = 5` criterion, `p = 19` examples, Proposition 6, and Proposition 10 |

## Main Results

All public declarations live in `namespace Papers.arxiv_2504_08709`:

- **Theorem 1**: `sign_metacommutationPerm`, `metacommutationPerm_eq_one_iff`,
  `card_fixedPoints_metacommutationPerm`, `cycleType_metacommutationPerm_eq_replicate`.
- **Theorem 2** & **Remark 3**: `not_isCoprime_charQuadPoly_cyclotomic_iff`,
  `nonTrivialCycleLength_eq_iff_not_isCoprime_cyclotomic`,
  `resultant_charQuadPoly_cyclotomic_eq_zero_iff`,
  `nonTrivialCycleLength_eq_iff_resultant_eq_zero`.
- **Corollaries 4 & 5**: `nonTrivialCycleLength_eq_two_iff`, `nonTrivialCycleLength_eq_three_iff`,
  `nonTrivialCycleLength_eq_four_iff`, `nonTrivialCycleLength_eq_six_iff`,
  `cycleType_of_nonTrivialCycleLength_eq_four`, `nonTrivialCycleLength_eq_five_iff`,
  `nonTrivialCycleLength_p19_re_one_eq_five_iff`.
- **Proposition 6**: `exists_hurwitzPrime_nonTrivialCycleLength_eq_prime`.
- **Theorem 7** & **Corollary 8**: `mem_left_inter_right_factors_iff`,
  `nonempty_left_inter_right_factors_iff`, `metacommutationPerm_fixed_iff_scaledCoord_dvd`,
  `metacommutationPerm_fixed_iff_scaledCoord_dvd_of_factorization`.
- **Proposition 9**: `metacommutationPerm_fixed_iff_re_mul_dvd`,
  `metacommutationPerm_fixed_iff_two_mul_re_dvd`.
- **Proposition 10**: `exists_two_hurwitzPrimes_cycleLength_eq_prime_diff_fixedPoint`.
