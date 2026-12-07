# The Linear Slicing Method for Equal Sums of Like Powers: Modular and Geometric Constraints

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None.

All definitions, lemmas, propositions, theorems, corollaries, mathematical remarks, and numerical
table entries in Valery Asiryan, *The Linear Slicing Method for Equal Sums of Like Powers: Modular
and Geometric Constraints* (`arXiv:2512.00551`, staged preprint dated December 6, 2025,
`ak+bk=ck+dk.tex`) hold mathematically as stated under standard
conventions (such as a nonzero step size $h \ne 0$ for the arithmetic progression $x_n = x_0 + n h$
in Lemma 2.5 and the section-level standing assumption $k \ge 2$ on the modulus $M_k$ in
Section 4).

## Source & Attribution

- **Title**: *The Linear Slicing Method for Equal Sums of Like Powers: Modular and Geometric Constraints*
- **Author**: Valery Asiryan
- **Copyright**: Copyright © 2025 Valery Asiryan (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2512.00551 (`arXiv:2512.00551v2`, staged preprint dated December 6, 2025; `SOURCE_LICENSE.txt` records publication date `2025-12-06` without a separate `vN` revision suffix)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is provided on an "as-is" basis without warranties or conditions of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2512_00551.lean` and `Papers/arxiv_2512_00551/*.lean`) and companion documentation (`README.md`) constitute an AI-generated Lean 4 formalization adapted from the source preprint by translating and proving its mathematical definitions, lemmas, propositions, theorems, corollaries, and numerical benchmarks in Lean 4. No endorsement by or affiliation with the original author is implied.

## Scope

This directory provides a complete, `sorry`-free formalization under standard Lean axioms
(`propext`, `Classical.choice`, and `Quot.sound`) of every mathematical definition, theorem,
proposition, lemma, corollary, quantitative remark, and numerical table entry in `arXiv:2512.00551`
(Sections 1–7 of `ak+bk=ck+dk.tex`). No custom axioms, imported
megatheorems, or conditional open-conjecture hypotheses are used.

The paper analyzes the Diophantine equation $a^k + b^k = c^k + d^k$ ($a, b, c, d \in \mathbb{Z}_{\ge 0}$,
$k > 1$) along linear slices $a + b = S$ and $c + d = S + h$ ($h \in \mathbb{Z}$):

1. **Central slice ($h = 0$) and symmetric strictly convex sums**: qualitative uniqueness over
   $\mathbb{R}$ and $\mathbb{Z}_{\ge 0}$, the two-exponent uniqueness corollary ($k > m > 0$),
   strictly convex symmetric functions $F(x) = \varphi(x) + \varphi(S - x)$ on $I \cap (S - I)$,
   strictly increasing first differences on arithmetic progressions, and the quantitative integer
   separation bound $\lvert a^k + b^k - c^k - d^k \rvert \ge k(k - 1)\lfloor S / 2 \rfloor^{k - 2} \ge k(k - 1) 3^{2 - k} S^{k - 2}$.
2. **Modular Divisibility Obstruction (MDO)**: for integer $k \ge 2$, the prime set
   $\mathcal{P}_k = \{p \text{ prime} : (p - 1) \mid (k - 1)\}$ and squarefree modulus
   $M_k = \prod_{p \in \mathcal{P}_k} p$ divide every integer solution shift $h = (c + d) - (a + b)$,
   with $M_k$ maximal among squarefree moduli satisfying $x^k \equiv x \pmod N$ for all
   $x \in \mathbb{Z}$; corollaries for parity ($2 \mid h$), prime exponents ($k \mid h$),
   asymptotic shift density $1 / M_k$, even exponents ($M_k = 2$), all odd exponents
   $k \in \{3, 5, \dots, 19\}$ plus $k = 61$ ($M_{61} = 56{,}786{,}730$) and $k = 841$
   ($M_{841} > 10^{21}$), and density oscillation ($\limsup_{k \to \infty} d_k = 1/2$,
   $\liminf_{k \to \infty} d_k = 0$).
3. **Shifted-slice geometry, range overlap, and exclusion zones**: monotonicity and strict convexity
   of the slice minimum $V_{\min}(S) = 2(S / 2)^k$, the global range-overlap bound
   $\min\{S, S + h\} \ge \lvert h \rvert / (2^{(k - 1)/k} - 1)$ and its $k = 13$ consequence
   $\min\{S, S + h\} \ge 3047$, the quadratic power-mean inequality and exclusion-zone bound
   $\delta^2 \ge S h / (2(k - 1))$ ($\delta = \lvert a - b \rvert / 2$), the combined MDO slice
   bound $\min\{S, S + h\} \ge 2 M_k / (k - 1)$, and strict dominance
   $1 / (2^{(k - 1)/k} - 1) > 2 / (k - 1)$ for all integers $k \ge 2$, instantiated jointly on
   Ramanujan–Hardy's cubic quadruple $(1, 12, 9, 10)$ and Euler's quartic quadruple
   $(59, 158, 133, 134)$.
4. **Asymptotic dominance on fixed slices**: the largest-power gap $M^k - (M - 1)^k > (M - 1)^k$
   for $M \ge 2$ and $k > M \log 2$, the fixed-slice upper bound
   $k \le M \log 2 \le \max\{a + b, c + d\} \log 2$ for $h \ne 0$, and finiteness of admissible
   exponents along any fixed non-central slice $(S, h)$.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations (`namespace Papers.arxiv_2512_00551`) |
|:--- |:--- |:--- |
| Section 2 (`\ref{sec:central}`) & Section 3 (`\ref{sec:general-convex}`) | `Papers.arxiv_2512_00551.CentralSlice` | `symmDomain`, `convex_symmDomain`, `symmConvexSum`, `symmConvexSum_central_uniqueness`, `powerSlice`, `powerSlice_central_uniqueness`, `pair_eq_of_rpow_add_eq_of_add_eq`, `pair_eq_of_nat_rpow_add_eq_of_add_eq`, `pair_eq_of_pow_add_eq_of_add_eq`, `pair_eq_of_two_rpow_add_eq`, `strictMonoOn_sub_arithProg_of_strictConvexOn`, `sepConst`, `quantitative_central_separation` |
| Section 1 (taxicab examples) & Section 4 (`\ref{sec:modular}`) | `Papers.arxiv_2512_00551.ModularObstruction` | `mdoPrimes`, `mdoModulus`, `squarefree_mdoModulus`, `mdoModulus_dvd_shift`, `dvd_mdoModulus_of_squarefree_of_pow_modEq`, `two_dvd_shift`, `prime_dvd_shift`, `HasIntAsymptoticDensity`, `hasIntAsymptoticDensity_mdoModulus_dvd`, `hasAsymptoticDensity_nat_mdoModulus_dvd`, `mdoModulus_of_even`, `mdoModulus_61`, `ten_pow_21_lt_mdoModulus_841`, `limsup_shiftDensity`, `liminf_shiftDensity`, `taxicab_three_witness`, `taxicab_four_witness` |
| Section 4 (table col. 5) & Section 5 (`\ref{sec:shifted-geometry}`) | `Papers.arxiv_2512_00551.ShiftedGeometry` | `sliceMin`, `isLeast_powerSlice_Icc`, `image_powerSlice_Icc`, `sliceMin_properties`, `overlapConst`, `overlap_bound`, `overlap_bound_thirteen_nat`, `choose_two_mul_le_choose_mul_pow`, `power_mean_quadratic_le`, `exclusion_zone`, `combined_slice_lower_bound_real`, `combined_slice_lower_bound_mdo`, `two_div_sub_one_lt_overlapConst`, `ramanujanHardy_joint_slice_constraints`, `euler_joint_slice_constraints` |
| Section 6 (`\ref{sec:asymptotic-dominance}`) & Section 7 (`\ref{sec:conclusion}`) | `Papers.arxiv_2512_00551.AsymptoticDominance` | `maxQuad`, `dominanceThreshold`, `rpow_sub_one_lt_rpow_sub_of_mul_log_two_lt`, `largest_gap_pow`, `asymptotic_dominance`, `asymptotic_dominance_rpow`, `no_solution_of_dominanceThreshold_lt`, `finite_exponents_on_shifted_slice` |
| Paper Umbrella | `Papers.arxiv_2512_00551` | Re-exports all four modules above |
