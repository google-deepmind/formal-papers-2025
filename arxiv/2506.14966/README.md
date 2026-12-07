# Using Real-Variable Techniques to Study Zeros of Complex-Valued Harmonic Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2506.14966v1`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Using Real-Variable Techniques to Study Zeros of Complex-Valued Harmonic Functions*
- **Author(s)**: Jennifer Brooks, Mary Jenkins, Samuel Liechty, Kaden Parker, Katherine Perez, Dallin Robison, Eli Sampson, Matthew G. Wilson
- **Copyright**: Copyright © 2025 Jennifer Brooks, Mary Jenkins, Samuel Liechty, Kaden Parker, Katherine Perez, Dallin Robison, Eli Sampson, Matthew G. Wilson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.14966 (`arXiv:2506.14966v1`); arXiv math.CV (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Mathematical Scope

This directory formalizes every compiled definition, lemma, proposition, main theorem, and worked numerical example of `arXiv:2506.14966v1` under standard Lean axioms, with no external axiom extensions or conditional assumptions. Reusable root-of-unity right-half-plane counting and unit-circle adjacency parity results are upstreamed to `PaperLib/NumberTheory/Cyclotomic/RightHalfPlane.lean`.

The paper investigates how the number of zeros of the complex-valued harmonic family

$$p(z) = z^m + c\left(z^k + \overline{z}^k\right) - 1$$

depends on the positive real parameter $c > 0$, where $m \in \mathbb{N}_{>0}$, $k \in \mathbb{Z} \setminus \{0\}$, $|k| < m$, and $\gcd(m, k) = 1$:

1. **Harmonicity and Polar Ray Reduction (Section 2)**:
   - For $k > 0$, $p$ is a complex-valued harmonic polynomial on $\mathbb{C}$ (`harmonicOnNhd_harmonicPoly`); for $k < 0$, $p$ is complex-valued harmonic on $\mathbb{C} \setminus \{0\}$ with a pole at the origin (`harmonicOnNhd_harmonicFamily_compl_zero`).
   - Because $c(z^k + \overline{z}^k) - 1$ is real-valued, every zero of $p$ lies on one of the $2m$ open rays $\theta = j\pi / m$ ($0 \le j < 2m$; `mem_openRay_of_harmonicFamily_eq_zero`), reducing the complex zero count to the sum of the numbers of positive real roots of the radial functions $f_j(r) = (-1)^j r^m + 2c \cos(kj\pi/m) r^k - 1$ (`finite_and_ncard_laurentZeroSet`, `finite_and_ncard_polyZeroSet`).

2. **Positive Real Zeros of the Radial Functions (Section 3)**:
   - All ten sign/parity cases for $f(r) = (-1)^j r^m + 2c\alpha r^k - 1$ ($\alpha = 0, > 0, < 0$; $j$ even or odd; $k > 0$ or $k < 0$) are proved together with exact critical tangency thresholds `posCritParam` and `negCritParam`, showing that as $c$ increases through $(0, \infty)$ each variable ray transitions $0 \to 1 \to 2$ positive roots when $k > 0$ ($j$ odd, $\alpha > 0$) and $2 \to 1 \to 0$ positive roots when $k < 0$ ($j$ even, $\alpha > 0$).

3. **Root-of-Unity Distribution and Six-Branch Zero-Counting Theorems (Sections 1 & 4)**:
   - Primitive $q$-th roots of unity have exactly $2\lfloor (q - 1)/4 \rfloor + 1$ powers in the open right half-plane $\mathrm{Re}(z) > 0$ (`Complex.card_range_pow_re_pos_of_isPrimitiveRoot`, `Complex.ncard_zpowers_re_pos_of_isPrimitiveRoot` in `PaperLib.NumberTheory.Cyclotomic.RightHalfPlane`, recalled in `RootOfUnityCounts.lean`).
   - Combining opposite-parity adjacency for odd $k$ (`Complex.even_iff_odd_of_areAdjacentRootsOfUnity_of_isPrimitiveRoot`, `even_iff_odd_of_areAdjacentRootsOfUnity_rayBaseOmega_pow`) and half-period parity reversal for even $k$ (`exists_mem_Ico_even_iff_odd_and_pow_eq_of_even`) yields closed-form zero counts across all six congruence-parity regimes of $(m \bmod 4, k \bmod 2)$:
     - **Polynomial family (`k > 0`, `harmonicPoly_zero_count_monotone`)**: the zero count is finite and increases monotonically on $(0, \infty)$ from minimum $m$ to maximum $m + N$ (`polyExtraZeros m k`).
     - **Laurent-type family (`k < 0`, `harmonicFamily_zero_count_antitone`)**: the zero count on $\mathbb{C} \setminus \{0\}$ is finite and decreases monotonically on $(0, \infty)$ from maximum $M + N$ to minimum $M$ (`laurentMinZeros m k`, `laurentExtraZeros m`).
   - Both worked examples in Section 1 are verified at all stated parameter values: $z^5 + c(z^4 + \overline{z}^4) - 1$ has $5$, $7$, and $11$ zeros at $c = 0.1, 1, 3$ (`polyZeroSet_five_four_counts`), and $z^5 + c(z^{-4} + \overline{z}^{-4}) - 1$ has $11$, $9$, and $5$ zeros at $c = 0.1, 0.2, 1$ (`laurentZeroSet_five_neg_four_counts`).

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations (`namespace Papers.arxiv_2506_14966` unless noted) |
| :--- | :--- | :--- |
| Root-of-unity right half-plane & adjacency (reusable) | `PaperLib/NumberTheory/Cyclotomic/RightHalfPlane.lean` | `Complex.card_range_pow_re_pos_of_isPrimitiveRoot`, `Complex.ncard_zpowers_re_pos_of_isPrimitiveRoot`, `Complex.AreAdjacentRootsOfUnity`, `Complex.areAdjacentRootsOfUnity_exp_iff`, `Complex.even_iff_odd_of_areAdjacentRootsOfUnity_of_isPrimitiveRoot` |
| Umbrella | `Papers/arxiv-2506.14966.lean` | Re-exports all seven paper modules |
| Core definitions | `Papers/arxiv-2506.14966/Defs.lean` | `harmonicFamily`, `harmonicPoly`, `polyZeroSet`, `laurentZeroSet`, `rayPoint`, `openRay`, `radialFunc`, `rayRadialFunc`, `radialPosZeroSet`, `rayPosZeroSet`, `posCritParam`, `negCritParam`, `rayBaseOmega`, `AreAdjacentRootsOfUnity`, `polyExtraZeros`, `laurentMinZeros`, `laurentExtraZeros` |
| Section 2 (Location of Zeros) | `Papers/arxiv-2506.14966/RaysAndRealZeros.lean` | `harmonicPoly_eq_eval_add_conj_eval`, `harmonicOnNhd_harmonicPoly`, `harmonicOnNhd_harmonicFamily_compl_zero`, `mem_openRay_of_harmonicFamily_eq_zero`, `disjoint_openRay_of_ne`, `finite_laurentZeroSet_and_ncard_eq_sum` |
| Section 3 (Positive Real Zeros of $f_j$) | `Papers/arxiv-2506.14966/RadialZeros.lean` | `existsUnique_pos_zero_of_even_of_alpha_eq_zero`, `radialPosZeroSet_eq_empty_of_odd_of_alpha_eq_zero`, `existsUnique_pos_zero_of_pos_of_even_of_alpha_pos`, `radialPosZeroSet_eq_empty_of_pos_of_odd_of_alpha_neg`, `existsUnique_pos_zero_of_pos_of_even_of_alpha_neg`, `exists_crit_pos_of_odd_of_alpha_pos`, `radialPosZeroSet_eq_empty_of_neg_of_odd_of_alpha_neg`, `existsUnique_pos_zero_of_neg_of_even_of_alpha_neg`, `existsUnique_pos_zero_of_neg_of_odd_of_alpha_pos`, `exists_crit_neg_of_even_of_alpha_pos` |
| Section 3 (Unified Complex Counts) | `Papers/arxiv-2506.14966/RadialZeroCounts.lean` | `finite_and_ncard_polyZeroSet`, `finite_and_ncard_laurentZeroSet`, `monotoneOn_ncard_polyZeroSet`, `antitoneOn_ncard_laurentZeroSet_of_neg` |
| Sections 4.0–4.2 (Counting Cases) | `Papers/arxiv-2506.14966/RootOfUnityCounts.lean` | `card_range_pow_re_pos_of_isPrimitiveRoot`, `even_iff_odd_of_areAdjacentRootsOfUnity_rayBaseOmega_pow`, `exists_mem_Ico_even_iff_odd_and_pow_eq_of_even`, `evenPosRayCount_eq`, `oddPosRayCount_eq_of_even`, `oddPosRayCount_eq_of_odd`, `two_mul_oddPosRayCount_cases`, `negExponentRayCounts_cases` |
| Section 1 & Sections 4.3–4.4 (Theorems 1 & 2) | `Papers/arxiv-2506.14966/MainTheorems.lean` | `harmonicPoly_zero_count_monotone`, `isLeast_ncard_polyZeroSet`, `isGreatest_ncard_polyZeroSet`, `harmonicPoly_max_zeros_cases`, `harmonicFamily_zero_count_antitone`, `isLeast_ncard_laurentZeroSet`, `isGreatest_ncard_laurentZeroSet`, `harmonicFamily_extremal_zeros_cases` |
| Section 1 (Examples 1 & 2, Six-Regime Witnesses) | `Papers/arxiv-2506.14966/ExamplesAndWitnesses.lean` | `polyZeroSet_five_four_counts`, `laurentZeroSet_five_neg_four_counts`, `harmonicPoly_six_regime_witnesses`, `harmonicFamily_six_regime_witnesses` |
