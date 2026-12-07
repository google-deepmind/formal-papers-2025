# Variant of Ramanujan Polynomials and a Conjecture of Maji & Sarkar (`arXiv:2507.12080`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free, **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`)
Lean 4 formalization of M. Charan, J. Meher, and S. Pathak,
*Variant of Ramanujan polynomials and a conjecture of Maji & Sarkar*
(`arXiv:2507.12080v1`),
exported via the umbrella module [`Papers/arxiv_2507_12080.lean`](Papers/arxiv_2507_12080/).

## Formalization Notes

During formalization of `arXiv:2507.12080v1`, four discrepancies were identified in the source
preprint. Each is accompanied by a compiling Lean counterexample (satisfying all remaining
hypotheses of the source claim) and a sharp amended theorem in the detailed notes below:

1. **Lemma 2.1(c), Eq. (7)**: `< 25 / 9` fails at `(k, j) = (3, 2)` (equals `25 / 9`); repaired to
   `≤ 25 / 9` for `k ≥ 3` and `< 25 / 9` for `k ≥ 4`.
2. **Theorem 1.2 / Theorem 3.1 / Section 5 at `ℓ = 1`**: `4(1 + 3/4^k)` fails at `k = 7` (and all
   `k ≥ 7`); repaired via valid `2 ≤ ℓ` theorems plus `4(1 + 3/(4k))` for `ℓ = 1`.
3. **Proposition 3.3(b) proof**: the intermediate lower bound `> 1.5` fails at `k = 4` (`≈ 1.152`);
   only `> 1` is needed.
4. **Section 5 discriminant lower bound**: omits `‖·‖` around `∏_{i < j} (α_i - α_j)^2`, which is
   strictly negative real at `(3, 1)`.

---

## Source & Attribution

- **Title**: *Variant of Ramanujan polynomials and a conjecture of Maji & Sarkar*
- **Author(s)**: Mrityunjoy Charan, Jaban Meher, and Siddhi Pathak
- **Source**: [https://arxiv.org/abs/2507.12080](https://arxiv.org/abs/2507.12080) (latest arXiv record: [`arXiv:2507.12080v1`](https://arxiv.org/abs/2507.12080v1), 2025-07-16)
- **Copyright**: Copyright © 2025 Mrityunjoy Charan, Jaban Meher, and Siddhi Pathak (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2507_12080.lean` and `Papers/arxiv_2507_12080/**/*.lean`) and accompanying `README.md` are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (and any formalization discrepancies recorded in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Canonical Carriers

Built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` types and theorems — `ℝ[X]`,
`ℚ[X]`, `ℂ`, `riemannZeta`, `bernoulli`, `Polynomial.discr`, `Polynomial.mahlerMeasure`,
`Real.IsSalem`, `minpoly`, `Irrational`, `IsRootEnumeration` (`TauCeti`),
`norm_discr_le_pow_mul_mahlerMeasure_pow` (`PaperLib.NumberTheory.Height.Resultant`),
`Polynomial.IsSelfReciprocal` (`PaperLib.Algebra.Polynomial.SelfReciprocal`), and Euler/zeta
bounds (`PaperLib.NumberTheory.Harmonic.*`). All paper declarations live in
`namespace Papers.arxiv_2507_12080`.

## Module Architecture

| Module | Scope |
|:--- |:--- |
| [`ZetaBounds.lean`](Papers/arxiv_2507_12080/ZetaBounds.lean) | Section 2 zeta estimates (`Lemmas 2.1–2.4`), `qCoeff`, `epsCoeff`, `(1 + x)^ℓ` secant inequality, `∑ ζ(2j)/4^j = 1/2`, `log 3` series evaluation, and approximation margins |
| [`PolynomialDefs.lean`](Papers/arxiv_2507_12080/PolynomialDefs.lean) | `classicalRamanujanPoly` (`R_{2k+1}`), `ramanujanVariantPoly` (`R_{k,ℓ}`), `ramanujanVariantTildePoly` (`\widetilde{R}_{k,ℓ}`), `monicEvenCounterpart` (`M_{k,ℓ}`), Euler formula expansion, reciprocity, and root-squaring transfer |
| [`RealZeros.lean`](Papers/arxiv_2507_12080/RealZeros.lean) | Zeros at `±1` (Prop. 3.1), exact 4 simple real roots for odd `ℓ` via Descartes' rule of signs (Prop. 3.2), real-root lower bounds for even `ℓ ≥ 2` (Prop. 3.3), and canonical roots `betaZero` (`β_{k,ℓ}`) and `alphaZero` (`α_{k,ℓ}`) |
| [`RealZeroBounds.lean`](Papers/arxiv_2507_12080/RealZeroBounds.lean) | Section 3 localization (`Thm. 3.1`), Theorem 1.2 (`2 ≤ ℓ` upper bound, odd-`ℓ` lower bound, repaired `ℓ = 1` bound `4(1 + 3/(4k))`), and Murty–Smyth–Wang `(2, 2.2)` enclosure and limit `β_{k,1} → 2` |
| [`TrigApproximation.lean`](Papers/arxiv_2507_12080/TrigApproximation.lean) | Trigonometric approximation `A_{k,ℓ}`, remainder `\Delta_{k,ℓ}` uniform unit-circle bound (Prop. 4.1), and real-valued unit-circle functions `F_{k,ℓ}` and `f_{k,ℓ}` |
| [`UnitCircleSignChanges.lean`](Papers/arxiv_2507_12080/UnitCircleSignChanges.lean) | Parity-split trigonometric identities for `f_{k,ℓ}`, exact evaluations at `π / 2` and `3π / 2`, and `≥ 2k - 2` unit-circle zeros of `M_{k,ℓ}` for `k ≥ 3` (Thm. 4.1) |
| [`UnitCircleZeros.lean`](Papers/arxiv_2507_12080/UnitCircleZeros.lean) | Unconditional proof of Conjecture 1.1 (`MajiSarkarConjecture`), Theorem 1.1 (`unit_circle_and_separable_ramanujanVariantPoly`), parity-complete real-zero classification, canonical `IsGreatest` root characterizations, `\widetilde{R}_{k,ℓ}` extension, Murty–Smyth–Wang theorem, and non-vacuity witnesses |
| [`DiscriminantMahler.lean`](Papers/arxiv_2507_12080/DiscriminantMahler.lean) | Section 5 rational models `ramanujanVariantPolyQ` / `ramanujanVariantQuotQ`, algebraicity of zeros, exact Mahler measure, repaired discriminant lower bound, `IsSalemLike`, and conditional irrationality & Salem-like theorems |
| [`AlgebraicWitnesses.lean`](Papers/arxiv_2507_12080/AlgebraicWitnesses.lean) | Unconditional Section 5 witnesses: exact factorizations, reducibility of `R_{3,1}`, `(3, 1)` discriminant sign witness, irrationality & non-integrality witnesses, degree-`4` `IsSalemLike` witnesses `(3, 2)` and `(4, 1)`, and joint intended-domain witnesses `(3, 3)` and `(4, 2)` |
| [`Errata.lean`](Papers/arxiv_2507_12080/Errata.lean) | Compiling counterexamples (under standard Lean axioms) refuting the incorrect strict/bound claims in Lemma 2.1(c), Theorem 1.2 / Theorem 3.1 / Section 5 at `ℓ = 1`, and Proposition 3.3 proof (`> 1.5` at `k = 4`) |

## Source Correspondence Map

| Source item (`arXiv:2507.12080v1`) | Formalization (`Papers.arxiv_2507_12080.*`) |
|:--- |:--- |
| Eq. (1) (`B_{2m} ≠ 0`) | `bernoulli_two_mul_ne_zero` (`PolynomialDefs.lean`) using `Harmonic.riemannZeta_two_mul_nat_re` |
| Eq. (2) (`R_{2k+1}`) | `classicalRamanujanPoly`, `classicalRamanujanPoly_eq_comp_X_sq` (`PolynomialDefs.lean`) |
| Murty–Smyth–Wang Theorem (unnumbered, Section 1) | `classicalRamanujanPoly_zero`, `murty_smyth_wang_zero`, `murty_smyth_wang_nonreal_zeros`, `murty_smyth_wang_real_zeros`, `murty_smyth_wang` (`UnitCircleZeros.lean`, `RealZeroBounds.lean`) |
| Conjecture 1.1 | `MajiSarkarConjecture`, `MajiSarkarConjecture_def`, `majiSarkarConjecture_holds` (`UnitCircleZeros.lean`) |
| Theorem 1.1 | `unit_circle_and_separable_ramanujanVariantPoly`, `separable_ramanujanVariantPoly`, `card_complex_roots_ramanujanVariantPoly`, `card_unitCircle_roots_ramanujanVariantPoly`, `isGreatest_real_roots_*` (`UnitCircleZeros.lean`) |
| Real-zero parity classification (consequence of Thm. 1.1 & Props. 3.1–3.3) | `isRoot_real_ramanujanVariantPoly_iff_of_{odd_k,even_odd,even_even}` & `card_roots_real_ramanujanVariantPoly_of_{odd_k,even_odd,even_even}` (`UnitCircleZeros.lean`) |
| Theorem 1.2 | Disproved at `ℓ = 1, k = 7` (`Errata.lean`); repaired `alphaZero_mem_Ioo_of_odd` (`3 ≤ ℓ`, odd `ℓ`), `alphaZero_gt_lower_of_odd` (`1 ≤ ℓ`, odd `ℓ`), `alphaZero_lt_upper_of_two_le` (`2 ≤ ℓ`), `alphaZero_lt_repaired_of_one` (`ℓ = 1`) (`RealZeroBounds.lean`) |
| Section 1 Remark (`\widetilde{R}_{k,ℓ}`) | `ramanujanVariantTildePoly`, `ramanujanVariantTildePoly_eq_ramanujanVariantPoly_of_odd`, `ramanujanVariantTildePoly_eq_comp_neg_X_of_even`, `unit_circle_and_separable_ramanujanVariantTildePoly`, `nonreal_unit_circle_ramanujanVariantTildePoly` (`PolynomialDefs.lean`, `UnitCircleZeros.lean`) |
| Section 2 (`M_{k,ℓ}`, Eq. (4), `q_j`) | `monicEvenCounterpart`, `monicEvenCounterpart_eq_sum_zeta`, `qCoeff`, `qCoeff_symm`, `reverse_*`, `aeval_monicEvenCounterpart_eq_zero_iff` (`PolynomialDefs.lean`, `ZetaBounds.lean`) |
| Lemma 2.1 (Eqs. (5)–(8)) | Parts (a), (b), (d): `one_add_two_inv_pow_lt_riemannZeta_re`, `riemannZeta_re_lt_one_add_mul_two_inv_pow`, `riemannZeta_div_sub_one_lt`, `tsum_riemannZeta_two_mul_div_four_pow`; repaired part (c): `oddRatioProd_le`, `oddRatioProd_lt_of_four_le` + disproof `erratum_bounds_lemma_part_c_false` |
| Lemma 2.2 | `strictAntiOn_qCoeff`, `qCoeff_lt_of_lt`, `qCoeff_le_qCoeff_one` (`ZetaBounds.lean`) |
| Lemma 2.3 | `one_add_pow_le_one_add_mul` (`ZetaBounds.lean`) |
| Lemma 2.4 (Eq. (9)) | `epsCoeff`, `epsCoeff_le_epsCoeff_two`, `epsCoeff_two_le`, `one_add_epsCoeff_pow_le`, `qCoeff_lt_one_add_epsCoeff` (`ZetaBounds.lean`) |
| Proposition 3.1 | `eval_one_ramanujanVariantPoly_eq_zero`, `eval_neg_one_ramanujanVariantPoly_eq_zero` (`RealZeros.lean`) |
| Proposition 3.2 | `existsUnique_gt_one_isRoot_monicEvenCounterpart_of_odd`, `isRoot_real_monicEvenCounterpart_iff_of_odd`, `card_roots_toFinset_monicEvenCounterpart_of_odd`, `card_roots_monicEvenCounterpart_of_odd` (`RealZeros.lean`) |
| Proposition 3.3 | `exists_four_real_roots_monicEvenCounterpart_of_even_odd`, `derivative_eval_one_monicEvenCounterpart_lt_zero`, `exists_six_real_roots_monicEvenCounterpart_of_even_even` (`RealZeros.lean`); proof intermediate-bound disproof `erratum_prop33_intermediate_bound_false` (`Errata.lean`) |
| Theorem 3.1 & Section 3 Remark | Disproved at `ℓ = 1, k = 7` (`Errata.lean`); repaired `betaZero_lt_upper_of_two_le` (`2 ≤ ℓ`), `betaZero_gt_lower_of_odd` (`1 ≤ ℓ`, odd `ℓ`), `betaZero_mem_Ioo_of_odd` (`3 ≤ ℓ`, odd `ℓ`), `isRoot_sq_lt_repaired_of_one` (`ℓ = 1`) (`RealZeroBounds.lean`) |
| Section 4 (`A_{k,ℓ}`, `\Delta_{k,ℓ}`, Eq. (13), Prop. 4.1 / Eq. (14), `F_{k,ℓ}`, `f_{k,ℓ}`, Eq. (17)) | `trigApproxPoly`, `diffPoly`, `norm_aeval_diffPoly_lt`, `circleEvalF`, `circleApproxF`, `abs_circleEvalF_sub_circleApproxF_lt` (`TrigApproximation.lean`) |
| Theorem 4.1 | `sin_mul_circleApproxF_of_odd`, `cos_mul_circleApproxF_of_even_{odd,even}`, `circleApproxF_{pi,three_pi}_div_two_of_even_{odd,even}`, `exists_finset_unitCircle_roots_monicEvenCounterpart` (`UnitCircleSignChanges.lean`) |
| Section 5 (Mahler measure & discriminant lower bound) | `mahlerMeasure_ramanujanVariantPoly{,Q}`, `norm_discr_ramanujanVariantPoly_{le,lt}`, `lower_{lt,le}_alphaZero_of_isRootEnumeration`, `alphaZero_mem_Ioo_concluding_{of_two_le,repaired_of_one,msw_of_one}` (`DiscriminantMahler.lean`), plus sign disproofs at `(3, 1)` (`AlgebraicWitnesses.lean`) |
| Section 5 (Algebraicity, irrationality, `IsSalemLike`, concrete witnesses) | `ramanujanVariantPolyQ`, `ramanujanVariantQuotQ`, `isAlgebraic_*`, `IsSalemLike`, `{minpoly,irrational,isSalemLike}_alphaZero_of_*` (`DiscriminantMahler.lean`); `(1, 1)`/`(3, 1)`/`(3, 2)`/`(4, 1)`/`(3, 3)`/`(4, 2)` unconditional witnesses (`AlgebraicWitnesses.lean`) |

*Scope note on historical Introduction background*: The unproved historical theorems of Grosswald
(Eq. (3), Section 1) and Dixit–Gupta (Section 1, together with the prose citation of
Banerjee–Sahani) appear purely as historical motivation in Section 1 and are never cited in any
proof in the paper; by contrast, the Murty–Smyth–Wang theorem (Section 1) is fully formalized
unconditionally as a corollary. All compiled mathematical claims of the paper are formalized in
full.

## Formalization Note 1: Strictness of the `25 / 9` odd-product bound (Lemma 2.1(c), Eq. (7))

1. **Source location**: Lemma 2.1(c), Eq. (7) (`arXiv:2507.12080v1`, Section 2).
2. **Counterexample and mathematical explanation**: The paper states
   $$\frac{(2j+1)(2k+3-2j)}{(2j-1)(2k+1-2j)} < \frac{25}{9}$$
   strictly for all $k \ge 3$ and $2 \le j \le k - 1$. At $(k, j) = (3, 2)$ (which satisfies $k \ge 3$
   and $2 \le j \le k - 1 = 2$), the left-hand side evaluates to
   $$\frac{5 \cdot 5}{3 \cdot 3} = \frac{25}{9},$$
   violating the strict inequality.
3. **Compiling Lean disproof**:
   - `Papers.arxiv_2507_12080.erratum_bounds_lemma_part_c_false` in
     [`Papers/arxiv_2507_12080/Errata.lean`](Papers/arxiv_2507_12080/Errata.lean).
4. **Repaired sharp theorems**:
   - `Papers.arxiv_2507_12080.oddRatioProd_le` (`≤ 25 / 9` for all `3 ≤ k` and `2 ≤ j ≤ k - 1`) in
     [`Papers/arxiv_2507_12080/ZetaBounds.lean`](Papers/arxiv_2507_12080/ZetaBounds.lean).
   - `Papers.arxiv_2507_12080.oddRatioProd_lt_of_four_le` (`< 25 / 9` for all `4 ≤ k` and
     `2 ≤ j ≤ k - 1`) in [`Papers/arxiv_2507_12080/ZetaBounds.lean`](Papers/arxiv_2507_12080/ZetaBounds.lean).
   - Note: `Papers.arxiv_2507_12080.sum_epsCoeff_lt` requires only `≤ 25 / 9`, so Proposition 4.1
     holds as stated for all $k \ge 3$.

---

## Formalization Note 2: Exponential `4^{-k}` upper bound at `ℓ = 1` (Theorem 1.2, Theorem 3.1, Section 5)

1. **Source locations** (`arXiv:2507.12080v1`):
   - Theorem 1.2 (Section 1).
   - Theorem 3.1 (Section 3) and its proof.
   - Section 5 concluding localization interval.
2. **Counterexample and mathematical explanation**: The theorems claim that for all odd $\ell \ge 1$
   (and in Section 5 / the remark after Theorem 3.1, for all $\ell \ge 1$),
   $$\alpha_{k,\ell} < (2\zeta(2))^{\ell}\left(\frac{2}{\zeta(2)}\left(1 + \frac{3 d_{\ell}}{4^k}\right)\right) = 2^{\ell+1}\zeta(2)^{\ell-1}\left(1 + \frac{3 d_{\ell}}{4^k}\right), \qquad d_{\ell} = \frac{(1.75)^{\ell}-1}{0.75},$$
   with the square-root form for $\beta_{k,\ell}$. At $\ell = 1$, $d_1 = 1$ and the claimed upper
   bound simplifies to $4(1 + 3 / 4^k)$. In the proof of Theorem 3.1, the base factor
   $(2\zeta(2))^{(\ell-1)/j}$ reduces to $1$ when $\ell = 1$, so it does not decay with $j$. Thus
   $$1 + \frac{3 d_1 \cdot 4^{j-(k+1)}}{j} = 1 + \frac{3}{j \cdot 4^{k+1-j}}$$
   attains its maximum on $\{1, \dots, k\}$ at $j = k$ (yielding $1 + 3/(4k)$), **not** at $j = 1$
   (yielding $1 + 3/4^k$). Consequently, the claimed bound fails for $\ell = 1$ at $k = 7$ (and every
   $k \ge 7$): at $(k, \ell) = (7, 1)$, $u := 4(1 + 3/4^7) = 16387/4096 \approx 4.00073$ gives
   $M_{7,1}(\sqrt{u}) < 0$, forcing $16387/4096 < \alpha_{7,1} \approx 4.01105$.
3. **Compiling Lean disproofs** (all in [`Papers/arxiv_2507_12080/Errata.lean`](Papers/arxiv_2507_12080/Errata.lean)):
   - `Papers.arxiv_2507_12080.eval_sqrt_monicEvenCounterpart_seven_one_lt_zero`
   - `Papers.arxiv_2507_12080.erratum_alphaZero_seven_one_gt_claimed_upper`
   - `Papers.arxiv_2507_12080.erratum_main_thm_real_l_odd_false`
   - `Papers.arxiv_2507_12080.erratum_real_zero_location_aux_thm_false`
   - `Papers.arxiv_2507_12080.erratum_concluding_interval_false`
4. **Repaired sharp theorems**:
   - Valid `2 ≤ ℓ` range (arbitrary parity, covering all odd `3 ≤ ℓ`):
     - `Papers.arxiv_2507_12080.isRoot_sq_lt_upper_of_two_le`,
       `Papers.arxiv_2507_12080.betaZero_lt_upper_of_two_le`,
       `Papers.arxiv_2507_12080.betaZero_mem_Ioo_of_odd`,
       `Papers.arxiv_2507_12080.alphaZero_lt_upper_of_two_le`,
       `Papers.arxiv_2507_12080.alphaZero_mem_Ioo_of_odd` in
       [`Papers/arxiv_2507_12080/RealZeroBounds.lean`](Papers/arxiv_2507_12080/RealZeroBounds.lean).
     - `Papers.arxiv_2507_12080.alphaZero_mem_Ioo_concluding_of_two_le` in
       [`Papers/arxiv_2507_12080/DiscriminantMahler.lean`](Papers/arxiv_2507_12080/DiscriminantMahler.lean).
     - Note: the lower bounds `Papers.arxiv_2507_12080.betaZero_gt_lower_of_odd` and
       `Papers.arxiv_2507_12080.alphaZero_gt_lower_of_odd` (`RealZeroBounds.lean`) remain true for
       all odd `ℓ ≥ 1`, including `ℓ = 1`.
   - Repaired `ℓ = 1` upper bounds (all `1 ≤ k`):
     - `Papers.arxiv_2507_12080.isRoot_sq_lt_repaired_of_one` (`β^2 < 4(1 + 3/(4k))`),
       `Papers.arxiv_2507_12080.alphaZero_lt_repaired_of_one` (`α_{k,1} < 4(1 + 3/(4k))`),
       `Papers.arxiv_2507_12080.isRoot_sq_lt_of_one` (`β^2 < 2.2^2`), and
       `Papers.arxiv_2507_12080.tendsto_betaZero_one` (`β_{k,1} → 2`) in
       [`Papers/arxiv_2507_12080/RealZeroBounds.lean`](Papers/arxiv_2507_12080/RealZeroBounds.lean).
     - `Papers.arxiv_2507_12080.alphaZero_mem_Ioo_concluding_repaired_of_one` and
       `Papers.arxiv_2507_12080.alphaZero_mem_Ioo_concluding_msw_of_one` in
       [`Papers/arxiv_2507_12080/DiscriminantMahler.lean`](Papers/arxiv_2507_12080/DiscriminantMahler.lean).

---

## Formalization Note 3: Intermediate `> 1.5` lower bound in proof of Proposition 3.3(b)

1. **Source location**: Proof of Proposition 3.3(b) (`arXiv:2507.12080v1`, Section 3).
2. **Counterexample and mathematical explanation**: In proving $H_{k,\ell} > 1$ for even $k \ge 4$
   and even $\ell \ge 2$, the proof asserts the intermediate lower bound
   $$4\,\zeta(4)^2\,\frac{k-3}{k+1}\left[\left(\frac{15}{\pi^2}\,\frac{1 + 4^{-k}}{1 + \frac{2k-1}{2k-3}\,4^{-k+1}}\right)^2 - 1\right] > 1.5.$$
   At $k = 4$, this expression evaluates to approximately $1.15205 < 1.5$.
3. **Compiling Lean disproof**:
   - `Papers.arxiv_2507_12080.erratum_prop33_intermediate_bound_false` in
     [`Papers/arxiv_2507_12080/Errata.lean`](Papers/arxiv_2507_12080/Errata.lean).
4. **Repaired sharp theorems**:
   - Only `> 1` is required to deduce `H_{k,ℓ} > 1` and `(derivative M_{k,ℓ}).eval 1 < 0` in
     Eq. (10); formalized faithfully in
     `Papers.arxiv_2507_12080.derivative_eval_one_monicEvenCounterpart_lt_zero` and
     `Papers.arxiv_2507_12080.exists_six_real_roots_monicEvenCounterpart_of_even_even` in
     [`Papers/arxiv_2507_12080/RealZeros.lean`](Papers/arxiv_2507_12080/RealZeros.lean).

---

## Formalization Note 4: Omitted norm bars around the discriminant root-difference product (Section 5)

1. **Source location**: Section 5, Concluding remarks (`arXiv:2507.12080v1`).
2. **Counterexample and mathematical explanation**: The paper passes from
   $|\mathrm{Disc}(R_{k,\ell})| \le (k+1)^{k+1} M(R_{k,\ell})^{2k}$ and
   $\mathrm{Disc}(R_{k,\ell}) = a_{0,k,\ell}^{2k}\prod_{1 \le i < j \le k+1}(\alpha_{i,k,\ell} - \alpha_{j,k,\ell})^2$
   to the lower bound
   $$\left((k+1)^{-(k+1)} \prod_{1 \le i < j \le k+1} (\alpha_{i,k,\ell} - \alpha_{j,k,\ell})^2\right)^{1/(2k)} \le |\alpha_{k,\ell}|$$
   (and places that un-normed product inside the concluding localization interval) without
   absolute-value bars around $\prod_{i < j}(\alpha_{i,k,\ell} - \alpha_{j,k,\ell})^2$. For any real
   polynomial with distinct roots, each non-real complex conjugate pair contributes
   $(z - \bar{z})^2 = -(2\,\mathrm{Im}(z))^2 < 0$, so whenever the number of non-real conjugate
   pairs is odd, the un-normed product is a **strictly negative real number** whose fractional
   $1/(2k)$ real power is not the modulus $|\mathrm{Disc}|^{1/(2k)}$. Specifically, at
   $(k, \ell) = (3, 1)$,
   $$R_{3,1}(x) = -\frac{1}{3628800}(x^2 + x + 1)(3x^2 - 13x + 3)$$
   has two real roots and one conjugate pair $e^{\pm 2\pi i/3}$, giving $\mathrm{Disc}(R_{3,1}) < 0$
   and $\prod_{i < j} (\alpha_{i,3,1} - \alpha_{j,3,1})^2 < 0$.
3. **Compiling Lean disproofs** (in [`Papers/arxiv_2507_12080/AlgebraicWitnesses.lean`](Papers/arxiv_2507_12080/AlgebraicWitnesses.lean)):
   - `Papers.arxiv_2507_12080.discr_ramanujanVariantPoly_three_one_lt_zero`
   - `Papers.arxiv_2507_12080.prod_roots_sub_sq_three_one_lt_zero`
4. **Repaired sharp theorems** (in [`Papers/arxiv_2507_12080/DiscriminantMahler.lean`](Papers/arxiv_2507_12080/DiscriminantMahler.lean)):
   - `Papers.arxiv_2507_12080.lower_lt_alphaZero_of_isRootEnumeration`,
     `Papers.arxiv_2507_12080.lower_le_alphaZero_of_isRootEnumeration`,
     `Papers.arxiv_2507_12080.alphaZero_mem_Ioo_concluding_of_two_le`,
     `Papers.arxiv_2507_12080.alphaZero_mem_Ioo_concluding_repaired_of_one`, and
     `Papers.arxiv_2507_12080.alphaZero_mem_Ioo_concluding_msw_of_one`, using the mathematically
     required norm `‖∏ i, ∏ j ∈ Finset.Ioi i, (r i - r j) ^ 2‖`.

---

## Source Proof & Remark Notes

1. **Unconditional `\widetilde{R}_{k,ℓ}` extension** (Section 1 Remark): the paper remarks the
   unit-circle localization of the unsigned variant `\widetilde{R}_{k,ℓ}(x)` (which equals
   `R_{k,ℓ}(x)` for odd `ℓ` and `R_{k,ℓ}(-x)` for even `ℓ`) for $k \ge 3$ and $\ell \ge 1$. Our
   Lean theorems `Papers.arxiv_2507_12080.unit_circle_and_separable_ramanujanVariantTildePoly` and
   `Papers.arxiv_2507_12080.nonreal_unit_circle_ramanujanVariantTildePoly`
   ([`Papers/arxiv_2507_12080/UnitCircleZeros.lean`](Papers/arxiv_2507_12080/UnitCircleZeros.lean)) prove it unconditionally
   for all $k \ge 1$ and $\ell \ge 1$.
2. **Evaluation typo at `3π/2` in proof of Theorem 4.1, Case (iii)**: the displayed formula writes
   $2^\ell \cdot 3(k-1)$ instead of $2^\ell (k-1)$ inside the positive bracket. Neither the sign
   $(-1)^{3k/2 - 1}$ nor the lower bound $> 2(2q_1)^\ell - 2^\ell - 2$ is affected. Formalized with
   the exact algebraic identity
   `Papers.arxiv_2507_12080.circleApproxF_three_pi_div_two_of_even_even` in
   [`Papers/arxiv_2507_12080/UnitCircleSignChanges.lean`](Papers/arxiv_2507_12080/UnitCircleSignChanges.lean).
3. **Sign-change count in prose of Theorem 4.1**: the prose says `F_{k,ℓ}` changes sign `2k - 1`
   times on `[0, 2π]`. The node grid in fact yields `2k - 2` sign changes in Cases (i)–(ii) (where
   $F_{k,\ell}(0) = F_{k,\ell}(2\pi) \neq 0$) and `2k - 3` interior sign changes plus the explicit
   zero at $\theta = 0$ ($z = 1$) in Case (iii), still establishing at least `2k - 2` distinct
   unit-circle zeros of `M_{k,ℓ}`.
4. **Odd-`k` irreducibility question in Section 5**: the paper asks whether $R_{k,\ell}(z)$ is
   irreducible over $\mathbb{Q}$ when $k$ is odd and notes numerical evidence suggesting so. For
   $(k, \ell) = (3, 1)$, $R_{3,1}(x)$ has the rational cyclotomic factor $x^2 + x + 1$, so it is
   **reducible** over $\mathbb{Q}$
   (`Papers.arxiv_2507_12080.not_irreducible_ramanujanVariantPolyQ_three_one`), though
   `alphaZero 3 1` is still irrational and non-integral (`irrational_alphaZero_three_one`,
   `not_isIntegral_alphaZero_three_one`). On the other hand, $R_{1,1}$ is irreducible
   (`irreducible_ramanujanVariantPolyQ_one_one`, yielding an algebraic integer `alphaZero 1 1`), and
   the even-$k$ quotient $R_{4,1}(x)/(x+1)$ is irreducible
   (`irreducible_ramanujanVariantQuotQ_four_one`), yielding an unconditional non-integral degree-$4$
   `IsSalemLike` witness (`isSalemLike_alphaZero_four_one`, `not_isIntegral_alphaZero_four_one`).
