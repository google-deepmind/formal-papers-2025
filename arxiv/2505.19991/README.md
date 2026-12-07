# Formalization of *From crank to congruences* (`arXiv:2505.19991v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tewodros Amdeberhan and Mircea Merca, *From crank to congruences* (`arXiv:2505.19991v1`), inside `namespace Papers.arxiv_2505_19991`.

All definitions, combinatorial interpretations, formal power-series identities, analytic $|q| < 1$ identities (over complete normed fields and $\mathbb{C}$), modular eta-quotient identities, congruence theorems, and Section 7 applications in `main.tex` are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms. Four typographical statement discrepancies in Section 7.1 (`Corollary 11 (b)` and `Corollary 12 (b)–(d)`) are formally disproved under standard Lean axioms and proved in their intended sharp forms as documented under `## Formalization Notes`.

## Source & Attribution

- **Title**: *From crank to congruences*
- **Author(s)**: Tewodros Amdeberhan, Mircea Merca
- **Copyright**: Copyright © 2025 Tewodros Amdeberhan, Mircea Merca (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.19991 (`arXiv:2505.19991v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Contents | Key Declarations |
| :--- | :--- | :--- |
| [Papers/arxiv_2505_19991.lean](Papers/arxiv_2505_19991/) | Public umbrella re-exporting all paper modules | — |
| [Defs.lean](Papers/arxiv_2505_19991/Defs.lean) | Crank $c(\lambda)$, $c_e(n), c_o(n), C(n)$ (`Def 1`), crank GF, $a(n)$ & 3 colored-partition models ($a(3)=16$), $\omega_k, \Delta_k$ | `crank`, `crankParityDiff`, `hasSum_crankParityDiff`, `seqANat`, `hasSum_seqANat`, `OddThreeColoredPartition`, `DistinctTwoadicColoredPartition`, `FirstTwoColoredPartition`, `omegaNat`, `omegaInt`, `triangularNat` |
| [QuintupleFoundations.lean](Papers/arxiv_2505_19991/QuintupleFoundations.lean) | Formal Jacobi triple product & bivariate quintuple product identity | `tprod_quintuple_product`, `tprod_quintuple_mul_eq`, `laurent_quintuple_product` |
| [QuintupleDissection.lean](Papers/arxiv_2505_19991/QuintupleDissection.lean) | Formal quintisection expansions of $\phi(X^2)^2$ and $\phi(X)^3$ (`Lemma 1` (a)--(b)) and $5$-dissections of $f_1 f_5$ and $f_2 f_{10}$ via `PentagonalDissectionExt` | `expand_two_pentagonalSeries_sq_quintisection`, `pentagonalSeries_cube_quintisection`, `pentagonalSeries_mul_expand_five_eq`, `expand_two_pentagonalSeries_mul_expand_ten_eq`, `dissect_five_one_three_f2_f10` |
| [FineCooper.lean](Papers/arxiv_2505_19991/FineCooper.lean) | Formal Fine's identity and Cooper's identity in $R\llbracket X \rrbracket$ | `fineSeries`, `pentagonalSeries_pow_five_eq_mul_fineSeries`, `cooperSeries`, `expand_two_pentagonalSeries_pow_five_eq_mul_cooperSeries` |
| [Quintuple.lean](Papers/arxiv_2505_19991/Quintuple.lean) | Analytic $\lVert q \rVert < 1$ quintuple product, Fine, Cooper, $5$-dissection, and `Lemma 1` (a)--(b) | `quintuple_product_analytic`, `qPochhammerInf_pow_five_div_sq_eq_tsum_fine`, `qPochhammerInf_sq_pow_five_div_sq_eq_tsum_cooper`, `qPochhammerInf_eq_five_dissection`, `qPochhammerInf_sq_quintisection`, `qPochhammerInf_cube_quintisection` |
| [ModTwoPowers.lean](Papers/arxiv_2505_19991/ModTwoPowers.lean) | `Theorem 4` (a)--(h), `Corollary 5`, and Section 4 congruences modulo $2, 4, 8, 16$ | `seqASeries_zmod_two`, `seqASeries_zmod_four`, `seqASeries_zmod_sixteen`, `seqANat_modEq_zero_pow_two_iff`, `seqANat_omegaNat_modEq_{one,three,five,seven,nine,eleven,thirteen,fifteen}_iff`, `seqANat_omegaNat_add_two_pow_modEq` |
| [EtaTrunc.lean](Papers/arxiv_2505_19991/EtaTrunc.lean) | Formal eta-quotient series bridges (`ModularForm.etaQuotientSeries`) and sparse/dense `List ℤ` truncation certificates | `eulerProductSeries_eq_pentagonalSeries`, `etaExp`, `etaQuotientSeries_eval`, `trunc_etaQuotientSeries_of_clear`, `trunc_etaQuotientSeries_of_clear_sp` |
| [EtaModularity.lean](Papers/arxiv_2505_19991/EtaModularity.lean) | Modularity of `ModularForm.etaQuotient` on $\Gamma_0(10)$, $\Gamma_{\chi_5}$, $\Gamma_0(14)$, $\Gamma_{\chi_7}$, Ligozat cusp boundedness, Hecke $U_p$ | `GammaChi5`, `GammaChi7`, `etaQuotFormGamma0_10`, `etaQuotFormGammaChi5`, `etaQuotU5FormGammaChi5`, `etaQuotFormGamma0_14`, `etaQuotFormGammaChi7`, `etaQuotU7FormGammaChi7`, `etaQuotU7MulFormGamma0_14` |
| [EtaEngine.lean](Papers/arxiv_2505_19991/EtaEngine.lean) | `qExpansion` formulas for `ModularForm.etaQuotient` and $U_p$ images, Sturm-bound equality | `etaQuot_qExpansion_intCast`, `etaQuotU5_qExpansion_intCast`, `etaQuotU7Mul_qExpansion_intCast`, `eq_of_qExpansion_intCast_trunc_SL2Z` |
| [EtaLevel10.lean](Papers/arxiv_2505_19991/EtaLevel10.lean) | Formal level-$10$ identities (`Theorem 3`, `Theorem 1` core, $p(5n+4)$, $\mathrm{dissect}_5(4, f_1^2 f_2)$) | `eta_identity_level_ten`, `dissect_five_four_crank_core`, `dissect_five_four_partition`, `dissect_five_four_f1_sq_f2` |
| [EtaLevel14.lean](Papers/arxiv_2505_19991/EtaLevel14.lean) | Formal level-$14$ identities (`Theorem 8` and `Theorem 6` core) | `eta_identity_level_fourteen`, `dissect_seven_two_seqA` |
| [MainIdentities.lean](Papers/arxiv_2505_19991/MainIdentities.lean) | Ramanujan $p(5n+4)$, `Theorem 1`, `Corollary 2` (a)--(c), `Theorem 3`, `Theorem 6`, `Corollary 7`, `Theorem 8` | `dissect_five_four_crankParitySeries`, `hasSum_crankParityDiff_five_mul_add_four_pow`, `five_dvd_crankParityDiff_five_mul_add_four`, `five_dvd_evenCrankCount_five_mul_add_four`, `five_dvd_oddCrankCount_five_mul_add_four`, `qPochhammerInf_level_ten_identity`, `hasSum_seqANat_seven_mul_add_two`, `seven_dvd_seqANat_seven_mul_add_two`, `qPochhammerInf_level_fourteen_identity` |
| [Applications1.lean](Papers/arxiv_2505_19991/Applications1.lean) | Section 7.1 `Corollary 9` (a)--(c), `Corollary 10` (a)--(e), `Corollary 11` (a)--(d), `Corollary 12` (a)--(d), plus statement disproofs and repairs | `cor1_a`--`cor1_c`, `cor2_a`--`cor2_e`, `cor3_a`, `cor3_b_literal_false`, `cor3_b_repaired`, `cor3_c`, `cor3_d`, `cor4_a`, `cor4_b_literal_false`--`cor4_d_literal_false`, `cor4_b_repaired`--`cor4_d_repaired` |
| [Applications2.lean](Papers/arxiv_2505_19991/Applications2.lean) | Section 7.2 `Corollary 13` (a)--(d) & `Corollary 14` (a)--(d); Section 7.3 `Corollary 15`–`16`; Section 7.4 `Corollary 17`–`18` | `cor5_a`--`cor5_d`, `cor6_a`--`cor6_d`, `sec73_cor1_a`, `sec73_cor1_b`, `sec73_cor2_a`, `sec73_cor2_b`, `sec74_cor1`, `sec74_cor2_a`, `sec74_cor2_b`, `sec74_cor2_b_six_mod10` |

## Proof Methodology

- **Modular-form & Sturm-bound proofs alongside $q$-series dissections**: Where Sections 3, 5, 6, and 7.1/7.4 invoke cusp-order counting, `RaduRK` symbolic output, or unexpanded algebraic simplifications, the formalization builds genuine `ModularForm` objects using `ModularForm.etaQuotient` and `ModularForm.ligozatCuspOrder` on $\Gamma_0(10)$, $\Gamma_{\chi_5}$, $\Gamma_0(14)$, and $\Gamma_{\chi_7}$ with `HeckeRing.GL2.heckeSlashUpperTri` and `ModularForm.sturm_bound_finiteIndex_SL2Z` (`EtaModularity.lean`–`EtaLevel14.lean`) to prove `Theorem 1`, `Theorem 3`, `Theorem 6`, and `Theorem 8` in `ℤ⟦X⟧` and for $\lVert q \rVert < 1$, while also proving Ramanujan's $5$-dissection of $\phi(q)$, `Lemma 1` (a)--(b), Fine's identity, and Cooper's identity from the formal bivariate quintuple product identity (`QuintupleFoundations.lean`–`Quintuple.lean`).
- **Section 7.4 `Corollary 18` (b) weights**: The printed statement (`main.tex:980–983`) states congruences modulo $5$ with coefficient $(1 - k)$ (formalized in `sec74_cor2_a`, `sec74_cor2_a_mod25`, `sec74_cor2_b`, `sec74_cor2_b_mod25`), while its proof (`main.tex:996–999`) uses Fine's weight $(1 - 6k)$ to obtain a congruence modulo $10$ (formalized as `sec74_cor2_b_six_mod10`); since $1 - k \equiv 1 - 6k \pmod{5}$, the modulo-$5$ statements match.

## Formalization Notes

All formal disproofs and sharp repairs below are proved in `namespace Papers.arxiv_2505_19991` ([Applications1.lean](Papers/arxiv_2505_19991/Applications1.lean)) strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). In each of the four Section 7.1 cases below, the proof in `main.tex` establishes the repaired statement:

1. **`Corollary 11 (b)` (`main.tex:689`, `arXiv:2505.19991v1`)**
   - **Printed statement**: For every non-negative integer $n$,
     $\sum_{k \in \mathbb{Z}} a(2n + 1 - 2\omega_k) \equiv 0 \pmod{2} \iff n \in \{\Delta_j \mid j \ge 0\}$.
   - **Discrepancy & counterexample**: Both the residue class ($\equiv 0$ vs $\equiv 1 \pmod{2}$) and the triangular membership argument ($n$ vs $2n + 1$) differ from what the generating-function argument at `main.tex:724–737` gives. Setting $A(m) = \sum_{k \in \mathbb{Z}} (-1)^k a(m - 2\omega_k)$, one has $\sum_{m=0}^\infty A(m) q^m = f_2^3 / f_1^3 \equiv f_1^3 = \sum_{j=0}^\infty (-1)^j (2j+1) q^{\Delta_j} \equiv \sum_{j=0}^\infty q^{\Delta_j} \pmod{2}$, so the sum is congruent to $1 \pmod{2}$ iff $m = 2n + 1$ (rather than $n$) is triangular. At $n = 0$, $0 = \Delta_0 \in \{\Delta_j \mid j \ge 0\}$, whereas $\sum_{k \in \mathbb{Z}} a(1 - 2\omega_k) = a(1) = 3 \equiv 1 \pmod{2}$.
   - **Formal disproof**: `Papers.arxiv_2505_19991.cor3_b_literal_false` ($\neg (\forall n \in \mathbb{N},\ (\sum_{k \in \mathbb{Z}} a(2n + 1 - 2\omega_k) \equiv 0 \pmod{2} \iff n \in \mathrm{range}(\Delta)))$).
   - **Sharp repair**: `Papers.arxiv_2505_19991.cor3_b_repaired` ($\forall n \in \mathbb{N},\ (\sum_{k \in \mathbb{Z}} a(2n + 1 - 2\omega_k) \equiv 1 \pmod{2} \iff 2n + 1 \in \mathrm{range}(\Delta))$).

2. **`Corollary 12 (b)` (`main.tex:701`, `arXiv:2505.19991v1`)**
   - **Printed statement**: $\sum_{k \in \mathbb{Z}} a(3n + 1 - 2\omega_k) \equiv 0 \pmod{3}$ for all $n \ge 0$.
   - **Discrepancy & counterexample**: The alternating sign $(-1)^k$ used in `main.tex:724–737` ($A(n) = \sum_{k=-\infty}^\infty (-1)^k a(n - 2\omega_k)$) is omitted in the display. Without $(-1)^k$, at $n = 1$ the non-zero terms occur for $k \in \{-1, 0, 1\}$ ($\omega_{-1} = 2$, $\omega_0 = 0$, $\omega_1 = 1$), giving $a(0) + a(4) + a(2) = 1 + 32 + 7 = 40 \equiv 1 \pmod{3}$.
   - **Formal disproof**: `Papers.arxiv_2505_19991.cor4_b_literal_false` ($\neg (\forall n \in \mathbb{N},\ \sum_{k \in \mathbb{Z}} a(3n + 1 - 2\omega_k) \equiv 0 \pmod{3})$).
   - **Sharp repair**: `Papers.arxiv_2505_19991.cor4_b_repaired` ($\forall n \in \mathbb{N},\ \sum_{k \in \mathbb{Z}} (-1)^k a(3n + 1 - 2\omega_k) \equiv 0 \pmod{3}$).

3. **`Corollary 12 (c)` (`main.tex:702`, `arXiv:2505.19991v1`)**
   - **Printed statement**: $\sum_{k \in \mathbb{Z}} a(3n + 2 - 2\omega_k) \equiv 0 \pmod{6}$ for all $n \ge 0$.
   - **Discrepancy & counterexample**: The alternating sign $(-1)^k$ from `main.tex:730–736` is omitted in the display. Without $(-1)^k$, at $n = 0$ the sum evaluates to $a(2) + a(0) = 7 + 1 = 8 \equiv 2 \pmod{6}$.
   - **Formal disproof**: `Papers.arxiv_2505_19991.cor4_c_literal_false` ($\neg (\forall n \in \mathbb{N},\ \sum_{k \in \mathbb{Z}} a(3n + 2 - 2\omega_k) \equiv 0 \pmod{6})$).
   - **Sharp repair**: `Papers.arxiv_2505_19991.cor4_c_repaired` ($\forall n \in \mathbb{N},\ \sum_{k \in \mathbb{Z}} (-1)^k a(3n + 2 - 2\omega_k) \equiv 0 \pmod{6}$).

4. **`Corollary 12 (d)` (`main.tex:703`, `arXiv:2505.19991v1`)**
   - **Printed statement**: $\sum_{k \in \mathbb{Z}} a(2n + 1 - 3\omega_k) \equiv 0 \pmod{3}$ for all $n \ge 0$.
   - **Discrepancy & counterexample**: The alternating sign $(-1)^k$ used in `main.tex:738–749` ($A(n) = \sum_{k=-\infty}^\infty (-1)^k a(n - 3\omega_k)$) is omitted in the display. Without $(-1)^k$, at $n = 1$ the sum evaluates to $a(3) + a(0) = 16 + 1 = 17 \equiv 2 \pmod{3}$.
   - **Formal disproof**: `Papers.arxiv_2505_19991.cor4_d_literal_false` ($\neg (\forall n \in \mathbb{N},\ \sum_{k \in \mathbb{Z}} a(2n + 1 - 3\omega_k) \equiv 0 \pmod{3})$).
   - **Sharp repair**: `Papers.arxiv_2505_19991.cor4_d_repaired` ($\forall n \in \mathbb{N},\ \sum_{k \in \mathbb{Z}} (-1)^k a(2n + 1 - 3\omega_k) \equiv 0 \pmod{3}$).

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2505_19991
```
