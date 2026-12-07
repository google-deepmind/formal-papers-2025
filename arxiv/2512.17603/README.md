# Locally-APN Binomials with Low Boomerang Uniformity in Odd Characteristic (`arXiv:2512.17603v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Namhun Koo, Soonhak Kwon, Minwoo Ko, and Byunguk Kim, *Locally-APN Binomials with Low Boomerang Uniformity in Odd Characteristic* (`arXiv:2512.17603v2`).

## Overview

For an odd prime power $q = p^n$ and the quadratic character $\chi$ on $\mathbb{F}_q$, the paper studies the binomial family
$$F_{r,u}(x) = x^r (1 + u \chi(x)), \qquad F_r(x) = F_{r,1}(x) = x^r (1 + \chi(x)),$$
and proves:

1. **Differential Uniformity & Locally-APN Property (Section 3.1, Theorem 3.1; Table 1 Rows 11–16; Table 3)**: When $q \equiv 3 \pmod{4}$, $r > 1$, $\gcd(r, q - 1) \mid 2$, and $(x + 1)^r - x^r = b$ has at most one solution in $S_{00} = \{x \in \mathbb{F}_q : \chi(x) = \chi(x+1) = 1\}$ for all $b \in \mathbb{F}_q^*$, both $F_r$ and $F_{r,-1}$ (hence $F_{r,u}$ for $u = \pm 1$) are locally-APN with $\delta_{F_{r,u}}(1, b) \le 2$ ($b \ne 0$) and $\delta_{F_{r,u}} = \delta_{F_{r,u}}(1, 0) = \frac{q+1}{4}$. This applies to all six exponent families in Table 3 (corresponding to Table 1 Rows 11–16 for $u = \pm 1$):
   - $r = p^k + 1$ ($n$ odd),
   - $r = \frac{3^k + 1}{2}$ ($p = 3$, $n$ odd, $\gcd(k, n) = 1$),
   - $r = 3$ ($q \equiv 11 \pmod{12}$),
   - $r = \frac{2q - 1}{3}$ ($q \equiv 11 \pmod{12}$),
   - $r = \frac{3^{(n+1)/2} - 1}{2}$ ($p = 3$, $n$ odd),
   - $r = \frac{3^{n+1} - 1}{8}$ ($p = 3$, $n$ odd).
2. **Differential Spectra for $r = 3$ and $r = \frac{2q-1}{3}$ (Sections 3.2–3.3, Theorems 3.8 and 3.11)**: When $q \equiv 11 \pmod{12}$ and $q > 11$:
   - For $r = 3$, $\omega_0 = \frac{3}{8}(q - 3) - \frac{\Gamma}{2}$, $\omega_1 = \frac{1}{2}(q + 1) + \Gamma$, $\omega_2 = \frac{1}{8}(q - 3) - \frac{\Gamma}{2} > 0$, and $\omega_{(q+1)/4} = 1$, where $\Gamma = \sum_{x \in S} \chi(x)\chi(x - 2^{(2q-1)/3})$ and $S = \{x \in \mathbb{F}_q : \chi(2x^3 - 1) = \chi(2x^3 - 4) = 1\}$.
   - For $r = \frac{2q - 1}{3}$, $\omega_0 = \frac{q - 3}{2}$, $\omega_1 = \frac{q + 5}{4}$, $\omega_2 = \frac{q - 3}{4}$, and $\omega_{(q+1)/4} = 1$.
3. **Boomerang Uniformity (Section 4.1, Theorem 4.1; Table 2 Rows 6–12)**: Under the same hypotheses ($q \equiv 3 \pmod{4}$, $r > 0$, $\gcd(r, q - 1) \mid 2$, and $D_{00}(b) \le 1$ for all $b \in \mathbb{F}_q^*$), both $F_r$ and $F_{r,-1}$ satisfy $\beta_{F_r} = \beta_{F_{r,-1}} \le 2$, covering all six Table 3 / Table 2 Rows 6–11 exponent families (with Table 2 Row 12, $\beta_{F_2} = 1$, strengthened in Theorem 4.9).
4. **Boomerang Spectrum of $F_2$ and $F_{(3^{n-1}+1)/2}$ in Characteristic $3$ (Section 4.2, Remark 4.7, Lemma 4.8, Theorem 4.9, and Corollary 4.10)**: For $p = 3$ and $n \ge 3$ odd, $\beta_{F_2} = \beta_{F_{(3^{n-1}+1)/2}} = 1$, with boomerang spectrum $\nu_0 = \frac{3q - 5 + 2\Lambda}{4}$ and $\nu_1 = \frac{q + 1 - 2\Lambda}{4}$, where $\Lambda = \sum_{x \in \mathbb{F}_q} \chi(x + 1)\chi(x^2 + 1)$ (contradicting the characteristic-$3$ claim of Mesnager–Wu as noted in Remark 4.7).

## Module Map

- [`Papers/arxiv_2512_17603.lean`](Papers/arxiv_2512_17603/): Root entry module importing all 15 modules below.
- [`Papers/arxiv_2512_17603/Defs.lean`](Papers/arxiv_2512_17603/Defs.lean): Definitions of `fParamBinomial`, `fBinomial`, `IsLocallyAPN`, `diffSpectrumCount`, `boomerangCount`, `boomerangUniformity`, `boomerangSpectrumCount`, `charSet`, `diffCharCount`, `boomerangCharCount`, `LinearlyEquivalent`, and `AffinelyEquivalent`, reusing `Function.addDeriv`, `Function.diffTableCount`, and `Function.differentialUniformity` from `PaperLib.FieldTheory.Finite.DifferentialUniformity`.
- [`Papers/arxiv_2512_17603/CharDecomp.lean`](Papers/arxiv_2512_17603/CharDecomp.lean): Field partition `mem_charSet_cases`, `F_r` difference formulas on `S_{ij}`, differential/boomerang count decompositions, and total spectrum sum identities.
- [`Papers/arxiv_2512_17603/Preliminaries.lean`](Papers/arxiv_2512_17603/Preliminaries.lean): Equivalence invariance and Section 2.1 field/power identities (`Lemma 2.2`).
- [`Papers/arxiv_2512_17603/CharacterSums.lean`](Papers/arxiv_2512_17603/CharacterSums.lean): Section 2 character-set cardinalities (`Lemma 2.3`), quadratic and cubic character sums (`Lemmas 2.4–2.5`), general Weil character-sum bounds (`Lemma 2.6`, via `PaperLib.NumberTheory.ExponentialSum.MulCharPoly`), power-GCD identities (`Lemma 2.7`, via `PaperLib.Data.Nat.PowGcd`), and Coulter–Matthews linear equivalence for arbitrary odd prime $p$ (`Lemma 2.8`).
- [`Papers/arxiv_2512_17603/TableThreeBounds.lean`](Papers/arxiv_2512_17603/TableThreeBounds.lean): `diffCharCount_zero_zero_le_one_of_sub_pow_le_one` plus `gcd(r, q - 1) ∣ 2` and `S_{00}` uniqueness bounds across all six Table 3 families.
- [`Papers/arxiv_2512_17603/DifferentialUniformity.lean`](Papers/arxiv_2512_17603/DifferentialUniformity.lean): Section 3.1 (`Lemmas 3.2–3.5`, `Theorem 3.1` `du_theorem`, `du_theorem_fParamBinomial_neg_one`), Table 3 (`du_theorem_table3_row1`–`du_theorem_table3_row6`), and Table 1 Rows 11–16 for `u = ±1` (`du_theorem_table1_row11`–`du_theorem_table1_row16`).
- [`Papers/arxiv_2512_17603/Mod12Helpers.lean`](Papers/arxiv_2512_17603/Mod12Helpers.lean): Shared `|F| ≡ 11 (mod 12)` arithmetic, `χ(3) = 1`, inverse-cube permutation `cubeEquivMod12`, spectrum zero-tail helper (`spectrum_other_eq_zero`), and squarefree-derivative lemma.
- [`Papers/arxiv_2512_17603/DifferentialSpectrumThreeChar.lean`](Papers/arxiv_2512_17603/DifferentialSpectrumThreeChar.lean): Section 3.2 character counts (`Lemma 3.6` for all `|F| ≡ 3 (mod 4)` with `ringChar F ≠ 3`, `Lemma 3.7`, and `card_filter_three_eq_two_mul_eight`).
- [`Papers/arxiv_2512_17603/DifferentialSpectrumThree.lean`](Papers/arxiv_2512_17603/DifferentialSpectrumThree.lean): Section 3.2 (`weil_bound_three_sum`, `small_mod12_omega2_pos`, and `Theorem 3.8` `ds_theorem_three`).
- [`Papers/arxiv_2512_17603/DifferentialSpectrumInvThree.lean`](Papers/arxiv_2512_17603/DifferentialSpectrumInvThree.lean): Section 3.3 (`Lemmas 3.9–3.10` and `Theorem 3.11` `ds_theorem_invThree`).
- [`Papers/arxiv_2512_17603/BoomerangUniformityLemmas.lean`](Papers/arxiv_2512_17603/BoomerangUniformityLemmas.lean): Section 4.1 (`Lemmas 4.2–4.6` and `boomerangCharCount_swap`).
- [`Papers/arxiv_2512_17603/BoomerangUniformity.lean`](Papers/arxiv_2512_17603/BoomerangUniformity.lean): Section 4.1 (`Theorem 4.1` `bu_theorem`, `bu_theorem_fParamBinomial_neg_one`, and `bu_theorem_table3_row1`–`bu_theorem_table3_row6` covering Table 2 Rows 6–11 and Table 3).
- [`Papers/arxiv_2512_17603/BoomerangSpectrumLemma.lean`](Papers/arxiv_2512_17603/BoomerangSpectrumLemma.lean): Section 4.2 characteristic-`3` helpers (`exp4Equiv`), `Lemma 4.8` (`boomerangCharCount_two_eq`), and `boomerangCount_two_one_eq_sum`.
- [`Papers/arxiv_2512_17603/BoomerangSpectrum.lean`](Papers/arxiv_2512_17603/BoomerangSpectrum.lean): Section 4.2 (`Theorem 4.9` `bs_theorem_two` and `Corollary 4.10` `bs_corollary_coulterMatthews_prev`, supporting `Remark 4.7`).
- [`Papers/arxiv_2512_17603/ErrataWitnesses.lean`](Papers/arxiv_2512_17603/ErrataWitnesses.lean): Concrete finite-field non-vacuity witnesses (`zmod11_r3_nonvacuity`, `galoisField27_r2_nonvacuity`, `zmod7_r3_S00_nonvacuity`, `zmod23_r3_nonvacuity`), sharpness witnesses for the `gcd(k, n) = 1` condition in `arXiv:2512.17603v2` (`coulterMatthews_coprime_sharpness_gf27`, `coulterMatthews_coprime_sharpness_gf3pow9`), and explicit counterexamples (`table2_row10_counterexample_gf27`, `lemma36_counterexample_gf27`) for the two remaining discrepancies in `arXiv:2512.17603v2` documented in [Formalization Notes](#formalization-notes).

## Scope

All definitions, lemmas, propositions, theorems, and corollaries in `arXiv:2512.17603v2` (including the general Weil character-sum bound of Lemma 2.6, Table 1 Rows 11–16 for $u = \pm 1$, Table 2 Rows 6–12, and Table 3) are formalized and proved in Lean 4 under standard Lean axioms, with zero `sorry`s, zero megatheorems, and zero custom axioms. All numerical confirmation remarks (Tables 1–2 and 4–5 and SageMath checks for $11 \le q < 100000$) are covered by the general theorems proved for all parameters, with concrete instances verified in `ErrataWitnesses.lean`. Two minor hypothesis/exponent discrepancies in `arXiv:2512.17603v2` are documented in [Formalization Notes](#formalization-notes) with explicit counterexamples in `ErrataWitnesses.lean`.

## Source & Attribution

- **Title**: *Locally-APN Binomials with Low Boomerang Uniformity in Odd Characteristic*
- **Author(s)**: Namhun Koo, Soonhak Kwon, Minwoo Ko, Byunguk Kim
- **Copyright**: Copyright © 2026 Namhun Koo, Soonhak Kwon, Minwoo Ko, Byunguk Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.17603 (`arXiv:2512.17603v2`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This section records two minor hypothesis/exponent discrepancies in `Locally-APNBinomialsR.tex` (`arXiv:2512.17603v2`) together with compiling finite-field counterexamples in [`ErrataWitnesses.lean`](Papers/arxiv_2512_17603/ErrataWitnesses.lean) and the sharp repaired statements formalized across the project. (In `arXiv:2512.17603v2`, the authors explicitly include $\gcd(k, n) = 1$ for $r = \frac{3^k+1}{2}$ in Tables 1–3 (`Locally-APNBinomialsR.tex:163, 235, 403`) and $q \equiv 11 \pmod{12}$ in Lemma 3.9 (`Locally-APNBinomialsR.tex:781`); sharpness of $\gcd(k, n) = 1$ is witnessed in `ErrataWitnesses.lean` by `coulterMatthews_coprime_sharpness_gf27` and `coulterMatthews_coprime_sharpness_gf3pow9`.)

1. **Lemma 3.6 (`\label{DU_lemma r=3 S00}`, `Locally-APNBinomialsR.tex:594-603`) — Characteristic-$3$ exclusion ($\mathrm{char}(\mathbb{F}_q) \ne 3$)**:
   - *Compiled statement*: Lemma 3.6 states that for $r = 3$ and $q \equiv 3 \pmod{4}$, $D_{00}(b) = 1$ if $\chi(2b - 1) = \chi(2(b - 2)) = \chi(3)$ and $0$ otherwise.
   - *Discrepancy*: When $p = 3$ and $n$ is odd (so $q = 3^n \equiv 3 \pmod{12}$ satisfies $q \equiv 3 \pmod{4}$), $3 = 0$ in $\mathbb{F}_q$ and $\chi(3) = 0$. For $q = 27$ and $b = 2$, $2b - 1 = 3 = 0$ and $2(b - 2) = 0$, so $\chi(2b - 1) = \chi(2(b - 2)) = \chi(3) = 0$ gives indicator value $1$, whereas $D_{00}(2) = 6$ (`lemma36_counterexample_gf27`).
   - *Repair*: Requiring $q \equiv 3 \pmod{4}$ together with $\mathrm{char}(\mathbb{F}_q) \ne 3$ (`ringChar F ≠ 3`), which encompasses both $q \equiv 7 \pmod{12}$ and $q \equiv 11 \pmod{12}$ (including Section 3.2's standing hypothesis $q \equiv 11 \pmod{12}$ at `Locally-APNBinomialsR.tex:579`), ensures $3 \ne 0$ in $\mathbb{F}_q$ and the stated formula holds (`diffCharCount_three_zero_zero_eq`, witnessed for $q = 7$ in `zmod7_r3_S00_nonvacuity`).

2. **Table 2 Row 10 (`\label{table_BU_Fr}`, `Locally-APNBinomialsR.tex:238`) — Exponent typo $\frac{3^{n+1}-1}{2}$ vs. $\frac{3^{(n+1)/2}-1}{2}$**:
   - *Compiled statement*: Table 2 Row 10 summarizes the fifth exponent family from Table 3 as $r = \frac{3^{n+1}-1}{2}$ ($p = 3$, $n$ odd) with $\beta_{F_r} \le 2$.
   - *Discrepancy*: For $p = 3$ and $n = 3$ odd ($q = 27$), the printed exponent $r = \frac{3^{3+1}-1}{2} = 40$ satisfies $40 \equiv 14 \pmod{26}$ (equivalently $F_{40} = F_{14}$ on $\mathbb{F}_{27}$), giving $\beta_{F_{40}} \ge 3 > 2$ (`table2_row10_counterexample_gf27`).
   - *Repair*: Using Table 3 Row 5's exponent $r = \frac{3^{(n+1)/2}-1}{2}$ (`Locally-APNBinomialsR.tex:406`, matching Table 1 Row 15 at `Locally-APNBinomialsR.tex:166`) yields $D_{00}(b) \le 1$, locally-APN with $\delta_{F_{r,u}} = \frac{q+1}{4}$, and $\beta_{F_r} \le 2$ for every odd $n$ (`du_theorem_table3_row5`, `du_theorem_table1_row15`, `bu_theorem_table3_row5`).

3. **Lemma 2.8 (`\label{CM linear equiv}`, `Locally-APNBinomialsR.tex:429-431`) — Generality of `n`**:
   - Lemma 2.8 states $F_{(p^k+1)/2}$ is linearly equivalent to $F_{(p^{n-k}+1)/2}$ for an odd prime $p$ and odd $n$. The proof holds for all $n \in \mathbb{N}$ and $k \le n$ without requiring $n$ to be odd, and `linearlyEquivalent_fBinomial_coulterMatthews` formalizes this sharper statement.
