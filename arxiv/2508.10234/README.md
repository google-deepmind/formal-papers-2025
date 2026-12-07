# Formalization of `arXiv:2508.10234v1`: *An Unimaginative Proof of Fermat's Two Squares Theorem*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Pigeonhole strict inequality in the telescoping-sum difference step (`main.tex`, lines 57–59, `arXiv:2508.10234v1`)**

   - **Source statement**: After forming the $R + 1$ consecutive positive differences (where $R = \lfloor \sqrt{p} \rfloor$),
     $$(y_1 - 0) + (y_2 - y_1) + \dots + (y_R - y_{R-1}) + (p - y_R) = p,$$
     the text deduces: *"so one of these $R + 1$ differences must be $< R$."*
   - **Note**: As a pigeonhole deduction from the sum of $R + 1$ positive differences equaling $p$ (with $0 < y_1 < \dots < y_R < p$), the strict bound $< R$ does not hold whenever $R(R + 1) < p < (R + 1)^2$, which occurs whenever $\sqrt{p} - \lfloor \sqrt{p} \rfloor > \frac{1}{2}$ (starting at $p = 13$, where $R = 3$ and $(R + 1)R = 12 < 13 < 16 = (R + 1)^2$). Note that for the paper's specific modular sequence $y_i = \langle u x_i \rangle_p$, a separate check of the boundary case $y_1 = R$ shows that one of the $R + 1$ differences does in fact lie strictly below $R$ (`Papers.arxiv_2508_10234.exists_yDiff_lt_sqrt`), even though that strict inequality does not follow from the telescoping sum alone.
   - **Counterexample (`Papers/arxiv_2508_10234/ThueRemarkAndErrata.lean`)**: `Papers.arxiv_2508_10234.pigeonhole_strict_lt_sqrt_counterexample` exhibits $p = 13$ (`Nat.Prime 13`, `13 % 4 = 1`, `R = Nat.sqrt 13 = 3`) and the strictly increasing sequence $0 < 4 < 7 < 10 < 13$, whose $R + 1 = 4$ positive differences $(4, 3, 3, 3)$ sum to $13$ while none is strictly less than $R = 3$.
   - **Sharp repaired step (`Papers/arxiv_2508_10234/TwoSquaresBookkeeping.lean`, `ThueRemarkAndErrata.lean`)**: Since $p < (R + 1)^2$, the sharp valid pigeonhole inference is that at least one of the $R + 1$ differences is $\le R$ (`exists_yDiff_le_sqrt`, `pigeonhole_le_sqrt_repaired`). The subsequent case analysis (`main.tex:59-65`) uses only $1 \le p - y_R \le R$ and $1 \le y_{i+1} - y_i \le R$ to identify differences among $\{x_1, \dots, x_R\} = \{1, \dots, R\}$, and therefore establishes $y_1 \le R$ unconditionally (`ySeq_zero_le_sqrt`).

## Source & Attribution

- **Title**: *An Unimaginative Proof of Fermat's Two Squares Theorem*
- **Author(s)**: Gennady Bachman
- **Copyright**: Copyright © 2025 Gennady Bachman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.10234 (`arXiv:2508.10234v1`); arXiv math.HO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical statements, definitions, constructions, and proof arguments in `main.tex` (`arXiv:2508.10234v1`) unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Quadratic residue `-1` via reciprocal pairing (`main.tex:47-48`)**: partitions `{2, ..., p - 2}` into `(p - 3) / 2` (an odd number of) reciprocal pairs `{u, v}` with `u * v ≡ 1 (mod p)`, rules out any 2-element partition with `u' * v' ≡ -1 (mod p)`, extracts `u ∈ {2, ..., p - 2}` with `p ∣ u ^ 2 + 1`, and verifies that `-1` must be a quadratic residue modulo any prime `p = a^2 + b^2`.
2. **Simultaneous existence and uniqueness of `p = a^2 + b^2` (`main.tex:38-66`)**: builds the sorted sequence `0 < y_0 < y_1 < ... < y_{R-1} < p` (`R = ⌊√p⌋`) of residues `(u * x) % p` (`1 ≤ x ≤ R`) and induced partners `x_i`, proves equivalence of the theorem with `y_0 ≤ R < y_1`, proves `R < y_1` by parity contradiction on `(y_1 - y_0)^2 + (x_0 - x_1)^2`, and proves `y_0 ≤ R` from consecutive differences (using the sharp `≤ R` pigeonhole bound from `p < (R + 1)^2`; see `## Formalization Notes`).
3. **Remark 2 and Thue's inequality (`main.tex:69-75`)**: models the least nonnegative residue `⟨n⟩_m` via `((n : ℤ) : ZMod m).val`, proves `min_{1 ≤ x < √p} ⟨u x⟩_p = y_0 < √p`, specializes Thue's lemma (`min_{1 ≤ |x| ≤ √m} ⟨a x⟩_m < √m`) proved in `PaperLib.NumberTheory.ModularRoots.ThueLemma`, and deduces a sum-of-two-squares representation from Thue's lemma.

## Module Map

| Module | Source Location (`main.tex`) | Key Declarations (`Papers.arxiv_2508_10234.*`) |
|:--- |:--- |:--- |
| `QuadraticResidueNegOne.lean` | Lines 47–48 (pairing proof of `u^2 ≡ -1 (mod p)` & necessity) | `innerResidueSet`, `modInv`, `invPartition_is_odd_pair_partition`, `no_negOnePairPartition`, `exists_sq_add_one_dvd`, `exists_sq_eq_neg_one_of_eq_sq_add_sq` |
| `TwoSquaresSequence.lean` | Lines 49–52 (sorted residue sequence and reduction) | `eq_sq_add_sq_bounds`, `eq_sq_add_sq_mod_dichotomy`, `yVal`, `ySeq`, `xSeq`, `twoSquares_iff_ySeq_zero_le_and_lt_one` |
| `TwoSquaresBookkeeping.lean` | Lines 38–43 (Theorem), lines 53–66 (uniqueness & existence) | `sqrt_lt_ySeq_one`, `yExt`, `yDiff`, `exists_yDiff_le_sqrt`, `ySeq_zero_le_sqrt`, `fermat_two_squares`, `fermat_two_squares_unique_ordered`, `fermat_two_squares_unique_sym2` |
| `ThueRemarkAndErrata.lean` | Lines 69–75 (Remark 2) & lines 57–59 (pigeonhole note) | `posSearchDomain`, `min_mod_residue_lt_sqrt`, `remark_thue_min_lt_sqrt`, `two_squares_from_thue`, `pigeonhole_strict_lt_sqrt_counterexample`, `pigeonhole_le_sqrt_repaired` |
| `PaperLib.NumberTheory.ModularRoots.ThueLemma` | Remark 2 citation (`\cite{Th}`, `\cite[Lemma 2.13]{NZM}`) | `Int.exists_thue_congruence`, `ZMod.exists_thue_val_intCast_lt_sqrt`, `ZMod.thue_min_val_intCast_lt_sqrt` |
