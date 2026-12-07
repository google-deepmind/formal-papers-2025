# Formalization of `arXiv:2511.06689`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sudip Bera, *"A combinatorial proof of the trace Cayley-Hamilton theorem"* (`arXiv:2511.06689`), proving the combinatorial constructions, intermediate identities, `2 × 2` analysis, and main trace Cayley-Hamilton theorems under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with the Case-1 upper-bound repair for `1 ≤ r ≤ n` detailed in [Formalization Notes](#formalization-notes).

## Formalization Notes

### Upper Summation Bound in the `1 ≤ r ≤ n` Trace Cayley-Hamilton Identity

- **Source location**: `Trace-Cayle-7.tex` (`arXiv:2511.06689`):
  - Abstract (`Trace-Cayle-7.tex:73-77`)
  - Section 1, Equation (2) (`Trace-Cayle-7.tex:120-124`)
  - Section 2, Theorem 2.1(2) (`Trace-Cayle-7.tex:225`)
- **Note**: In the three locations above, the identity for `1 ≤ r ≤ n` is written with upper summation index `n - 1`, namely:
  $$\mathrm{Tr}(A^r) + \mathrm{Tr}(A^{r-1}) d_1 + \cdots + \mathrm{Tr}(A^{r-(n-1)}) d_{n-1} + r d_r = 0.$$
  By contrast, Theorem 2.2(2) (`Trace-Cayle-7.tex:233`), the `n = 2` verification in Example 2.1 (`Trace-Cayle-7.tex:419-431`), and the Section 3 proof (`Trace-Cayle-7.tex:808-812`) terminate the sum at `k = r - 1` (`c_1 \ell_{r-1}`, i.e., `\mathrm{Tr}(A) d_{r-1}`). When `r < n`, the literal `n - 1` upper bound includes terms with `k ≥ r` (producing negative matrix exponents for `k > r`, and double-counting the `k = r` term with `\mathrm{Tr}(A^0) = n` when `r ≤ n - 1`).
- **Counterexample (`n = 3, A = I_3, r = 2`)**: When `n = 3` and `r = 2`, all indices `k ∈ {1, 2}` satisfy `k ≤ r`, so every power `A^{2 - k}` has nonnegative exponent. For `A = 1 : Matrix (Fin 3) (Fin 3) ℤ` (which is invertible, `IsUnit A.det`, with `p_A(λ) = (λ - 1)^3 = λ^3 - 3 λ^2 + 3 λ - 1`, so `d_1 = -3`, `d_2 = 3`, and `\mathrm{Tr}(A^m) = 3`), the literal expression evaluates to:
  $$\mathrm{Tr}(A^2) + \mathrm{Tr}(A^1) d_1 + \mathrm{Tr}(A^0) d_2 + 2 d_2 = 3 + 3(-3) + 3(3) + 2(3) = 9 \neq 0.$$
  This is proved under standard Lean axioms in [`Papers.arxiv_2511_06689.literal_trace_cayley_hamilton_le_counterexample_three_two`](Papers/arxiv_2511_06689/TraceCayleyHamilton.lean) and generalized to the refutation [`Papers.arxiv_2511_06689.not_literal_trace_cayley_hamilton_le`](Papers/arxiv_2511_06689/TraceCayleyHamilton.lean).
- **Formalization**: Replacing the upper summation bound `n - 1` by `r - 1` (`Finset.Ico 1 r`) restores the identity for every finite square matrix `A` over a commutative ring and all `1 ≤ r ≤ n`:
  $$\mathrm{Tr}(A^r) + \sum_{k=1}^{r-1} \mathrm{Tr}(A^{r-k}) d_k + r d_r = 0.$$
  This sharp form is proved in [`Papers.arxiv_2511_06689.trace_cayley_hamilton_le`](Papers/arxiv_2511_06689/TraceCayleyHamilton.lean), and its hypotheses are verified jointly on a non-diagonal invertible `3 × 3` integer matrix in [`Papers.arxiv_2511_06689.trace_cayley_hamilton_nonvacuity`](Papers/arxiv_2511_06689/TraceCayleyHamilton.lean).

## Source & Attribution

- **Title**: *A combinatorial proof of the trace Cayley-Hamilton theorem*
- **Author(s)**: Sudip Bera
- **Copyright**: Copyright © 2025 Sudip Bera (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.06689 (`arXiv:2511.06689v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

- [`Papers/arxiv_2511_06689.lean`](Papers/arxiv_2511_06689/): umbrella module exporting all formalized sections under `namespace Papers.arxiv_2511_06689`.
- [`Defs.lean`](Papers/arxiv_2511_06689/Defs.lean): directed walks (`Walk`), closed walks (`ClosedWalk`), total closed-walk weight `closedWalkWeightSum` ($c_r$), concrete directed cycles (`Equiv.Perm.ConcreteCycle`), linear subdigraphs (`LinearSubdigraph`), signed linear-subdigraph sums `lsdSignedWeightSum` ($\ell_r$), and the correspondence between simple closed walks and pointed concrete cycles (`ClosedWalk.toConcreteCycle`, `concreteCycleToClosedWalk`).
- [`CharpolyAndWalks.lean`](Papers/arxiv_2511_06689/CharpolyAndWalks.lean): bijection `linearSubdigraphVerticesEquivPerm` between linear subdigraphs covering a vertex subset and permutations, principal-minor and determinant expansions (`principalMinor_eq_sum_linearSubdigraph`, `det_eq_sum_linearSubdigraph`, `principalMinorSum_eq_sum_linearSubdigraph`), characteristic polynomial coefficient formula (`coeff_charpoly_sub_eq_lsdSignedWeightSum`), matrix power entry formula (`pow_apply_eq_sum_walk_weight`), and trace identity (`trace_pow_eq_closedWalkWeightSum`).
- [`Involution.lean`](Papers/arxiv_2511_06689/Involution.lean): ordered pairs `WalkLsdPair V r` of nonempty closed walks and linear subdigraphs of total length `r`, partition into `IsGood` and `IsBad`, and the sign-reversing fixed-point-free involution `badInvolution` proving `sum_badPairs_eq_zero`.
- [`TraceCayleyHamilton.lean`](Papers/arxiv_2511_06689/TraceCayleyHamilton.lean): explicit $r$-to-$1$ GOOD-pair bijection (`goodPairEquivVertexInLsd`, `sum_goodPairs_eq`), master convolution identity (`sum_walkLsdPair_weight_add_mul_lsd`), Theorem 2.2 (`combinatorial_trace_cayley_hamilton_gt`, `combinatorial_trace_cayley_hamilton_le`), Theorem 2.1 (`trace_cayley_hamilton_gt`, repaired `trace_cayley_hamilton_le`), the `n = 3, A = 1, r = 2` counterexample and universal refutation for the literal `n - 1` upper bound, and a non-diagonal `3 × 3` witness (`trace_cayley_hamilton_nonvacuity`).
- [`ExampleTwoByTwo.lean`](Papers/arxiv_2511_06689/ExampleTwoByTwo.lean): complete `2 × 2` matrix analysis (`twoByTwoMatrix`) for `r = 1, 2, 3`, classifying linear subdigraphs on `Fin 2`, enumerating the `2, 4, 8` closed walks of lengths `1, 2, 3` (`closedWalkEquivFun`), verifying individual figure weights and `c_1, c_2, c_3, \ell_1, \ell_2`, and proving the explicit trace identities plus a concrete integer witness.

### Shared Upstream Imports

- `PaperLib.Combinatorics.PermCycle.Basic` (`Equiv.Perm.ConcreteCycle`, `Equiv.Perm.concreteCycles`, `TauCeti.orbitCount`)
- `PaperLib.LinearAlgebra.Charpoly.PrincipalMinor` (`Matrix.principalMinor`, `Matrix.principalMinorSum`, `Matrix.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum`)

## Source Correspondence

Compiled source: `Trace-Cayle-7.tex` (up to `\end{document}` at line 1154; commented `\iffalse...\fi` material at lines 980–1118 is excluded).

| Source Item (`Trace-Cayle-7.tex`) | Lean Declaration(s) | Notes |
|:--- |:--- |:--- |
| Sec. 1 digraph, walks, $\ell_r$, $c_r$ (`L132-206`) | `Walk`, `ClosedWalk`, `LinearSubdigraph`, `lsdSignedWeightSum`, `closedWalkWeightSum` | Over any finite vertex type `V` and commutative semiring/ring `K` |
| Eq. (3) (`L145-148`) | `det_eq_sum_linearSubdigraph` | Derived from `principalMinor_eq_sum_linearSubdigraph` at `Finset.univ` |
| Eq. (6) (`L171-174`) | `principalMinorSum_eq_sum_linearSubdigraph` | Fiberwise over `i`-subsets of `V` |
| Lemma 1.1 (`L176-182`) | `coeff_charpoly_sub_eq_lsdSignedWeightSum` | Generalized to `0 ≤ i ≤ Fintype.card V` |
| Remark 1.2 (`L197-200`) | `coeff_charpoly_sub_eq_lsdSignedWeightSum` | Explanatory remark on Lemma 1.1 |
| Lemma 1.3 (`L207-209`) | `pow_apply_eq_sum_walk_weight` | Generalized to all `k : ℕ` |
| Lemma 1.4 (`L210-212`) | `trace_pow_eq_closedWalkWeightSum` | Follows from `pow_apply_eq_sum_walk_weight` |
| Remark 1.5 (`L216-218`) | `trace_pow_eq_closedWalkWeightSum` | Explanatory remark on Lemma 1.4 |
| Theorem 2.1(1) (`L221-224`) | `trace_cayley_hamilton_gt` | `r > n` case |
| Theorem 2.1(2) (`L225`) | `trace_cayley_hamilton_le`, `literal_trace_cayley_hamilton_le_counterexample_three_two`, `not_literal_trace_cayley_hamilton_le` | Literal `n - 1` upper bound refuted; sharp `r - 1` bound (`Finset.Ico 1 r`) proved ([Formalization Notes](#formalization-notes)) |
| Theorem 2.2 (`L229-235`) | `combinatorial_trace_cayley_hamilton_gt`, `combinatorial_trace_cayley_hamilton_le` | Proved via `badInvolution` and `goodPairEquivVertexInLsd` |
| Example 2.1 (`L237-547`, Figures 1–7) | `twoByTwoMatrix`, `linearSubdigraphsOfLength_fin2_one`, `linearSubdigraphsOfLength_fin2_two`, `card_closedWalk_fin2`, `closedWalk1_weights`, `closedWalk2_weights`, `closedWalk3_weights`, `example_twoByTwo_r_eq_one`, `_two`, `_three` | Also matches all TikZ walk and linear-subdigraph enumerations; caption of Figure 5 (`L384`) prints "length 1" for length-2 walks |
| Sec. 3 (`L555-977`, Figures 8–9) | `badInvolution`, `badInvolution_involutive`, `badInvolution_ne`, `weight_badInvolution`, `sum_badPairs_eq_zero`, `goodPairEquivVertexInLsd`, `sum_goodPairs_eq` | Sign-reversing involution on BAD pairs and $r$-to-$1$ bijection on GOOD pairs |
