# Recognizing Numbers (`arXiv:2502.07314`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Pranshu Gaba and Arnab Sur, *"Recognizing Numbers"* (`arXiv:2502.07314`), characterizing subsets of additive and multiplicative monoids over $\mathbb{N}$, $\mathbb{Z}$, $\mathbb{Q}$, $\mathbb{R}$, and $\mathbb{C}$ recognizable by finite monoids.

## Source & Attribution

- **Title**: *Recognizing Numbers*
- **Author(s)**: Pranshu Gaba, Arnab Sur
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2502.07314 (`arXiv:2502.07314v1`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_2502_07314.lean`: Root export module re-exporting all five submodules.
- `Papers/arxiv_2502_07314/Defs.lean`: Section 2 preliminaries — recognizability by finite monoids (`IsRecognizedBy`, `IsRecognizable`, `recSet`, additive variants), Boolean closure (`prop:closure-properties-rec`), bridge to `Cslib` regular languages (`Cslib.Computability.Languages.SyntacticMonoid` / `Language.IsRegular.iff_finite_monoid`), idempotent monoids, monoid zeros, arbitrary divisibility (`def:arbitrarily-divisible`), periodicity predicates, and finite-support sequence monoids `NatSeq` ($N^*$) and `IntSeq` ($Z^*$).
- `Papers/arxiv_2502_07314/AdditiveMonoids.lean`: Section 3 (`sec:additive-monoids`) — complete characterizations of $\mathrm{Rec}(\mathbb{N}, +)$, $\mathrm{Rec}(\mathbb{Z}, +)$, $\mathrm{Rec}(\mathbb{Q}_{\ge 0}, +)$, $\mathrm{Rec}(\mathbb{Q}, +)$, $\mathrm{Rec}(\mathbb{R}, +)$, $\mathrm{Rec}(\mathbb{C}, +)$, and $\mathrm{Rec}(\mathbb{R}_{\ge 0}, +)$ (Table 1, Propositions `prop:arbitrarily-divisible-monoid` and `prop:Rec-arbitrarily-divisible-group-trivial`, Remark `rem:arbitrarily-divisible-monoid-rationals`).
- `Papers/arxiv_2502_07314/MultiplicativeGeneral.lean`: Section 4.0 — monoids with adjoined zero (`prop:monoids-with-zero-rec`), Mezei's theorem (`thm:mezei`), sign-product decomposition (`rem:Rec-multiplicative-monoids-with-negatives`), exact characterizations of $\mathrm{Rec}(\mathbb{R}, \times)$ and $\mathrm{Rec}(\mathbb{C}, \times)$ (`rem:rec-reals-and-complex-under-multipication`), finite-index quotient factorization for `FreeMonoid A`, `A →₀ ℕ`, and `A →₀ ℤ` (`lem:infinitely-generated-rec-morphism`, `prop:pi-tilde-rec`), and uncountability of $\mathrm{Rec}(A^*)$ via `MonoidM3` (`rem:rec-infinite-generated-free-monoid-uncountable`).
- `Papers/arxiv_2502_07314/MultiplicativeNat.lean`: Section 4.1 — prime-factorization isomorphism $(\mathbb{N}_+, \times, 1) \simeq^* N^*$, Proposition `prop:non-recognizable-subsets-of-N*` (exact Part 1, compiling counterexamples, sharp $\mathcal{P}(0)$ / $\neg \mathcal{P}(0)$ iff repairs, and bounded-prefix versions for Parts 2–3), non-recognizability of perfect squares and even-length sequences, and uncountability of $\mathrm{Rec}(N^*)$, $\mathrm{Rec}(\mathbb{N}_+, \times)$, and $\mathrm{Rec}(\mathbb{Z}, \times)$.
- `Papers/arxiv_2502_07314/MultiplicativeRat.lean`: Section 4.2 — signed prime-factorization isomorphism $(\mathbb{Q}_{>0}, \times, 1) \simeq^* Z^*$, Proposition `prop:Rec-Z*-sequence-lenth-unbounded` and its infinite prime-factors corollary, Proposition `prop:Z*-unrecognizable` (compiling counterexamples, sharp $\mathcal{P}(0)$ / $\neg \mathcal{P}(0)$ iff repairs, and bounded-prefix versions), uncountability of $\mathrm{Rec}(Z^*)$, $\mathrm{Rec}(\mathbb{Q}_{>0}, \times)$, and $\mathrm{Rec}(\mathbb{Q}, \times)$ (with counterexamples documenting the paper's `S(X)` / `{(0, 1)}` remark), and unconditional joint non-vacuity witnesses (`nonvacuity_witnesses`).

## Paper-to-Lean Coverage

All declarations live in `namespace Papers.arxiv_2502_07314`.

| Paper reference (`main.tex`) | Lean declaration(s) |
| --- | --- |
| §2 Recognizability & surjectivity (`107-112`) | `IsRecognizedBy`, `IsRecognizable`, `recSet`, `isRecognizable_iff_surjective`, `isRecognizable_freeMonoid_iff_isRegular` (via `Cslib`) |
| Proposition `prop:closure-properties-rec` (`114-119`) | `IsRecognizable.union`, `IsRecognizable.inter`, `IsRecognizable.compl`, additive versions |
| §2 Idempotents & unique zero (`87-96`) | `IsIdempotentMonoid`, `IsMonoidZero`, `isMonoidZero_unique` |
| §3.1 & Table 1: $(\mathbb{Z}_{\ge 0}, +, 0)$ (`129-149`) | `freeMonoidUnitMulEquivNat`, `isAddRecognizable_nat_iff_isRegular_unary`, `isAddRecognizable_nat_iff_isUltimatelyPeriodic` |
| §3.2 & Table 1: $(\mathbb{Z}, +, 0)$ (`129-164`) | `isAddRecognizable_int_iff_isPeriodic` |
| Definition `def:arbitrarily-divisible` (`173-176`) | `IsArbitrarilyDivisible`, `IsAddArbitrarilyDivisible` |
| Proposition `prop:arbitrarily-divisible-monoid` (`180-196`) | `isIdempotentElem_map_of_isArbitrarilyDivisible`, `isIdempotentMonoid_mrange_of_isArbitrarilyDivisible` |
| Remark `rem:arbitrarily-divisible-monoid-rationals` (`198-207`) | `map_pow_eq_of_isArbitrarilyDivisible`, `map_root_eq_of_isArbitrarilyDivisible`, `map_root_pow_eq_of_isArbitrarilyDivisible` |
| §3.3 & Table 1: $(\mathbb{Q}_{\ge 0}, +, 0)$ (`209-216`) | `isAddArbitrarilyDivisible_nnrat`, `map_pos_eq_map_one_nnrat`, `addRecSet_nnrat` |
| Proposition `prop:Rec-arbitrarily-divisible-group-trivial` (`224-237`) | `map_eq_one_of_isArbitrarilyDivisible_group`, `recSet_of_isArbitrarilyDivisible_group`, `addRecSet_of_isAddArbitrarilyDivisible_group` |
| §3.4 & Table 1: $\mathbb{Q}, \mathbb{R}, \mathbb{C}$ under `+` (`219-222`) | `addRecSet_rat`, `addRecSet_real`, `addRecSet_complex` |
| §3.5 & Table 1: $(\mathbb{R}_{\ge 0}, +, 0)$ (`239-246`) | `isAddArbitrarilyDivisible_nnreal`, `map_pos_eq_map_one_nnreal`, `addRecSet_nnreal` |
| Proposition `prop:monoids-with-zero-rec` (`253-260`) | `isRecognizable_withZero_iff`, `recSet_withZero`, `mulEquivWithZeroNonzero`, `isRecognizable_iff_nonzero` |
| Theorem `thm:mezei` (Mezei) (`268-273`) | `isRecognizable_pi_iff`, `isRecognizable_prod_iff` |
| Remark `rem:Rec-multiplicative-monoids-with-negatives` (`275-278`) | `intUnitsMulEquivZMod2`, `recSet_intUnits`, `nonzeroMulEquivPosProdSign`, `isRecognizable_iff_pos_neg` |
| Remark `rem:rec-reals-and-complex-under-multipication` (`280-287`) | `recSet_posReal`, `recSet_nonzeroComplex`, `recSet_real_mul`, `recSet_complex_mul` |
| Lemma `lem:infinitely-generated-rec-morphism` (`292-305`) | `exists_quotient_factorization_freeMonoid`, `exists_quotient_factorization_finsupp_nat`, `exists_quotient_factorization_finsupp_int` |
| Proposition `prop:pi-tilde-rec` (`307-319`) | `exists_finite_index_setoid_freeMonoid`, `exists_finite_index_setoid_finsupp_nat`, `exists_finite_index_setoid_finsupp_int` |
| Remark `rem:rec-infinite-generated-free-monoid-uncountable` (`321-324`) | `MonoidM3`, `isRecognizedBy_monoidM3_of_image`, `uncountable_recSet_freeMonoid` |
| §4.1 Prime-factorization isomorphism (`330-350`) | `nthPrime`, `pnatMulEquivNatSeq`, `posIntMulEquivPNat`, `isRecognizable_pnat_iff_natSeq` |
| Proposition `prop:non-recognizable-subsets-of-N*` (`356-374`) | `not_isAddRecognizable_natSeq_len`, `not_isAddRecognizable_natSeq_forall_iff`, `not_isAddRecognizable_natSeq_exists_iff`, `not_isAddRecognizable_natSeq_forall_prefix`, `not_isAddRecognizable_natSeq_exists_prefix` (see Formalization Notes) |
| §4.1 Applications & uncountability (`376-378`) | `not_isRecognizable_perfectSquares_pnat`, `not_isAddRecognizable_natSeq_even_len`, `uncountable_addRecSet_natSeq`, `uncountable_recSet_pnat`, `uncountable_recSet_int_mul` |
| §4.2 Signed prime-factorization isomorphism (`382-392`) | `posRatMulEquivIntSeq`, `isRecognizable_posRat_iff_intSeq` |
| Proposition `prop:Rec-Z*-sequence-lenth-unbounded` (`396-406`) | `exists_intSeqLen_gt_of_isAddRecognizable`, `infinite_primeFactors_of_isRecognizable_posRat` |
| Proposition `prop:Z*-unrecognizable` (`410-417`) | `not_isAddRecognizable_intSeq_forall_iff`, `not_isAddRecognizable_intSeq_exists_iff`, `not_isAddRecognizable_intSeq_forall_prefix`, `not_isAddRecognizable_intSeq_exists_prefix` (see Formalization Notes) |
| §4.2 Uncountability of $\mathrm{Rec}(Z^*)$ (`419-424`) | `uncountable_addRecSet_intSeq`, `uncountable_recSet_posRat`, `uncountable_recSet_rat_mul` (see Formalization Notes) |

## Formalization Notes

Three minor points in `main.tex` (`arXiv:2502.07314`) require precision when formalized literally; in each case we provide both compiling Lean counterexamples to the literal reading and complete proofs of the sharp corrected statements and intended conclusions.

1. **Zero-entry boundary condition in Proposition `prop:non-recognizable-subsets-of-N*` Parts 2–3 (`main.tex:356-362`).**
   For a finite-support sequence $\sigma \in N^*$ (where $\sigma(i) = 0$ for all $i > |\sigma|$), the literally stated universal quantification over all coordinates $\{\sigma \in N^* \mid \forall i,\; \mathcal{P}(\sigma(i))\}$ is empty (hence recognizable) whenever $\neg \mathcal{P}(0)$, and the existential quantification $\{\sigma \in N^* \mid \exists i,\; \mathcal{P}(\sigma(i))\}$ is all of $N^*$ (hence recognizable) whenever $\mathcal{P}(0)$.
   - Compiling counterexamples: `Papers.arxiv_2502_07314.isAddRecognizable_natSeq_forall_odd_counterexample` ($\mathcal{P} = \mathrm{Odd}$) and `Papers.arxiv_2502_07314.isAddRecognizable_natSeq_exists_even_counterexample` ($\mathcal{P} = \mathrm{Even}$).
   - Exact sharp characterizations: for every non-trivial property $\mathcal{P}$ of $\mathbb{N}$, Part 2 is non-recognizable if and only if $\mathcal{P}(0)$ (`Papers.arxiv_2502_07314.not_isAddRecognizable_natSeq_forall_iff`), and Part 3 is non-recognizable if and only if $\neg \mathcal{P}(0)$ (`Papers.arxiv_2502_07314.not_isAddRecognizable_natSeq_exists_iff`).
   - Bounded-prefix interpretation: when quantification is restricted to the active prefix $1 \le i \le |\sigma|$, both statements hold unconditionally for every non-trivial $\mathcal{P}$ (`Papers.arxiv_2502_07314.not_isAddRecognizable_natSeq_forall_prefix` and `Papers.arxiv_2502_07314.not_isAddRecognizable_natSeq_exists_prefix`). Part 1 (`not_isAddRecognizable_natSeq_len`) holds unconditionally as stated.

2. **Zero-entry boundary condition in Proposition `prop:Z*-unrecognizable` Parts 1–2 (`main.tex:410-417`).**
   The same phenomenon occurs for finite-support integer sequences $\sigma \in Z^*$: under unbounded quantification over all coordinates $i \in \mathbb{N}_+$, Part 1 is empty whenever $\neg \mathcal{P}(0)$ and Part 2 is all of $Z^*$ whenever $\mathcal{P}(0)$.
   - Compiling counterexamples: `Papers.arxiv_2502_07314.isAddRecognizable_intSeq_forall_odd_counterexample` ($\mathcal{P} = \mathrm{Odd}$) and `Papers.arxiv_2502_07314.isAddRecognizable_intSeq_exists_even_counterexample` ($\mathcal{P} = \mathrm{Even}$).
   - Exact sharp characterizations: `Papers.arxiv_2502_07314.not_isAddRecognizable_intSeq_forall_iff` ($\neg \mathrm{IsAddRecognizable} \iff \mathcal{P}(0)$) and `Papers.arxiv_2502_07314.not_isAddRecognizable_intSeq_exists_iff` ($\neg \mathrm{IsAddRecognizable} \iff \neg \mathcal{P}(0)$).
   - Bounded-prefix interpretation ($1 \le i \le |\sigma|$): both hold unconditionally for every non-trivial property $\mathcal{P}$ of $\mathbb{Z}$ (`Papers.arxiv_2502_07314.not_isAddRecognizable_intSeq_forall_prefix` and `Papers.arxiv_2502_07314.not_isAddRecognizable_intSeq_exists_prefix`).

3. **Intermediate witness family $S(X)$ in the uncountability argument for $\mathrm{Rec}(Z^*)$ (`main.tex:419-424`).**
   The conclusion that $\mathrm{Rec}(Z^*)$ (and hence $\mathrm{Rec}(\mathbb{Q}_{>0}, \times)$ and $\mathrm{Rec}(\mathbb{Q}, \times)$) is uncountable is true, and we prove it directly via the distinct parity homomorphisms $Z^* \to (\mathbb{Z}/2\mathbb{Z}, +)$ summing coordinates over subsets $A \subseteq \mathbb{N}_+$ (`Papers.arxiv_2502_07314.uncountable_addRecSet_intSeq`, `uncountable_recSet_posRat`, `uncountable_recSet_rat_mul`). However, the intermediate claim in `main.tex:420-423` that $\{(0, 1)\}$ is recognizable in $(\mathbb{Z}^2, +)$ and that $S(X) = \{\sigma \in Z^* \mid \sum_{n \in X} \sigma(n) = 1 \land \sum_{n \notin X} \sigma(n) = 0\}$ belongs to $\mathrm{Rec}(Z^*)$ does not hold, because every non-empty recognizable subset of $(\mathbb{Z}, +)$ is periodic and therefore infinite.
   - Compiling counterexamples: `Papers.arxiv_2502_07314.not_isAddRecognizable_singleton_int_prod` (proving $\{(0, 1)\} \notin \mathrm{Rec}(\mathbb{Z} \times \mathbb{Z}, +)$) and `Papers.arxiv_2502_07314.not_isAddRecognizable_paper_witness_intSeq` (proving $S(A) \notin \mathrm{Rec}(Z^*)$ for every nonempty $A \subseteq \mathbb{N}_+$).
