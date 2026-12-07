# Permutation patterns in streams (`arXiv:2507.11291v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Permutation patterns in streams*
- **Author(s)**: Benjamin Aram Berendsohn
- **Source**: https://arxiv.org/abs/2507.11291v2
- **Source Paper License**: CC-BY-4.0 (https://creativecommons.org/licenses/by/4.0/)
- **Copyright**: Copyright © 2025 Benjamin Aram Berendsohn (retained under CC-BY-4.0).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source work. No endorsement by or affiliation with the original authors or copyright holders is implied.

Lean 4 (`v4.36.0`) formalization of Benjamin Aram Berendsohn, *Permutation patterns in streams*
(`arXiv:2507.11291v2`). Every theorem, lemma, proposition, observation, algorithm, and invariant in
the manuscript is formally verified without `sorry`, using only standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), and the Section 6 open conjecture (Conjecture 6.1) is stated
strictly as a `Prop` definition (`Papers.arxiv_2507_11291.sizeThreeSpaceConjecture`).

## Source, Licensing & Attribution

- **Title**: *Permutation patterns in streams*
- **Source Paper Author(s)**: Benjamin Aram Berendsohn
- **Source Paper Copyright**: Copyright © 2025 Benjamin Aram Berendsohn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.11291v2 (`arXiv:2507.11291v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC-BY-4.0`, https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization Author(s)**: Google DeepMind
- **Formalization Code License**: Apache License 2.0 (`Apache-2.0`, https://www.apache.org/licenses/LICENSE-2.0)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode, and Section 7 of Apache-2.0).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from `arXiv:2507.11291v2`. No endorsement by or affiliation with the original author or copyright holder is implied.

## Upstream Libraries Reused

This formalization builds directly on canonical upstream abstractions rather than redefining
streaming or communication-complexity primitives:

- **Mathlib**: `Equiv.Perm`, `Fin`, `OrderEmbedding`, `Finset`, `Nat.clog`, `Nat.sqrt`,
  `Real.logb`, and `Fintype`.
- **CSLib** (`Cslib.Streaming.Algorithm`): `Cslib.Streaming.Algorithm`, `Algorithm.run`,
  `Algorithm.state`, `Algorithm.toMultiPass`, and `Algorithm.SpaceLE`.
- **cslib-frontier** (`CslibFrontier.CommunicationComplexity.Basic`,
  `CslibFrontier.CommunicationComplexity.Disjointness`): `BitString`, `Protocol`,
  `ecomplexityFun`, `disjointness`, and the exact deterministic communication complexity bound
  `ecomplexityFun_disjointness` ($\mathrm{DCC}(\mathrm{Disj}_n) = n + 1$, Kushilevitz and Nisan
  1997, Example 1.21).

## Module Overview

All declarations live in `namespace Papers.arxiv_2507_11291` and are re-exported by
`Papers/arxiv_2507_11291.lean`.

| Module | Contents |
|---|---|
| `Papers/arxiv_2507_11291/Defs.lean` | Pattern containment, monotone patterns, complement/reverse symmetries, `IsPermStream`, `IsSeqStream`, `ppmProblem`, `seqPpmProblem`, multi-pass streaming space complexity (`SolvableInSpace`, `minPassSpace`, `minSpace`), `disjFun`, `intersectsFun`, $k$-hardness (`IsKHard`), and one-way two-party protocols (`OneWayProtocol`, `minOneWayComm`). |
| `Papers/arxiv_2507_11291/Prelims.lean` | Section 2: Theorem 2.1 (`DCC(Disj_n) = n + 1`, `DCC(Intersects_n) = n + 1`), Lemma 2.2 (streaming lower bound from $k$-$Q$-hardness), Lemma 2.3 (complement invariance), Observation 2.4 (reversal transpose & symmetric-$Q$ preservation + asymmetric counterexample). |
| `Papers/arxiv_2507_11291/Reductions.lean` | Section 4: Lemma 4.1 (one-step pattern extension reductions for 1-pass space, $p$-pass space, and $k$-$Q$-hardness) plus domain-length monotonicity. |
| `Papers/arxiv_2507_11291/Monotone.lean` | Section 3 (part 1): Lemma 3.1 ($k \lceil \log_2 n \rceil$-bit upper bound for monotone patterns, with `(1, 1)` SequencePPM boundary witness), order-2 Davenport–Schinzel bound ($2s - 1$), and Lemma 3.3 ($\Omega(\log n)$ for monotone $k \ge 2$). |
| `Papers/arxiv_2507_11291/MonotoneLarge.lean` | Section 3 (part 2) & Section 1: Lemma 3.2 ($\Omega(k \log n)$ for monotone $k \ge 4$, $n > k^2$), Theorem 1.2 ($\Theta(k \log n)$ for monotone $k \ge 2$ on `PPM` and `SequencePPM`), and Theorem 1.1 ($\Omega(\log n)$ for all patterns of length $k \ge 2$). |
| `Papers/arxiv_2507_11291/LowerBoundsSeq.lean` | Section 4: Lemma 4.2 ($\Omega(n/p)$ for non-monotone length-3 `SequencePPM`), Theorem 4.3 and Theorem 1.3 ($\Omega_\pi(n/p)$ and $\Omega_\pi(n)$ for all non-monotone `SequencePPM`), and the `not_isKHard_disj_pat4231_four` witness. |
| `Papers/arxiv_2507_11291/LowerBoundsPerm.lean` | Section 4.1: Lemmas 4.5 (`4231`, `4213`, `4132`, `4123`), 4.6 (`4312`), and 4.7 (`3142`, `2143`); Theorem 4.4 and Theorem 1.4 ($\Omega_\pi(n/p)$ and $\Omega_\pi(n)$ for all non-monotone $k \ge 4$ `PPM`). |
| `Papers/arxiv_2507_11291/Algo312.lean` | Section 5.1: Algorithm 1 (`alg312`), Lemma 5.1 (`alg312_inv_prefix`), and the $O(\sqrt{n \log n})$-bit 1-pass algorithms for `312-PPM_n` and `132-PPM_n`. |
| `Papers/arxiv_2507_11291/Algo213Inv.lean` | Section 5.2 (part 1): 4-part streaming algorithm `alg213` for `213-PPM_n`, full inductive prefix invariant `alg213_inv_full`, and explicit state-space cardinality bound `card_state213_le`. |
| `Papers/arxiv_2507_11291/Algo213.lean` | Section 5.2 (part 2) & Section 1: soundness/completeness of `alg213`, $O(\sqrt{n} \log n)$-bit 1-pass algorithms for `213-PPM_n` and `231-PPM_n`, and Theorem 1.5. |
| `Papers/arxiv_2507_11291/OneWay.lean` | Section 5.3 & Section 6: Proposition 5.2 (exact 1-bit one-way communication complexity + 0-bit boundary characterization), Conjecture 6.1 (`sizeThreeSpaceConjecture` + `sizeThreeSpaceConjecture_upper_half`), and concrete non-vacuity witnesses. |

## Paper-to-Lean Statement Map

Every claim in `arXiv:2507.11291v2` maps 1:1 to a declaration in `namespace Papers.arxiv_2507_11291`:

| Paper Item (`arXiv:2507.11291v2`) | Lean Declaration (`Papers.arxiv_2507_11291.*`) |
|---|---|
| Theorem 1.1 (Section 1) | `theorem_lb_easy`, `theorem_lb_easy_real`, `theorem_lb_easy_seq`, `theorem_lb_easy_seq_real` |
| Theorem 1.2 (Section 1) | `theorem_compl_mon`, `theorem_compl_mon_real` |
| Theorem 1.3 (Section 1) | `theorem_lb_non_mon_seq` |
| Theorem 1.4 (Section 1) | `theorem_lb_non_mon` |
| Theorem 1.5 (Section 1) | `theorem_ub_non_mon_3` |
| Theorem 2.1 (Kushilevitz–Nisan, Section 2.2) | `ecomplexityFun_disjFun`, `ecomplexityFun_intersectsFun` |
| Lemma 2.2 (Section 2.2) | `ecomplexityFun_le_of_solvableInSpace_of_isKHard`, `dcc_div_le_of_isKHard` |
| Lemma 2.3 (Section 2.3) | `minPassSpace_complement_ppm`, `minSpace_complement_ppm`, `minPassSpace_complement_seqPpm`, `minSpace_complement_seqPpm` |
| Observation 2.4 (Section 2.3) | `isKHard_reverse_ppm_transpose`, `isKHard_reverse_ppm_of_symm`, `isKHard_reverse_seqPpm_transpose`, `isKHard_reverse_seqPpm_of_symm` |
| Lemma 3.1 (Section 3) | `solvableInSpace_monotone_ppm`, `solvableInSpace_monotone_seqPpm` |
| Lemma 3.2 (Section 3) | `monotone_lb_ge_four` |
| Lemma 3.3 (Section 3) | `monotone_lb_ge_two` |
| Lemma 4.1 (Section 4) | `solvableInSpace_onePass_of_isOneStepExt_ppm`, `solvableInSpace_onePass_of_isOneStepExt_seqPpm`, `solvableInSpace_of_isOneStepExt_ppm`, `solvableInSpace_of_isOneStepExt_seqPpm`, `isKHard_of_isOneStepExt_ppm`, `isKHard_of_isOneStepExt_seqPpm` |
| Lemma 4.2 (Section 4) | `isKHard_intersects_seqPpm_of_nonMonotone_three`, `lemma_lb_non_mon_seq_3` |
| Theorem 4.3 (Section 4) | `theorem_lb_non_mon_seq_passes` |
| Theorem 4.4 (Section 4.1) | `theorem_lb_non_mon_passes` |
| Lemma 4.5 (Section 4.1) | `isKHard_intersects_ppm_4abc` |
| Lemma 4.6 (Section 4.1) | `isKHard_intersects_ppm_pat4312` |
| Lemma 4.7 (Section 4.1) | `isKHard_intersects_ppm_3142_or_2143` |
| Algorithm 1 (Section 5.1) | `State312`, `alg312` |
| Lemma 5.1 (Section 5.1) | `Inv312`, `alg312_inv_prefix` |
| Section 5.1 space bound | `solvableInSpace_pat312_ppm_param`, `solvableInSpace_pat312_ppm`, `solvableInSpace_pat132_ppm` |
| Section 5.2 algorithm & space bound | `State213`, `alg213`, `alg213_inv_full`, `card_state213_le`, `solvableInSpace_pat213_ppm`, `solvableInSpace_pat231_ppm` |
| Proposition 5.2 (Section 5.3) | `proposition_cc_ppm_easy_le`, `proposition_cc_ppm_easy_eq` |
| Conjecture 6.1 (Section 6) | `sizeThreeSpaceConjecture`, `sizeThreeSpaceConjecture_upper_half` |

## Formalization Notes

During formalization of `arXiv:2507.11291v2`, four boundary or polarity subtleties in the source
statements were identified, verified with compiling witnesses under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), and addressed with exact repaired statements so that every
downstream theorem holds unconditionally:

1. **Disjointness vs. set-intersection polarity (Section 2.2 and Lemmas 4.2, 4.5, 4.6, 4.7)**:
   Section 2.2 defines $\mathrm{Disj}_n(S, T)$ as $S \cap T = \emptyset$ (`disjFun n`) and defines
   $k$-$Q$-hardness with exact output agreement (`τ ∈ P.yes ↔ Q a b = true`), while the reductions
   in Section 4 produce streams containing $\pi$ if and only if $S \cap T \ne \emptyset$
   (`intersectsFun n`, the Boolean negation of `disjFun n`). Under literal uncomplemented
   `disjFun`, `4231-PPM_4` is not `1-(disjFun 1)`-hard (proved in
   `Papers.arxiv_2507_11291.not_isKHard_disj_pat4231_four`). Because deterministic communication
   complexity is invariant under Boolean complement (`Papers.arxiv_2507_11291.ecomplexityFun_not_eq`),
   $\mathrm{DCC}(\mathrm{Intersects}_n) = \mathrm{DCC}(\mathrm{Disj}_n) = n + 1$
   (`Papers.arxiv_2507_11291.ecomplexityFun_intersectsFun`), so stating the Section 4 hardness
   lemmas for `intersectsFun n` preserves all streaming lower bounds verbatim.

2. **Symmetry hypothesis in Observation 2.4**:
   Observation 2.4 states that if $\pi\text{-}\mathrm{PPM}_n$ is $k$-$Q$-hard then
   so is $\pi^{\mathrm{rev}}\text{-}\mathrm{PPM}_n$. Reversing an interleaved stream exchanges
   Alice's and Bob's chunks, yielding $k$-$Q^{\mathsf{T}}$-hardness
   (`Papers.arxiv_2507_11291.isKHard_reverse_ppm_transpose`), which recovers $k$-$Q$-hardness
   whenever $Q$ is symmetric (`Papers.arxiv_2507_11291.isKHard_reverse_ppm_of_symm`). For
   asymmetric $Q$, the unguarded claim fails: `Papers.arxiv_2507_11291.exists_asymmetric_not_isKHard_reverse_ppm`
   exhibits an explicit asymmetric $Q$ at $n = 7$, $\pi = 4123$ for which $\pi\text{-}\mathrm{PPM}_7$
   is $1$-$Q$-hard while $\pi^{\mathrm{rev}}\text{-}\mathrm{PPM}_7$ is not. All uses in Section 4
   apply the observation to the symmetric function `intersectsFun n`.

3. **Degenerate `(k, n) = (1, 1)` case in Lemma 3.1**:
   Lemma 3.1 states that monotone $\pi\text{-}\mathrm{SequencePPM}_n$ is solvable
   in $k \lceil \log_2 n \rceil$ bits. For `PPM` this holds for all $k, n \in \mathbb{N}$
   (`Papers.arxiv_2507_11291.solvableInSpace_monotone_ppm`), and for `SequencePPM` it holds for
   all $(k, n) \ne (1, 1)$ (`Papers.arxiv_2507_11291.solvableInSpace_monotone_seqPpm`). At
   $k = 1, n = 1$, however, $1 \cdot \lceil \log_2 1 \rceil = 0$ bits (a single state) cannot
   distinguish the empty sequence `[]` from `[0]`, as proved in
   `Papers.arxiv_2507_11291.not_solvableInSpace_seqPpm_one_one`. All downstream theorems assume
   $k \ge 2$, where $k \lceil \log_2 n \rceil$ holds unconditionally.

4. **Trivial-range boundary in Proposition 5.2**:
   Proposition 5.2 states that the one-way two-party communication complexity of
   $\pi\text{-}\mathrm{PPM}_n$ is one bit whenever $|\pi| \le 3$. The $1$-bit upper bound holds
   for all $|\pi| \le 3$ and all $n$ (`Papers.arxiv_2507_11291.proposition_cc_ppm_easy_le`), and
   the exact value is $1$ bit whenever $2 \le |\pi| \le 3$ and $|\pi| \le n$
   (`Papers.arxiv_2507_11291.proposition_cc_ppm_easy_eq`). When $|\pi| \le 1$ or $n < |\pi|$,
   pattern containment is constant on all permutations of length $n$, so the one-way communication
   complexity is $0$ bits (`Papers.arxiv_2507_11291.minOneWayComm_eq_zero_of_lt`).
