# Capacity-Achieving Codes for Noisy Insertion Channels (`arXiv:2509.24161v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hengfeng Liu, Chunming Tang, and Cuiling Fan, *Capacity-Achieving Codes for Noisy Insertion Channels* (`arXiv:2509.24161v2`).

## Formalization Notes

All formalization notes below refer to the compiled LaTeX source `Capacity-Achieving_Codes_for_Noisy_Insertion_Channels_20260311164203.tex` of `arXiv:2509.24161v2`.

### 1. Algorithm 1 Complementary-Substitution Update (`\label{alg:decoding}`, lines 540–541)

- **Source location**: Section 3.1, Algorithm 1 (`\label{alg:decoding}`, `.tex` lines 540–541 of `arXiv:2509.24161v2`).
- **Source statement**: In the $|r| = n$ branch when $(S_0, S_1) \not\equiv (a, b)$, `.tex` line 540 determines $(v, i)$ from
  $$q - 1 - 2v \equiv S_0 - a \pmod{2q}, \qquad i(q - 1 - 2v) \equiv S_1 - b \pmod{qn},$$
  and `.tex` line 541 instructs: *"Set $x \leftarrow r$, and update $x_i \leftarrow q - 1 - v$."*
- **Note**: Comparing the congruences on `.tex` line 540 against Equations (9)–(10) (`\label{1chan}` and `\label{2chan}`, `.tex` lines 295–301) in the proof of Theorem 3,
  $$\sum_{j=1}^n u''_j - \sum_{j=1}^n u_j = q - 1 - 2w, \qquad \sum_{j=1}^n j u''_j - \sum_{j=1}^n j u_j = i(q - 1 - 2w),$$
  the variable $v$ solving `.tex` line 540 is the original transmitted symbol $w = x_i$ rather than the received corrupted symbol $r_i = q - 1 - x_i$. Consequently, updating $x_i \leftarrow q - 1 - v$ leaves the corrupted symbol $r_i$ in place instead of restoring $x_i \leftarrow v$.
- **Lean counterexample**: `Papers.arxiv_2509_24161.alg1_literal_update_counterexample` (`Papers/arxiv_2509_24161/Decoding.lean`) constructs the codeword
  $$x = [0, 1, 3, 2] \in \mathcal{C}_{F(6, 3, 3, 3, 1, 3, 3, 0)}(4)$$
  and noisy descendant $y = [0, 1, 0, 3, 2] \in D_{ct}^{*(\le 1)}(x)$ whose signature is $r = \sigma(y) = [0, 1, 0, 2]$ (a complementary substitution at $1$-based position $i = 3$ replacing $3$ by $\overline{3} = 0$). Solving the congruences on `.tex` line 540 gives $v = 3$ and $i = 3$, so the literal update `decodeCabLiteralAlg1 4 4 6 3 r` outputs `some [0, 1, 0, 2] ≠ some x`.
- **Amended formalization**: `decodeCab` (`Papers/arxiv_2509_24161/Decoding.lean`) performs the update $x_i \leftarrow v$ (`r.set (iCand - 1) v`), verified in `decodeCab_eq_of_eq_or_complPointSub` and `decodeCF_eq_of_noisyDescendant` (`decodeCF 4 4 6 3 3 3 1 3 3 0 y = some x`).

## Source & Attribution

- **Title**: *Capacity-Achieving Codes for Noisy Insertion Channels*
- **Author(s)**: Hengfeng Liu, Chunming Tang, Cuiling Fan
- **Copyright**: Copyright © 2026 Hengfeng Liu, Chunming Tang, Cuiling Fan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.24161 (`arXiv:2509.24161v2`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Covered source scope**: All compiled definitions, examples, propositions, lemmas, theorems, corollaries, constructions, remarks, and Algorithm 1 in Sections 1–3 of `Capacity-Achieving_Codes_for_Noisy_Insertion_Channels_20260311164203.tex` (`arXiv:2509.24161v2`), up to `\end{document}`:
  - Complement operations (`complSymbol`, `IsComplementOp`), insertion rules (`complInsertAt`, `tandemDupAt`, `IsRandomInsertion`), descendant cones (`cDescendantCone`, `tDescendantCone`, `ctDescendantCone`, `noisyOneDescendantCone`, `noisyDescendantCone`), codes (`IsComplInsCode`, `IsNoisyInsCode`), code rate (`codeRate`), and capacities (`exactComplCapacity`, `noisyInsCapacity`).
  - Signatures (`signature`), irreducible words (`IsIrreducible`, `irrWords`, Theorem 1, enumeration $|\mathrm{Irr}(n)| = q(q-2)^{n-1}$), common-descendant characterization (Proposition 1, Theorem 2), and classification of signature alterations under up to one random insertion (Lemma 1).
  - Component codes $C_{(a,b)}(n)$ (Construction 1, Theorem 3, Corollary 4, Example 4), $C_{T(c,d)}(n)$ (Construction 2, single-deletion/insertion correction), and $SVT_{(e,f,g)}(n, P, q)$ (Definition 6, Construction 3, Lemma 2).
  - Codeword array decomposition $A_2(x)$, RLL-bounded irreducible words $S_n^{\mathrm{Irr}}(3\log_q n + 2)$ (Definition 7, Lemma 3), $2$-burst insertion code $C_{B(h,w,e,f,g)}(n)$ (Construction 4, Lemma 4, Corollary 5, Remark 6), and final code $\mathcal{C}_{F(a,b,d,h,w,e,f,g)}(n)$ (Construction 5, Theorem 7).
  - Exact capacity equality $\mathsf{cap}_q^{\mathrm{noisy}} = \mathsf{cap}_q^{\mathrm{exact}} = \log_q(q - 2)$ for even $q \ge 4$ (`noisyInsCapacity_eq`, `exactComplCapacity_eq`), vanishing asymptotic rate penalty of $C_B$ (Remark 6, `exists_vanishing_redundancy_codeCB_family`), and Remark 8 asymptotic rate convergence (`exists_asymptoticallyOptimal_codeCF_family`).
  - Explicit decoders `decodeCab`, `decodeCT`, `decodeSVT`, `decodeArrayBurst`, and `decodeCF` implementing Algorithm 1 (Section 3.1) with end-to-end recovery `decodeCF_eq_of_noisyDescendant`. The typographical complement-update bug in Algorithm 1 line 541 ($x_i \leftarrow q - 1 - v$ instead of $x_i \leftarrow v$) is counterexampled in `alg1_literal_update_counterexample` and repaired in `decodeCab` (`## Formalization Notes`).
- **Open problems**: Section 4 (Conclusion) states two open research problems (Open Problem 1 concerning $p$ random insertions and the conjectured capacity $\log_q(q - 2)$, and Open Problem 2 concerning tandem duplications of length at most $3$ with $p$ random insertions). Neither open problem is claimed or axiomatized.
- **Asymptotic time complexity**: Algorithm 1's $O(N)$ runtime claim is reflected structurally in the single-pass signature computation and linear-scan syndrome/position recovery functions (`signature`, `decodeCab`, `eraseIdxScan`, `decodeCT`, `decodeSVT`, `decodeArrayBurst`, `decodeCF`), while Lean's functional model proves algebraic correctness rather than machine wall-clock bounds.

## Section-to-Module Mapping

| Source section / item | Lean module | Key declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2509_24161.lean` | Re-exports all five modules under `Papers.arxiv_2509_24161` |
| Section 2: Definitions 1–4, Eqs. (1)–(7), Examples 1–2 | `Papers/arxiv_2509_24161/Preliminaries.lean` | `IsComplementOp`, `complSymbol`, `complInsertAt`, `tandemDupAt`, `cDescendantCone`, `ctDescendantCone`, `noisyDescendantCone`, `IsComplInsCode`, `IsNoisyInsCode`, `codeRate`, `exactComplCapacity`, `noisyInsCapacity`, `example1_ctDescendant`, `example2_noisyDescendant` |
| Section 3: Definition 5, Example 3, Theorem 1, Proposition 1, Theorem 2, Lemma 1 | `Papers/arxiv_2509_24161/Preliminaries.lean` | `inSymbolPlus`, `signature`, `signature_eq_iff_exists_blockDecomp`, `IsIrreducible`, `irrWords`, `isIrreducible_iff_forall_adj`, `card_irrWords`, `signature_eq_of_mem_ctDescendantCone`, `ctDescendantCone_inter_nonempty_iff_signature_eq`, `IsPointInsertion`, `IsComplPointSub`, `IsTwoBurstInsertion`, `signature_mem_noisyDescendantCone_cases` |
| Section 3: Construction 1, Theorem 3, Corollary 4, Example 4 | `Papers/arxiv_2509_24161/ComponentCodes.lean` | `codeCab`, `codeCab_corrects_complPointSub`, `codeCab_unique_of_eq_or_complPointSub`, `exists_card_codeCab_ge`, `example4Codewords`, `codeCab_four_six_zero_zero_eq`, `card_codeCab_four_six_zero_zero` |
| Section 3: Construction 2, Definition 6, Construction 3, Lemma 2 | `Papers/arxiv_2509_24161/ComponentCodes.lean` | `codeCT`, `codeCT_corrects_pointDeletion`, `codeCT_corrects_pointInsertion`, `IsPBoundedSingleDelCode`, `codeSVT`, `isPBoundedSingleDelCode_codeSVT` |
| Section 3: Array $A_2(x)$, Definition 7, Lemma 3 | `Papers/arxiv_2509_24161/BurstAndFinalCodes.lean` | `evenSubseq`, `oddSubseq`, `interleave`, `array_split_of_isTwoBurstInsertion`, `maxRunLength`, `IsRll`, `irrRllWords`, `card_irrRllWords_ge` |
| Section 3: Construction 4, Lemma 4, Corollary 5, Remark 6, Construction 5, Theorem 7 | `Papers/arxiv_2509_24161/BurstAndFinalCodes.lean` | `codeCB`, `codeCB_corrects_twoBurstInsertion`, `exists_card_codeCB_ge`, `redundancy_codeCB_le`, `codeCF`, `codeCF_isNoisyInsCode`, `exists_card_codeCF_ge` |
| Section 1, Remark 6, Theorem 7, Remark 8: exact capacities and asymptotic rate | `Papers/arxiv_2509_24161/Capacity.lean` | `card_le_of_isComplInsCode`, `noisyInsCapacity_le_exactComplCapacity`, `exactComplCapacity_le`, `noisyInsCapacity_ge`, `noisyInsCapacity_eq`, `exactComplCapacity_eq`, `exists_vanishing_redundancy_codeCB_family`, `exists_asymptoticallyOptimal_codeCF_family` |
| Section 3.1, Algorithm 1 | `Papers/arxiv_2509_24161/Decoding.lean` | `decodeCab`, `decodeCab_eq_of_eq_or_complPointSub`, `decodeCT`, `decodeSVT`, `decodeArrayBurst`, `decodeCF`, `decodeCF_eq_of_noisyDescendant`, `alg1_literal_update_counterexample` |
