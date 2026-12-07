# Formalization of *Innamark: A Whitespace Replacement Information-Hiding Method*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical model, algorithms, invariants, similarity
metrics, and robustness properties of *Innamark: A Whitespace Replacement Information-Hiding
Method* (`arXiv:2502.12710`). All formal definitions, equations, and theorems are proved
unconditionally under standard Lean axioms inside `namespace Papers.arxiv_2502_12710`.

## Source & Attribution

- **Title**: *Innamark: A Whitespace Replacement Information-Hiding Method*
- **Author(s)**: Malte Hellmeier, Hendrik Norkowski, Ernst-Christoph Schrewe, Haydar Qarawlus, Falk Howar
- **Copyright**: Copyright © 2025 Malte Hellmeier, Hendrik Norkowski, Ernst-Christoph Schrewe, Haydar Qarawlus, Falk Howar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.12710 (`arXiv:2502.12710v3`); DOI: https://doi.org/10.1109/ACCESS.2025.3583591
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, equations (1)–(6), algorithms
(`Algorithm 1` and `Algorithm 2`), structural invariants, capacity characterizations, imperceptibility
metrics, and robustness properties stated in `main.tex`
(`arXiv:2502.12710`). The paper's empirical Wikipedia benchmark (1,000,000 articles), manual
application-level copy-paste experiments across third-party software, and Kotlin/Java prototype
implementations are experimental evaluations outside the scope of mathematical theorem proving.

## Module Structure

- [Papers/arxiv_2502_12710.lean](Papers/arxiv_2502_12710/) — Top-level umbrella re-exporting all
  modules below.
- [Papers/arxiv_2502_12710/Alphabet.lean](Papers/arxiv_2502_12710/Alphabet.lean) — Section 2.2 Unicode whitespace sets
  ($\mathcal{S}$, $\mathcal{A}_+$, $\mathcal{A}_-$, $\delta$, $\phi$), modular `Alphabet` carrier,
  default `innamarkAlphabet`, Equations (1) and (4) (`digitsPerByteReal_eq_digitsPerByte`,
  `digitsPerByte_four`, `digitsPerByte_eq_self_iff`), base-$|\mathcal{A}_-|$ byte coding
  (`encodeByte`, `encodeBytes`, `decodeChunk`, `decodeBytes`, `decodeChunkLiteral`), and the
  concrete `'J'` (`0x4A = 74`) example.
- [Papers/arxiv_2502_12710/Algorithm.lean](Papers/arxiv_2502_12710/Algorithm.lean) — Section 3 1-byte `InnamarkTagFlags`
  bitfield and modular `TagCodec` (`rawTagCodec`, `defaultTagCodec`, `checksumTagCodec`), repaired
  1-to-1 cyclic embedding (`insertCyclic`) and literal Algorithm 1 (`insertLiteral`), prose-aligned
  (`extractRawAligned`) and literal Algorithm 2 (`extractRawLiteral`) extraction, Equation (3)
  (`delta_not_mem_insertCyclic`, `delta_not_mem_insertLiteral`), re-embedding idempotence, exact
  round-trip correctness, blindness, and compiling counterexamples for compiled-source
  discrepancies.
- [Papers/arxiv_2502_12710/Evaluation.lean](Papers/arxiv_2502_12710/Evaluation.lean) — Section 4 bounded-capacity
  characterizations (`embedRaw_recoverable_iff_le_maxRawBytes`,
  `embedDefault_recoverable_iff_le_maxDefaultTaggedBytes`, `embeddingCapacity_innamark_le`), exact
  UTF-8 file-size increase (`utf8ByteLength_insertCyclic_innamark`), caret-navigation and
  non-space preservation, Winkler's Jaro and Jaro–Winkler similarity (Equations (5) and (6)) with
  unit-interval bounds and exact closed-form payload-independence theorems
  (`jaroSimilarity_insertCyclic`, `jaroWinklerSimilarity_insertCyclic`), modification and usage
  robustness theorems (cropping, block replacement, formatting invariance, retyping vulnerability),
  and the end-to-end `"Lorem ipsum..."` / `"John"` witness
  (`innamark_lorem_john_end_to_end_witness`).

## Upstream Library Reuse

- `CslibFrontier.Crypto.Primitives.ByteString`: `Cslib.Crypto.Byte`, `Cslib.Crypto.byteBitsBE`,
  `Cslib.Crypto.byteOfBitsBE`, and their round-trip theorems for byte and 1-byte tag bitfield
  representation.
- `Mathlib.Data.Nat.Digits.Defs`, `Mathlib.Data.Nat.Digits.Lemmas`: `Nat.ofDigits`,
  `Nat.digitsAppend`, and `Nat.setInvOn_digitsAppend_ofDigits` for fixed-length positional byte
  coding.
- `Mathlib.Data.Nat.Log`, `Mathlib.Analysis.SpecialFunctions.Log.Base`: `Nat.clog` and
  `Real.logb` for proving Equations (1) and (4).

## Source-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2502_12710.*`) |
| :--- | :--- |
| §2.2, Table 1 (`main.tex:194-220`): $\mathcal{S}$, $\delta$, $\mathrm{U+200B} \notin \mathcal{S}$ | `unicodeSpaces`, `card_unicodeSpaces`, `classicSpace_mem_unicodeSpaces`, `zeroWidthSpace_not_mem_unicodeSpaces` |
| §2.2, Table 2 (`main.tex:230-256`): $\mathcal{A}_+$, $\mathcal{A}_-$, $\phi$, $\mathcal{A}_+ \subset \mathcal{S}$ | `Alphabet`, `innamarkAlphabet`, `card_innamarkAlphabet_fullSet`, `innamarkAlphabet_fullSet_ssubset_unicodeSpaces` |
| §3.1–3.2, Eqs. (1) & (4) (`main.tex:345, 388, 425, 456`): $d = \lceil \log_2 2^8 / \log_2 |\mathcal{A}_-| \rceil = 4$ | `digitsPerByteReal`, `digitsPerByte`, `digitsPerByteReal_eq_digitsPerByte`, `digitsPerByteReal_four`, `digitsPerByte_eq_self_iff` |
| §3.1 (`main.tex:376-384`): 1-byte `InnamarkTag` header and `TagCodec` | `InnamarkTagFlags`, `InnamarkTagFlags.ofByte_toByte`, `InnamarkTagFlags.toByte_ofByte`, `TagCodec`, `defaultTagCodec`, `checksumTagCodec` |
| Alg. 1 lines 4–12 & Alg. 2 lines 17–24 (`main.tex:344-352, 455-464`) | `encodeByte`, `encodeBytes`, `decodeChunk`, `decodeBytes`, `decodeChunk_encodeByte`, `decodeBytes_encodeBytes`, `encodeByte_decodeChunk_of_base_four` |
| §3.1 `'J'` (`0x4A = 74`) example (`main.tex:408`) | `encodeByte_example_J` |
| Alg. 1 lines 14–31 & Eq. (3) (`main.tex:354-372, 395-398`) | `insertCyclic`, `insertLiteral`, `delta_not_mem_insertCyclic`, `delta_not_mem_insertLiteral`, `insertCyclic_insertCyclic` |
| §3.1 Eq. (2) & sharp capacity repair (`main.tex:390-393`) | `extractRawAligned_insertCyclic_eq_iff`, `eq2_insufficient_counterexample` |
| §2.1.1 & Alg. 2 (`main.tex:186, 419, 429-466`): round-trip & blindness | `extractBytesAligned_embedRaw`, `extractBytesLiteral_embedRaw`, `extractWithTag_embedWithTag`, `extractDefault_embedDefault`, `extractBytesAligned_blind` |
| §4.2 (`main.tex:501-523`): bounded capacity | `maxRawBytes`, `maxDefaultTaggedBytes`, `embedRaw_recoverable_iff_le_maxRawBytes`, `embedDefault_recoverable_iff_le_maxDefaultTaggedBytes`, `embeddingCapacity_innamark_le` |
| §4.3.1, Eqs. (5) & (6) (`main.tex:541-557`): Jaro & Jaro–Winkler | `jaroSimilarity`, `jaroWinklerSimilarity`, `jaroSimilarity_nonneg`, `jaroSimilarity_le_one`, `jaroWinklerSimilarity_bounds`, `jaroSimilarity_insertCyclic`, `jaroWinklerSimilarity_insertCyclic` |
| §4.3.2–4.3.4 (`main.tex:566-614`): length, UTF-8 size, caret navigation | `length_insertCyclic`, `utf8ByteLength_insertCyclic_innamark`, `zeroWidthSpace_not_mem_insertCyclic_innamark`, `filter_not_unicodeSpaces_insertCyclic_innamark` |
| §4.4 (`main.tex:617-670`): modification & usage robustness | `extractBytesAligned_sublist_of_count_ge`, `extractBytesAligned_block_replace_after_first_copy`, `extractBytesAligned_block_replace_before_suffix`, `extractBytesAligned_formatting_invariant`, `extractBytesAligned_retype_ne_some` |
| §3.1 & Appendix (`main.tex:408, 711-712`): `"Lorem ipsum..."` + `"John"` | `innamark_lorem_john_end_to_end_witness` |

## Formalization Notes

Three minor statement and pseudocode discrepancies were identified while formalizing
`main.tex` (`arXiv:2502.12710`). Each is accompanied by a compiling
counterexample theorem and a sharp repaired theorem proved under standard Lean axioms:

1. **Algorithm 1 wrap-around branch drops one space per copy (`main.tex:365-366` vs
   `main.tex:120, 571, 611`).**
   In the `Insert secret message` loop of Algorithm 1 (`main.tex:355-371`), when $c = \delta$ and
   $i = |SM_H| + 1$, the `else` branch resets $i \gets 0$ without appending a replacement character
   to $CT_{SM}$. Consequently, literal Algorithm 1 (`insertLiteral`) deletes
   $\lfloor \mathrm{count}(\delta, CT) / (|SM_H| + 2) \rfloor$ characters
   (`length_insertLiteral`), strictly shortening the cover text whenever
   $\mathrm{count}(\delta, CT) \ge |SM_H| + 2$ (`insertLiteral_length_lt_counterexample`, where a
   13-character cover text shrinks to 12 characters), contrary to the paper's one-to-one
   character-count preservation claim. Emitting the separator $\phi$ and advancing $i \gets 1$ in
   the wrap-around branch (`insertCyclic`) restores exact length preservation
   (`length_insertCyclic`) and aligns with the paper's prose description (`main.tex:408`) and
   experimental results (`main.tex:571`).

2. **Equation (2) capacity threshold omits the separator $\phi$ (`main.tex:390-393`).**
   Equation (2) states that $|\{x \in CT : x = \delta\}| \ge |SM_H|$ suffices to include $SM_H$
   fully in $CT$. Because Algorithm 1 uses the first occurrence of $\delta$ for the separator
   character $\phi$ (`main.tex:358-360`), a cover text with exactly $|SM_H|$ spaces omits the final
   symbol of $SM_H$ under both `insertLiteral` and `insertCyclic`, causing extraction to fail
   (`eq2_insufficient_counterexample` on a 4-space cover text with $|SM_H| = 4$). The sharp
   necessary and sufficient threshold for nonempty $SM_H$ on clean cover texts is
   $|SM_H| + 1 \le \mathrm{count}(\delta, CT)$ (`extractRawAligned_insertCyclic_eq_iff`,
   `embedRaw_recoverable_iff_le_maxRawBytes`).

3. **Algorithm 2 extraction start-alignment (`main.tex:419` vs `main.tex:439-447`) and line 22
   decoding radix (`main.tex:460`).**
   - *Start-alignment*: Section 3.2 prose (`main.tex:419`) specifies scanning until the first
     occurrence of $\phi$ before collecting $SM_H$, whereas the pseudocode in Algorithm 2 lines
     2–10 (`main.tex:439-447`, `extractRawLiteral`) collects any $\mathcal{A}_-$ symbols appearing
     before the first $\phi$ and then terminates at the first $\phi$. Both versions agree on
     unmodified embedded cover texts (`extractBytesLiteral_embedRaw`), but under prefix-cropping
     attacks that remove the initial $\phi$, `extractRawLiteral` returns a truncated fragment even
     when a subsequent copy is completely intact (`extractRawLiteral_prefix_crop_counterexample`),
     whereas the prose-aligned extractor `extractRawAligned` recovers the intact copy cleanly
     (`extractBytesAligned_sublist_of_count_ge`).
   - *Decoding radix*: Algorithm 2 line 22 (`main.tex:460`, `decodeChunkLiteral`) accumulates
     $b \gets b + r \cdot d^y$ using the digit count $d = \lceil \log_2 2^8 / \log_2 |\mathcal{A}_-|
     \rceil$ rather than the alphabet base $|\mathcal{A}_-|^y$. We prove that $d = |\mathcal{A}_-|$
     holds uniquely for $|\mathcal{A}_-| = 4$ (`digitsPerByte_eq_self_iff`), so literal line 22
     coincides with exact base-$|\mathcal{A}_-|$ decoding on the default Innamark alphabet
     (`decodeChunkLiteral_eq_decodeChunk_of_base_four`) but fails for any modular alphabet of size
     $|\mathcal{A}_-| \ne 4$ (`decodeChunkLiteral_counterexample_base_two`,
     `decodeChunkLiteral_counterexample_base_five`). Replacing $d^y$ by $|\mathcal{A}_-|^y$
     (`decodeChunk`) makes decoding exact for every alphabet with $|\mathcal{A}_-| \ge 2$
     (`decodeChunk_encodeByte`, `decodeBytes_encodeBytes`).

4. **Notation clarifications in Equations (5)–(6) (`main.tex:543-555`).**
   Equation (5) writes $m > 0$ for the branch condition and $c$ inside the rational expression,
   where `main.tex:551` identifies both as the matching character count ($c = m$), and Equation (6)
   follows Winkler (1990) / Apache Commons Text with standard common-prefix cap $i \le 4$ and
   scaling factor $0.1$.
