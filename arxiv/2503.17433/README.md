# Congruences on Posets, Relatively Pseudocomplemented and Boolean Posets

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ivan Chajda and Helmut Länger, *"Congruences on posets, relatively pseudocomplemented and Boolean posets"* (`arXiv:2503.17433v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two statement discrepancies in the compiled source `main.tex` (`arXiv:2503.17433v1`, Ivan Chajda and Helmut Länger, *"Congruences on posets, relatively pseudocomplemented and Boolean posets"*).

### 1. Section 5, Example 5.3 (`main.tex`, lines 811–818) — Congruence Classification on the 12-Element Boolean Poset

- **Source statement**: For the 12-element Boolean poset $\mathbf{P} = (P, \le, {}', 0, 1)$ shown in Figure 6, Example 5.3 lists eight non-trivial congruences $\Theta_1, \dots, \Theta_8$ (with the eighth relation printed on line 818 as $\Theta_6 := [0, b']^2 \cup [b, 1]^2$, corresponding to $\Theta_8$ in Figure 7 on line 851), including
  $$\Theta_1^{\mathrm{cand}} := [0,a]^2 \cup [b,e]^2 \cup [c,d']^2 \cup [d,c']^2 \cup [e',b']^2 \cup [a',1]^2$$
  and
  $$\Theta_2^{\mathrm{cand}} := [0,d]^2 \cup [c,e']^2 \cup [b,a']^2 \cup [a,b']^2 \cup [e,c']^2 \cup [d',1]^2.$$
- **Note**: Neither $\Theta_1^{\mathrm{cand}}$ nor $\Theta_2^{\mathrm{cand}}$ is compatible with the binary operator $\mathrm{Max}\,L$, so neither belongs to $\mathrm{Con}\,\mathbf{P}$. In Figure 6, the vertical line from $a$ to $d'$ passes through $e$ (and dually $a, b \le e \iff e' \le a', b'$), so $e \le d'$ and $e' \le a'$. Consequently:
  1. $(b, e) \in \Theta_1^{\mathrm{cand}}$ and $(c, d') \in \Theta_1^{\mathrm{cand}}$, while $\mathrm{Max}\,L(b, c) = \{0\}$ and $\mathrm{Max}\,L(e, d') = \{e\}$, yet $(0, e) \notin \Theta_1^{\mathrm{cand}}$.
  2. $(c, e') \in \Theta_2^{\mathrm{cand}}$ and $(b, a') \in \Theta_2^{\mathrm{cand}}$, while $\mathrm{Max}\,L(c, b) = \{0\}$ and $\mathrm{Max}\,L(e', a') = \{e'\}$, yet $(0, e') \notin \Theta_2^{\mathrm{cand}}$.
- **Amended statement & Lean verification**: The congruence lattice $\mathrm{Con}\,\mathbf{P}$ consists of the eight congruences $\{\Delta, \Theta_3, \Theta_4, \Theta_5, \Theta_6, \Theta_7, \Theta_8, \nabla\}$ (six non-trivial congruences). Verified on the concrete Boolean poset carrier `PosetTwelve` (`IsBooleanPoset PosetTwelve`) in `Papers/arxiv_2503_17433/BooleanTwelveExamples.lean`:
  - Counterexamples: `PosetTwelve.not_compatible_maxL_candTheta1` and `PosetTwelve.not_compatible_maxL_candTheta2`.
  - Sharp classification: `PosetTwelve.booleanPosetCon_eq_cases`.

### 2. Section 5, Remark 5.6 (`main.tex`, line 902) — Non-Permutability and Regularity on the 12-Element Boolean Poset

- **Source statement**: Remark 5.6 illustrates non-permutability and non-regularity of congruences on the Boolean poset $\mathbf{P}$ of Example 5.3 by observing that $(0, b') \in (\Theta_1^{\mathrm{cand}} \circ \Theta_2^{\mathrm{cand}}) \setminus (\Theta_2^{\mathrm{cand}} \circ \Theta_1^{\mathrm{cand}})$, and that $\Theta_1^{\mathrm{cand}}, \Theta_3$ share the class $[d, c']$ while $\Theta_2^{\mathrm{cand}}, \Theta_4$ share the class $[b, a']$.
- **Note**: Because $\Theta_1^{\mathrm{cand}}, \Theta_2^{\mathrm{cand}} \notin \mathrm{Con}\,\mathbf{P}$, those specific witnesses do not belong to $\mathrm{Con}\,\mathbf{P}$. Furthermore, among the eight actual congruences $\{\Delta, \Theta_3, \Theta_4, \Theta_5, \Theta_6, \Theta_7, \Theta_8, \nabla\}$ of $\mathbf{P}$, no two distinct congruences share a congruence class, so $\mathbf{P}$ is congruence regular.
- **Amended statement & Lean verification**: Congruence permutability still fails on $\mathbf{P}$ via the genuine congruences $\Theta_3, \Theta_4 \in \mathrm{Con}\,\mathbf{P}$: $(a, 0) \in \Theta_3$ and $(0, c) \in \Theta_4$ give $(a, c) \in \Theta_3 \circ \Theta_4$, whereas $[a]\Theta_4 = \{a, b'\}$ and $[c]\Theta_3 = \{c, d'\}$ are disjoint, so $(a, c) \notin \Theta_4 \circ \Theta_3$. Non-uniformity ($\Theta_3$ and $\Theta_4$ have classes of cardinalities $4$ and $2$) and non-representability of the principal filter $[b', 1]$ as a congruence kernel hold verbatim on $\mathbf{P}$. Verified in `Papers/arxiv_2503_17433/BooleanTwelveExamples.lean`:
  - Congruence regularity of `PosetTwelve`: `PosetTwelve.congruence_regular`.
  - Repaired non-permutability witness: `PosetTwelve.not_congruence_permutable`.
  - Non-uniformity and non-kernel principal filter: `PosetTwelve.not_congruence_uniform` and `PosetTwelve.exists_filter_not_ker`.

## Source & Attribution

- **Title**: *Congruences on posets, relatively pseudocomplemented and Boolean posets*
- **Author(s)**: Ivan Chajda, Helmut Länger
- **Copyright**: Copyright © 2025 Ivan Chajda, Helmut Länger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.17433 (`arXiv:2503.17433v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, finite poset classifications, operation tables, and remarks in `main.tex` (`arXiv:2503.17433v1`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Two statement discrepancies in Section 5 (Example 5.3 and Remark 5.6 concerning the congruence lattice of the 12-element Boolean poset in Figure 6) are documented with formal counterexamples and sharp amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Source Items | Lean Module |
|:--- |:--- |:--- |
| Section 2 (Preliminaries) | Extremal operators $\mathrm{Max}\,L$, $\mathrm{Min}\,U$, order isomorphisms, ACC/DCC, operator compatibility, $\Delta$, $\nabla$ | `Papers/arxiv_2503_17433/Defs.lean` |
| Section 3 (Congruences on posets) | Definition 3.1, Theorem 3.2, Proposition 3.3, Proposition 3.5, Corollary 3.6, Lemma 3.7, Definition 3.8, Corollary 3.9 | `Papers/arxiv_2503_17433/PosetCongruence.lean` |
| Section 3 (Example 3.4) | Non-lattice 6-element poset (Figure 1), 10 congruences, Hasse diagram (Figure 2), $\Theta_5 \wedge \Theta_8 = \Delta \neq \Theta_5 \cap \Theta_8$ | `Papers/arxiv_2503_17433/PosetSixExamples.lean` |
| Section 4 (Relatively pseudocomplemented posets) | Example 4.1, Lemma 4.2, Definition 4.3, Example 4.4, Malcev operator, Lemma 4.5, Theorem 4.6, Example 4.7 (Figure 3), Lemma 4.8, Definition 4.9, Theorem 4.10, Definition 4.11, Lemma 4.12, Proposition 4.13 | `Papers/arxiv_2503_17433/RelPseudocomplement.lean` |
| Section 5 (Boolean posets — general theory) | Identities `(D1)`–`(D4)`, uniqueness of complementation, Definition 5.1, Lemma 5.4, Pixley operator, Theorem 5.5, Theorem 5.7, Corollary 5.8 | `Papers/arxiv_2503_17433/BooleanPoset.lean` |
| Section 5 (Boolean posets — Example 5.2) | 10-element Boolean poset (Figure 4), 6 congruences (Figure 5), $\Theta_1 \wedge \Theta_2 = \Delta \neq \Theta_1 \cap \Theta_2$, Lemma 5.4 kernel obstructions | `Papers/arxiv_2503_17433/BooleanTenExamples.lean` |
| Section 5 (Boolean posets — Example 5.3 & Remarks) | 12-element Boolean poset (Figure 6), 8 congruences (Figure 7), Lemma 5.4, Remark 5.6, Remark 5.9 | `Papers/arxiv_2503_17433/BooleanTwelveExamples.lean` |
