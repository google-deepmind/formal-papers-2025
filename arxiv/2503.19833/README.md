# Material Interpretation and Constructive Analysis of Maximal Ideals in $\mathbb{Z}[X]$

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Franziskus Wiesnet's preprint *Material Interpretation and Constructive Analysis of Maximal Ideals in $\mathbb{Z}[X]$* (`arXiv:2503.19833`, submitted 2025-04-10).

## Source & Attribution

- **Title**: *Material Interpretation and Constructive Analysis of Maximal Ideals in $\mathbb{Z}[X]$*
- **Author(s)**: Franziskus Wiesnet
- **Copyright**: Copyright © 2025 Franziskus Wiesnet (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.19833 (`arXiv:2503.19833v2`); arXiv math.LO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All proofs are checked under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s. The formalization covers all definitions, lemmas, theorems, and constructive witness procedures in Section 2 of `arXiv:2503.19833`:

- **Classical Proof (Section 2.1)**:
  - `Lem:NotField` (`not_isField_of_isLocalization_away`, `not_isField_localization_away`): for any nonzero $d \in \mathbb{Z}$, $\mathbb{Z}[d^{-1}]$ is not a field.
  - `Lem:IntField` (`isField_of_isIntegral_extension`): if $A \subseteq B$ is an integral ring extension and $B$ is a field, then $A$ is a field.
  - `Lem:IntExt` (`isIntegral_of_adjoin_singleton_eq_top`): if $B = A[x]$ and $x$ is integral over $A$, then $A \subseteq B$ is an integral extension.
  - `Thm:Class` (`exists_prime_mem_of_isMaximal`): every maximal ideal of $\mathbb{Z}[X]$ contains a prime number.
- **Constructive Analysis & Material Interpretation (Sections 2.2 and 2.4)**:
  - `Def:ExplMaxIdeal` (`IsExplicitMaximalIdeal`, `HasNotExplicitMaximalEvidence`, `NotExplicitMaximalWitness`): explicit maximal ideals $(M, \nu)$ on a ring $R$ and the five-clause refutation witness structure, together with bridges to classical `Ideal.IsMaximal` (`IsExplicitMaximalIdeal.toIdeal`, `IsExplicitMaximalIdeal.isMaximal`, `exists_isExplicitMaximalIdeal_of_isMaximal`) and a concrete witness on $\langle 5, X - 2 \rangle \subseteq \mathbb{Z}[X]$.
  - `Lem:MaxToPrime` (`listProdMemOrWitness`, `finProdMemOrWitness`, `exists_mem_of_prod_mem_or_evidence`): constructive primality of explicit maximal ideals over finite products.
  - `Lem:PolyDivision` (`polyPseudoDiv`, `polyPseudoDiv_spec`, `exists_pow_leadingCoeff_mul_add_degree_lt`): pseudo-division in $\mathbb{Z}[X]$ clearing leading-coefficient denominators.
  - `Thm:Main` and `Sec:ConstrCont` (`maxZX`, `exists_prime_mem_or_notExplicitMaximalEvidence`, `exists_prime_mem_or_witness`, `exists_prime_mem_of_isExplicitMaximalIdeal`, `maxZX_const_false_const_one`, `maxZX_two_X_sub_one_const_two`): constructive `MaxZX` decision/refutation procedure over $\mathbb{Z}[X]$ via adjugate matrix identities and polynomial remainder evaluation, plus concrete refutation witnesses.

Sections 1 (informal introduction to strong negation and Gödel's Dialectica interpretation) and 3 (informal outlook on Zariski's lemma, Hilbert's Nullstellensatz, the Universal Krull–Lindenbaum lemma, and Hilbert's 17th problem) are expository and are not formalized.

## Module Structure

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_2503_19833.lean](Papers/arxiv_2503_19833/) | Top-level umbrella module re-exporting all formalization submodules. |
| [Defs.lean](Papers/arxiv_2503_19833/Defs.lean) | `IsExplicitMaximalIdeal`, `HasNotExplicitMaximalEvidence`, `NotExplicitMaximalWitness`, `MaxZXWitness`, classical maximal-ideal bridge, and `⟨5, X - 2⟩` witness. |
| [Classical.lean](Papers/arxiv_2503_19833/Classical.lean) | Classical lemmas (`Lem:NotField`, `Lem:IntField`, `Lem:IntExt`) and classical theorem (`Thm:Class`). |
| [Constructive.lean](Papers/arxiv_2503_19833/Constructive.lean) | Constructive product primality (`Lem:MaxToPrime`), polynomial pseudo-division (`Lem:PolyDivision`), `MaxZX` procedure (`Thm:Main`), and concrete witness theorems (`Sec:ConstrCont`). |
