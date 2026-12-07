# Formalization of `arXiv:2505.06360`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Further remarks on $z$-ideals of semirings** by Ahmed Maatallah and
Amartya Goswami.

## Source & Attribution

- **Title**: Further remarks on $z$-ideals of semirings
- **Authors**: Ahmed Maatallah, Amartya Goswami
- **Source**: [arXiv:2505.06360v1](https://arxiv.org/abs/2505.06360) (`arXiv:2505.06360`, dated
  2025-05-09, `paper.tex`, as recorded in
  `SOURCE_LICENSE.txt`)
- **Copyright**: Copyright © 2025 Ahmed Maatallah, Amartya Goswami (retained under the source
  license)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  [License Deed](https://creativecommons.org/licenses/by/4.0/) |
  [Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: In accordance with Section 5 of the CC BY 4.0 legal code, the
  source work and this adapted formalization are provided as-is without warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2505_06360.lean`,
  `Papers/arxiv_2505_06360/*.lean`, and `PaperLib/RingTheory/Ideal/ZIdeal.lean`) and companion
  documentation (`README.md`) are an AI-generated mathematical formalization adapted
  from the source preprint.
- **Non-Endorsement**: Neither the original authors nor the licensors endorse this adapted work or
  its maintainers.

## Scope

This formalization covers all definitions, theorems, propositions, lemmas, and remarks in
`paper.tex` (`arXiv:2505.06360`, 2025-05-09):

1. **Standing semiring convention**: Throughout the paper and its primary reference, "semiring"
   denotes a commutative unital semiring (`[CommSemiring S]`).
2. **Routine formalization conventions**: In Lemma 3, the proof handles the
   unit-ideal exponent $n = 0$ directly alongside $\mathcal{M}_x = \mathcal{M}_{x^n}$ for
   $n \ge 1$ (`Ideal.maximalIdealInter_pow`); in Proposition 7, $z$-strong irreducibility
   explicitly includes properness and the $z$-ideal property (`Ideal.IsZStronglyIrreducible`), as
   assumed in the paper's proof and reflected in the separating example `(4)` over $\mathbb{Z}$.
3. **Self-contained prerequisite proofs**: In addition to the main results of `arXiv:2505.06360`,
   the formalization proves the cited foundational results of Goswami (2025) from scratch under standard
   Lean axioms (`PaperLib/RingTheory/Ideal/ZIdeal.lean`): colon stability of $z$-ideals
   and $z$-closure product/intersection preservation, the bzi-semiring product-closure
   equivalence, Krull-type separation of multiplicative submonoids by prime $z$-ideals, and the
   implication from $z$-strong irreducibility to strong irreducibility.

Every declaration is proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s, zero external axioms, and zero open-conjecture assumptions. No
statement discrepancies were found (`## Formalization Notes`).

## Module and Source Map

| Source section / label | Lean module | Main declarations |
|:--- |:--- |:--- |
| Preliminaries (lines 68–80) | `PaperLib/Topology/Separation/PSpace.lean`, `PaperLib/RingTheory/Ideal/ZZeroIdeal.lean`, `PaperLib/RingTheory/Ideal/ZIdeal.lean` | `Ideal.IsZIdeal`, `Ideal.maximalIdealInter`, `Ideal.zClosure`, `Ideal.zClosure_zClosure_mul_zClosure`, `Ring.IsBZISemiring`, `Ring.isBZISemiring_iff_forall_isZIdeal_mul`, `Ideal.IsZMaximal`, `Ideal.IsZSemiprime`, `Ideal.IsZPrime`, `Ideal.IsStronglyIrreducible`, `Ideal.IsZStronglyIrreducible`, `Ideal.IsZStronglyIrreducible.isStronglyIrreducible`, `Ideal.exists_isPrime_isZIdeal_le_disjoint` |
| Theorem 1 (`\label{wbzi}`, lines 81–92) | `Papers/arxiv_2505_06360/ZIdeals.lean` | `Ideal.isZPrime_of_isPrime_and_isZIdeal`, `Ideal.IsZPrime.isPrime`, `Ideal.isZPrime_iff_isPrime_and_isZIdeal` |
| Remark 2 (lines 94–96) | `Papers/arxiv_2505_06360/ZIdeals.lean` | `Ideal.isZPrime_iff_isPrime_and_isZIdeal` (removes `Ring.IsBZISemiring`) |
| Lemma 3 (`\label{radical}`, lines 102–111) | `PaperLib/Topology/Separation/PSpace.lean`, `Papers/arxiv_2505_06360/ZIdeals.lean` | `Ideal.IsZIdeal.isRadical`, `Ideal.isRadical_of_isZIdeal_via_maximalIdealInter` |
| Proposition 4 (lines 98–100, 113–122) | `Papers/arxiv_2505_06360/ZIdeals.lean` | `Ideal.le_of_sq_le_of_isZIdeal`, `Ideal.IsZIdeal.isZSemiprime` |
| Definition 1 (`\label{radd}`, lines 131–138) | `PaperLib/RingTheory/Ideal/ZIdeal.lean`, `Papers/arxiv_2505_06360/ZRadical.lean` | `Ideal.zRadical`, `Ideal.IsZRadical`, `Ideal.zRadical_eq_sInf_isPrime_and_isZIdeal` |
| Lemma 5 (`\label{Lemma of z-rad}`, lines 142–177) | `Papers/arxiv_2505_06360/ZRadical.lean` | `Ideal.zRadical_isZIdeal`, `Ideal.le_zRadical`, `Ideal.zRadical_mono`, `Ideal.zRadical_idem`, `Ideal.zRadical_mul_eq_zRadical_inf`, `Ideal.zRadical_inf`, `Ideal.zRadical_mul`, `Ideal.zRadical_properties`, `Ideal.zRadicalOperator` |
| Theorem 6 (`\label{z-radical}`, lines 181–192) | `Papers/arxiv_2505_06360/ZRadical.lean` | `Ideal.IsZIdeal.zRadical_eq`, `Ideal.IsZIdeal.isZRadical`, `Ideal.IsZRadical.isZIdeal`, `Ideal.isZIdeal_iff_isZRadical` |
| Proposition 7 (lines 198–214) | `Papers/arxiv_2505_06360/ZRadical.lean` | `Ideal.IsZPrime.isZStronglyIrreducible`, `Ideal.IsZStronglyIrreducible.isZPrime`, `Ideal.isZPrime_iff_isZStronglyIrreducible` |
| Remark 8 (lines 216–230) | `Papers/arxiv_2505_06360/ZIdeals.lean` | `Ideal.IsMaximal.isZMaximal`, `Ideal.IsZMaximal.isMaximal`, `Ideal.isZMaximal_iff_isMaximal`, `Ideal.zClosure_radical_eq_zClosure`, `Ideal.zClosure_eq_zClosure_radical` |
| Intended-domain witnesses ($\mathbb{Z}$, $\mathbb{N}$, $\mathrm{Fin}\,2 \to \mathbb{Q}$) | `Papers/arxiv_2505_06360/Witnesses.lean` | `Int.isZPrime_span_two`, `Int.not_isZIdeal_mul_span_two`, `Int.isZIdeal_span_six`, `Int.not_isZPrime_span_six`, `Int.zClosure_span_four`, `Int.zRadical_span_twelve`, `Int.forall_isZIdeal_inf_le_span_four`, `Nat.nonUnitIdeal`, `Nat.not_isZIdeal_bot`, `Nat.not_isZPrime_bot`, `Ring.isBZISemiring_fin_two_rat`, `Ideal.not_isZPrime_bot_fin_two_rat` |

## Verification

- Build: `lake build --no-ansi -q PaperLib.RingTheory.Ideal.ZIdeal 'Papers.arxiv_2505_06360'`
- Lint: `lake exe runLinter --no-build PaperLib.RingTheory.Ideal.ZIdeal 'Papers.arxiv_2505_06360'`
- Module system: `lake exe module-system PaperLib`
- Axiom audit: `lake exe axioms --module PaperLib.RingTheory.Ideal.ZIdeal --module 'Papers.arxiv_2505_06360'`
