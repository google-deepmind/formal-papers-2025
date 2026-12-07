# arXiv:2507.04573v1 — A New Characterization of Weakly Laskerian (FSF) Modules

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete formalization in Lean 4 of Ali Fathi, *A new characterization of the weakly Laskerian
(FSF) modules* (`arXiv:2507.04573v1`), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms or
assumed conjectures.

## Source & Attribution

- **Title**: *A new characterization of the weakly Laskerian (FSF) modules*
- **Author(s)**: Ali Fathi
- **Copyright**: Copyright © 2025 Ali Fathi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.04573 (`arXiv:2507.04573v1`); DOI: https://doi.org/10.4134/CKMS.c240263; Communications of the Korean Mathematical Society, 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Faithfulness

- **Source version**: Formalized directly from the staged source `FSF-new.tex` (`arXiv:2507.04573v1`, dated `2025-07-06`; `SOURCE_LICENSE.txt`).
- **Standing ring hypothesis**: The paper's standing assumption that the commutative Noetherian ring $R$ has nonzero identity (`Nontrivial R`) is omitted in the formalized statements because over the zero ring every module is a subsingleton and satisfies all conditions vacuously.
- **Indexing convention**: In `AscendingChain.lean`, the inductive sequences `seqMaxPrime`, `seqAssPrime`, and `seqElem` use 0-based indexing `n : ℕ` corresponding to 1-based step index `n + 1` in `FSF-new.tex`, while `seqSubmodule 0 = ⊥` matches $M_0 = 0$.

## Formalization Notes

None. All compiled mathematical definitions, lemmas, and theorems in `FSF-new.tex` (`arXiv:2507.04573v1`, dated `2025-07-06`) formalize faithfully on canonical carriers without statement discrepancies.

## Formalized Results & Module Map

- `PaperLib/RingTheory/Support/WeaklyLaskerian.lean` (`PaperLib.RingTheory.Support.WeaklyLaskerian`): canonical definitions `Module.IsWeaklyLaskerian` and `Module.IsFSF`, `Submodule.associatedPrimes_eq_quotient`, `Module.IsWeaklyLaskerian.of_isLasker` (Laskerian modules are weakly Laskerian, Section 1), closure and permanence properties, and separating $\mathbb{Z}$-module examples.
- `Papers/arxiv_2507_04573/AscendingChain.lean`: inductive ascending chain construction (`seqSubmodule`, `seqMaxPrime`, `seqAssPrime`, `seqElem`, `limitSubmodule`, `seqSubmodule_strictMono`, `coe_limitSubmodule`) and its specification API, single-step associated-prime calculation (`associatedPrimes_quotient_sup_ideal_smul_eq_singleton`), Lemma 1 (`\label{lem1}`, `lemma_one`), unnumbered Lemma 2 (`lemma_two`), `limitSubmodule_colon_eq`, and implication `(i) ⇒ (ii)` (`exists_fg_support_eq_associatedPrimeSpectrum_of_isWeaklyLaskerian`).
- `Papers/arxiv_2507_04573/Main.lean`: Section 1 recalls (`associatedPrimes_quotient_of_isMinimalPrimaryDecomposition`, `isWeaklyLaskerian_of_isLasker`), exact-sequence proof of `(iii) ⇒ (i)` (`associatedPrimes_quotient_subset_union`, `isWeaklyLaskerian_of_isFSF`), the main TFAE equivalence (`weaklyLaskerian_tfae`) and its iff/ideal-set corollaries (`isWeaklyLaskerian_iff_exists_fg_support_eq_associatedPrimeSpectrum`, `isWeaklyLaskerian_iff_isFSF`, `isWeaklyLaskerian_iff_exists_fg_image_support_eq_associatedPrimes`), and intended-domain non-vacuity checks over $\mathbb{Z}$ (`directSum_nat_quotient_span_two_int_tfae_witness`, `finsupp_nat_int_contradiction_witness`).
- `Papers/arxiv_2507_04573.lean`: top-level entry point importing `AscendingChain` and `Main`.
