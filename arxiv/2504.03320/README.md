# On the consistency of stronger lower bounds for NEXP (`arXiv:2504.03320`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, self-contained Lean 4 formalization of Neil Thapen,
*"On the consistency of stronger lower bounds for NEXP"* (`arXiv:2504.03320`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s.

## Source & Attribution

- **Title**: *On the consistency of stronger lower bounds for NEXP*
- **Author(s)**: Neil Thapen
- **Copyright**: Copyright © 2025 Neil Thapen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.03320 (`arXiv:2504.03320v4`); DOI: https://doi.org/10.46298/lmcs-21(4:23)2025; Logical Methods in Computer Science, Volume 21, Issue 4 (November 21, 2025) lmcs:15468
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

| Source item | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| Definition 1.4 (`def:St_1`) | `Papers.arxiv_2504_03320.ForallSigmaTilde1b1True` | Theory $\forall\tilde\Sigma^{1,b}_1(\mathbb{N})$ of all true $\forall \vec z \exists \vec X\,\phi(\vec X, \vec z)$ sentences ($\phi \in \Sigma^b_\infty(\vec X)$). |
| Lemma 2.2 (`lem:model`) | `Papers.arxiv_2504_03320.lemma_model` | For every $k \in \mathbb{N}$, a model $M$ with $n = \lvert y\rvert \in \mathrm{Log}$ and relations $R, Z$ satisfying $T_2(R, Z)$, $\forall e < 2^{n^k}\,\mathrm{comp}(e, 2^{n^k}, Z^e)$, and $\neg\mathrm{PHP}(2^n, R)$. |
| Proposition 2.1 (`pro:exp_poly_simple`) | `Papers.arxiv_2504_03320.prop_exp_poly_simple`, `Papers.arxiv_2504_03320.prop_exp_poly_simple_consistent` | Consistency of $V^0_2 + \mathrm{Exp} + \{\neg\alpha^c_{\phi_{\mathrm{PHP}}} : c \in \mathbb{N}\}$ and unprovability $V^0_2 + \mathrm{Exp} \nvdash \mathsf{NEXP} \subseteq \mathsf{EXP}/\mathsf{poly}$. |
| Theorem 1.2 (`the:exp_poly`) | `Papers.arxiv_2504_03320.theorem_exp_poly`, `Papers.arxiv_2504_03320.theorem_exp_poly_consistent` | Consistency of $V^0_2 + \forall\tilde\Sigma^{1,b}_1(\mathbb{N}) + \{\neg\alpha^c_{\phi_{\mathrm{PHP}}} : c \in \mathbb{N}\}$ and unprovability $V^0_2 + \forall\tilde\Sigma^{1,b}_1(\mathbb{N}) \nvdash \mathsf{NEXP} \subseteq \mathsf{EXP}/\mathsf{poly}$. |
| Theorem 1.3 (`the:conexp`) | `Papers.arxiv_2504_03320.theorem_conexp`, `Papers.arxiv_2504_03320.theorem_conexp_consistent` | Consistency and unprovability $V^0_2 + \forall\tilde\Sigma^{1,b}_1(\mathbb{N}) \nvdash \mathsf{NEXP} \subseteq \mathsf{coNEXP}$ (parameter-free $\mathsf{coNEXP}$). |

## Module Structure

1. [`Syntax.lean`](Papers/arxiv_2504_03320/Syntax.lean) — Two-sorted bounded arithmetic syntax (`BATerm`, `Formula`, `Sentence`), $\Sigma^{1,b}_0$ / $\tilde\Sigma^{1,b}_1$ / $\forall\tilde\Sigma^{1,b}_1$ classes, two-sorted semantics (`TwoSortedStruct`, `StdModel`), sound Hilbert calculus (`Provable`, `Provable.sound`), `BASIC`, `V02`, `ModelsT2Rel`, and `ForallSigmaTilde1b1True` (Definition 1.4).
2. [`Matching.lean`](Papers/arxiv_2504_03320/Matching.lean) — Finite partial matchings `PMatch m` between `m + 1` pigeons and `m` holes, decision trees `PMatch.PHPTree m`, matching extensions, and restriction operations.
3. [`PHP.lean`](Papers/arxiv_2504_03320/PHP.lean) — `BASIC` arithmetic lemmas, Cantor pairing `pairVal`, $\neg\mathrm{PHP}(x, R)$ (`negPhpFormula`), $\phi_{\mathrm{PHP}}(x) := \exists Y\,\neg\mathrm{PHP}(x, Y)$ (`phiPHP`), soundness in `StdModel` (`stdModel_not_phiPHP`), and the $V^0_2$ step-down lemma `v02_phiPHP_step_down`.
4. [`TuringMachine.lean`](Papers/arxiv_2504_03320/TuringMachine.lean) — Universal single-tape deterministic Turing machine formalized via Mathlib's `Turing.TM0`, bounded-arithmetic tableau formula `compFormula`, `acceptsFormula`, `expAxiom`, `accExpFormula`, `alphaExpPoly`, standard-model truth of `expAxiom`, and $V^0_2$ uniqueness of computation (`v02_comp_unique_accepts`).
5. [`CanonTreeSwap.lean`](Papers/arxiv_2504_03320/CanonTreeSwap.lean) — Canonical decision tree construction for DNF families under PHP matching restrictions (`canonTree`, `canonTree_sound_true`, `canonTree_sound_false`) and stage-swapping lemmas (`swapMatch`).
6. [`RazborovEncode.lean`](Papers/arxiv_2504_03320/RazborovEncode.lean) — Razborov-style injective encoding of bad partial matchings for the PHP switching lemma.
7. [`SwitchingLemma.lean`](Papers/arxiv_2504_03320/SwitchingLemma.lean) — Quantitative PHP switching lemma (`card_bad_canonTree_le`, `exists_good_matching_family`, `exists_good_ext_family`) bounding the fraction of partial matchings on which a bounded-width DNF fails to collapse to a shallow PHP decision tree.
8. [`TreeForcing.lean`](Papers/arxiv_2504_03320/TreeForcing.lean) — Concrete forcing machinery for PHP decision trees: inductive switching for arbitrary `RelFormula` ($\Sigma^b_\infty(R, \vec U)$) (`exists_treeRep_family`), pigeon-extension, tree-decision, and binary-search steps (`binary_search_forcing`).
9. [`MetaLang.lean`](Papers/arxiv_2504_03320/MetaLang.lean) — First-order arithmetic meta-language `LMeta` with countable Skolem oracles (`stdOracles 0` encoding universal TM computations and `stdOracles (oracleIdxOf ψ)` witnessing all true $\forall\tilde\Sigma^{1,b}_1(\mathbb{N})$ sentences), Gödel coding of partial matchings and PHP trees, and compactness/Downward Löwenheim–Skolem construction of the countable nonstandard elementary extension `MStar` with `nNs`.
10. [`NonstandardTransfer.lean`](Papers/arxiv_2504_03320/NonstandardTransfer.lean) — Named `LMeta` operations on `MStar`, the logarithmic cut `CutElem`, transfer of `BASIC` (`cut_models_BASIC`), and transfer of `msOracle 0` (`cut_oracle0_comp`) and all $\forall\tilde\Sigma^{1,b}_1(\mathbb{N})$ witnesses to `CutElem`.
11. [`ForcingTransfer.lean`](Papers/arxiv_2504_03320/ForcingTransfer.lean) — Transfer of the switching lemma, binary-search induction step, and tree-representation semantics from `ℕ` to `MStar`.
12. [`ModelConstruction.lean`](Papers/arxiv_2504_03320/ModelConstruction.lean) — Countable generic forcing chain `(G1)`–`(G4)` building the generic PHP-violating relation `RGen`, Truth Lemma (`truth_lemma`), $\Sigma^b_\infty(R, \vec U)$-induction (`relFormula_ind`), and the forcing model `ForcingModel : TwoSortedStruct CutElem DefSet` satisfying `V02`, `ForallSigmaTilde1b1True`, `negPhpFormula` at `aCut = 2^{nNs}`, and uniform TM computation slices `ZDefSet`.
13. [`Main.lean`](Papers/arxiv_2504_03320/Main.lean) — Slice transformation `compSliceFormula`, proof of `lemma_model` (Lemma 2.2), refutation `forcingModel_not_alphaExpPoly`, and proofs of `prop_exp_poly_simple` (Proposition 2.1), `theorem_exp_poly` (Theorem 1.2), and `theorem_conexp` (Theorem 1.3).

## Proof Architecture

Rather than taking the constant-depth Frege lower bound of Krajíček–Pudlák–Woods / Pitassi–Beame–Impagliazzo and Parikh's theorem as external black boxes, this formalization proves the PHP switching lemma directly from first principles (`Matching.lean`, `CanonTreeSwap.lean`, `RazborovEncode.lean`, `SwitchingLemma.lean`, `TreeForcing.lean`) and constructs a single countable nonstandard forcing model `ForcingModel` (`MetaLang.lean`–`ModelConstruction.lean`) that simultaneously models $V^0_2 + \forall\tilde\Sigma^{1,b}_1(\mathbb{N})$, violates $\mathrm{PHP}(2^{n_{\mathrm{ns}}}, R)$, and encodes all universal TM computations in `ZDefSet`. From this single model, Lemma 2.2, Proposition 2.1, Theorem 1.2, and Theorem 1.3 follow directly without compactness or external proof-complexity axioms.

## Formalization Notes

- **`BASIC` length and smash axioms (`Syntax.lean`)**: Following Buss (1985) as cited in the paper, the standard model uses $|x| = \lceil \log_2(x + 1)\rceil$ (`Nat.size`, with $|0| = 0$, $|1| = 1$, $|2x| = |x| + 1$ for $x \neq 0$, and $|2x + 1| = |x| + 1$) and $x \# y = 2^{|x|\cdot|y|}$. Accordingly, `BASIC` includes Buss's recursive and defining axioms for $\lfloor \cdot / 2 \rfloor$, $|\cdot|$, and $\#$, including $|x \# y| = |x| \cdot |y| + 1$ (clarifying the informal summary $|x \# y| = |x| \cdot |y|$ in Section 1 of the paper).
