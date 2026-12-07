# On an Inferential Semantics for Intuitionistic Sentential Logic

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Alexander V. Gheorghiu's paper
*On an inferential semantics for intuitionistic sentential logic* (`arXiv:2503.05360`).

## Formalization Notes

Source formalized: `main.tex` (Alexander V. Gheorghiu, *On an inferential semantics for
intuitionistic sentential logic*, `arXiv:2503.05360`, March 2025, updated April 2025; *Journal of
Logic and Computation*, 2025).

Three statement discrepancies were identified in the source LaTeX. Each entry below cites the exact
source location, describes the discrepancy, references a compiling Lean 4 counterexample on
canonical carriers (`IntFormula ℕ`, `BaseExtension.Base ℕ`, `Bool`) in
[`Errata.lean`](Papers/arxiv_2503_05360/Errata.lean), and states the amended formulation proved in the main formalization.
All declarations live inside `namespace Papers.arxiv_2503_05360`.

---

### 1. Printed Implication Clause Definition (`main.tex:210`)

- **Source location**: `main.tex`, Section 3, line 210:
  $$
  \mathcal{M}_{\mathbb{X}}(\varphi_1 \to \varphi_2) := \{ (\varphi_1^\flat \land \varphi_2^\flat \to \varphi_2^\flat),\; (\varphi_1^\flat \to \varphi_2^\flat) \}.
  $$
- **Note**: Neither of the two printed clauses contains the flattened implication atom
  $(\varphi_1 \to \varphi_2)^\flat$. Consequently, the printed definition fails to force
  $(\varphi_1 \to \varphi_2)^\flat \leftrightarrow (\varphi_1^\flat \to \varphi_2^\flat)$
  and breaks the forward implications of Lemma 2, Lemma 4, Lemma 5 (item 3), and Lemma 6 even on
  $\varphi = p \to p$.
- **Compiling Lean counterexamples**:
  - `PaperErrata.erratum1_printed_mints_counterexample` (`Errata.lean`): for
    $\varphi = \mathrm{var}\, 0 \to \mathrm{var}\, 0$ (which has no occurrences of $\bot$),
    $\vdash \varphi[\bot^\flat/\bot]$ and $\vdash \varphi$ hold, while the literal printed
    system `printedMintsClauses` does not derive $\varphi^\flat$ (refuted under
    $v(a) := (a = 0) : \mathbb{N} \to \mathrm{Bool}$).
  - `PaperErrata.erratum1_printed_modMints_counterexample`,
    `PaperErrata.erratum1_printed_reductions_imp_counterexample`, and
    `PaperErrata.erratum1_printed_correspondence_counterexample` (`Errata.lean`): analogous
    counterexamples for Lemma 4, Lemma 5 (item 3), and Lemma 6 over the empty base.
- **Formalized statement**: Replace the printed clauses in `ClausalTranslation.mintsComplexClauses`
  (`ClausalTranslation.lean`) by the standard Mints implication clauses:
  $$
  \{ ((\varphi_1 \to \varphi_2)^\flat \land \varphi_1^\flat) \to \varphi_2^\flat,\;
     (\varphi_1^\flat \to \varphi_2^\flat) \to (\varphi_1 \to \varphi_2)^\flat \}.
  $$
  Both formulas are valid basic clauses (`ClausalTranslation.isBasicClause_of_mem_mintsComplexClauses`)
  and validate Lemmas 2, 4, 5, and 6 (`ClausalTranslation.intProvable_mints_iff`,
  `intProvable_modMints_iff`, `modMints_imp_iff`, and `BaseExtension.correspondence_iff`).

---

### 2. Unsubstituted Falsum on the Left-Hand Side of Lemma 2 (`main.tex:225`)

- **Source location**: `main.tex`, Section 3, lines 202 and 221–227 (Lemma 2), which assumes
  $\varphi$ contains $\bot$ only as the conclusion of an implication and asserts:
  $$
  \vdash \varphi[\bot^\flat/\bot] \quad \text{iff} \quad \mathcal{M}_{\mathbb{X}} \vdash \varphi^\flat.
  $$
- **Note**: Even under the syntactic restriction of line 202 and with the repaired
  implication clauses of Item 1, replacing $\bot$ by the free basic sentence $\bot^\flat$ on the
  left-hand side turns intuitionistic falsum into an unconstrained propositional variable, which no
  longer validates *ex falso quodlibet*.
- **Compiling Lean counterexample**:
  - `PaperErrata.erratum2_mints_botSubst_counterexample` and
    `PaperErrata.exists_erratum2_mints_botSubst_counterexample` (`Errata.lean`): for
    $\varphi := (\mathrm{var}\, 0 \to \bot) \to (\mathrm{var}\, 0 \to \mathrm{var}\, 1)$, the
    syntactic restriction `IntFormula.BotOnlyImpConsequent φ` holds and `M_X ⊢ φ^\flat` holds for
    every valid flattening `(flat, y)`, whereas `∅ ⊬ φ[⊥^\flat/⊥]` fails under the valuation
    $v(a) := (a = 0 \lor a = \bot^\flat) : \mathbb{N} \to \mathrm{Bool}$.
- **Formalized statement**: State Lemma 2 (`ClausalTranslation.intProvable_mints_iff` in
  `ClausalTranslation.lean`) directly as $\vdash \varphi \iff \mathcal{M}_{\mathbb{X}} \vdash \varphi^\flat$
  (which holds for all formulas $\varphi$, without needing `BotOnlyImpConsequent`).

---

### 3. Missing Freshness Side Condition on Bases in Lemma 6 (`main.tex:318–323`)

- **Source location**: `main.tex`, Section 4, lines 318–323 (Lemma 6), which states *"For any base
  $\mathscr{B}$, $[\mathscr{B}], \mathcal{N} \vdash \varphi^\flat$ iff $\Vdash_{\mathscr{B}} \varphi$."*
- **Note**: Because the modified clausal system $\mathcal{N}$ equates $\chi^\flat$ with
  the logical behavior of $\chi$ (and $\bot^\flat$ with falsum), a base $\mathscr{B}$ whose
  atomic rules already mention one of the auxiliary flattening atoms $\bot^\flat$ or
  $\chi^\flat$ (for compound $\chi \in \Xi$) can directly assert $\varphi^\flat$ in
  $[\mathscr{B}], \mathcal{N}$ without supporting $\varphi$ in $\mathscr{B}$. While the backward
  direction ($\Vdash_{\mathscr{B}} \varphi \implies [\mathscr{B}], \mathcal{N} \vdash \varphi^\flat$)
  holds unconditionally for every base $\mathscr{B}$, the forward direction fails without a
  freshness assumption excluding those auxiliary flattening atoms from $\mathscr{B}$.
- **Compiling Lean counterexamples**:
  - `PaperErrata.erratum3_correspondence_compound_counterexample` and
    `PaperErrata.exists_erratum3_correspondence_compound_counterexample` (`Errata.lean`): for
    $\varphi := \mathrm{var}\, 0 \land \mathrm{var}\, 1$ and the single-rule base
    $\mathscr{B} := \{ \varepsilon \Rightarrow (\mathrm{var}\, 0 \land \mathrm{var}\, 1)^\flat \}$,
    $[\mathscr{B}], \mathcal{N} \vdash \varphi^\flat$ holds while $\not\Vdash_{\mathscr{B}} \varphi$.
  - `PaperErrata.erratum3_correspondence_bot_counterexample` and
    `PaperErrata.exists_erratum3_correspondence_bot_counterexample` (`Errata.lean`): for
    $\varphi := \bot$ and $\mathscr{B} := \{ \varepsilon \Rightarrow \bot^\flat \}$,
    $[\mathscr{B}], \mathcal{N} \vdash \bot^\flat$ holds while $\not\Vdash_{\mathscr{B}} \bot$.
- **Formalized statement**: Restrict Lemma 6 (`BaseExtension.correspondence_iff` in
  `Correspondence.lean`) to bases satisfying `B.Avoids (freshAtoms flat Ξ)` (no rule in `B`
  mentions `flat ⊥` or `flat χ` for non-atomic `χ ∈ Ξ`), while retaining the unconditional
  backward theorem `BaseExtension.correspondence_backward`. Since the empty base vacuously avoids
  `freshAtoms flat Ξ` (`base_avoids_empty`), the empty-base case `correspondence_empty_iff` and
  the main soundness-and-completeness theorem (`suppValid_empty_iff_intProvable_empty`) hold
  without restriction.

## Source & Attribution

- **Title**: On an Inferential Semantics for Intuitionistic Sentential Logic
- **Author**: Alexander V. Gheorghiu
- **Copyright**: Copyright © 2025 Alexander V. Gheorghiu (retained by the author under CC BY 4.0;
  the source LaTeX does not carry a separate publisher copyright line)
- **Source**: <https://arxiv.org/abs/2503.05360> (`arXiv:2503.05360v2`, March 2025, updated April
  2025; *Journal of Logic and Computation*, 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (Legal Code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source paper and all materials licensed under CC BY 4.0 are
  provided as-is and without warranties of any kind (see Section 5 of the CC BY 4.0 legal code at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2503_05360/*.lean`)
  and the accompanying documentation (`README.md`)
  are an AI-generated formalization adapted from the source paper. Modifications consist of
  translating the definitions, proofs, and metatheorems into Lean 4 over canonical intuitionistic
  syntax and Hilbert/sequent calculi, including three statement repairs documented in
  `## Formalization Notes`. No endorsement by, or affiliation with, the original author is implied.

## Scope

- **Mathematical coverage**: All formalizable definitions, lemmas, equations, and theorems of
  Sections 2–4 (`main.tex`, lines 93–369) are formalized under `namespace Papers.arxiv_2503_05360`,
  together with the cut-free single-succedent sequent calculus equivalence (`IntG3Deriv`)
  supporting Mints' clausal representation theorem and a finite-context generalization
  (`BaseExtension.suppValid_finset_iff_intProvable`). Section 1 (Introduction) and Section 5
  (Discussion) are informal motivation and philosophical commentary.
- **Explicit standing assumption**: Theorem 1 (`BaseExtension.suppValid_empty_iff_intProvable_empty`)
  and subformula-flattening existence (`IntFormula.exists_flat_injOn`) make explicit the standard
  assumption `[Infinite P]` on the type of basic sentences (needed for arbitrary subformula
  flattening injections and false on finite atom types).
- **Statement repairs**: Three statement discrepancies in the source LaTeX (`main.tex:210`,
  Lemma 2 at `main.tex:225`, and Lemma 6 at `main.tex:318–323`) are repaired in
  `ClausalTranslation.lean` and `Correspondence.lean`, with compiling `ℕ`/`Bool` counterexamples in
  `Errata.lean` and full details in `## Formalization Notes`.

## Section-to-Module Map

| Source location (`main.tex`) | Mathematical content | Lean module & key declarations (under `Papers.arxiv_2503_05360`) |
|:--- |:--- |:--- |
| Section 2 (lines 99–186; Definitions 1–4, Figure 1, Lemma 1) | Atomic rules, bases, `⊢_B`, logical weight `w(φ)`, support `⊩_B` / `⊩`, empty-base lemma, Hilbert soundness | [`BaseSemantics.lean`](Papers/arxiv_2503_05360/BaseSemantics.lean): `BaseExtension.AtomicRule`, `BaseExtension.BaseDerives`, `BaseExtension.suppEmpty`, `BaseExtension.suppCtx`, `BaseExtension.SuppValid`, `BaseExtension.suppValid_iff_suppCtx_empty`, `IntProvable.suppValid` |
| Supporting calculus for Sections 3–4 | Cut-free single-succedent sequent calculus `G3ip`, admissibility of cut, equivalence with `IntProvable` | [`SequentCalculus.lean`](Papers/arxiv_2503_05360/SequentCalculus.lean): `IntG3DerivN`, `IntG3Deriv`, `IntG3Deriv.cut`, `IntProvable.iff_intG3Deriv` |
| Sections 3–4 (lines 191–298; Lemmas 2–5) | Clauses, repaired Mints' system `M_X`, Lemma 2 (repaired), Lemma 3, modified system `N`, Lemma 4, Lemma 5, flattening map existence | [`ClausalTranslation.lean`](Papers/arxiv_2503_05360/ClausalTranslation.lean): `IntFormula.IsBasicClause`, `IntFormula.IsClause`, `ClausalTranslation.mintsClauses`, `ClausalTranslation.modMintsClauses`, `ClausalTranslation.intProvable_mints_iff`, `ClausalTranslation.inf_resolution`, `ClausalTranslation.intProvable_modMints_iff`, `ClausalTranslation.modMints_*_iff`, `IntFormula.exists_flat_injOn` |
| Section 4 (lines 300–368; equation `(*)`, Lemma 6, Theorem 1) | Base-to-clause embedding `[-]`, `B ⊆ C ↔ [B] ⊆ [C]`, equation `(*)`, bridge base `modMintsBase`, amended Lemma 6, Theorem 1 (`⊩ φ ↔ ⊢ φ`), finite-context completeness | [`Correspondence.lean`](Papers/arxiv_2503_05360/Correspondence.lean): `BaseExtension.ruleToFormula`, `BaseExtension.baseToClauses`, `BaseExtension.baseToClauses_subset_iff`, `BaseExtension.baseToClauses_intProvable_iff`, `BaseExtension.modMintsBase`, `BaseExtension.correspondence_iff`, `BaseExtension.suppValid_empty_iff_intProvable_empty`, `BaseExtension.suppValid_finset_iff_intProvable` |
| Formalization notes witnesses (lines 210, 225, 318–323) | Canonical `ℕ`/`Bool` counterexamples to the three unamended source statements | [`Errata.lean`](Papers/arxiv_2503_05360/Errata.lean): `PaperErrata.erratum1_*`, `PaperErrata.erratum2_*`, `PaperErrata.erratum3_*` |

## Verification

From the repository root:

```bash
lake build --no-ansi -q
lake exe module-system Papers
lake exe axioms --module Papers.arxiv_2503_05360.Correspondence
lake exe axioms --module Papers.arxiv_2503_05360.Errata
```
