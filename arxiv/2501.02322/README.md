# Sequent Calculus for the Subintuitionistic Logic $\mathsf{WF_{N_2}}$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Fatemeh Shirmohammadzadeh Maleki, *"Sequent calculus for the
subintuitionistic logic $\mathsf{WF_{N_2}}$"*, `arXiv:2501.02322v1` (`arXiv:2501.02322`, 2025).

## Formalization Notes

Source preprint: Fatemeh Shirmohammadzadeh Maleki, *"Sequent calculus for the subintuitionistic
logic $\mathsf{WF_{N_2}}$"*, `arXiv:2501.02322v1` (`arXiv:2501.02322`, 2025).

### 1. Typographical Two-Premise $(R_{\lor_\square})$ Rule in Table 3

- **Source location**: `Gentzen-style_for_WFN2.tex`,
  Table 3 (lines 558–561), referenced in Section 4 (line 602) and Theorem 4.1
  (lines 616–618).
- **Statement in compiled TeX**: Table 3 prints the right disjunction rule $(R_{\lor_\square})$ of
  the classical multi-succedent modal sequent calculus $\mathsf{G3M_{Nec}}$ with two premises:
  $$\frac{\Gamma \Rightarrow \Delta, A \qquad \Gamma \Rightarrow \Delta, B}{\Gamma \Rightarrow \Delta, A \lor B} R_{\lor_\square}$$
  (repeating the premise pattern of $(R_{\land_\square})$ immediately above it), whereas the cited
  source for $\mathsf{G3M_{Nec}}$ (E. Orlandelli, *"Sequent calculi and interpolation for
  non-normal modal and deontic logics"*, `arXiv:1903.11342v4`, Table 1) and Table 2
  (lines 311–314) of `arXiv:2501.02322v1` use the standard multi-succedent G3 single-premise rule
  $$\frac{\Gamma \Rightarrow \Delta, A, B}{\Gamma \Rightarrow \Delta, A \lor B} R_{\lor_\square}.$$
- **Formal counterexample under the printed rule**: Under the two-premise rule (formalized verbatim
  as `Papers.arxiv_2501_02322.G3MNecDerivPrinted` in
  `Papers/arxiv_2501_02322/ModalSequent.lean`), for any two distinct propositional atoms $p \neq q$
  (and concretely $p_0, p_1$ over $\mathbb{N}$), the sequent
  $p \lor q \Rightarrow p \lor q$ is not derivable:
  - `Papers.arxiv_2501_02322.not_nonempty_g3mNecDerivPrinted_or_id` and
    `Papers.arxiv_2501_02322.not_nonempty_g3mNecDerivPrinted_or_id_nat` show that the generalized
    identity property stated on line 602 ($A, \Gamma \Rightarrow \Delta, A$ derivable for all $A$)
    fails on $A = p_0 \lor p_1$ with $\Gamma = \Delta = \emptyset$.
  - `Papers.arxiv_2501_02322.gwfProves_and_not_g3mNecDerivPrinted_or` (in
    `Papers/arxiv_2501_02322/ModalEmbedding.lean`) shows that Theorem 4.1 fails on
    $\Gamma = \{p \lor q\}$ and $\Delta = \{p \lor q\}$, since
    $\mathsf{GWF_{N_2}} \vdash p \lor q \Rightarrow p \lor q$ while its $\square$-translation
    $p \lor q \Rightarrow p \lor q$ has no derivation in `G3MNecDerivPrinted`.
- **Resolution**: `Papers.arxiv_2501_02322.G3MNecDeriv` uses Orlandelli's standard single-premise
  rule $\Gamma \Rightarrow \Delta, A, B \vdash \Gamma \Rightarrow \Delta, A \lor B$, under which
  generalized identity (`G3MNecDeriv.idGeneral`), height-preserving invertibility, weakening,
  contraction, cut admissibility (`G3MNecDeriv.cut`), Theorem 4.1
  (`gwfProves_iff_g3mNecProves_map_boxTrans`), and Theorem 4.2
  (`wfProves_conjFinset_imp_disjFinset_iff_mNecProves_boxTrans`) hold unconditionally.

## Source & Attribution

- **Title**: *Sequent calculus for the subintuitionistic logic $\mathsf{WF_{N_2}}$*
- **Author(s)**: Fatemeh Shirmohammadzadeh Maleki
- **Copyright**: Copyright © 2025 Fatemeh Shirmohammadzadeh Maleki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.02322 (`arXiv:2501.02322v1` / `arXiv:2501.02322`); arXiv math.LO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, proof systems, structural admissibility lemmas, cut-elimination theorems,
neighborhood completeness theorems, modal companion embeddings, and single-succedent results in
`arXiv:2501.02322v1` are formalized inside `namespace Papers.arxiv_2501_02322` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or
unproved hypotheses.

- **Section 2 — Neighborhood Semantics and Hilbert System $\mathsf{WF_{N_2}}$**:
  - Propositional language $\mathsf{Frm}$ (`WFForm`), $N$-neighborhood frames (`NFrame`, extending
    `NeighborhoodFrame`), superset closure (`NFrame.IsSupersetClosed`, shown equivalent to
    `NeighborhoodFrame.IsMonotonic`), $N$-neighborhood models (`NModel`), satisfaction, validity,
    and semantic entailment (`WFForm.Entails`).
  - Hilbert-style axiomatic system $\mathsf{WF_{N_2}}$ (`IsWFAxiom`, `WFProves`) and restricted
    consequence relation from assumptions (`WFDerives`), Weak Deduction Theorem
    (`wfDerives_singleton_iff`, `wfDerives_list_iff`), and soundness and strong completeness with
    respect to superset-closed $N$-neighborhood frames (`wfDerives_iff_entails`,
    `wfProves_iff_valid`).
- **Section 3 — Multi-Succedent Sequent Calculus $\mathsf{GWF_{N_2}}$**:
  - Extended formula hierarchy $\mathsf{Frm} \subseteq \mathsf{Frm_1} \subseteq \mathsf{Frm_2}$
    (`SeqForm`, `SeqForm.IsFrm`, `SeqForm.IsFrm1`, `SeqForm.IsStrictImplicational`) and proof trees
    of $\mathsf{GWF_{N_2}}$ (`GWFDeriv`, `GWFProvesAt`, `GWFProves`).
  - Generalized identity (`GWFDeriv.idGeneral`), height-preserving rule invertibility (`invAndL`,
    `invAndR_left`, `invAndR_right`, `invOrL_left`, `invOrL_right`, `invOrR`, `invMatImpL_left`,
    `invMatImpL_right`, `invMatImpR`), empty-context strict-implication inversion
    (`GWFDeriv.invImpR_empty`), height-preserving weakening (`weakenL`, `weakenR`), and
    height-preserving contraction (`contrL`, `contrR`).
  - Syntactic weight (`SeqForm.weight`), cut-height (`GWFDeriv.cutHeight`), cut admissibility
    (`GWFDeriv.cut`, `GWFProves.cut`), extended subformula property
    (`GWFDeriv.extSubformula_property`), absence of $(R_\supset)$ when the succedent lies in
    $\mathsf{Frm}$ (`GWFDeriv.not_usesMatImpR_of_forall_isFrm`), and deductive equivalence between
    $\mathsf{WF_{N_2}}$ and $\mathsf{GWF_{N_2}}$
    (`wfProves_conjFinset_imp_disjFinset_iff_gwfProves`).
- **Section 4 — Syntactic Embedding into Classical Modal Logic $\mathsf{M_{Nec}}$**:
  - Classical modal language $\mathcal{L}_\square$ (`ModalBoxForm`), Hilbert system
    $\mathsf{M_{Nec}}$ (`MNecProves`) and its equivalence with the neighborhood modal logic
    $\mathrm{EM} + \square\top$ (`mNecProves_iff_mem_logicEM_add_boxTop`), and G3-style sequent
    calculus $\mathsf{G3M_{Nec}}$ (`G3MNecDeriv`, `G3MNecProves`) with full structural and cut
    admissibility and Hilbert equivalence
    (`mNecProves_conjMultisetBox_imp_disjMultisetBox_iff_g3mNecProves`).
  - Došen $\square$-translation (`WFForm.boxTrans`, `SeqForm.boxTrans`), faithful sequent-calculus
    embedding (`gwfProves_iff_g3mNecProves_map_boxTrans`), and syntactic modal companion theorems
    (`isModalCompanion_wfProves_mNecProves`,
    `wfProves_conjFinset_imp_disjFinset_iff_mNecProves_boxTrans`,
    `wfProves_iff_boxTrans_mem_logicEM_add_boxTop`).
  - In Table 3 (`Gentzen-style_for_WFN2.tex`), $(R_{\lor_\square})$ is printed
    with two premises rather than Orlandelli's single-premise G3 rule; see
    [Formalization Notes](#formalization-notes) for the formal counterexample
    (`not_nonempty_g3mNecDerivPrinted_or_id`, `gwfProves_and_not_g3mNecDerivPrinted_or`) and the
    single-premise repair (`G3MNecDeriv`).
- **Section 5 — Single-Succedent Calculus $\mathsf{GWF^s_{N_2}}$ and Disjunction Property**:
  - Single-succedent sequent calculus $\mathsf{GWF^s_{N_2}}$ (`GWFsDeriv`, `GWFsProvesAt`,
    `GWFsProves`), generalized identity (`GWFsDeriv.idGeneral`), height-preserving left weakening
    (`GWFsDeriv.weakenL`), height-preserving rule invertibility, height-preserving left
    contraction (`GWFsDeriv.contrL`), and cut admissibility (`GWFsDeriv.cut`, `GWFsProves.cut`).
  - Height-preserving embedding into $\mathsf{GWF_{N_2}}$ (`gwfProvesAt_of_gwfsProvesAt`),
    succedent-disjunction translation from $\mathsf{GWF_{N_2}}$
    (`gwfsProves_disjMultiset_of_gwfProves`), three-way equivalence among $\mathsf{WF_{N_2}}$,
    $\mathsf{GWF_{N_2}}$, and $\mathsf{GWF^s_{N_2}}$ (`wfProves_gwfProves_gwfsProves_tfae`), and
    the disjunction property for $\mathsf{GWF^s_{N_2}}$ (`gwfsProves_or_iff`) and
    $\mathsf{WF_{N_2}}$ (`wfProves_or_iff`).

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2501_02322/SyntaxSemantics.lean` | Language $\mathsf{Frm}$, $N$-neighborhood frames/models, superset closure, satisfaction, and entailment (Section 2) |
| `Papers/arxiv_2501_02322/HilbertCompleteness.lean` | Hilbert system $\mathsf{WF_{N_2}}$, Weak Deduction Theorem, canonical model, soundness, and strong completeness (Section 2) |
| `Papers/arxiv_2501_02322/SequentCalculus.lean` | Extended languages $\mathsf{Frm_1}, \mathsf{Frm_2}$, calculus $\mathsf{GWF_{N_2}}$, identity, hp-invertibility, hp-weakening, and hp-contraction (Section 3.1) |
| `Papers/arxiv_2501_02322/CutAndEquivalence.lean` | Cut admissibility, extended subformula property, $(R_\supset)$-free lemma, and equivalence of $\mathsf{GWF_{N_2}}$ with $\mathsf{WF_{N_2}}$ (Sections 3.1–3.2) |
| `Papers/arxiv_2501_02322/ModalSyntax.lean` | Modal language $\mathcal{L}_\square$, Hilbert system $\mathsf{M_{Nec}}$, and equivalence with $\mathrm{EM} + \square\top$ (Section 4) |
| `Papers/arxiv_2501_02322/ModalSequent.lean` | Modal sequent calculus $\mathsf{G3M_{Nec}}$, structural rules, cut admissibility, box inversion, and printed-rule counterexample (Section 4) |
| `Papers/arxiv_2501_02322/ModalEmbedding.lean` | Completeness of $\mathsf{G3M_{Nec}}$ for $\mathsf{M_{Nec}}$, $\square$-translation, faithful sequent embedding, and modal companion theorems (Section 4) |
| `Papers/arxiv_2501_02322/SingleSuccedent.lean` | Single-succedent calculus $\mathsf{GWF^s_{N_2}}$, structural and cut admissibility, equivalence with $\mathsf{GWF_{N_2}}$ and $\mathsf{WF_{N_2}}$, and disjunction property (Section 5) |
| `Papers/arxiv_2501_02322.lean` | Top-level umbrella module exporting the formalization |
