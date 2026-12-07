# Unified Gentzen Approach to Connexive Logics over Wansing's C

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Open-Assumption Set Inclusion vs. Equality for Open Derivations in `nC`

#### Compiled Source Location

- `connexive-logics-EPTCS.tex` (`arXiv:2501.00498v1`), Section 3 ("Gentzen-style natural deduction systems"):
  - **Lemma 3.7, part 2(a)** (lines 2035–2061)
  - **Theorem 3.9** (lines 2588–2603)

#### Mathematical Explanation

In Section 3 (Definition 3.1), the basic connexive natural deduction system $\mathrm{nC}$ extends $\mathrm{NJ}^+$ with the connexive negation introduction and elimination rules, without $(\mathrm{EM})$ or $(\mathrm{GEM})$. Under Definitions 3.3 and 3.5, every elimination rule requires a composite major premise, and a normal derivation contains no maximum formula.

1. **Lemma 3.7(2)(a) for $\mathrm{nC}$**: Lemma 3.7(2) states that for any $i \in \{1, 2, 3, 4\}$, if $S_i - (\mathrm{cut}) \vdash \Gamma \Rightarrow \beta$, then there exists a normal derivation $\mathcal{D}'$ in $N_i$ satisfying $\mathrm{oa}(\mathcal{D}') = \Gamma$ and $\mathrm{end}(\mathcal{D}') = \beta$. For $i = 1$ ($S_1 = \mathrm{sC}$, $N_1 = \mathrm{nC}$) and distinct propositional variables $p \neq q$, the sequent $\{p, q\} \Rightarrow p$ is cut-free provable in $\mathrm{sC}$ by $(\mathrm{init1})$. However, in $\mathrm{nC}$, tracing major premises along any non-assumption elimination-rooted normal derivation of $p$ forces at least one non-atomic open assumption (`normal_nC_elim_has_nonvar_oa`), while no introduction rule has conclusion $p$. Consequently, any normal $\mathrm{nC}$-derivation $\mathcal{D}'$ of $p$ whose open assumptions are all atomic variables must equal the assumption leaf $p$ itself (`normal_nC_var_eq_assume`), so $\mathrm{oa}(\mathcal{D}') = \{p\} \neq \{p, q\}$.
2. **Theorem 3.9 for open derivations in $\mathrm{nC}$**: Theorem 3.9 states that every derivation $\mathcal{D}$ in $N \in \{\mathrm{nC}, \mathrm{nC3}, \mathrm{nMC}, \mathrm{nCN}\}$ has a normal derivation $\mathcal{D}'$ with $\mathrm{oa}(\mathcal{D}') = \mathrm{oa}(\mathcal{D})$ and $\mathrm{end}(\mathcal{D}') = \mathrm{end}(\mathcal{D})$. Because vacuous discharge is permitted in $(\to\mathrm{I})$ (Definition 3.1(1)), applying $(\to\mathrm{E})$ to $((\to\mathrm{I})\; p)$ (vacuously discharging $q$) and the open assumption $q$ constructs a non-normal $\mathrm{nC}$-derivation $\mathcal{D}$ with $\mathrm{oa}(\mathcal{D}) = \{p, q\}$ and $\mathrm{end}(\mathcal{D}) = p$. By the same structural fact, no normal $\mathrm{nC}$-derivation $\mathcal{D}'$ of $p$ has $\mathrm{oa}(\mathcal{D}') = \{p, q\}$.

In $\mathrm{nC3}$, $\mathrm{nMC}$, and $\mathrm{nCN}$, unused open assumptions $\theta$ can be reintroduced without forming maximum formulas because $(\mathrm{EM})$ and $(\mathrm{GEM})$ are treated as introduction rules (Remark 3.4), using $(\to\mathrm{E})$ on the discharged assumption $(\theta \to \beta)$ and $\theta$. In $\mathrm{nC}$, neither rule is present.

#### Formalized Lean Counterexamples

All counterexamples are proved on genuine `Formula`, `SeqCutFreeProves`, `NDeriv`, and `NDeriv.IsNormal` definitions in [`Equivalence.lean`](Papers/arxiv_2501_00498/Equivalence.lean):

- `Papers.arxiv_2501_00498.erratum_lemma_nc_systems_nC_counterexample`: for any atom type `α` and distinct `p q : α`, `SeqCutFreeProves .sC {.var p, .var q} (.var p)` holds while `¬ ∃ d' : NDeriv .nC [] (.var p), d'.IsNormal ∧ d'.oa = {.var p, .var q}`.
- `Papers.arxiv_2501_00498.erratum_lemma_nc_systems_nC_counterexample_fin2`: concrete `Fin 2` instantiation with `p = 0`, `q = 1`.
- `Papers.arxiv_2501_00498.erratum_normalization_nC_counterexample`: for distinct `p q : α`, exhibits `d : NDeriv .nC [] (.var p)` with `d.oa = {.var p, .var q}` having no normal `d' : NDeriv .nC [] (.var p)` with `d'.oa = {.var p, .var q}`.
- `Papers.arxiv_2501_00498.erratum_normalization_nC_counterexample_fin2`: concrete `Fin 2` instantiation with `p = 0`, `q = 1`.

#### Repaired Formal Statements Proved in Lean

1. **Universal open-assumption inclusion across all systems (including open $\mathrm{nC}$)**:
   - `Papers.arxiv_2501_00498.seqCutFree_to_normalND_subset`: any cut-free sequent derivation in `L.toSeqSystem` yields a normal derivation `d' : NDeriv L [] β` with `d'.oa ⊆ Γ`.
   - `Papers.arxiv_2501_00498.normalization_subset`: any derivation `d : NDeriv L [] β` normalizes to `d' : NDeriv L [] β` with `d'.IsNormal` and `d'.oa ⊆ d.oa`.
   - `Papers.arxiv_2501_00498.Reduces.oa_subset`: single-step reductions `d ≫ d'` satisfy `d'.oa ⊆ d.oa`.
2. **Exact open-assumption equality where the source statement holds**:
   - `Papers.arxiv_2501_00498.seqCutFree_to_normalND_exact` and `Papers.arxiv_2501_00498.normalization_exact`: exact equality `d'.oa = Γ` and `d'.oa = d.oa` hold for $\mathrm{nC3}$, $\mathrm{nMC}$, and $\mathrm{nCN}$ (`L.hasEM = true ∨ L.hasGEM = true`), witnessed concretely by `nonvacuity_nC3_exact_oa` and `nonvacuity_nMC_exact_oa`.
   - `Papers.arxiv_2501_00498.seqCutFree_empty_to_normalND` and `Papers.arxiv_2501_00498.normalization_closed_nC`: exact equality `d'.oa = ∅` holds for closed derivations (`Γ = ∅`, `d.oa = ∅`) in $\mathrm{nC}$.
   - `Papers.arxiv_2501_00498.equivalence_nC_sC`, `Papers.arxiv_2501_00498.equivalence_nC3_sC3`, `Papers.arxiv_2501_00498.equivalence_nMC_sMCStar`, and `Papers.arxiv_2501_00498.equivalence_nCN_sCNStar` (Theorem 3.8) hold unconditionally for all four systems.

## Source & Attribution

- **Title**: *Unified Gentzen Approach to Connexive Logics over Wansing's C*
- **Author(s)**: Norihiro Kamide
- **Copyright**: Copyright © 2024 Norihiro Kamide (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.00498 (`arXiv:2501.00498v1`); DOI: https://doi.org/10.4204/EPTCS.415.19; EPTCS 415, 2024, pp. 214-228
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers Norihiro Kamide's paper *"Unified Gentzen Approach to Connexive Logics over Wansing's C"* (`arXiv:2501.00498v1`, `connexive-logics-EPTCS.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

All formalizable definitions, propositions, lemmas, and theorems in Sections 2 and 3 of the compiled paper are formalized:

1. **Sequent calculi (Section 2)**: positive intuitionistic sequent calculi $\mathrm{LJ}^+$ and $\mathrm{LJ}^+ + (\mathrm{Peirce})$, connexive sequent calculi $\mathrm{sC}$, $\mathrm{sC3}$, $\mathrm{sMC}$, $\mathrm{sCN}$, $\mathrm{sMC}^*$, and $\mathrm{sCN}^*$ over finite-set antecedents, generalized initial sequents, cut-free admissibility of weakening, direct Gentzen $(\mathrm{mix})$-elimination for $\mathrm{LJ}^+$ and Peirce-free calculi, Africk's cut-free completeness for $\mathrm{LJ}^+ + (\mathrm{Peirce})$, the Gurevich–Vorob'ev–Rautenberg embedding $\mathrm{sMC} \leftrightarrow \mathrm{LJ}^+ + (\mathrm{Peirce})$, cut-elimination for $\mathrm{sMC}$ and $\mathrm{sCN}$, cut-free equivalences $\mathrm{sMC} \leftrightarrow \mathrm{sMC}^*$ and $\mathrm{sCN} \leftrightarrow \mathrm{sCN}^*$, and theorem-level separation across all six pairs of $\{\mathrm{C}, \mathrm{C3}, \mathrm{MC}, \mathrm{CN}\}$.
2. **Natural deduction (Section 3)**: capture-free locally-nameless natural deduction calculi $\mathrm{NJ}^+$, $\mathrm{nC}$, $\mathrm{nC3}$, $\mathrm{nMC}$, and $\mathrm{nCN}$, open-assumption sets $\mathrm{oa}(\mathcal{D})$, normality (`IsNormal`), elimination frames and the Prawitz-style reduction relation $\gg$ (`Reduces`), translation to and from cut-free sequent derivations, provability equivalence with the companion sequent calculi, and normalization.

**Statement-discrepancy scope note**: For Section 3's Lemma 3.7 (part 2(a)) and Theorem 3.9, exact open-assumption equality ($\mathrm{oa}(\mathcal{D}') = \Gamma$ and $\mathrm{oa}(\mathcal{D}') = \mathrm{oa}(\mathcal{D})$) is proved for $\mathrm{nC3}$, $\mathrm{nMC}$, $\mathrm{nCN}$, and closed derivations ($\Gamma = \emptyset$) in $\mathrm{nC}$, whereas open derivations in $\mathrm{nC}$ satisfy the sharp open-assumption inclusion ($\mathrm{oa}(\mathcal{D}') \subseteq \Gamma$ and $\mathrm{oa}(\mathcal{D}') \subseteq \mathrm{oa}(\mathcal{D})$). Compiling Lean counterexamples and amended statements are documented in `## Formalization Notes`.

## Module Structure & Source Correspondence

| Module | Mathematical Content |
|:--- |:--- |
| [Syntax.lean](Papers/arxiv_2501_00498/Syntax.lean) | Formulas (`PosFormula`, `Formula`), embedding translation (`Formula.fTrans`), sequent calculi (`PosSeqDeriv`, `SeqDeriv`), generalized initial sequents, and weakening |
| [MixElimination.lean](Papers/arxiv_2501_00498/MixElimination.lean) | Direct Gentzen $(\mathrm{mix})$-elimination and cut-elimination for $\mathrm{LJ}^+$ and Peirce-free connexive calculi ($\mathrm{sC}$, $\mathrm{sC3}$, $\mathrm{sMC}^*$, $\mathrm{sCN}^*$) |
| [NaturalDeduction.lean](Papers/arxiv_2501_00498/NaturalDeduction.lean) | Locally-nameless natural deduction systems (`NatDedSystem`, `NDeriv`), open assumptions `oa`, `IsNormal`, capture-free substitution/abstraction, and reduction $\gg$ (`Reduces`) |
| [PeirceCutElimination.lean](Papers/arxiv_2501_00498/PeirceCutElimination.lean) | Africk's cut-free completeness for $\mathrm{LJ}^+ + (\mathrm{Peirce})$, Gurevich–Vorob'ev–Rautenberg embedding, cut-elimination for $\mathrm{sMC}$ and $\mathrm{sCN}$, equivalences with $\mathrm{sMC}^*$ and $\mathrm{sCN}^*$, and separation |
| [Equivalence.lean](Papers/arxiv_2501_00498/Equivalence.lean) | Bidirectional translations between natural deduction and cut-free sequent calculi, equivalence theorems, normalization theorems, and $\mathrm{nC}$ counterexamples |

### Section-to-Declaration Mapping (`connexive-logics-EPTCS.tex`, `arXiv:2501.00498v1`)

- **Section 2 (Gentzen-style sequent calculi)**:
  - Definition 2.1 ($\mathrm{LJ}^+$, $\mathrm{sC}$, $\mathrm{sC3}$, $\mathrm{sMC}$, and $\mathrm{sCN}$): `PosSeqSystem`, `PosSeqDeriv`, `PosSeqProves`, `PosSeqCutFreeProves`, `SeqSystem`, `SeqDeriv`, `SeqProves`, `SeqCutFreeProves` (`Syntax.lean`)
  - Proposition 2.3 (generalized initial sequents): `PosSeqDeriv.pos_initial_sequent`, `PosSeqDeriv.pos_initial_sequent_cutFree`, `SeqDeriv.initial_sequent`, `SeqDeriv.initial_sequent_cutFree` (`Syntax.lean`)
  - Proposition 2.4 (cut-free admissibility of weakening): `PosSeqDeriv.weaken_cutFree`, `SeqDeriv.weaken_cutFree` (`Syntax.lean`)
  - Theorem 2.5 (cut-elimination for $\mathrm{LJ}^+$ and $\mathrm{sC}$): `cut_elimination_ljPlus`, `cut_elimination_sC` (`MixElimination.lean`)
  - Theorem 2.6 (cut-elimination for $\mathrm{sC3}$, $\mathrm{sMC}$, and $\mathrm{sCN}$, including $f$-embedding): `cut_elimination_sC3` (`MixElimination.lean`); `pos_completeness_ljPlusPeirce_cutFree`, `cut_elimination_ljPlusPeirce`, `Formula.fTrans`, `embedding_sMC`, `embedding_sMC_cutFree`, `cut_elimination_sMC`, `cut_elimination_sCN` (`PeirceCutElimination.lean`)
  - Theorem 2.7 (separation of $\mathrm{C}$, $\mathrm{C3}$, $\mathrm{MC}$, and $\mathrm{CN}$): `seqCutFree_sC3_em`, `seqCutFree_sMC_peirce`, `not_seqProves_sMC_em`, `not_seqProves_sC3_peirce`, `separation_C_C3_MC_CN`, `separation_theorems`, `separation_fin2_witness` (`PeirceCutElimination.lean`)
  - Definition 2.8 ($\mathrm{sMC}^*$ and $\mathrm{sCN}^*$): `SeqSystem.sMCStar`, `SeqSystem.sCNStar`, `SeqDeriv.gExMiddle` (`Syntax.lean`)
  - Proposition 2.10 (generalized initial sequents for $\mathrm{sMC}^*$ and $\mathrm{sCN}^*$): `SeqDeriv.initial_sequent`, `SeqDeriv.initial_sequent_cutFree` (`Syntax.lean`)
  - Proposition 2.11 (cut-free admissibility of weakening for $\mathrm{sMC}^*$ and $\mathrm{sCN}^*$): `SeqDeriv.weaken_cutFree` (`Syntax.lean`)
  - Theorem 2.12 (equivalence between $\mathrm{sMC}$/$\mathrm{sCN}$ and $\mathrm{sMC}^*$/$\mathrm{sCN}^*$): `equivalence_sMC_sMCStar`, `equivalence_sCN_sCNStar` (`PeirceCutElimination.lean`)
  - Theorem 2.13 (cut-elimination for $\mathrm{sMC}^*$ and $\mathrm{sCN}^*$): `cut_elimination_sMCStar`, `cut_elimination_sCNStar` (`MixElimination.lean`)
- **Section 3 (Gentzen-style natural deduction systems)**:
  - Definition 3.1 ($\mathrm{NJ}^+$, $\mathrm{nC}$, $\mathrm{nC3}$, $\mathrm{nMC}$, and $\mathrm{nCN}$): `NatDedSystem`, `NDeriv` (`NaturalDeduction.lean`)
  - Definition 3.3 & Remark 3.4: `NDeriv.isIntroRoot`, `NDeriv.isElimRoot`, `NDeriv.oa`, `NatDedProves` (`NaturalDeduction.lean`)
  - Definition 3.5: `NDeriv.isIntroOrElimSplit`, `NDeriv.isNormal`, `NDeriv.IsNormal`, `NDeriv.substBoundAt`, `NDeriv.substBound0` (`NaturalDeduction.lean`)
  - Definition 3.6 (reduction relation): `ElimFrame`, `Reduces`, `Reduces.oa_subset`, `Reduces.not_isNormal`, `exists_reduces_iff_not_isNormal` (`NaturalDeduction.lean`)
  - Lemma 3.7 (translations between $\mathrm{nC}$-family and $\mathrm{sC}$-family): `NDeriv.toSeqDeriv`, `nd_to_seq` (part 1); `seqCutFree_to_normalND_exact`, `seqCutFree_empty_to_normalND`, `seqCutFree_to_normalND_subset`, and `erratum_lemma_nc_systems_nC_counterexample` (part 2) (`Equivalence.lean`)
  - Theorem 3.8 (equivalence between $\mathrm{nC}$-family and $\mathrm{sC}$-family): `equivalence_nd_seq`, `equivalence_nC_sC`, `equivalence_nC3_sC3`, `equivalence_nMC_sMCStar`, `equivalence_nCN_sCNStar` (`Equivalence.lean`)
  - Theorem 3.9 (normalization for $\mathrm{nC}$, $\mathrm{nC3}$, $\mathrm{nMC}$, and $\mathrm{nCN}$): `normalization_exact`, `normalization_closed_nC`, `normalization_subset`, and `erratum_normalization_nC_counterexample` (`Equivalence.lean`)

## Verification

Build and check the complete formalization via:

```bash
lake build
```
