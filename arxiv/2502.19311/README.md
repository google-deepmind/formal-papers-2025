# Faithful Logic Embeddings in HOL -- Deep and Shallow (`arXiv:2502.19311v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Christoph Benzmüller, *Faithful Logic Embeddings in HOL -- Deep and
Shallow* (`arXiv:2502.19311v3`), all proved inside `namespace Papers.arxiv_2502_19311` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no megatheorems or
unproved hypotheses.

## Source & Attribution

- **Title**: *Faithful Logic Embeddings in HOL -- Deep and Shallow*
- **Author(s)**: Christoph Benzmüller
- **Copyright**: Copyright © 2025 Christoph Benzmüller (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.19311 (`arXiv:2502.19311v3`); arXiv cs.LO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Canonical Carriers

The formalization covers all mathematical definitions, semantic and syntactic modal systems,
embedding translations, faithfulness and surjectivity theorems (together with their countermodels),
Hilbert-calculus derivations, Sahlqvist correspondence theorems, Figure 5 and modal-cube
countermodels, Löb-axiom characterizations, and the full 80-pair modal logic cube classification
for $F_1$–$F_{10}$ from `final.tex` (`arXiv:2502.19311v3`) and the
accompanying formal developments in `isabelle/`.

Where canonical definitions exist upstream, the formalization bridges directly to them:

- `PaperLib.Computability.TypeTheory.SimpleType` (`SimpleType`, `SimpleType.infinite_carrier`)
  for simple type projections and infinite base domains.
- `PaperLib.Logic.Modal.Defs` (`ModalFormula`, `ModalFormula.Satisfies`) and
  `PaperLib.Logic.Modal.Correspondence` (`ModalFormula.ValidOnFrame`, `SetRel.induce`,
  `SetRel.restrictVal`, `SetRel.isRefl_iff_forall_validOnFrame_axiomT`,
  `SetRel.isSymm_iff_forall_validOnFrame_axiomB`,
  `SetRel.isTrans_iff_forall_validOnFrame_axiomFour`) for deep modal syntax and Sahlqvist
  correspondences.
- `PaperLib.Logic.NonClassical.KripkeSemantics` (`UnimodalFormula`, `UnimodalFormula.satisfies`,
  `UnimodalFormula.FrameValid`, `UnimodalFormula.loebFormula`,
  `UnimodalFormula.frameValid_loebFormula_iff`, `KripkeFrame.wellFounded_inv_iff_has_max`) for
  unimodal Kripke frames and the Löb axiom.

Empirical Isabelle/HOL prover/model-finder timing comparisons, pedagogical discussion, and
screenshot commentary in Sections 1 and 8–10 are outside the mathematical theorem inventory.

## Module Map

- `Papers/arxiv_2502_19311.lean`: top-level umbrella importing all ten submodules.
- `Papers/arxiv_2502_19311/HolSemantics.lean`: simple types (`HolType`, `⇒ₕ`, `toSimpleType`),
  HOL signatures and terms (`HolSig`, `HolTerm`), frames, assignments, pre-models (`HolFrame`,
  `HolAssign`, `HolPreModel`), denotation and Henkin semantics (`Denotes`, `IsHenkinModel`,
  `evalHenkin`, `ValidInAllHenkin`), standard models (`IsStandardFrame`, `IsStandardModel`,
  `ValidInAllStandard`), and concrete standard witnesses.
- `Papers/arxiv_2502_19311/Embeddings.lean`: relational preliminaries (`EquivalenceRel`,
  `IsEuclidean`, `ConverseWf`), deep embedding (`PmlFormula`, `relativeTruthD`, `ValDOn`, `ValD`),
  maximal shallow embedding (`MaxShallowFormula`, `relativeTruthS`, `ValSOn`, `ValS`), minimal
  shallow embedding (`MinShallowFormula`, `relativeTruthM`, `ValM`), and canonical bridges
  (`toModalFormula`, `toUnimodalFormula`).
- `Papers/arxiv_2502_19311/Faithfulness.lean`: deep-to-shallow translations (`dpToShMax`,
  `dpToShMin`), mutual faithfulness theorems (`faithful1a`, `faithful1b`, `faithful2`,
  `faithful3`), minimal-shallow surjectivity (`sound1`, `sound2`), maximal-shallow surjectivity
  counterexamples (`not_sound3_maxShallow`, `not_sound4_maxShallow`), and S5 faithfulness
  (`valDS5On_iff_valSS5On`, `valDS5_iff_valSS5`, `valDS5On_imp_valMS5`, `valDS5_imp_valMS5`,
  `not_valMS5_imp_valDS5On`).
- `Papers/arxiv_2502_19311/HilbertCalculi.lean`: object-level Hilbert calculi (`HilbertKDeriv`,
  `HilbertS4Deriv`, `HilbertS5Deriv`) with soundness and derived theorems (`hilbertKDeriv_kDia`,
  `hilbertKDeriv_sider610`), plus embedded Hilbert rules and Sider Ex. 6.10 derivations (`t1a_*`,
  `t1b_*`) across all three embeddings.
- `Papers/arxiv_2502_19311/Correspondence.lean`: Sahlqvist correspondences for reflexivity ($M$),
  symmetry ($B$), and transitivity ($4$) across minimal shallow (`cM_min`, `cB_min`, `c4_min`),
  maximal shallow (`cM_max`, `cB_max`, `c4_max`), and deep (`cM_deep`, `cB_deep`, `c4_deep`)
  embeddings, bridges to `PaperLib.Logic.Modal.Correspondence`, and derived **KB** / **K4B**
  theorems (`kb_theorem_*`, `k4b_theorem_*`).
- `Papers/arxiv_2502_19311/Countermodels.lean`: Figure 5 countermodel (`fig5Rel`, `fig5Pred`,
  `not_refl_imp_axiom4_*`) and countermodels to modal collapse (`not_modalCollapse_*`), linearity
  (`not_linearity_*`), and Church–Rosser (`not_churchRosser_*`) across all three embeddings.
- `Papers/arxiv_2502_19311/LoebAxiom.lean`: Löb formulas (`loebD`, `loebS`, `loebM`), 1-world
  general-validity countermodels (`loeb1_*`), full characterization (`ConverseWf R ∧ IsTrans w R`,
  `loeb3_*`), irreflexivity (`loeb3c_*`), and `UnimodalFormula.loebFormula` bridges across all
  three embeddings.
- `Papers/arxiv_2502_19311/CubeLogics.lean`: the eight modal cube logics (`CubeLogic`,
  `CubeLogic.subLogic`), frame conditions (`CubeLogic.SatFrame`), and syntactic axiom schema
  equivalences (`CubeLogic.SatAxiomMin`, `CubeLogic.SatAxiomMax`, `CubeLogic.SatAxiomDeep`,
  `cubeLogic_satAxiom*_iff_satFrame`).
- `Papers/arxiv_2502_19311/CubeFormulas.lean`: cube test formulas $F_1$–$F_{10}$ across all three
  embeddings (`F1m`–`F10m`, `F1s`–`F10s`, `F1d`–`F10d`), indexed evaluators (`evalCubeFormula*`,
  `cubeFormulaHoldsIn`), cross-embedding bridges, and positive cube soundness (`holds_F1_*`–
  `holds_F10_*`, `holds_evalCubeFormula*`).
- `Papers/arxiv_2502_19311/CubeClassification.lean`: semantic and syntactic cube validity
  (`CubeValid*`, `CubeAxValid*`), unified 80-pair classification theorems
  (`cubeFormula_valid_*_iff`, `cubeFormula_axValid_*_iff`), and per-formula weakest-logic
  corollaries (`cube_valid_F1_min`–`cube_valid_F10_min`, `cube_valid_F1_max`–
  `cube_valid_F10_max`, `cube_valid_F1_deep`–`cube_valid_F10_deep`).

## Source Typographical Notes

No compiled mathematical claim in `arXiv:2502.19311v3` is false under its standing assumptions.
Five minor typographical slips in `final.tex` are resolved cleanly according to surrounding
mathematical context:

1. `final.tex:109`: the equality constant is printed as $=_{\alpha\Rightarrow\alpha\Rightarrow\alpha}$
   where range type $o$ ($=_{\alpha\Rightarrow\alpha\Rightarrow o}$, matching `final.tex:116`) is
   intended.
2. `final.tex:182`: Section 5 prose reads "deeply embedded" in one place where "maximally shallowly
   embedded" is intended.
3. `final.tex:195`: minimal shallow atomic formulas are written $a^s$ where $a^m$ is intended.
4. `final.tex:331`: formula $F_5$ carries an unmatched closing parenthesis.
5. `final.tex:346`: the count of formula–logic pairs in the modal cube is printed as $3^2 \times 10$
   rather than $2^3 \times 10 = 80$.

## Related formalizations

- **Original Rocq/Coq/Isabelle/AFP formalization (Christoph Benzmüller)** — Original Rocq/Coq/Isabelle/AFP formalization described in arXiv:2502.19311; this Lean 4 package is an independent AI-generated formalization from the paper.
