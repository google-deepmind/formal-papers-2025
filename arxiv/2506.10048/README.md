# Growing a Modular Framework for Modal Systems — HOLMS (`arXiv:2506.10048v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record four discrepancies identified in the compiled LaTeX source of Antonella
Bilotta, *"Growing a Modular Framework for Modal Systems- HOLMS: a HOL Light Library"*
(`arXiv:2506.10048v1`), together with compiling Lean counterexamples and repaired formalizations.

---

### 1. Reversed inclusion symbol in Lemma "$\mathbb{S}\mathbf{5}$ extends $\mathbb{B}$" (`chapters/Modal-Logic.tex`, lines 1026–1045)

- **Source location**: `chapters/Modal-Logic.tex`, Section 1.4, Lemma "$\mathbb{S}\mathbf{5}$
  extends $\mathbb{B}$" (`arXiv:2506.10048v1`, lines 1026–1045).
- **Note**: While the lemma title ("$\mathbb{S}\mathbf{5}$ extends $\mathbb{B}$") and the
  accompanying proof both establish $\mathbb{B} \subseteq \mathbb{S}\mathbf{5}$ (deriving
  $\mathcal{S}5 \vdash A \to \Box\Diamond A$), the boxed statement on line 1029 prints the reversed
  inclusion $\mathbb{S}\mathbf{5} \subseteq \mathbb{B}$. In fact $\mathbb{S}\mathbf{5} \not\subseteq
  \mathbb{B}$: the schema $\Box a \to \Box\Box a$ is provable in $\mathbb{S}\mathbf{5}$ (`K4_in_S5`),
  whereas `fin3_refl_symm_not_trans` exhibits a three-element reflexive, symmetric, non-transitive
  frame in `BFrame` falsifying $\Box a \to \Box\Box a$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2506_10048.not_extends_S5_B` in `SoundnessAndCube.lean`.
  - Repaired inclusion: `Papers.arxiv_2506_10048.B_sub_S5` and `B_lt_S5` (`ProperlyExtends BAx
    S5Ax`) in `SoundnessAndCube.lean`.

---

### 2. Seriality argument in the proof of Lemma 1.6.8(2) (`chapters/Modal-Logic.tex`, lines 2062–2070)

- **Source location**: `chapters/Modal-Logic.tex`, Section 1.6.2.3, Lemma 1.6.8 (`lem:appr_std_frame`),
  item 2 (`arXiv:2506.10048v1`, lines 2062–2070).
- **Note**: To prove that the standard relation `Rel_D^A` on `W_D^A` is serial, the prose
  takes `x = w` and invokes axiom `T` ($\Box B \to B$) on `w ∈ W_T^A` to claim `Rel_D^A(w, w)`.
  However, `Rel_D^A` is not reflexive in general on `W_D^A`. For $p := \Box a \to a$ (which is
  unprovable in $\mathbb{D}$ by `not_proves_D_T`), a maximal consistent extension $w \in W_D^p$
  containing $\neg p$ contains $\Box a$ while omitting $a$, so `Rel_D^p(w, w)` fails.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2506_10048.D_standard_rel_not_refl` in `Completeness.lean`.
  - Repaired proof: `Papers.arxiv_2506_10048.SERF_MAXIMAL_CONSISTENT` in `Completeness.lean`
    constructs a genuine successor `x` by extending the $\mathbb{D}$-consistent list $\{B \mid \Box
    B \in w\}$ via `DAx` ($\Box C \to \Diamond C$) and `EXTEND_MAXIMAL_CONSISTENT`.

---

### 3. Printed `L□` rule in `G3KGL` (`chapters/Modal-Logic.tex`, line 3012)

- **Source location**: `chapters/Modal-Logic.tex`, Section 1.8.2.4, display for `L□` in `G3KGL`
  (`arXiv:2506.10048v1`, line 3012).
- **Note**: The printed rule `L□` replaces the premise active formulas `x: A, w R x, w:
  □A, Γ ⇒ Δ` of Negri's calculus `G3KGL` with `w: A, w R x, x: □A, Γ ⇒ Δ` (transferring `A`
  back to world `w` instead of the successor `x`, and moving `□A` to `x`). With that printed rule in
  the full calculus (`G3KGLBadDeriv`), the closed modal formula $\Box a \to (a \lor \Box\bot)$ becomes
  derivable, yet it is false at world `0` of the two-world irreflexive transitive frame
  $W = \{0, 1\}$, $R = \{(0, 1)\}$, $V(a) = \{1\}$ in `ITF`.
- **Counterexample and formalization**:
  - Counterexample: `G3KGLBadDeriv` and `Papers.arxiv_2506_10048.g3kgl_printed_lbox_unsound` in
    `SequentCalculusDefs.lean`.
  - Repaired calculus & soundness: `G3KGLDeriv` (using the standard premise `x: A, w R x, w: □A,
    Γ ⇒ Δ`), `G3KGLDeriv.sound` (on `TRANSNT`), and `G3KGLDeriv.sound_ITF` in
    `SequentCalculusDefs.lean`.

---

### 4. Printed `Ser` rule in `G3KD` omits freshness and distinctness (`chapters/Modal-Logic.tex`, lines 2922–2923)

- **Source location**: `chapters/Modal-Logic.tex`, Section 1.8.2.3, Table `tab:corresponding-rules`,
  row $\mathbf{D}$ (`Ser`) (`arXiv:2506.10048v1`, lines 2922–2923).
- **Note**: The printed `Ser` rule in `Table~\ref{tab:corresponding-rules}` displays
  `w R y, Γ ⇒ Δ / Γ ⇒ Δ` with neither the eigenvariable freshness condition (`y` not occurring in
  `Γ, Δ`) nor distinctness (`y ≠ w`). In the resulting full calculus (`G3KDBadDeriv`), instantiating
  `y = w` makes the reflexivity schema $\Box a \to a$ derivable, even though $\Box a \to a$ is
  not satisfied at world `0` of the two-world serial frame $W = \{0, 1\}$, $R = \{(0, 1), (1, 0)\}$,
  $V(a) = \{1\}$ in `SER`.
- **Counterexample and formalization**:
  - Counterexample: `G3KDBadDeriv` and `Papers.arxiv_2506_10048.g3kd_printed_ser_unsound` in
    `SequentCalculusDefs.lean`.
  - Amended rule & soundness: `G3KExtDeriv.ser` (with explicit hypotheses `y ≠ w` and
    `¬ occursInSeq y Γ Δ`) and `G3KDRules.sound` in `SequentCalculusDefs.lean`.

## Source & Attribution

- **Title**: *Growing a Modular Framework for Modal Systems- HOLMS: a HOL Light Library*
- **Author(s)**: Antonella Bilotta
- **Copyright**: Copyright © 2025 Antonella Bilotta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.10048 (`arXiv:2506.10048v1`); arXiv cs.LO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization proves the paper's modal-logic definitions, defined-connective forcing
(`lem:forc_conn`), correspondence theorems, full Modal Cube collapses and separations (covering
all 25 cube systems from `fig:modal_cube`), soundness, consistency, finite model property,
canonical completeness (`GEN_COUNTERMODEL`, `GEN_COUNTERMODEL_HOLMS`, `GL_ITF_VALID`,
`GL_COMPLETENESS_THEOREM`), bisimulation invariance, polymorphic completeness and adequacy over both
`APPR` and `CHAR` frame classes, `G3cp` completeness and bidirectional equivalence with
`PropForm.G3Proves`, labelled sequent calculi syntax, soundness, weakening, contraction, general label
substitution, syntactic cut elimination, rule invertibility, `MP`/`RN` admissibility, Hilbert
completeness and relational adequacy for `G3K` and `G3KD..G3KS5` (`Fact 1.8.1`), modal schema
derivations, shallow goal-stack rules, and finite countermodels **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

All declarations live strictly in `namespace Papers.arxiv_2506_10048` and interoperate with
canonical `PaperLib` carriers (`ModalFormula`, `UnimodalFormula`, `LTL.Formula`, `PropForm`,
`SetRel.IsSerial`, `SetRel.IsEuclidean`, `SetRel.IsBisimulationBetween`,
`SetRel.BisimilarBetween`, `G3Deriv`, `PropForm.G3Proves`).

HOL Light's interactive OCaml tactic execution loop (`HOLMS_TAC` / `STEP_TAC`) is represented
mathematically through the logical soundness of its underlying shallow goal-stack inference rules
(`goalstack_refl`, `goalstack_boxr1/2`, `goalstack_boxr1_mem`, `goalstack_boxr2_mem`,
`goalstack_boxl1/2`, `goalstack_boxrLob1/2`, `HOLDS_NNFC_*`) and the explicit finite countermodels
from `fig:countermodel-GL`. For `G3KGL`, soundness on `TRANSNT`/`ITF`, weakening, contraction, general
identity, `RN` admissibility, `L4`/`4`, and `GL` derivations are proved directly alongside the
Note #3 disproof `g3kgl_printed_lbox_unsound` (while syntactic cut elimination and proof-search
termination for `G3KGL`, cited from Sara Negri's papers rather than proved in `arXiv:2506.10048v1`,
are not reproved here).

## Module Map

| Module | Paper Sections | Contents |
|:--- |:--- |:--- |
| `Defs.lean` | Appendix A, §§1.1–1.7, §3.1.1, §§4.1–4.4 | Relation properties, `FormBox`/`Form`, Kripke semantics, all Modal Cube frame classes & axiom schemas, `ModProves`, `CHAR`/`APPR`, bisimulations, `LTLProp`, standard models |
| `RelationsAndSyntax.lean` | Appendix A, §§1.1–1.2, §1.5, §3.1.1, §4.1 | `Fact 1.1` (`lem:binary`), `FINITE_EQ_ITF_TRANSNT`, `WellFounded` bridges, `lem:forc_conn`, subformula/subsentence finiteness & substitution on `FormBox`/`Form`, `FINITE_NOREPETITION`, LTL & `PaperLib` bridges |
| `HilbertDeduction.lean` | §§1.3, 4.3.1–4.3.2 | Deduction theorem (`MODPROVES_DEDUCTION_LEMMA`), propositional tautology checker `evalProp`, `MLK_*` propositional combinators |
| `HilbertRulesAndSubst.lean` | §§1.3, 4.3.2 | Box distribution/necessitation rules, `conjList` deduction lemmas, semantic consequence soundness (`entails_of_valid`/`_CHAR`/`_APPR`), uniform substitution closure & invariance, `K_SOUNDNESS` |
| `Correspondence.lean` | §§1.5, 4.3.4 | Correspondence lemmata (`D, T, 4, B, 5, GL`), `TRANSNT_EQ_LOB`, `ITF_NT`, `CHAR_CAR`/`APPR_CAR`, all `*_CHAR_*` & `*_APPR_*` Modal Cube characterizations, `PaperLib` correspondence bridges |
| `SoundnessAndCube.lean` | §§1.4, 1.6.1, 4.3.3 | Parametric & instantiated soundness, frame nonemptiness & consistency, all Modal Cube collapses, separations, `ProperlyExtends` edges & non-inclusions, `not_extends_S5_B` |
| `MaximalConsistent.lean` | §§1.6.2.1–1.6.2.2, 4.4.2.1–4.4.2.2, 4.5 | Consistency/Lindenbaum lemmas (1.6.1–1.6.5), `GEN_TRUTH_LEMMA` (1.6.6), `GEN_COUNTERMODEL` / `GEN_COUNTERMODEL_HOLMS` (1.6.7), `finite_standard_universe`, `2^n` FMP bound |
| `Completeness.lean` | §§1.6.2.3, 4.4.2.3 | `*_MAXIMAL_CONSISTENT` (1.6.8, repaired `D` seriality & `D_standard_rel_not_refl`), `*_ACCESSIBILITY_LEMMA` (1.6.9), `*_COMPLETENESS_THM` on `List Form`, `GL_ITF_VALID`, `GL_COMPLETENESS_THEOREM` |
| `BisimulationAndGenCompleteness.lean` | §§1.7, 4.4.3.3 | `PaperLib` bisimulation bridge, relational/functional invariance (`BISIMILAR_VALID`, Theorems 1.7.1–1.7.3), `GEN_LEMMA_FOR_GEN_COMPLETENESS`, `*_COMPLETENESS_THM_GEN`, `*_COMPLETENESS_THM_NUM`, `*_ADEQUACY`, `*_CHAR_COMPLETENESS_THM_GEN`, `*_CHAR_ADEQUACY` |
| `SequentCalculusDefs.lean` | §§1.8.1–1.8.2, 4.6 | `LSFormula`, `G3cpDeriv`, `G3KDeriv`, `G3KExtDeriv`, `G3KGLDeriv`, soundness on `FRAME`/`SER`..`S5Frame`/`TRANSNT`/`ITF`, `G3Deriv`/`PropForm.G3Proves` bridges, `g3kgl_printed_lbox_unsound`, `g3kd_printed_ser_unsound` |
| `SequentCalculusStructural.lean` | §1.8.2.2, §1.8.2.4 | Injective label renaming (`mapLabel`), fresh label generation, height-indexed derivations `G3KExtDerivH`, weakening admissibility for `G3cp`, `G3K*`, `G3K`, and `G3KGL` |
| `SequentCalculus.lean` | §§1.8.2, 4.6.1–4.6.2 | General identity, syntactic `RN` admissibility, derivations of `K..GL` & `□(□A → ◇A)`, goal-stack rules/`HOLDS_NNFC`, `fig:countermodel-GL` countermodels |
| `SequentCalculusCut.lean` | §§1.8.2, 4.6.1 | Contraction admissibility, general label substitution (`mapLabel_gen`), syntactic cut elimination (`G3cp`, `G3K`, `G3K*`), rule invertibility, `MP` admissibility |
| `SequentCalculusCompleteness.lean` | §§1.8.1–1.8.2 | Hilbert completeness & relational adequacy (`Fact 1.8.1`), `G3KGL` transitivity corollaries, §1.8.1 `G3cp` propositional completeness & bidirectional equivalence with `PropForm.G3Proves` |
