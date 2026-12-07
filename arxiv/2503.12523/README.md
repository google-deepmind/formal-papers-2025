# Distribution-Free Modal Logics: Sahlqvist -- Van Benthem Correspondence

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies and minor typographical slips observed when
formalizing *Distribution-Free Modal Logics: Sahlqvist -- Van Benthem Correspondence*
(`arXiv:2503.12523v1`, DOI `10.3390/logics3030010`, *Logics* 3(3) 2025). Each major item `E1`--`E7`
is accompanied by a concrete countermodel satisfying all standing assumptions of the paper and a
sharp amended statement formalized under standard Lean axioms in
[ErrataCounterexamples.lean](Papers/arxiv_2503_12523/ErrataCounterexamples.lean) and the core modules.

---

### E1. Table 1 Proof System (`\label{proof system}`, `main.tex:268, 272`)

#### E1a. Unsound Deduction Rule `(\varphi \vdash \psi) / (\vdash \varphi \rightarrow \psi)` (`main.tex:272`)

- **Note**: Table 1 in `arXiv:2503.12523v1` (`main.tex:272`) includes the inference rule
  `(\varphi \vdash \psi) / (\vdash \varphi \rightarrow \psi)`. Because DfML implication `→` only
  satisfies distribution/co-distribution axioms `(A1)`, `(A2)`, and `(N)` rather than modus ponens or
  residuation (`p → p` need not equal `⊤`), `⊤ ⊢ p₀ → p₀` is derivable under the literal Table 1
  system (`DfMLTable1RawProof.ded_imp`, `table1_raw_proves_top_imp_id`) yet fails in general modal
  lattices and sorted extended frames.
- **Counterexamples**:
  - `e1aFrame` (`Bool` extended sorted frame with `I := (· = ·)` and `TImp := fun _ _ _ ↦ True`,
    `e1aFrame_isExtendedFrame`) does not satisfy `⊤ ⊢ p₀ → p₀` (`e1a_frame_counterexample`).
  - `e1aChainLattice` (3-element chain `Fin 3` modal lattice) does not satisfy `⊤ ⊢ p₀ → p₀`
    (`e1a_chain_counterexample`).
- **Formalization**: `DfMLProof` (`ModalLattice.lean`) omits the deduction rule (`e1a_repaired_unprovable`),
  yielding full soundness with respect to `ModalLattice` (`proof_iff_validInAllModalLattices`) and
  sorted frames (`DfMLProof.sound_sortedFrame`).

#### E1b. Omitted Converse of `(A1)` (`main.tex:268`)

- **Note**: `main.tex:268` prints the sequent
  `(\varphi \vee \psi) \rightarrow \vartheta \vdash (\varphi \rightarrow \vartheta) \wedge (\psi \rightarrow \vartheta)`,
  which is already derivable from antimonotonicity of `→` in its first argument and `∧`-intro,
  while omitting the converse sequent
  `((\varphi \rightarrow \vartheta) \wedge (\psi \rightarrow \vartheta)) \vdash (\varphi \vee \psi) \rightarrow \vartheta`
  required for axiom `(A1)` in the Lindenbaum--Tarski modal lattice.
- **Counterexample**: The 4-element `Bool × Bool` model (`a1Box`, `a1Dia`, `a1Wn`, `a1Imp`, `a1Eval`)
  validates every rule of `DfMLTable1RawProof` (`DfMLTable1RawProof.valid_in_a1Countermodel`) while
  falsifying `((p₀ → p₂) ∧ (p₁ → p₂)) ⊢ (p₀ ∨ p₁) → p₂` (`table1_a1_converse_unprovable`).
- **Formalization**: `DfMLProof.imp_or_left` (`ModalLattice.lean`) includes the `(A1)` converse
  (`e1b_repaired_provable`), completing the `ModalLattice (LindenbaumAlgebra)` construction.

---

### E2. Polarity Closure Composition `λ(ρ V) = V''` (`main.tex:309`)

- **Note**: In Section 2.2.2 (`main.tex:309`), `arXiv:2503.12523v1` writes
  `\lambda \rho V = ({}^\bot V)^\bot = V''`. In fact, `(λ_I, ρ_I)` is a residuated pair (`λ_I ⊣ ρ_I`),
  so `λ_I ∘ ρ_I` is an *interior* operator (`lambdaI_rhoI_subset`: `λ_I(ρ_I V) ⊆ V`) rather than a
  closure operator.
- **Counterexample**: The separated, quasi-serial polarity `e2Polarity` on `(Fin 2, Fin 2, ≤)`
  (`e2Polarity_isSeparated`, `e2Polarity_isQuasiSerial`) satisfies
  `lambdaI e2Polarity (rhoI e2Polarity {0}) = ∅ ≠ {0} = closureDual e2Polarity {0}`
  (`e2_lambdaI_rhoI_ne_closureDual`).
- **Formalization**: The dual Galois closure `V''` equals `rhoDualI I (lambdaDualI I V)`
  (`rhoDualI_lambdaDualI_eq_closureDual` in `GaloisPolarity.lean`, instantiated at
  `e2_repaired_closureDual`), where `λ^∂_I(V) = {x | ∃ y ∈ V, x I y}` and
  `ρ^∂_I(U) = {y | ∀ x, x I y → x ∈ U}`.

---

### E3. Omission of Quasi-Seriality `(F0)` in Table 2 (`\label{frames axioms}`, `main.tex:388–407, 503, 563–565, 807–830`)

- **Note**: Table 2 (`\label{frames axioms}`, `main.tex:388–397`) includes only `(F1)`
  (separation) and `(F2)` (smoothness) as standing frame axioms, introducing `(F0)` (quasi-seriality)
  "for convenience only" (`main.tex:399`). However, `main.tex:503` writes
  `\overline{F}_j(\vec{G}[\emptyset]_k) = \emptyset`, `main.tex:563–565` takes `⊥ = ∅` in
  `G(Z₁)`, and Theorem `\label{full abstraction of trans in sorted modal}` (`main.tex:807–830`)
  states semantic coincidence across all formulas including `⊥` and `⊤`. Without `(F0)`, `∅` need
  not be Galois stable or co-stable (`⊥_{G(Z₁)} = ∅''`).
- **Counterexample**: `e3Frame` (`Fin 2`, `I x y ↔ x = 0 ∧ y = 0`) satisfies `IsTable2Frame` (`(F1)`
  and `(F2)`) and `(F3)` (`IsMonotoneRels`) while violating `(F0)` (`e3Frame_table2_and_f3_not_f0`).
  In `e3Frame`:
  - `(⊥ : ComplexAlgebra e3Frame).extent = {1} ≠ ∅` (`e3_bot_extent_ne_empty`);
  - `DfMLFormula.bot.bullet.evalSet M = ∅ ≠ {1} = M.toDfMLModel.sat .bot`
    (`e3_fullAbstraction_bot_fails`);
  - `□⊥ ⊢ ⊥` is valid on `e3Frame`, while its `•`-translation fails in `SortedModel e3Frame`
    (`e3_fullAbstraction_sequent_fails`).
- **Formalization**:
  - `ComplexAlgebra.bot_extent_eq_empty_iff` (`ResiduatedFrame.lean`) and
    `closureAt_empty_eq_empty_iff` / `sortedClosureOp_update_empty` (`GaloisPolarity.lean`) characterize
    `⊥ = ∅` via quasi-seriality (`e3_bot_extent_eq_empty_iff`).
  - `DfMLFormula.fullAbstraction`, `DfMLFormula.fullAbstraction_sequent` (`SortedModalLogic.lean`),
    and `sahlqvist_correspondence_full` (`SahlqvistCorrespondence.lean`) assume `(F0)` and `(F2)`
    for arbitrary formulas, while `DfMLFormula.allTranslations_sound_of_isSmooth_botTopFree` and
    `sahlqvist_correspondence_botTopFree` require `(F2)` alone on `⊥`/`⊤`-free formulas
    (`e3_botTopFree_box_sound`).

---

### E4. Unsoundness of `(R5.6a)`: `(\eta \cap \zeta)'' \mapsto \eta'' \cap \zeta''` (`main.tex:501, 982`)

- **Note**: Table `\label{rewrite rules table}` (`main.tex:982`) states rule `(R5.6a)` as
  `(\eta \cap \zeta)'' \mapsto \eta'' \cap \zeta''`, and `main.tex:501` states that Galois closure
  preserves intersections. Since closure is order-preserving rather than meet-preserving, only
  `(U₁ ∩ U₂)'' ⊆ U₁'' ∩ U₂''` holds in general (`closureOne_inter_subset`), not equality.
- **Counterexample**: `e4Frame` (`(Fin 3, Fin 3, ≠)`) satisfies `(F0)`--`(F3)`
  (`e4Frame_isExtendedFrame`), yet the `(R5.6a)` step `e4_paperReductionStep` from
  `e4Sys₁` (`P₀'' ∩ P₁'' ≤₁ (P₀ ∩ P₁)''`) to `e4Sys₂` (`P₀'' ∩ P₁'' ≤₁ P₀'' ∩ P₁''`) fails both
  `Equiv` (`e4_not_equiv`) and `FrameEquiv` (`e4_not_frameEquiv`).
- **Formalization**: `SoundReductionStep` restricts `(R5.6a)` in `SortedFormula.headRewrites` to
  `(η'' ∩ ζ'')'' ↦ η'' ∩ ζ''`, where both sides are Galois-closed and hence equal (`inter` of
  Galois sets is Galois).

---

### E5. Unsoundness of `(R5.9)`: `P_2 \rightarrow (P_1 \rightarrow Q) \mapsto (P_1 \odot P_2) \rightarrow Q` (`main.tex:993`)

- **Note**: Table `\label{rewrite rules table}` (`main.tex:993`) states `(R5.9)` for arbitrary
  variables `P₁, P₂, Q` without an associativity hypothesis on `R^{111}` (because `↣` is defined from
  `R^{111}` via residuation on powersets/Galois sets without assuming associativity in general frames).
- **Counterexample**: `e5Frame` (`(Fin 2, Fin 2, =)`, `TImp y x v ↔ v = 0 ∧ x = 0`) satisfies
  `(F0)`--`(F3)` (`e5Frame_isExtendedFrame`), yet `e5_paperReductionStep` between `e5Sys₁` and
  `e5Sys₂` fails both `Equiv` (`e5_not_equiv`) and `FrameEquiv` (`e5_not_frameEquiv`).
- **Formalization**: `impPow_impPow_eq_odot_impPow_of_assoc` (`ReductionCalculus.lean`, instantiated at
  `e5_repaired_of_assoc`) proves the equivalence under explicit `R111` associativity, and Contraction
  retains an unconditional correspondence via its co-translation (`ex_contraction_co_correspondent`).

---

### E6. Unsoundness of `(R8)`: `(\zeta \rightarrow P) \leq_\sharp (\xi \rightarrow P) \mapsto \xi \leq_\sharp \zeta` (`main.tex:944`)

- **Note**: Table `\label{reduction rules}` (`main.tex:944`) allows cancelling `→ P` from
  `ζ → P ≤_# ξ → P` unconditionally to obtain `ξ ≤_# ζ`. Even when `P` is fresh, `R^{111}` can fail
  to have enough witnesses (or fail monotonicity) to embed `ζ` into `P` via an upper-set `ζ`.
- **Counterexample**: `e6Frame` (`(Fin 2, Fin 2, =)` with `TImp = ⊥`) satisfies `(F0)`--`(F3)`
  (`e6Frame_isExtendedFrame`), making `e6Sys₁` (`P₀ ↣ P₂ ≤₁ P₁ ↣ P₂`) vacuously valid while
  `e6Sys₂` (`P₁ ≤₁ P₀`) fails (`e6_not_equiv`, `e6_not_frameEquiv`).
- **Formalization**: The backward implication `ξ ≤₁ ζ → (ζ ↣ P ≤₁ ξ ↣ P)` holds unconditionally
  (`r8_backward`, `e6_repaired_backward`), and full `FrameEquiv` holds under freshness of `P`,
  Galois stability of `ζ`, `∀ u, ∃ x, F.R111 u u x`, and `∀ z u x, F.R111 z u x → preceqOne F.I u z`
  (`r8_frameEquiv_repaired` in `ReductionCalculus.lean`).

---

### E7. Unsoundness of `(R9)` and Example `(K1)` (`main.tex:946, 1412–1416`)

- **Note**: Table `\label{reduction rules}` (`main.tex:946`) strips closure from `ζ''` in
  `ζ'' ∩ ⊞ P ≤_# θ₁' ∩ ... ∩ θₙ'` whenever `P` is constrained, without requiring `ζ` to evaluate
  to a Galois-closed set; Example `(K1)` (`main.tex:1412–1416`) applies `(R9)` with `ζ = ◇| P₁` to
  replace `(◇| P₁)'' ∩ ⊟ P₂ ≤₁ (◇| (P₁ ∩ P₂))''` by `◇| P₁ ∩ ⊟ P₂ ≤₁ (◇| (P₁ ∩ P₂))''`.
- **Counterexample**: `e7Frame` (`(Fin 3, Fin 3, ≠)`, `RDia x z ↔ x ≠ 2 ∧ z ≠ 2`, `RBox y _ ↔ y = 2`)
  satisfies `(F0)`--`(F3)` (`e7Frame_isExtendedFrame`). In `e7Frame`, the post-`(R9)` system
  `e7Sys₂` is frame-valid (`e7_sys2_valid`), whereas the pre-`(R9)` system `e7Sys₁` (Example `(K1)`)
  is not valid in `e7Model` (`e7_sys1_invalid`), giving a counterexample to `Equiv` (`e7_not_equiv`) and `FrameEquiv`
  (`e7_not_frameEquiv`).
- **Formalization**: Forward entailment (`ζ'' ∩ ⊞ P ≤ ξ → ζ ∩ ⊞ P ≤ ξ`) holds unconditionally (`r9_forward`,
  `e7_repaired_forward`), and equivalence holds whenever `ζ` evaluates to a Galois-closed set
  (`r9_equiv_of_isGalois`, `e7_repaired_equiv_of_isGalois`). Thus `ex_k1_valid_implies_correspondent`
  and `ex_k2_valid_implies_correspondent` (`WorkedCorrespondents.lean`) establish unconditional
  validity-implies-correspondent implications and full equivalences whenever `F.diaVert` (resp.
  `F.diaMinus`) preserves Galois stability (resp. co-stability).

---

### Minor Typographical & Formalization Notes (`arXiv:2503.12523v1`)

1. **Remark `\label{simple minimal}` (`main.tex:1313`)**: In the `(m = 0, n > 1)` specialization of
   `\eqref{lambda-P-again}`, `main.tex:1313` prints `\exists^1 z (z \mathbf{I} w_1 \vee \cdots \vee z \mathbf{I} w_n)`
   instead of `\exists^1 z (z \mathbf{I} y \wedge (z = u_1 \vee \cdots \vee z = u_n))` as in
   `\eqref{lambda-P-again}` (`main.tex:1302`). `lambdaFormula` in `LocalCorrespondent.lean`
   implements the general `\eqref{lambda-P-again}` definition directly.
2. **Example `(K1)` (`main.tex:1426–1430`)**: Line 1426 writes `z \mathbf{R}_\Diamond u` in `POS`
   where `w \mathbf{R}_\Diamond u` (matching the bound witness `w \mathbf{I} y`) is required, and
   line 1430 writes `x \leq u` where the minimal instantiation `λ(P₁) = λ s. z ≤ s` produces
   `z \leq u`. `ex_k1_localCorrespondent` (`WorkedCorrespondents.lean`) proves the exact simplified
   formula `∀ z, x R_◇ z → ∀ y, x I y → ∃ w u, w I y ∧ w R_◇ u ∧ z ⪯₁ u ∧ x R''_□ u`.
3. **Example `(K2)` (`main.tex:1438`)**: Step 3 attributes `(◇| P'')' ↦ □| P'''` to `(R5.3)`
   instead of `(R5.1)` (`ex_k2_isPaperSahlqvist` in `ReductionDecidability.lean`).
4. **Second Fischer--Servi example (`main.tex:1629`)**: Step 7 drops `''` on the antecedent before
   `⊞((◇| P)'' ▷ (◇- Q₁)'')''`, which is not an instance of syntactic `(R2)` (whose consequent must
   be `ξ'` or `ξ''`). It is justified semantically because `⊞(...)` evaluates to a Galois co-stable
   set (`SortedFormula.isGaloisAt_of_isGaloisClosed` and `r2_galoisClosed_frameEquiv` in
   `ReductionDecidability.lean`, used in `ex_fischer_servi_2_correspondent`).
5. **Section 5.2 (`main.tex:1667`)**: The third residuation condition on `G(Z_∂)` is printed as
   `B ⊆ G ↤ B`, a typographical slip for `D ⊆ G ↤ B`, which dualizes to `A ⊇ F' ↚ C`
   (`GrishinDualResiduation` and `GrishinDualResiduation.coResiduation` in `KripkeCollapse.lean`).

## Source & Attribution

- **Title**: *Distribution-Free Modal Logics: Sahlqvist -- Van Benthem Correspondence*
- **Author(s)**: Chrysafis, Hartonas
- **Copyright**: Copyright © 2025 Chrysafis, Hartonas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.12523 (`arXiv:2503.12523v1`); DOI: https://doi.org/10.3390/logics3030010; Logics 3(3) 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Exact formalized version**: `arXiv:2503.12523v1` (the latest version recorded in `arxiv_metadata.json`).
- **Namespace isolation**: All declarations reside inside `namespace Papers.arxiv_2503_12523`.
- **Mathematical scope**:
  - **Formalized in full (Sections 2–5)**: normal lattice operators and modal lattices (`ModalLattice`), polarity and Galois stable/co-stable lattices, smooth sorted operators and preservation of residuals (`GaloisPolarity`), sorted residuated frames, interaction identities, and complex modal lattices (`ResiduatedFrame`), relational DfML semantics, soundness, sorted modal companion, and full abstraction (`SortedModalLogic`), multi-sorted first-order frame language and standard translation (`SortedFirstOrder`), reduction calculus, termination, alpha-equivariance, decidability, and Section 4 examples/non-examples (`Reduction*`), guarded second-order translation, prenex normal form, minimal Galois-closed instantiations, computable first-order correspondent extraction, and the full Sahlqvist–Van Benthem correspondence theorems (`GuardedSecondOrder`–`SahlqvistCorrespondence`, `WorkedCorrespondents`), Kripke collapse (Section 5.1) and Lambek/Grishin substructural extensions (Section 5.2) (`KripkeCollapse`).
  - **Discrepancies and repairs (`E1`–`E7`)**: Where Table 1, Section 2.2.2, Table 2 (quasi-seriality `(F0)`), or reduction rules `(R5.6a)`, `(R5.9)`, `(R8)`, `(R9)` omit necessary side conditions or contain statement discrepancies, the formalization proves sharp repaired/conditional theorems alongside finite countermodels (`ErrataCounterexamples.lean`) documented in `## Formalization Notes`.
  - **External literature remarks excluded**: Remark 5.2 (reviewing Suzuki's constructive substructural canonicity/correspondence system) and Section 5.3 (historical survey of SCAN, DLS, SQEMA, and ALBA) are background literature surveys rather than theorems proved in the paper.

## Upstream Canonical Carriers Reused

- `Mathlib.Order.Concept`: `upperPolar`, `lowerPolar`, `extentClosure`, `intentClosure`, `Order.IsExtent`, `Order.IsIntent`, `Concept`, `Concept.swapEquiv`.
- `PaperLib.ModelTheory.MultiSorted.Basic`: `FirstOrder.MSLanguage`, `MSStructure`, `LHom`, `MSBoundedFormula`, `MSFormula`, `MSSentence`, `Realize`, `IsPositive`.
- `PaperLib.Logic.Modal.StandardTranslation` & `PaperLib.Logic.Modal.Correspondence`: `ModalFormula`, `SetRel`, `Satisfies`, `ValidOnFrame`, `kripkeLanguage`, `SetRel.isRefl_iff_validOnFrame_axiomT_var`, `SetRel.isTrans_iff_validOnFrame_axiomFour_var`.

## Module Inventory

| File | Paper Scope | Key Declarations |
|:--- |:--- |:--- |
| [Papers/arxiv_2503_12523.lean](Papers/arxiv_2503_12523/) | Root export module | Re-exports all 18 formalization modules |
| [ModalLattice.lean](Papers/arxiv_2503_12523/ModalLattice.lean) | §2.1 | `ModalLattice`, `DfMLFormula`, `DfMLProof`, `DfMLTable1RawProof`, `LindenbaumAlgebra`, `proof_iff_validInAllModalLattices`, `exists_nonDistributive_modalLattice` |
| [GaloisPolarity.lean](Papers/arxiv_2503_12523/GaloisPolarity.lean) | §2.2.2, §2.3 | `GaloisOne`, `GaloisDual`, `IsSmoothRel`, `sortedClosureOp_closureAt`, `sortedClosureOp_update_empty`, `sortedClosureOp_sSup`, `sortedPowersetResidual_eq_galois_formulas` |
| [ResiduatedFrame.lean](Papers/arxiv_2503_12523/ResiduatedFrame.lean) | §2.2.1, §2.2.3, §2.3 | `SortedFrame`, `IsTable2Frame`, `IsExtendedFrame`, interaction identities, `ComplexAlgebra`, `ComplexAlgebra.toModalLattice`, `exists_nontrivial_extendedFrame` |
| [SortedModalLogic.lean](Papers/arxiv_2503_12523/SortedModalLogic.lean) | §2.2.4, §3.1, §3.3 | `DfMLModel`, `DfMLProof.sound_sortedFrame`, `SortedFormula`, `SortedModel`, `bullet`, `circ`, `DfMLFormula.fullAbstraction`, `DfMLFormula.allTranslations_sound_of_isSmooth_botTopFree` |
| [SortedFirstOrder.lean](Papers/arxiv_2503_12523/SortedFirstOrder.lean) | §3.2–3.3 | `frameLang`, `propLang`, `modelLang`, `SortedFormula.stdTrans`, `realize_stdTrans`, `realize_stdTrans₂`, `SortedSequent.validInModel_iff_realize_stdTrans` |
| [ReductionSyntax.lean](Papers/arxiv_2503_12523/ReductionSyntax.lean) | §4.1 | `IsPositive`, `IsBoxedAtom`, `IsSimpleAntecedent`, `IsSimpleSahlqvist`, `InequalitySystem`, `IsCanonicalSahlqvist` |
| [ReductionCalculus.lean](Papers/arxiv_2503_12523/ReductionCalculus.lean) | §4.1 | `SoundReductionStep` `(R1)`–`(R7)`, `PaperReductionStep` `(R1)`–`(R9)`, `SoundReduces.frameEquiv`, repaired `(R5.6a)`/`(R5.9)`/`(R8)`/`(R9)` |
| [ReductionTermination.lean](Papers/arxiv_2503_12523/ReductionTermination.lean) | §4.1 | `InequalitySystem.measure`, `SoundReductionStep.measure_lt`, `InequalitySystem.freshIdx` |
| [ReductionEquivariance.lean](Papers/arxiv_2503_12523/ReductionEquivariance.lean) | §4.1 | `SortedFormula.renameVars`, `SoundReductionStep.renameVars`, `isCanonicalSahlqvist_renameVars` |
| [ReductionDecidability.lean](Papers/arxiv_2503_12523/ReductionDecidability.lean) | §4.1, §4.2–4.4 exs. | `canonNext`, `DfMLSequent.decidable_isSoundSahlqvist`, `r2_galoisClosed_frameEquiv`, §4 examples/non-examples |
| [GuardedSecondOrder.lean](Papers/arxiv_2503_12523/GuardedSecondOrder.lean) | §4.2 Steps 2–3 | `tInvFormula`, `InequalitySystem.WellFormedCvc`, `guardedSOValid_iff_frameValid` |
| [BoxedAtomNF.lean](Papers/arxiv_2503_12523/BoxedAtomNF.lean) | §4.2–4.3 | `containsBot`, `evalSet_eq_empty_of_isSimpleAntecedent_containsBot`, `NonemptyBoxChain`, `decomposeBoxedAtom` |
| [SimpleAntecedentNF.lean](Papers/arxiv_2503_12523/SimpleAntecedentNF.lean) | §4.2 Step 4 | `RootVar`, `SimpleAntNF`, `extractSimpleAntNF`, `InequalitySystem.step4Formula`, `realize_step4Formula_iff_guardedSO` |
| [LocalCorrespondent.lean](Papers/arxiv_2503_12523/LocalCorrespondent.lean) | §4.2 Steps 5–6 | `minimalModel`, `lambdaFormula`, `substPropFormula`, `InequalitySystem.localCorrespondent_correct` |
| [SahlqvistCorrespondence.lean](Papers/arxiv_2503_12523/SahlqvistCorrespondence.lean) | §4.2–4.4 | `sahlqvist_correspondence_full`, `sahlqvist_correspondence_negation`, `sahlqvist_correspondence_boxDia`, `sahlqvist_correspondence_botTopFree` |
| [WorkedCorrespondents.lean](Papers/arxiv_2503_12523/WorkedCorrespondents.lean) | §4.2–4.4 exs. | `ex_box_p_correspondent`, `ex_p_dia_correspondent`, `ex_dia_dia_correspondent`, `ex_p_wn_wn_equiv_of_F3`, `ex_wn_wn_p_correspondent`, `ex_weakening_correspondent`, `ex_contraction_*`, `ex_exchange_one_correspondent`, `ex_fischer_servi_*`, `ex_k1_valid_implies_correspondent`, `ex_k2_valid_implies_correspondent` |
| [ErrataCounterexamples.lean](Papers/arxiv_2503_12523/ErrataCounterexamples.lean) | `E1`–`E7` | Finite countermodels and verified repairs for all seven formalization notes |
| [KripkeCollapse.lean](Papers/arxiv_2503_12523/KripkeCollapse.lean) | §5.1–5.2 | `ofKripkeFrame`, `correspondent_axiomT_ofKripkeFrame`, `correspondent_axiomFour_ofKripkeFrame`, `LambekFrame`, `exchange_correspondence`, `GrishinDualResiduation.coResiduation` |

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2503_12523'
lake exe axioms --module 'Papers.arxiv_2503_12523'
```
