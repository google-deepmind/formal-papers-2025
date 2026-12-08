# Bi-intuitionistic logics through the abstract algebraic logic lens

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jonte Deakin and Ian Shillito, *"Bi-intuitionistic logics through the abstract algebraic logic lens"* (`arXiv:2503.17159v1`), developed across `Papers.arxiv_2503_17159` and reusable algebraic-logic infrastructure in `PaperLib.Logic.AlgebraicLogic`.

## Source & Attribution

- **Title**: *Bi-intuitionistic logics through the abstract algebraic logic lens*
- **Author(s)**: Jonte Deakin, Ian Shillito
- **Copyright**: Copyright © 2025 Jonte Deakin, Ian Shillito (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.17159 (`arXiv:2503.17159v1`); arXiv math.LO (2025); compiled TeX source `DeakinShillito.tex`.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers.arxiv_2503_17159` and in the supporting `PaperLib.Logic.AlgebraicLogic` modules are proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero custom axioms, and zero external megatheorems.

In addition to every mathematical definition, construction, lemma, proposition, theorem, and corollary proved in Sections 2–6 of `DeakinShillito.tex`, the formalization directly establishes under standard Lean axioms:

- **Section 2 AAL foundations** (`PaperLib.Logic.AlgebraicLogic`): Blok–Pigozzi algebraizability (`Basic`, `Algebraizability`), the Isomorphism Theorem `Fi_S(A) ≃o Con_K(A)` (`Isomorphism`), and the general bridge theorems for Craig/Maehara interpolation (`BridgeInterpolation`), right deductive uniform interpolation and coherence (`BridgeCoherence`), and DDT/EDPC (`BridgeEDPC`).
- **Bi-Heyting algebraic prerequisites cited in Section 5**: prime-filter/Esakia duality proof of the amalgamation property for bi-Heyting algebras (`BiHeytingAP.lean`), the relative congruence extension property for `biHeytingClass` and Maehara interpolation for `sBIL`, a direct Kripke-bisimulation refutation of right uniform interpolation for `sBIL` yielding non-coherence of `biHeytingClass`, and Taylor's 2016 EDPC criterion (`BridgeApplications.lean`).

Illustrative background examples (Examples 2.13 and 2.20) and Section 7 conclusions/acknowledgements are expository context. Two mathematical statement/proof discrepancies uncovered during formalization—concerning the converse direction of Theorem 5.3 (and the second proof of Corollary 5.4) and the omitted `"degrees of"` qualifier in the printed statement of Theorem 6.5—are recorded with compiling counterexamples and proved repairs in [Formalization Notes](#formalization-notes), together with minor typographical slips resolved cleanly in the Lean definitions and theorems.

## Module Map

### Paper Modules (`Papers.arxiv_2503_17159`)

- [`Papers/arxiv_2503_17159.lean`](Papers/arxiv_2503_17159/) — Root umbrella re-exporting all formalization modules below.
- [`Syntax.lean`](Papers/arxiv_2503_17159/Syntax.lean) — Bi-intuitionistic signature `biIntLang`, `BiIntFormula`, bi-depth `biDepth`, equational variety `biHeytingClass` (`Def. 4.1–4.2`, `Lem. 4.3`), and generalized Hilbert calculi `wBIHPrv` and `sBIHPrv` (`Sec. 3.1–3.2`, `Fig. 1`, `Lem. 3.2`).
- [`Kripke.lean`](Papers/arxiv_2503_17159/Kripke.lean) — Preordered Kripke models `KripkeModel` (`Def. 3.3–3.4`), zig-zag reachability and jellyfish equivalence (`Def. 3.5`, `Lem. 3.6`), persistence (`Lem. 3.7`), `n`-bisimilarity (`Def. 3.8`, `Lem. 3.9`), and canonical prime-theory soundness and completeness (`Thm. 3.10`).
- [`StrongAlg.lean`](Papers/arxiv_2503_17159/StrongAlg.lean) — Implicativity (`Thm. 4.4`), finite algebraizability (`Cor. 4.5`), `(ALG3)`/`(ALG4)`/`(ALG1)`/`(ALG2)` (`Prop. 4.6–4.7`, `Prop. 4.13–4.14`), algebraic soundness (`Prop. 4.8`), Lindenbaum–Tarski bi-Heyting algebra `SLindenbaum` (`Def. 4.9–4.10`, `Lem. 4.11`), completeness (`Prop. 4.12`), and identification of `biHeytingClass` as the equivalent algebraic semantics of `sBIL` (`Thm. 4.15`, `Cor. 4.16`).
- [`WeakEquiv.lean`](Papers/arxiv_2503_17159/WeakEquiv.lean) — Lattice-filter characterization of `wBIL`-filters (`Def. 4.17`, `Lem. 4.18`), simplicity of the 3-element chain `Chain3` and non-algebraizability of `wBIL` (`Thm. 4.19`), equivalentiality (`Thm. 4.20`), finite congruence-formula reduction (`Prop. 4.21`), and `ladderModel` non-finite equivalentiality (`Thm. 4.22`).
- [`NoAlgSemantics.lean`](Papers/arxiv_2503_17159/NoAlgSemantics.lean) — Zig-zag construction `xmasLightsM` (`Def. 4.23`), `2n`-bisimilarity (`Lem. 4.24`), Blok–Rebagliato / Moraschini contextual replacement (`Lem. 4.25`), `biHeytingClass ⊨ φ = ψ ↔ φ ⊣⊢_w ψ` (`Lem. 4.26`), and non-existence of any `τ`-algebraic semantics for `wBIL` over `biHeytingClass` (`Thm. 4.27`).
- [`BiHeytingAP.lean`](Papers/arxiv_2503_17159/BiHeytingAP.lean) — Prime-filter and Esakia/co-Esakia lifting lemmas on `HeytingSpectrum`, and direct amalgamation `FirstOrder.Language.Amalgamation biHeytingClass` (`amalgamation_biHeytingClass`, `Cor. 5.4`) inside `OrderDual (UpperSet (AmalgPoint F₁ F₂))`.
- [`BridgeApplications.lean`](Papers/arxiv_2503_17159/BridgeApplications.lean) — Applications of AAL bridge theorems (Section 5): Craig and Maehara interpolation for `sBIL`, RCEP for `biHeytingClass`, commutative-ring counterexample to the converse of Theorem 5.3, direct `ruiCounterModel` refutation of right uniform interpolation for `sBIL` and coherence of `biHeytingClass` (`Cor. 5.8`), principal-congruence characterization, Taylor's EDPC criterion (`Lem. 5.12`), and failure of DDT for `sBIL` (`Thm. 5.13`).
- [`PreservingTruth.lean`](Papers/arxiv_2503_17159/PreservingTruth.lean) — Truth preservation `biIntPresTruth` (`Def. 6.1`, `Cor. 6.2`) and degree-of-truth preservation `biIntPresDegTruth` (`Def. 6.3`) over `biHeytingClass`, empty-context weak Lindenbaum–Tarski algebra `WLindenbaum` (`Lem. 6.4`), completeness `wBIL = biIntPresDegTruth` (`Thm. 6.5`), and the counterexample separating `wBIL` from `biIntPresTruth`.

### Reusable Algebraic-Logic Prerequisites (`PaperLib.Logic.AlgebraicLogic`)

- [`PaperLib/Logic/AlgebraicLogic/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Logic/AlgebraicLogic/Basic.lean) — Equational consequence, structural sentential logics, deductive filters, Leibniz hierarchy classes, and contextual congruence replacement.
- [`PaperLib/Logic/AlgebraicLogic/Algebraizability.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Logic/AlgebraicLogic/Algebraizability.lean) — Equivalent algebraic semantics, uniqueness of algebraizing varieties, syntactic characterization of algebraizability, and implicativity.
- [`PaperLib/Logic/AlgebraicLogic/Isomorphism.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Logic/AlgebraicLogic/Isomorphism.lean) — Relative congruence lattices and the Blok–Pigozzi Isomorphism Theorem `Fi_S(A) ≃o Con_K(A)`.
- [`PaperLib/Logic/AlgebraicLogic/TermFilters.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Logic/AlgebraicLogic/TermFilters.lean) — Term-filter congruences and quotient transfer utilities.
- [`PaperLib/Logic/AlgebraicLogic/RingCounterexample.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Logic/AlgebraicLogic/RingCounterexample.lean) — Commutative unital ring logic `commRingLogic` and variety `commRingClass`.
- [`PaperLib/Logic/AlgebraicLogic/BridgeInterpolation.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Logic/AlgebraicLogic/BridgeInterpolation.lean) — `AP → Craig`, `Maehara ↔ AP ∧ RCEP`, and the commutative-ring separation of Craig interpolation from amalgamation.
- [`PaperLib/Logic/AlgebraicLogic/BridgeCoherence.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Logic/AlgebraicLogic/BridgeCoherence.lean) — Finite-presentation change theorem, Kowalski–Metcalfe `RUI ↔ IsCoherentVariety ∧ Maehara`, and conjunction obstruction for single-formula RUI.
- [`PaperLib/Logic/AlgebraicLogic/BridgeEDPC.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Logic/AlgebraicLogic/BridgeEDPC.lean) — Blok–Pigozzi bridge equivalence `DDT ↔ HasEDPC` for finitary, finitely algebraizable logics.

## Formalization Notes

### Statement and Proof Discrepancies (`arXiv:2503.17159v1`)

This section documents mathematical discrepancies identified when formalizing Jonte Deakin and Ian Shillito, *"Bi-intuitionistic logics through the abstract algebraic logic lens"* (`arXiv:2503.17159v1`, compiled source `DeakinShillito.tex`). Each entry cites the exact compiled location, summarizes the counterexample verified in Lean 4 under the paper's standing assumptions, and points to the proved repair.

### 1. Converse of Theorem 5.3 and Second Proof of Corollary 5.4

- **Compiled Location**: `DeakinShillito.tex` (`arXiv:2503.17159v1`), Section 5.1, Theorem 5.3 (lines 2230–2237) and the alternative proof of Corollary 5.4 (lines 2272–2273).
- **Discrepancy**: In Section 5.1, Craig interpolation is defined without side premises (Definition 5.1, lines 2209–2215) and the amalgamation property is given in Definition 5.2 (lines 2220–2225). Theorem 5.3 then states that if a logic $\mathsf{L}$ is algebraizable with equivalent algebraic semantics $\mathcal{K}$, then $\mathsf{L}$ has Craig interpolation if and only if $\mathcal{K}$ has the amalgamation property. While the reverse direction ($\mathcal{K}$ has amalgamation $\implies \mathsf{L}$ has Craig interpolation) holds, the forward direction ($\mathsf{L}$ has Craig interpolation $\implies \mathcal{K}$ has amalgamation) does not hold in general: the cited Czelakowski–Pigozzi bridge equivalence characterizes **Maehara (deductive) interpolation with side premises**, which requires both amalgamation and the relative congruence extension property ($\mathrm{AP} \land \mathrm{RCEP}$). Consequently, the second proof of Corollary 5.4 (lines 2272–2273), which infers amalgamation of $\mathcal{BHA}$ directly from Craig interpolation of $\mathsf{sBIL}$ using the converse direction of Theorem 5.3, does not go through as written.
- **Compiled Counterexample**:
  - `Papers.arxiv_2503_17159.erratum_thm53_converse_counterexample` (`Papers/arxiv_2503_17159/BridgeApplications.lean`), instantiating `FirstOrder.Language.exists_isEquivAlgSemantics_craig_not_amalgamation` (`PaperLib/Logic/AlgebraicLogic/BridgeInterpolation.lean`) built on `commRingLogic` and `commRingClass` (`PaperLib/Logic/AlgebraicLogic/RingCounterexample.lean`).
  - Under all standing hypotheses (`commRingLogic` is finitary and finitely algebraizable with equivalent algebraic semantics the variety `commRingClass` of commutative unital rings), `commRingLogic` satisfies finitary Craig interpolation (`FirstOrder.Language.commRingLogic_hasFinitaryCraigInterpolation`) while `commRingClass` fails the amalgamation property (`FirstOrder.Language.not_amalgamation_commRingClass` and `FirstOrder.Language.commRingClass_not_amalgamation`, on the span $\mathbb{Z}[x] \hookrightarrow \mathbb{Z}[x, x^{-1}]$ via `Polynomial.toLaurent` and $\mathbb{Z}[x] \hookrightarrow \mathbb{Z}[x, y]/(xy)$).
- **Verified Repair**:
  - The sound bridge theorems `FirstOrder.Language.IsEquivAlgSemantics.hasCraigInterpolation_of_amalgamation` ($\mathrm{AP} \implies \text{Craig}$) and `FirstOrder.Language.IsEquivAlgSemantics.hasMaeharaInterpolation_iff_amalgamation_and_hasRelativeCEP` ($\text{Maehara} \iff \mathrm{AP} \land \mathrm{RCEP}$) are proved in `PaperLib/Logic/AlgebraicLogic/BridgeInterpolation.lean`.
  - Both halves of Corollary 5.4 are proved unconditionally under standard Lean axioms: `Papers.arxiv_2503_17159.amalgamation_biHeytingClass` in `Papers/arxiv_2503_17159/BiHeytingAP.lean` (via prime-filter/Esakia duality) and `Papers.arxiv_2503_17159.hasCraigInterpolation_sBIL` (together with `hasRelativeCEP_biHeytingClass` and `hasMaeharaInterpolation_sBIL`) in `Papers/arxiv_2503_17159/BridgeApplications.lean`.

### 2. Omitted `"degrees of"` in the Statement of Theorem 6.5

- **Compiled Location**: `DeakinShillito.tex` (`arXiv:2503.17159v1`), Section 6, Theorem 6.5 (line 2515).
- **Discrepancy**: The displayed theorem statement prints `"The logic wBIL is the logic preserving truth over BHA."`, omitting the phrase `"degrees of"` (contrasting with the sentence immediately preceding it on line 2512 and the proof on lines 2518–2549, which establish equivalence with the logic preserving *degrees of* truth $\vdash_{pdt}$ from Definition 6.3). Taken literally as printed, the claim that $\mathsf{wBIL}$ coincides with the logic preserving truth (`biIntPresTruth`, Definition 6.1) over $\mathcal{BHA}$ is false.
- **Compiled Counterexample**:
  - `Papers.arxiv_2503_17159.wBIL_ne_biIntPresTruth` (`Papers/arxiv_2503_17159/PreservingTruth.lean`) proves `¬ (∀ Γ φ, wBIL.entails Γ φ ↔ biIntPresTruth.entails Γ φ)`.
  - Specifically, `{BiIntFormula.var 0}` truth-preserves `(BiIntFormula.var 0).dn` (`preservesTruth_var0_dn`, matching `sBIHPrv` via rule `(sDN)`), whereas `¬ wBIHPrv {BiIntFormula.var 0} (BiIntFormula.var 0).dn` (`not_wBIHPrv_var0_dn`), witnessed by the two-world Kripke model `0 ≤ 1` in which `var 0` is forced only at `1`.
- **Verified Repair**:
  - `Papers.arxiv_2503_17159.wBIHPrv_iff_preservesDegTruth` and `Papers.arxiv_2503_17159.wBIL_entails_iff_biIntPresDegTruth` (`Papers/arxiv_2503_17159/PreservingTruth.lean`) prove that `wBIL` coincides with `biIntPresDegTruth`, the logic preserving *degrees of* truth over `biHeytingClass`.

### Minor Source Typographical Notes

Several minor typographical slips in `DeakinShillito.tex` are resolved directly in the Lean formalization:

- **Bi-depth definition (Section 3.1, line 845)**: prints `d(p) = d(⊥) = d(⊥) = 1` instead of `d(p) = d(⊥) = d(⊤) = 1` (formalized in `biDepth` with `biDepth .top = 1`).
- **Lindenbaum–Tarski congruence (Definition 4.9, line 1520)**: prints `⊢_i` in the equivalence relation for `SLindenbaum`; formalized using `sBIHPrv`.
- **Three-element chain proof (Theorem 4.19, line 1831)**: prints the intermediate pair `(1, 1/2)` where `(1, 0)` is used in the simplicity argument on `Chain3`.
- **Proposition 4.21 wording (line 1924)**: prints `"finite, finitary"` where `"finitely equivalential, finitary"` is intended.
- **Zig-zag construction bound (Definition 4.23, line 2016)**: upper bound `n` vs `2n` for `≤_i` in `xmasLightsM` (formalized with the full `2n`-bisimilarity bound in `xmasLightsM_nbisim`).
- **Theorem 4.27 exponent (line 2164)**: prints `(¬~)^n` where `(¬~)^{n+1}` is required in the induction step.
- **Theorem 5.7 side conditions**: the informal statement omits the standard standing assumptions (finitary, finitely algebraizable logic over an equational variety), which are made explicit in `FirstOrder.Language.IsEquationalVariety.hasRightDeductiveUniformInterpolation_iff_zero`.

## Related formalizations

- **algbiint (Rocq mechanization by Deakin and Shillito)** ([https://github.com/ianshil/algbiint](https://github.com/ianshil/algbiint)) — Authors' original Rocq/Coq mechanization accompanying arXiv:2503.17159; this Lean 4 package is an independent AI-generated formalization from the paper.
