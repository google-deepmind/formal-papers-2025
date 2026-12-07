# Certified Symbolic Finite Transducers: Formalization and Applications to String Analysis

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, abstract product semantics, canonical interval algebra, monadic algorithmic refinement, and string-replacement transducer construction in Shuanglong Kan and Anthony W. Lin, *Certified Symbolic Finite Transducers: Formalization and Applications to String Analysis* (`arXiv:2504.07203`).

All theorems in this package are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms. Sections 5.2–5.3 of the source paper report empirical SMT-LIB 2024 solver benchmarks and Isabelle/HOL proof-size statistics rather than mathematical theorems, and are outside the scope of formalization.

## Source & Attribution

- **Title**: *Certified Symbolic Finite Transducers: Formalization and Applications to String Analysis*
- **Author(s)**: Shuanglong Kan, Anthony W. Lin
- **Copyright**: Copyright © 2025 Shuanglong Kan, Anthony W. Lin (retained under CC BY 4.0; the source LaTeX file retains the unedited LIPIcs template placeholder `\Copyright{Jane Open Access and Joan R. Public}`)
- **Source**: https://arxiv.org/abs/2504.07203 (`arXiv:2504.07203`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules & Formalized Results

All public declarations live under `namespace Papers.arxiv_2504_07203` and are re-exported by [`Papers/arxiv_2504_07203.lean`](Papers/arxiv_2504_07203/).

### 1. [`Defs.lean`](Papers/arxiv_2504_07203/Defs.lean) — SFTs, SFAs, εSFAs & `Cslib` Bridges (Sections 2 & 3, Figures 1, 2, 3, 5)

- **Mathematical SFTs (Definition 1, `main.tex:185–223`)**: `MathSFT`, `MathSFTTransition`, `MathSFT.RunFrom`, `MathSFT.IsAcceptingRun`, `MathSFT.TraceOfRun`, `MathSFT.IsAcceptingTrace`, `MathSFT.productWord`, `MathSFT.productLang`.
- **Figure 1 Example (`main.tex:225–242`)**: `caseFlipSFT` and `caseFlipSFT_bigSMALL`, verifying that `"bigSMALL"` maps to `"BIGsmall"`.
- **Set-Based Models (Figures 2, 3, 5, `main.tex:252–318, 373–392`)**: `Tlabel`, `LTTS`, `SFT`, `SFT.WellFormed`, `SymLTS`, `SFA`, `SFA.WellFormed`, `eSFA`, `eSFA.WellFormed`, `inputE`, `outputE`, `SFT.LTTSReachable`, `SFT.Translates`, `outputL`.
- **Upstream `Cslib` Integration**:
  - `SFA.toNAFinAcc : Cslib.Automata.NA.FinAcc Q α` and `Cslib.Automata.Acceptor (SFA Q α) α`.
  - `eSFA.toεNAFinAcc : Cslib.Automata.εNA.FinAcc Q α` and `Cslib.Automata.Acceptor (eSFA Q α) α`.
  - `SFT.toεTransducer : Cslib.Automata.NA.εTransducer Q (Option α) (Option β)`, `Cslib.Automata.Transducer (SFT Q α ι β) α β`, `SFT.translates_iff_cslib_εTransducer`, and `outputL_eq_image_translates`.
  - `MathSFT.toSFT`, `MathSFT.productWord_eq_toSFT`, `MathSFT.outputL_toSFT`: faithful embedding of Definition 1 into Figure 2.
- **Symbolic `ε`-Elimination (Section 3, `main.tex:297`)**: `eSFA.toSFA`, `eSFA.toSFA_wellFormed`, `eSFA.toSFA_finite`, `eSFA.toSFA_language`, and `eSFA.toSFA_language_eq_cslib_toNAFinAcc` (connecting to `Cslib.Automata.εNA.FinAcc.toNAFinAcc_language_eq`).

### 2. [`Product.lean`](Papers/arxiv_2504_07203/Product.lean) — Abstract Product Operation & `productT_correct` (Section 3, Figures 4 & 6)

- **Output-Function Lifting (`main.tex:352, 399–400`)**: `liftOutput`, `liftOutput_ok1`, `liftOutput_ok2`, and uniqueness `eq_liftOutput_of_ok`.
- **Abstract Product (Figure 4, `main.tex:324–346`)**: `productT`, `productT_wellFormed`.
- **Product Correctness (Lemma `productT_correct`, Figure 6, `main.tex:395–407`)**:
  - `productT_correct`: proves `(productT T A F).language = outputL T A` (generalizing Figure 6 to distinct state types `Q₁, Q₂` and requiring only `A.WellFormed`).
  - `productT_wellFormed_and_correct`: proves both `(productT T A F).WellFormed` and `(productT T A F).language = outputL T A` under `T.WellFormed` and `A.WellFormed`.
  - `productT_toSFA_language`: combines `productT_correct` with `eSFA.toSFA_language`.
  - `productT_correct_witness`: non-degenerate joint-hypothesis witness exercising symbol-to-symbol, `ε`-output, and `ε`-input transitions simultaneously.

### 3. [`Intervals.lean`](Papers/arxiv_2504_07203/Intervals.lean) — Canonical Interval Algebra (Section 4.1, `main.tex:418–441`)

- **Operations**: `IntervalList`, `semIs`, `emptyIs`, `nemptyIs`, `intersectIs` (over `[LinearOrder α]`), and `diffIs` (over any discrete linear order `[LinearOrder α] [SuccOrder α] [PredOrder α]`).
- **Canonical Form**: `Canonical` and `canonical_iff_index` (proving exact equivalence with the paper's indexed conditions `i_k ≤ j_k` and `j_k < i_{k+1}`).
- **Correctness & Preservation**: `emptyIs_eq_true_iff`, `emptyIs_eq_isEmpty_of_canonical`, `nemptyIs_eq_true_iff`, `canonical_intersectIs`, `semIs_intersectIs`, `canonical_diffIs`, `semIs_diffIs`.
- **Concrete Examples**: `diffIs_example_paper` verifying `diffIs [(1, 5)] [(3, 4)] = [(1, 2), (5, 5)]` (`main.tex:420`), and `intersectIs_example`.

### 4. [`Refinement.lean`](Papers/arxiv_2504_07203/Refinement.lean) — Monadic Algorithmic & Interval Refinement (Section 4.2, Figures 7–11)

- **Refinement Monad (`Refine_Monadic`)**: `NRes` (`fail` / `res`, `PartialOrder`, `ret`, `spec`, `bind`, `foreach`), `NRes.foreach_rule`, and `NRes.foreach_eq_ret_of_invariant`.
- **Algorithmic Product (Figures 7–10, `main.tex:452–536`)**: `prodsImp`, `subtransCompEps`, `subtransComp`, `transCompImp`, `productTImp`, with `prodsImp_correct` and `prodsImp_eq_ret`.
- **Refinement Correctness (Figure 11, `main.tex:539–554`)**:
  - `productTImp_unconstrained_fe_counterexample` (see Formalization Notes below).
  - `productTImp_eq_ret`, `productTImp_correct`, and joint-hypothesis witness `productTImp_correct_witness`.
- **Interval-Level Refinement (Section 4.1 + Figure 10)**: `IntervalSFT`, `IntervalSFA`, `IntervalESFA`, `subtransCompInterval` (calling `nemptyIs (intersectIs l₁ l₂)`), `productTIntervalImp`, and `productTIntervalImp_correct` proving canonical-form preservation and exact refinement to `productT` via `semIs`.

### 5. [`Replacement.lean`](Papers/arxiv_2504_07203/Replacement.lean) — String Replacement Application (Section 5.1, Figures 12–14 & Listing 1)

- **Replacement Semantics (`main.tex:586–591, 708`)**: `ReplaceMatch` (single-occurrence match replacement) and `ReplaceRel` (combining match and no-match cases).
- **Three-Step Construction (Figures 12–14, `main.tex:595–706`)**:
  - Step 1: `patternSFT`, `patternSFT_wellFormed`, `patternSFT_translates_iff`.
  - Step 2: `constEmitSFT`, `constEmitSFT_wellFormed`, `constEmitSFT_translates_iff`.
  - Step 3: `replaceSFT`, `replaceSFT_wellFormed`, `replaceSFT_translates_iff`, `outputL_replaceSFT`, and `productT_replaceSFT_language` (under the structural condition that initial states of `A_P` have no incoming transitions in `A_P`, satisfied by Figure 12's pattern SFA).
- **Concrete Verification (`/[0-9]+/` → `"NUM"`, Figures 12–14 & Listing 1, `main.tex:592–735`)**:
  - `digitsPatternSFA`, `digitsPatternSFA_language`, `digitsPatternSFA_noIncomingInit`.
  - `numString_ascii` verifying ASCII codes `[78, 85, 77]` for `"NUM"`.
  - `numReplaceSFT`, `singletonSFA`, `singletonSFA_language`, and `listing1_sat_example` verifying that on input `"2024,2025"` the product forward image contains both `"2024,NUM"` (Listing 1 witness) and `"NUM,2025"`.

## Formalization Notes

- **Missing specification of `fe` in Lemma `productT_imp_correct` (Figure 11, `main.tex:541–550`, `arXiv:2504.07203`)**:
  In Figure 11, Lemma `productT_imp_correct` assumes finiteness of the eight component sets of `T` and `A` and states `productT_imp T A F fe ≤ SPEC (λ A. A = productT T A F)`, without including the specification of the boolean checker `fe` stated in the preceding text (`main.tex:535`: `fe (M f) s` holds iff some element of `s` maps to `none` under `M f`). Without this hypothesis on `fe`, the literal statement does not hold: `Papers.arxiv_2504_07203.productTImp_unconstrained_fe_counterexample` constructs well-formed finite `T` and `A` satisfying all eight finiteness assumptions together with `fe := fun _ _ ↦ true` for which `productTImp T A liftOutput fe` inserts an `ε`-transition absent from `productT T A liftOutput`. Adding the specification `∀ f s, fe f s = true ↔ ∃ x ∈ s, f (some x) = none` from `main.tex:535` yields the repaired refinement theorem `Papers.arxiv_2504_07203.productTImp_correct` (and exact deterministic equality `Papers.arxiv_2504_07203.productTImp_eq_ret`), inhabited by `Papers.arxiv_2504_07203.productTImp_correct_witness`.
- **Simplified presentation details in source figures**: As noted in the footnote at `main.tex:445`, the Isabelle snippets in the paper simplify several details of the underlying development: `LTS` in Figure 3 (`main.tex:314`) omits the outer `set` constructor, and `trans_comp_imp` in Figure 9 (`main.tex:491`) passes `T2` where the `ε`-transition branch requires the state set `Q` (`nfa_states A`, matching Figure 4 `main.tex:331, 336`). In addition, `replaceSFT_translates_iff` makes explicit the condition that initial states of the pattern SFA `A_P` have no incoming transitions in `A_P` (so the prefix `(Σ, id)` self-loop on `A_P.init` cannot be re-entered mid-pattern; this holds for `digitsPatternSFA` in Figures 12 and 14 via `digitsPatternSFA_noIncomingInit`).
