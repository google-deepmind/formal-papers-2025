# Matching logic — a new axiomatization (`arXiv:2506.13801v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Laurenţiu Leuştean** and **Dafina Trufaş**, *"Matching logic -- a new axiomatization"* (`arXiv:2506.13801v3`, 2025).

## Formalization Notes

Source paper: Laurenţiu Leuştean and Dafina Trufaş, *"Matching logic -- a new axiomatization"*, `arXiv:2506.13801v3` (`cs.LO`, 2025).

The four items below record typographical slips in compiled theorem or lemma statements of `arXiv:2506.13801v3` whose literal text is refuted on genuine matching-logic carriers under all standing assumptions of the paper, together with the intended amended statements justified by the authors' own proofs.

### Item 1: Contravariant Antecedent Premise in `\label{psi-to-vp-chi-to-gamma-vp-to-chi-to-psi-to-gamma}`

- **Compiled location**: `appML-theorems-derived-rules.tex`, lines 634–636 (`\label{psi-to-vp-chi-to-gamma-vp-to-chi-to-psi-to-gamma}`, Chapter 1, Subsection 1.1.1).
- **Literal statement in `arXiv:2506.13801v3`**:
  `Γ ⊢ φ → ψ` and `Γ ⊢ χ → γ` imply `Γ ⊢ (φ → χ) → (ψ → γ)`.
- **Explanation**: Implication is contravariant in its first argument. Step (1) of the authors' proof (`appML-theorems-derived-rules.tex:670`) explicitly writes `(1) Γ ⊢ ψ → φ (Assumption)`, confirming that `Γ ⊢ φ → ψ` in the displayed statement is a typographical transposition for `Γ ⊢ ψ → φ`. Taking `φ = ⊥`, `ψ = ¬ ⊥`, `χ = ⊥`, and `γ = ⊥` over `Γ = ∅`, both `∅ ⊢_{𝒢ᶜ} ⊥ → ¬ ⊥` and `∅ ⊢_{𝒢ᶜ} ⊥ → ⊥` hold, whereas `(⊥ → ⊥) → (¬ ⊥ → ⊥)` evaluates to `∅` in the two-element matching-logic interpretation and is therefore unprovable in `𝒢ᶜ`.
- **Compiling counterexample**: `Papers.arxiv_2506_13801.errata1_covariant_imp_counterexample` (`Papers/arxiv_2506_13801/Soundness.lean`).
- **Formalized statement**: `Papers.arxiv_2506_13801.prop_imp_mono_imp` and `Papers.arxiv_2506_13801.gc_psi_to_vp_chi_to_gamma_vp_to_chi_to_psi_to_gamma` (`Papers/arxiv_2506_13801/GcPropositionalBasic.lean`), assuming `Γ ⊢ ψ → φ` and `Γ ⊢ χ → γ`.

### Item 2: Right-Argument Equality Congruence Premises in `\label{lemma-eq-cong-or-2}` and `\label{lemma-eq-cong-and-2}`

- **Compiled location**: `theorems-derived-rules-equal.tex`, lines 53–54 and lines 57–58 (`\label{lemma-eq-cong-and-2}`, Chapter 2, Subsection 2.1.3).
- **Literal statement in `arXiv:2506.13801v3`**:
  - `\eqref{lemma-eq-cong-or-2}`: `Γ ⊢ ψ =_def ψ` implies `Γ ⊢ (χ ∨ φ) =_def (χ ∨ ψ)`.
  - `\eqref{lemma-eq-cong-and-2}`: `Γ ⊢ ψ =_def ψ` implies `Γ ⊢ (χ ∧ φ) =_def (χ ∧ ψ)`.
- **Explanation**: In both lines, the premise was typeset as the reflexive tautology `Γ ⊢ ψ =_def ψ` (with `φ` unconstrained) instead of `Γ ⊢ φ =_def ψ`, as used in the authors' proof via `\eqref{sim-pairs-or-right}` and `\eqref{sim-pairs-and-right}` (`theorems-derived-rules-equal.tex:73-75`) and subsequently cited in `congruence.tex:43-44`. Taking `φ = ¬ ⊥` and `ψ = ⊥` over `Γ = ∅`, `∅ ⊢_{𝒯_def} ⊥ =_def ⊥` holds while neither `(⊥ ∨ ¬ ⊥) =_def (⊥ ∨ ⊥)` nor `(¬ ⊥ ∧ ¬ ⊥) =_def (¬ ⊥ ∧ ⊥)` is valid in the two-element definedness interpretation.
- **Compiling counterexamples**: `Papers.arxiv_2506_13801.errata2_eq_cong_or_right_counterexample` and `Papers.arxiv_2506_13801.errata2_eq_cong_and_right_counterexample` (`Papers/arxiv_2506_13801/Soundness.lean`).
- **Amended statements**: `Papers.arxiv_2506_13801.tdef_eq_cong_or_right` and `Papers.arxiv_2506_13801.tdef_eq_cong_and_right` (`Papers/arxiv_2506_13801/TdefBasic.lean`), assuming `Γ ⊢ φ =_def ψ`.

### Item 3: Defined Equality vs. Equivalence in Closing Proposition Items (2) and (3) of Subsection 2.2.7

- **Compiled location**: `thm-subst-equal-patterns.tex`, lines 167–176 (Chapter 2, Subsection 2.2.7).
- **Literal statement in `arXiv:2506.13801v3`**:
  For `φ` a subpattern of `χ` and `θ` obtained from `χ` by replacing one or more occurrences of `φ` with `ψ`:
  - Item (2): if `{x₁, ..., xₙ} = FV(φ) ∪ FV(ψ)`, then `⊢ ∀ x₁ ... ∀ xₙ (φ ↔ ψ) → (χ ↔ θ)`.
  - Item (3): if `{x₁, ..., xₙ} = BV(χ)`, then `⊢ ∀ x₁ ... ∀ xₙ (φ ↔ ψ) → (χ ↔ θ)`.
- **Explanation**: The Proposition is introduced immediately beforehand (`thm-subst-equal-patterns.tex:157`) as an immediate corollary of Theorem `\ref{thm-subst-equal-more}` (`⊢ ∀ x₁ ... ∀ xₙ (φ =_def ψ) → (χ ↔ θ)`), and Item (1) writes `φ =_def ψ`, whereas Items (2) and (3) write `φ ↔ ψ` in the antecedent. Unlike `φ =_def ψ = ⌊φ ↔ ψ⌋`, material equivalence `φ ↔ ψ` is evaluated pointwise and does not propagate across non-boolean application contexts: in the two-element definedness interpretation `boolSwapInterpretation` on `Bool` where `{true} · {true} = {false}`, taking closed quantifier-free patterns `φ = σ`, `ψ = ⊥`, `χ = σ · σ`, `θ = σ · ⊥`, and `n = 0` (`FV(φ) ∪ FV(ψ) = BV(χ) = ∅`), the element `false` satisfies `σ ↔ ⊥` (`true ∉ {false}` and `⊥` evaluates to `∅`) while `χ` evaluates to `{false}` and `θ` evaluates to `∅`, giving a counterexample to `(σ ↔ ⊥) → ((σ · σ) ↔ (σ · ⊥))`.
- **Compiling counterexample**: `Papers.arxiv_2506_13801.errata3_subst_iff_counterexample` (`Papers/arxiv_2506_13801/Soundness.lean`).
- **Amended statements**: `Papers.arxiv_2506_13801.tdef_subst_equal_of_freeVars_eq` and `Papers.arxiv_2506_13801.tdef_subst_equal_of_boundVars_eq` (`Papers/arxiv_2506_13801/TdefDeductionContext.lean`), using `Pattern.definedEq defSym φ ψ` inside `Pattern.forallList xs`.

### Item 4: Transitivity Hypothesis in Abstract Multi-Occurrence Replacement

- **Compiled location**: `prelim-abstractML.tex`, lines 16–22 (`\label{replacement-thm-more-occurence-abstractML}`, Appendix D).
- **Literal statement in `arXiv:2506.13801v3`**:
  For any congruence `≡` on the set of patterns and patterns `φ, ψ, χ, θ` such that `φ` is a subpattern of `χ` and `θ` is obtained from `χ` by replacing one or more occurrences of `φ` with `ψ`, `φ ≡ ψ` implies `χ ≡ θ`.
- **Explanation**: In the paper (`appML-congruence.tex:11-29` and `congruence.tex:11-28`: *"Then `≡` is a congruence that is also an equivalence relation"*), a congruence on patterns is defined solely by unary compatibility with `¬`, `∨` (left and right), `∧` (left and right), `→` (left and right), `∀`, `∃`, and application (left and right), without bundling transitivity. A relation closed only under single-argument compatibility need not be closed under simultaneous replacement of two occurrences: over the infinite variable supply `ℕ`, the single-occurrence replacement relation `Pattern.ReplacesOne (.var 0) (.var 1)` satisfies `IsPatternCongruence` and relates `.var 0` to `.var 1`, yet does not relate `(.var 0) · (.var 0)` to `(.var 1) · (.var 1)`. Adding transitivity makes multi-occurrence replacement hold, and every congruence to which the paper applies this theorem (`𝒢ᶜ`-provable `↔`, `𝒯_def`-provable `↔`, and `𝒯_def`-provable `=_def`) is proved to be an equivalence relation before applying replacement.
- **Compiling counterexample**: `Papers.arxiv_2506_13801.prelim_replacement_replacesSome_counterexample_without_trans` (`Papers/arxiv_2506_13801/Defs.lean`).
- **Formalized statement**: `Papers.arxiv_2506_13801.prelim_replacement_replacesSome` (`Papers/arxiv_2506_13801/Defs.lean`), including `(htrans : ∀ {α β γ}, R α β → R β γ → R α γ)`.

## Source & Attribution

- **Title**: *Matching logic -- a new axiomatization*
- **Author(s)**: Laurenţiu Leuştean, Dafina Trufaş
- **Copyright**: Copyright © 2025 Laurenţiu Leuştean, Dafina Trufaş (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.13801 (`arXiv:2506.13801v3`); arXiv cs.LO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, proof system, lemma, proposition, theorem, corollary, and appendix bridge in `arXiv:2506.13801v3` (Chapters 1 and 2 together with Appendices A–D) is formalized in `namespace Papers.arxiv_2506_13801`. Four minor typographical slips in the compiled `v1` manuscript are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Shared Foundations (`PaperLib/Logic/ProofTheory/MatchingLogic/`)

All paper statements are formulated on universe-polymorphic shared matching-logic carriers in `PaperLib`:

- `Papers/arxiv_2506_13801/Prerequisites/Logic/ProofTheory/MatchingLogic/Syntax.lean`: `MatchingLogic.Pattern Sym V`, free/bound/occurring variable sets, atomic/quantifier-free/sentence predicates, and derived connectives (`iff`, `definedness`, `totality`, `definedEq`, `memPat`, `forallList`).
- `Papers/arxiv_2506_13801/Prerequisites/Logic/ProofTheory/MatchingLogic/Congruence.lean`: single-hole pattern contexts `PatternContext` and application contexts `AppContext`, subpattern replacement relations `IsSubpattern`, `ReplacesOne`, and `ReplacesSome`, pattern congruences `IsPatternCongruence`, and finitary Hilbert calculi `HilbertCalculus` (`Provable`, `IsWeakerThan`, `IsEquivCalculus`).
- `Papers/arxiv_2506_13801/Prerequisites/Logic/ProofTheory/MatchingLogic/Substitution.lean`: capture-allowing free substitution `Pattern.subf`, bound-variable renaming `Pattern.subb`, capture-avoidance `Pattern.FreeFor`, free-variable replacement relations `ReplacesOneFreeVar` and `ReplacesFreeVars`, syntactic substitution identities, and general alpha-congruence `Pattern.congruence_subb`.
- `Papers/arxiv_2506_13801/Prerequisites/Logic/ProofTheory/MatchingLogic/Semantics.lean`: powerset-valued applicative matching-logic interpretations `PatternInterpretation`, definedness interpretations `InterpretsDefinedness`, global consequence relations `GlobalConsequence` and `GlobalDefConsequence`, and concrete two-element interpretations.

## Paper Module Map (`Papers/arxiv_2506_13801/`)

| Module | Source Coverage | Key Results |
|:--- |:--- |:--- |
| `Defs.lean` | Appendices A–D (`proof-system-appML-*.tex`, `prelim-abstractML.tex`) | Proof systems `propGcCalculus`, `gcCalculus` ($\mathcal{G}^c$), `hCalculus` ($\mathcal{H}$), `tdefCalculus` ($\mathcal{T}_{\mathrm{def}}$), `tdefCalculusAvoiding`, `TdefProvableNoGenOnFree`, `tdefSingletonCalculus`, and Appendix D theorems `prelim_*` |
| `GcPropositionalBasic.lean` | Ch. 1 §1.1.1 (`appML-theorems-derived-rules.tex:1-721`) | Positive propositional theorems, associativity, distributivity, and derived rules in $\mathcal{G}^c$ |
| `GcPropositionalNegIff.lean` | Ch. 1 §1.1.1 (`appML-theorems-derived-rules.tex:723-1438`) | Classical negation, double negation, De Morgan equivalences, and $\leftrightarrow$-compatibility rules in $\mathcal{G}^c$ |
| `GcFirstOrderApp.lean` | Ch. 1 §1.1.2–1.1.7 & §1.2.2 (`appML-*.tex`, `Gc-equiv-H.tex`) | First-order & application rules in $\mathcal{G}^c$, `gc_cong_and_equiv_dnd`, `gc_replacement`, `gc_bounded_substitution`, `h_weaker_gc`, and `gc_equiv_h` ($\mathcal{G}^c \sim \mathcal{H}$) |
| `HDerivedRules.lean` | Ch. 1 §1.2.1–1.2.2 (`appML-H-theorems-derived-rules.tex`, `Gc-equiv-H.tex`) | Propositional and first-order derived rules in $\mathcal{H}$ and `gc_weaker_h` ($\mathcal{G}^c \lesssim \mathcal{H}$) |
| `TdefBasic.lean` | Ch. 2 §2.1 (`theorems-derived-rules*.tex`, `congruence.tex`, `thm-replacement.tex`) | First-order, definedness $\lceil \varphi \rceil$, totality $\lfloor \varphi \rfloor$, equality $\varphi =_{\mathrm{def}} \psi$, application rules, congruences `tdef_cong_and_equiv_dnd` & `tdef_cong_and_equiv_eqdef`, and replacement theorems `tdef_replacement_dnd` & `tdef_replacement_eqdef` |
| `TdefSubstitution.lean` | Ch. 2 §2.1.2 (`-NFV`) & §2.2.1–2.2.6 (`theorems-Subf.tex`, `thm-bounded-substitution.tex`, `thm-universal-existential-spec.tex`, `*-more.tex`) | Substitution of equal variables (`tdef_subf_more_occurrences`), `tdef_bounded_substitution`, universal & existential specification (`tdef_universal_specification`, `tdef_existential_specification`), and quantifier/definedness/application laws in $\mathcal{T}_{\mathrm{def}}$ |
| `TdefDeductionContext.lean` | Ch. 2 §2.2.7–2.2.9 (`thm-subst-equal-patterns.tex`, `thm-deduction.tex`, `theorems-derived-rules-app-contexts.tex`) | Substitutivity of equal patterns (`tdef_subst_equal_more`), Deduction Theorem (`tdef_deduction`, `tdef_deduction_iff_of_isSentence`), and application-context framing & propagation (`tdef_appContext_*`) |
| `MembershipWeaker.lean` | Ch. 2 §2.2.10 & §2.3 (`membership.tex`, `membership-singleton.tex`, `Gc-weaker-new-system.tex`) | Derived membership $x \in \varphi$ in $\mathcal{T}_{\mathrm{def}}$ and under `(singleton-simple)`/`(existence)`, plus `gc_weaker_tdef` ($\mathcal{G}^c \lesssim \mathcal{T}_{\mathrm{def}}$) and `h_weaker_tdef` ($\mathcal{H} \lesssim \mathcal{T}_{\mathrm{def}}$) |
| `Soundness.lean` | Ch. 2 §2.4 (`soundness.tex`) & `## Formalization Notes` | Semantic soundness (`tdef_soundness`, `gc_soundness`, `h_soundness`, `tdefSingleton_soundness`), consistency, non-degenerate witness, and compiling counterexamples for `## Formalization Notes` Items 1–3 |
