# On the Formal Metatheory of the Pure Type Systems using One-sorted Variable Names and Multiple Substitutions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sebastián Urciuoli, *On the Formal Metatheory of the Pure Type Systems using One-sorted Variable Names and Multiple Substitutions* (`arXiv:2510.12300v1`, EPTCS 431, 2025, pp. 17–33).

## Formalization Notes

Formalized source: Sebastián Urciuoli, *On the Formal Metatheory of the Pure Type Systems using One-sorted Variable Names and Multiple Substitutions*, `arXiv:2510.12300v1` (EPTCS 431, 2025, pp. 17–33).

All mathematical arguments in the paper hold as intended. Two minor typographical notation slips in the compiled LaTeX are recorded below alongside compiling Lean counterexamples to the literal printed symbols and full proofs of the intended statements.

### 1. Typographical Variable Name in `fvAsg` (Lemma 3.1(ii), `main.tex` line 671)

- **Compiled source text** (`main.tex`, line 671):
  ```text
  fvAsg : ∀ {Γ M A w} → Γ ⊢ M ∶ A → x * M · A → w ∈ dom Γ
  ```
- **Observation**: The binder list quantifies `{Γ M A w}` and the conclusion states `w ∈ dom Γ`, matching Lemma 3.1(i) (`fvCxt`, line 670: `w * A → w ∈ dom Γ`), the proof immediately following on lines 676–688 (which analyzes free occurrences of `w` in `M · A`), and the contrapositive `freshAsg` in Corollary 3.1.1(ii) (line 697: `w ∉ dom Γ → Γ ⊢ M ∶ A → w # M · A`). In line 671, `x * M · A` is a typographical slip for `w * M · A`. If `x` and `w` are read literally as independent universally quantified variables, the implication asserts that whenever any free variable `x` occurs in `M · A` for a derivable judgment `Γ ⊢ M : A`, every variable `w` belongs to the finite list `dom Γ`, which fails since any `VarSupply` carrier is infinite.
- **Lean counterexample & amended theorem** (`Papers/arxiv_2510_12300/Typing.lean`):
  - Counterexample to the literal independent-variable reading: `Papers.arxiv_2510_12300.not_fvAsg_literal_typo` (instantiated on `V = ℕ` with `Γ = [(0, .const ())]`, `M = .var 0`, `D = .const ()`, `x = 0`, `w = 1`).
  - Proved intended theorem: `Papers.arxiv_2510_12300.fvAsg` (`HasType A R Γ M D → FreeIn w (.app M D) → w ∈ dom Γ`).

### 2. Omitted Turnstile Subscripts in Figure 3 (Theorems 4.9 and 4.11, `main.tex` lines 996, 1008, 1027, 1034–1038)

- **Compiled source text** (`main.tex`, Figure 3, lines 985–1042):
  In Figure 3 (*Standard (Finitary) PTS*), the rules `prod` (lines 1014–1018), `abs` (lines 958–963, invoked at line 1030), and `app` (lines 978–981, invoked at line 1032) print the finitary typing turnstile $\vdash_{\mathsf{s}}$, whereas `cons` (line 996), `sort` (line 1008), `var` (line 1027), and `conv` (lines 1034–1038) print the unsubscripted turnstile $\vdash$.
- **Observation**: Section 4.5 defines the mutually inductive finitary judgments $\Gamma\,\mathsf{ok}_{\mathsf{s}}$ and $\Gamma \vdash_{\mathsf{s}} M : A$ and proves soundness (Theorem 4.9: `ptsSound : Γ ⊢ M ∶ A → Γ ⊢ₛ M ∶ A`, lines 1052–1053) and completeness (Theorem 4.11: `ptsComplete : Γ ⊢ₛ M ∶ A → Γ ⊢ M ∶ A`, lines 1071–1072) by structural induction across all rules of Figure 3. If Figure 3 were read literally so that only `prod`, `abs`, and `app` conclude $\vdash_{\mathsf{s}}$, the inductive relation $\vdash_{\mathsf{s}}$ would have no base constructors and would be empty, contradicting Theorem 4.9 (`ptsSound`) on any derivable sort judgment `[] ⊢ c s₁ : c s₂`.
- **Lean counterexample & repaired system** (`Papers/arxiv_2510_12300/Metatheory.lean`):
  - Counterexample to the literal three-rule reading: `Papers.arxiv_2510_12300.HasTypeStdLiteralFig3`, `Papers.arxiv_2510_12300.not_hasTypeStdLiteralFig3`, and `Papers.arxiv_2510_12300.not_ptsSound_literal_fig3_typo`.
  - Intended finitary system and equivalence theorems: `Papers.arxiv_2510_12300.WfCxtStd`, `Papers.arxiv_2510_12300.HasTypeStd`, `Papers.arxiv_2510_12300.ptsSoundCxt`, `Papers.arxiv_2510_12300.ptsSound`, `Papers.arxiv_2510_12300.ptsCompleteCxt`, and `Papers.arxiv_2510_12300.ptsComplete`.

### 3. Terminology Note on Many-Step $\beta$-Reduction (Section 2.5)

- **Section 2.5 (`main.tex` lines 538–539)**: The prose sentence describes many-step $\beta$-reduction `_→β*_` as the `"symmetric-and-transitive"` closure while immediately giving the unambiguous formal Agda definition `_→β*_ = Star (_∼α_ ∪ _→β_)` (`Star` being the standard reflexive-and-transitive closure, alongside `_≃β_ = EqClosure (_∼α_ ∪ _→β_)` for symmetric equivalence closure). `BetaReds` follows the formal specification `Relation.ReflTransGen (fun M N ↦ AlphaConv M N ∨ BetaRed M N)`.

## Source & Attribution

- **Title**: *On the Formal Metatheory of the Pure Type Systems using One-sorted Variable Names and Multiple Substitutions*
- **Author(s)**: Sebastián Urciuoli
- **Copyright**: Copyright © 2025 Sebastián Urciuoli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.12300v1 (`arXiv:2510.12300v1`, submitted `2025-10-14`, updated `2025-10-15`); DOI: https://doi.org/10.4204/EPTCS.431.2; EPTCS 431, 2025, pp. 17–33
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formal definitions, lemmas, theorems, and corollaries in Sections 2, 3, and 4 of `arXiv:2510.12300v1` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2510_12300`. Sections 1 (Introduction), 5 (Related Work), and 6 (Conclusions) consist of historical context, system comparisons, and code-size remarks and contain no formal mathematical claims.

In addition to the general metatheory parameterized by arbitrary constant/sort types $\mathcal{C}$, decidable variable supplies $\mathcal{V}$, axiom relations $\mathcal{A}$, and product rules $\mathcal{R}$, the formalization instantiates `VarSupply` on both `ℕ` and `String` (realizing Section 1's string-named variable motivation) and instantiates the Pure Type System metatheory on Barendregt's Calculus of Constructions ($\lambda C$) over `String` variable names.

## Module Structure & Section Mapping

| Paper Section | Lean Module | Mathematical Content |
|:--- |:--- |:--- |
| Sections 2.1–2.3 (Figures 1a–1b, Lemmas 2.1–2.6) | `Papers/arxiv_2510_12300/Syntax.lean` | Variable supplies (`VarSupply`, `instVarSupplyNat`, `instVarSupplyString`), first-order Church-style $\lambda$-terms with $\Pi$-types (`Term`), free/fresh variable predicates (`delVar`, `fv`, `FreeIn`, `FreshFor`), least-index fresh-name choice operators (`chiNat`, `chiVar`, `chiRes`), and Stoughton's capture-avoiding multiple substitutions (`sub`, `unarySub`, `noCapture`, `subEqRes`, `updFresh`, `composRenUpd`, `subDistribUpd`, `subComp`). |
| Sections 2.4–2.5 (Lemmas 2.7–2.9, Theorem 2.10, Lemma 2.11, Theorem 2.12, Lemmas 2.13–2.14) | `Papers/arxiv_2510_12300/Conversion.lean` | Inductive $\alpha$-conversion via syntactic equality after fresh renaming (`AlphaConv`, `iotaAlpha`, `compatSubAlpha`, `subAlpha`, `equivalence_alphaConv`, `composRenUnary`, sharpness witness `exists_composRenUnary_ne`), soundness and completeness relative to recursive $\alpha$-conversion (`AlphaConvStd`, `soundAlpha`, `alphaEq`, `completeAlpha`), and contextual $\beta$-reduction/conversion under substitution (`CtxClosure`, `BetaContr`, `BetaRed`, `BetaReds`, `BetaConv`, `compatRedSub`, `compatRedsSub`, `compatConvSub`). |
| Section 3 & Sections 4.1–4.3 (Figure 2, Lemma 3.1, Corollary 3.1.1, Lemma 3.2, Lemmas 4.1–4.4, Corollary 4.4.1) | `Papers/arxiv_2510_12300/Typing.lean` | Typing contexts (`Cxt`, `dom`), mutually inductive infinitary PTS judgments (`WfCxt`, `HasType`, `IsType`), free-variable scoping and freshness (`fvCxt`, `fvAsg`, `freshCxt`, `freshAsg`), context validity (`validCxt`), $\Pi$-generation (`genProd`), thinning (`thinning`), syntactic validity (`validDecl`, `syntacticValidity`), and $\alpha$-conversion closure (`AlphaConvCxt`, `closAlphaCxt`, `closAlphaAsg`, `closAlphaPr`). |
| Sections 4.4–4.5 (Lemmas 4.5–4.8, Figure 3, Theorem 4.9, Lemma 4.10, Theorem 4.11) | `Papers/arxiv_2510_12300/Metatheory.lean` | Well-typed multiple substitutions (`TypedSub`, `subRen`, `closureSub`), context substitution and cut (`subCxt`, `subUnary`, `subUnary_of_validType`, `cut`), standard finitary PTS judgments (`WfCxtStd`, `HasTypeStd`), soundness and completeness (`ptsSoundCxt`, `ptsSound`, `unaryRen`, `ptsCompleteCxt`, `ptsComplete`), and concrete Calculus of Constructions ($\lambda C$) instantiations over `String` variables. |
| Paper Umbrella | `Papers/arxiv_2510_12300.lean` | Re-exports all four modules and documents full paper correspondence. |

See `## Formalization Notes` for two minor typographical notation slips noted in the compiled LaTeX source.
