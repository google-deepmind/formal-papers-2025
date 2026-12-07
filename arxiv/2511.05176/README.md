# Deterministic List Decoding of Reed--Solomon Codes (`arXiv:2511.05176v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Soham Chatterjee, Prahladh Harsha, and Mrinal Kumar, *Deterministic list decoding of Reed-Solomon codes*, covering the full deterministic Sudan and Guruswami--Sudan Reed--Solomon list-decoding algorithms, local bivariate `Split` procedure, Hensel lifting and resultant guarantees, explicit polynomial field-operation and finite-field bit-complexity bounds, and counterexample witnesses for literal discrepancies in the preprint.

## Source & Attribution

- **Title**: *Deterministic list decoding of Reed-Solomon codes*
- **Author(s)**: Soham Chatterjee, Prahladh Harsha, Mrinal Kumar
- **Copyright**: Copyright © 2026 Soham Chatterjee, Prahladh Harsha, Mrinal Kumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.05176 (`arXiv:2511.05176v2`); arXiv cs.CC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers & deterministic RAM model**: Statements are formulated directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers—specifically `TauCeti.reedSolomonCode`, `Polynomial.degreeLT F k`, `F[X][Y]`, `Polynomial.Bivariate.weightedDeg`, `Polynomial.Bivariate.VanishesWithMult`, and `Polynomial.Bivariate.henselQuadIter`—together with a self-contained deterministic field-RAM computation tree (`FieldProg F α`) measuring exact output (`eval`), field-operation count (`cost`), and finite-field bit complexity (`bitCost`).
- **Compiled source coverage & statement refinements**: Every formalizable compiled item in `arXiv:2511.05176v2` (`deterministicGS.tex`, stopping at `\end{document}` and excluding uncompiled `\iffalse...\fi` blocks and comments) is proved in `Papers/arxiv_2511_05176/` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. In particular:
  - `\label{thm:intro-main}` (`detGSDecodeProg_spec`, `detGSDecodeProg_codewords`, `cost_detGSDecodeProg`, `bitCost_detGSDecodeProg`) and `\label{thm:intro-sudan}` (`detSudanDecodeProg_spec`, `detSudanDecodeProg_codewords`, `cost_detSudanDecodeProg`, `bitCost_detSudanDecodeProg`) are proved unconditionally across all finite fields (in fact `detGSDecodeProg` works over arbitrary fields `F` for operation count and finite fields for bit complexity) and all parameters `n, k`, removing Section 3.3's large-characteristic convenience assumption in Sudan's algorithm via deterministic Frobenius slicing (`insepReduceProg`).
  - Three literal discrepancies in intermediate statements/algorithms (resultant `X`-degree bound `2 e₁ e₂`, non-strict `≥ √((k-1)n)` thresholds in Guruswami--Sudan factorization, and Hensel round bound `t = 2 ⌈log₂ deg_Y P⌉ + 1` with omitted `V ≠ 0`) are documented with finite-field Lean witnesses in [Formalization Notes](#formalization-notes) and [`Errata.lean`](Papers/arxiv_2511_05176/Errata.lean), alongside the repaired hypotheses proved across the formalization.

## Module Architecture

### Reusable `PaperLib` Modules

| Module | Mathematical content |
| :--- | :--- |
| `PaperLib/Algebra/Polynomial/BivariateResultantExt.lean` | `weightedDeg`, `degX`, `totDeg` on `R[X][Y]`; sharp Sylvester resultant degree bound `d₂ e₁ + d₁ e₂`; Bézout resultant identity and Gauss's lemma bridges between `F[X][Y]` and `(RatFunc F)[Y]`; bivariate Hasse derivatives (`bivarHasseDeriv`), Taylor shifts (`bivarTaylor`), and `VanishesWithMult` root-containment divisibility in arbitrary characteristic. |
| `PaperLib/Algebra/Polynomial/HenselLift.lean` | Power-series and shifted polynomial Newton iteration (`evalPowerSeries`, `newtonStepPowerSeries`, `newtonIterPoly`); quadratic Hensel lifting (`henselQuadStep`, `bivarXIdeal`, `henselQuadIter`) with `d · 5^i` total-degree bounds and bounded-degree unit equivalence (`exists_henselQuadIter_unit_factors`). |
| `PaperLib/InformationTheory/Coding/ReedSolomon.lean` | Canonical `TauCeti.reedSolomonCode` membership API. |
| `PaperLib/Algebra/Polynomial/BivariateShift.lean` | Coordinate shifts, `evalBivarXRingHom`, and bivariate variable-swap `RingEquiv`. |

### Paper Modules (`Papers.arxiv_2511_05176`)

| Module | Summary |
| :--- | :--- |
| [`FieldProgram.lean`](Papers/arxiv_2511_05176/FieldProgram.lean) | `FieldProg F α` computation tree (`eval`, `cost`, `bitCost`), `fieldBitLen`, binary exponentiation, and basic `F[X]` arithmetic. |
| [`UnivarDivProg.lean`](Papers/arxiv_2511_05176/UnivarDivProg.lean) | Deterministic univariate degree detection, Euclidean division, monic normalization, and modular reduction mod `(X - C α) ^ m`. |
| [`UnivarGcdProg.lean`](Papers/arxiv_2511_05176/UnivarGcdProg.lean) | Deterministic extended Euclidean algorithm with Bézout degree bounds, list GCD, and root-power splitting `p(Y) = (Y - β)^m p̂(Y)`. |
| [`LinearAlgebraAlg.lean`](Papers/arxiv_2511_05176/LinearAlgebraAlg.lean) | Deterministic Gauss--Jordan inhomogeneous/homogeneous solvers and Vandermonde subword interpolation (`interpolateSubwordProg`). |
| [`BivarProg.lean`](Papers/arxiv_2511_05176/BivarProg.lean) | Deterministic `F[X][Y]` operations: arithmetic, specialization, substitution, Hasse derivatives, reduction mod `(X - C α)^M`, pure-`X` primitive part, and exact division. |
| [`Interpolation.lean`](Papers/arxiv_2511_05176/Interpolation.lean) | Received-word agreement, `Real.sqrt` ↔ `Nat.sqrt` bridges, weighted monomial counting, and deterministic Sudan & GS interpolation (`sudanInterpolateProg`, `gsInterpolateProg`, `eval_eq_zero_and_Y_sub_C_dvd_of_gs`). |
| [`WordListProg.lean`](Papers/arxiv_2511_05176/WordListProg.lean) | Candidate list equality, deduplication, agreement-threshold filtering, and zero-point index partitioning. |
| [`SudanHelpers.lean`](Papers/arxiv_2511_05176/SudanHelpers.lean) | Power-series/polynomial Newton iteration (`newton_iteration_lemma`, `newtonIterPolyProg`), Frobenius `p`-th root descent (`insepReduceProg`), and `deg_Y = 1` solver (`degOneCandProg`). |
| [`Sudan.lean`](Papers/arxiv_2511_05176/Sudan.lean) | Unconditional deterministic Sudan factorization (`detSudanFactorProg`) and full decoder (`detSudanDecodeProg`) over every finite field. |
| [`LocalFactors.lean`](Papers/arxiv_2511_05176/LocalFactors.lean) | `localRootMult`, `localRootCofactor`, and mutually exclusive local factor classes `IsClassA`, `IsClassB`, `IsClassC`, `IsClassD`. |
| [`LocalParts.lean`](Papers/arxiv_2511_05176/LocalParts.lean) | Canonical local factor products `localPart{A,B,C,D}`, primitive associate decomposition, monic specialization, and linear-factor routing. |
| [`LocalSplit.lean`](Papers/arxiv_2511_05176/LocalSplit.lean) | Useless bivariates (`IsUseless`), point/word/set stability (`IsStableAt`, `IsStableWord`, `IsStableSet`), `IsSplitOutput` specification, and degree-drop bounds. |
| [`HenselGcdProg.lean`](Papers/arxiv_2511_05176/HenselGcdProg.lean) | Algorithmic resultant/Gauss bridges, swell-free primitive bivariate GCD (`bivarPrimGcdProg`), base-case splitting (`baseCaseSplitProg`), and quadratic Hensel lifting (`henselQuadIterProg`). |
| [`SplitClaims.lean`](Papers/arxiv_2511_05176/SplitClaims.lean) | Repaired Hensel round count `splitRounds`, degree bound `splitDegBound`, nontrivial GCD claim (`clm_nontrivial_gcd_{U,E}`), and empty-system classification (`clm_linear_system_no_sol`). |
| [`SplitSysProg.lean`](Papers/arxiv_2511_05176/SplitSysProg.lean) | Step-3 linear-system solver (`splitConSolProg`) reducing `U · h_t ≡ V` and `E · g_t ≡ F` mod `(X - C α)^M` to `solveHomogProg`. |
| [`SplitAlg.lean`](Papers/arxiv_2511_05176/SplitAlg.lean) | `combineSplitsProg`, primitive recursive `splitPrimProg`, full `splitProg` (`splitProg_spec`, `splitProg_unstable_deg_lt`, `splitProg_monic_spec`), and `O((dX + dY + 1)^80)` cost bounds. |
| [`GSRefinement.lean`](Papers/arxiv_2511_05176/GSRefinement.lean) | Deterministic uselessness/stability tests, Step-2 potential `gsPotential`, invariant preservation (`isValidGSState_step`), zero matching (`zeros_match_agreements_of_isValidGSState`), and Step-3 extraction (`extractFromStableListProg`). |
| [`GuruswamiSudan.lean`](Papers/arxiv_2511_05176/GuruswamiSudan.lean) | Step-2 worklist loop (`gsRefineLoopProg`), full `detGSFactorProg`, and deterministic Reed--Solomon decoder `detGSDecodeProg` with complexity bounds. |
| [`Errata.lean`](Papers/arxiv_2511_05176/Errata.lean) | Finite-field counterexample witnesses for literal discrepancies in `arXiv:2511.05176v2` and small-characteristic Sudan strengthening witness. |
| [`../arxiv-2511.05176.lean`](Papers/arxiv_2511_05176/) | Root paper umbrella module re-exporting all 19 submodules. |

## Theorem Correspondence

| Compiled Source Item (`deterministicGS.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| `\label{thm:intro-main}` (Theorem 1.1) | `detGSDecodeProg`, `detGSDecodeProg_spec`, `detGSDecodeProg_codewords`, `cost_detGSDecodeProg`, `bitCost_detGSDecodeProg` | `GuruswamiSudan` |
| `\label{thm:intro-sudan}` (Theorem 1.2) | `detSudanDecodeProg`, `detSudanDecodeProg_spec`, `detSudanDecodeProg_codewords`, `cost_detSudanDecodeProg`, `bitCost_detSudanDecodeProg` | `Sudan` |
| `\label{lem:NI}` (Newton iteration) | `newton_iteration_lemma`, `newtonStepPowerSeries`, `newtonIterPoly_eq_of_eval_eq_zero` | `SudanHelpers`, `PaperLib.Algebra.Polynomial.HenselLift` |
| `\label{obs:intro-list-membership}` | `localPartD_eq_one_of_monic`, `associated_mul_localParts_of_monic`, `Y_sub_C_dvd_localPart{A,B}`, `eval_eq_of_Y_sub_C_dvd_of_associated_localPartA` | `LocalParts` |
| `\label{thm:intro-split}` (Monic Split) | `splitProg_monic_spec` | `SplitAlg` |
| `\label{lem:res}` (Resultant properties) | `bivar_resultant_properties`, `natDegree_resultant_degX_le`, `exists_mul_add_mul_eq_C_resultant_bivar`, `resultant_eq_zero_iff_not_isCoprime_ratFunc` | `HenselGcdProg`, `PaperLib.Algebra.Polynomial.BivariateResultantExt` |
| `\label{lem:gauss}` (Gauss's lemma) | `bivar_gauss_lemma`, `not_isCoprime_ratFunc_iff_exists_common_dvd_pos_natDegree` | `HenselGcdProg`, `PaperLib.Algebra.Polynomial.BivariateResultantExt` |
| Hasse derivatives & multiplicity | `bivarHasseDeriv`, `bivarTaylor`, `VanishesWithMult`, `X_sub_C_pow_dvd_eval_of_vanishesWithMult`, `Y_sub_C_dvd_of_sum_vanishesWithMult_gt_weightedDeg` | `PaperLib.Algebra.Polynomial.BivariateResultantExt` |
| Polynomial arithmetic primitives | `FieldProg`, `polyDivModProg`, `polyExtGcdProg`, `polyListGcdProg`, `solveInhomogProg`, `solveHomogProg`, `bivarExactDivProg`, `bivarPrimPartProg`, `bivarPrimGcdProg` | `FieldProgram`, `UnivarDivProg`, `UnivarGcdProg`, `LinearAlgebraAlg`, `BivarProg`, `HenselGcdProg` |
| `\label{thm:sudan-technical}` & Algorithm 1 | `detSudanFactorProg`, `detSudanFactorProg_spec`, `cost_detSudanFactorProg`, `bitCost_detSudanFactorProg`, `insepReduceProg` | `Sudan`, `SudanHelpers` |
| `\label{clm:sudan-correctness-1}` | `eval_eq_zero_of_agree_gt_sudan`, `Y_sub_C_dvd_of_agree_gt_sudan`, `sudanInterpolateProg_spec` | `Interpolation` |
| `\label{constant-y-degree}` & `\label{lem:close-enough-polynomials-are-roots-GS}` | `gsMult`, `gsDeg`, `gsInterpolateProg`, `gsInterpolateProg_spec`, `eval_eq_zero_and_Y_sub_C_dvd_of_gs` | `Interpolation` |
| `\label{thm:det-gs}` & `\label{algo:det-gs-algo}` | `detGSFactorProg`, `detGSFactorProg_spec`, `cost_detGSFactorProg`, `bitCost_detGSFactorProg` | `GuruswamiSudan` |
| `\label{obs:list-membership-category}` | `IsClass{A,B,C,D}`, `isClass_exhaust_of_isPrimitive`, `Y_sub_C_dvd_localPart{A,B}` | `LocalFactors`, `LocalParts` |
| `\label{obs:uselss}` & `\label{def:useless}` | `IsUselessAt`, `IsUseless`, `not_dvd_of_monic_of_isUselessAt`, `not_Y_sub_C_dvd_of_isUseless`, `bivarIsUselessProg` | `LocalSplit`, `GSRefinement` |
| `\label{def:stability}` | `IsStableTypeA`, `IsStableTypeB`, `IsStableAt`, `IsStableWord`, `IsStableSet`, `isStableWord_of_natDegree_eq_one` | `LocalSplit`, `GSRefinement` |
| `\label{thm:split}` & `\label{cor:split-on-unstable-inputs}` | `IsSplitOutput`, `natDegree_lt_and_add_le_of_not_isStableAt`, `splitProg_spec`, `splitProg_unstable_deg_lt` | `LocalSplit`, `SplitAlg` |
| `\label{obs:useful-and-content}`, Step 2 termination | `gsPotential`, `gsPotential_drop_of_split`, `IsValidGSState`, `isValidGSState_step`, `zeros_match_agreements_of_isValidGSState`, `extractFromStableListProg_spec` | `GSRefinement`, `GuruswamiSudan` |
| `\label{lem:HL}` & `\label{lem:hensel-degree-bounds}` | `hensel_lifting_lemma`, `henselQuadIterProg`, `hensel_degree_bounds_and_uniqueness`, `henselQuadStep_mem_pow`, `totDeg_henselQuadIter_le`, `exists_henselQuadIter_unit_factors` | `HenselGcdProg`, `PaperLib.Algebra.Polynomial.HenselLift` |
| `\label{algo:Combine-Splits}` & `\label{lem:base-case-split}` | `combineSplitsProg`, `eval_combineSplitsProg`, `polySplitRootPowerProg`, `baseCaseSplitProg`, `isSplitOutput_combine` | `UnivarGcdProg`, `LocalSplit`, `HenselGcdProg`, `SplitAlg` |
| `\label{clm:nontrivial-gcd}`, `\label{algo:split}` | `splitRounds`, `splitDegBound`, `clm_nontrivial_gcd_{U,E}`, `clm_linear_system_no_sol`, `splitConSolProg`, `splitProg`, `cost_splitProg`, `bitCost_splitProg` | `SplitClaims`, `SplitSysProg`, `SplitAlg` |

## Verification

Build, lint, module-system check, and axiom audit (all under standard Lean axioms):

```bash
lake build \
  PaperLib.Algebra.Polynomial.BivariateResultantExt \
  PaperLib.Algebra.Polynomial.HenselLift
lake exe runLinter --no-build \
  PaperLib.Algebra.Polynomial.BivariateResultantExt \
  PaperLib.Algebra.Polynomial.HenselLift
lake exe module-system 'Papers.arxiv_2511_05176' \
  PaperLib.Algebra.Polynomial.BivariateResultantExt \
  PaperLib.Algebra.Polynomial.HenselLift
lake exe axioms --module 'Papers.arxiv_2511_05176'
lake exe axioms --module PaperLib.Algebra.Polynomial.BivariateResultantExt
lake exe axioms --module PaperLib.Algebra.Polynomial.HenselLift
```

## Formalization Notes

This section documents literal statement discrepancies identified during formalization of Soham Chatterjee, Prahladh Harsha, and Mrinal Kumar, *Deterministic list decoding of Reed-Solomon codes*, `arXiv:2511.05176v2` (`deterministicGS.tex`), along with scope-strengthening and minor notation notes. Each discrepancy below is accompanied by a compiling finite-field counterexample witness in [`Errata.lean`](Papers/arxiv_2511_05176/Errata.lean) satisfying all standing assumptions of the preprint, together with the repaired formulation proved in the formalization under standard Lean axioms.

### Literal Statement Discrepancies (`arXiv:2511.05176v2`)

#### 1. Sylvester Resultant `X`-Degree Bound (`\label{lem:res}` (1), line 348)

- **Compiled source**: `deterministicGS.tex`, Section 3.1, `\label{lem:res}` part (1), line 348:
  > If each $g_i$ is a polynomial of degree at most $e_1$ and each $h_j$ is a polynomial of degree at most $e_2$ then $\deg(\Res_Y(g,h))\leq 2e_1e_2$
- **Discrepancy**: In the `(d₁ + d₂) × (d₁ + d₂)` Sylvester matrix, `d₂` columns come from `g` (each entry of `X`-degree `≤ e₁`) and `d₁` columns come from `h` (each entry of `X`-degree `≤ e₂`), so each generalized diagonal contributes `X`-degree at most `d₂ e₁ + d₁ e₂`. When `e₁ < d₁` or `e₂ < d₂` (in particular whenever `e₂ = 0 < d₂`), `2 e₁ e₂` can be strictly smaller than `deg(Res_Y(g, h))`.
- **Counterexample witness (`Errata.lean`)**: `errata_lem_res_part1_counterexample` over `ZMod 2` takes `g = Y ^ 3 + bivarX` (`d₁ = 3`, `e₁ = 1`) and `h = Y - bivarX` (`d₂ = 1`, `e₂ = 1`), giving `Polynomial.resultant g h = X ^ 3 + X` of `X`-degree `3 > 2 = 2 * 1 * 1` (attaining `d₂ e₁ + d₁ e₂ = 3`).
- **Repair proved**: `Polynomial.Bivariate.natDegree_resultant_degX_le` (`PaperLib/Algebra/Polynomial/BivariateResultantExt.lean`) and `bivar_resultant_properties` (`HenselGcdProg.lean`) establish `(Polynomial.resultant g h).natDegree ≤ h.natDegree * degX g + g.natDegree * degX h` (which specializes via `d₁, d₂ ≤ totDeg` and `e₁, e₂ ≤ totDeg` to `2 * totDeg g * totDeg h`).

#### 2. Exact-Equality Boundary `= √((k - 1) n)` in Guruswami--Sudan (`\label{lem:close-enough-polynomials-are-roots-GS}`, lines 524, 542, 554, 693, 723, 729)

- **Compiled source**: `deterministicGS.tex`, Section 1 (`\label{thm:intro-main}`, line 174) specifies agreement *"greater than $\sqrt{(k-1)n}$"*, and Section 5 (lines 561, 566) defines `L` using *"more than $\sqrt{(k-1)n}$"*; however, lines 524, 542, 554, and 693/723/729 state non-strict *"at least $\sqrt{(k-1)n}$"*.
- **Discrepancy**: At exact equality `agree(f, w) = √((k - 1) n)`, both root containment and zero-locus extraction can fail:
  1. For `Q` of `(1, k - 1)`-weighted degree `D = m · √((k - 1) n)` vanishing with multiplicity `m` at every point of `w`, `Q(X, f(X))` has degree `≤ m · √((k - 1) n)` and need not vanish identically when `f` has `m · √((k - 1) n)` roots counted with multiplicity.
  2. When `k = 1`, `√((k - 1) n) = 0`, so every constant polynomial `Y - c` satisfies non-strict agreement `≥ 0`, including factors that never vanish on any received point `(α_j, β_j)` and thus cannot be recovered from the zero locus of a stable polynomial `g`.
- **Counterexample witnesses (`Errata.lean`)**:
  1. `errata_gs_root_containment_boundary_counterexample` over `ZMod 5` (`k = 2`, `n = 4`, `√((k - 1) n) = 2`): for every `m ≥ 1`, `Q = Y ^ m * (Y - 1) ^ m` has `deg_Y Q = 2 m ≥ 1`, `weightedDeg 1 1 Q = 2 m = m * √((k - 1) n)`, and `VanishesWithMult Q (α j) (β j) m` at all four points `(0,0), (1,0), (2,1), (3,1)`, while `f = 3 X ∈ degreeLT (ZMod 5) 2` has exact agreement `2 = √((k - 1) n)`, yet `Q.eval f ≠ 0` and `(Y - C f) ∤ Q`.
  2. `errata_det_gs_extraction_boundary_counterexample` over `ZMod 5` (`k = 1`, `n = 2`, `√((k - 1) n) = 0`): for `w = ![(0, 0), (1, 0)]`, `g = (Y - 1)(Y - 2)(Y - 3)(Y - 4)` is primitive, non-useless, and word-stable on `w`, divisible by distinct degree-`0` factors `Y - 1` and `Y - 2` of agreement `0 = √((1 - 1) · 2)`, yet `{j | g(w_j) = 0} = ∅`.
- **Repair proved**: `Interpolation.lean` (`gsMult`, `gsDeg`, `eval_eq_zero_and_Y_sub_C_dvd_of_gs`), `GSRefinement.lean`, and `GuruswamiSudan.lean` (`detGSFactorProg`, `detGSFactorProg_spec`, `detGSDecodeProg`, `detGSDecodeProg_spec`) use the strict agreement threshold `(((k : ℝ) - 1) * (n : ℝ)).sqrt < (wordAgreement w f : ℝ)` (matching `\label{thm:intro-main}`).

#### 3. Hensel Round Count and Nonzero Constraint in `\label{clm:nontrivial-gcd}` / `\label{algo:split}` (lines 1007, 1022, 1061, 1068–1075, 1111)

- **Compiled source**: `deterministicGS.tex`, Section 6.2:
  - Lines 1007 and 1061 choose `t := 2 ⌈log₂(deg_Y P)⌉ + 1` Hensel lifting rounds.
  - Line 1022 and lines 1068–1075 (`\label{algo:split}`, Step 3) omit the nonzero constraint `(U, V) ≠ (0, 0)` / `V ≠ 0` (and `(E, F) ≠ (0, 0)` / `F ≠ 0`).
- **Discrepancies**:
  1. Because `t = 2 ⌈log₂(deg_Y P)⌉ + 1` ignores `deg_X P`, `2 ^ t` can be strictly smaller than the resultant degree bound `deg Res_Y(P, V) ≤ (deg_Y V)(deg_X P) + (deg_Y P)(deg_X V) ≤ (2 deg_Y P - 1) deg_X P` (line 1111 states `deg Γ ≤ 2 deg_X(P)^2` and `2^t > deg Γ` without comparing `2^t` to `deg_X P`). Consequently, spurious nonzero solutions `(U, V)` modulo `(X - α)^{2^t}` can exist even when `gcd(P, V) = 1`.
  2. Without `V ≠ 0` (or `(U, V) ≠ (0, 0)`), the trivial zero solution `(U, V) = (0, 0)` always satisfies the homogeneous congruence and degree bounds, yielding `gcd(P, 0) = P` instead of a proper factor of smaller `Y`-degree.
- **Counterexample witness (`Errata.lean`)**: `errata_split_hensel_rounds_counterexample` over `ZMod 3` constructs `P = Y * (Y - 1) - bivarX ^ 10` (primitive, `deg_Y P = 2`, `deg_X P = 10`, `2 ⌈log₂ 2⌉ + 1 = 3` so `2 ^ 3 = 8`), lifts `g_t = Y`, `h_t = Y - 1` modulo `⟨X⟩^8`, and nonzero `U = 1`, `V = Y - 1` satisfying `U * h_t ≡ V mod ⟨X⟩^8` and all stated degree bounds, yet `gcd(P, V)` has `Y`-degree `0` both in `(RatFunc (ZMod 3))[Y]` and across all common divisors in `(ZMod 3)[X][Y]`.
- **Repair proved**: `SplitClaims.lean` defines `splitRounds P := max 1 (Nat.clog 2 (2 * P.natDegree * degX P + 2))`, ensuring `(2 * P.natDegree - 1) * degX P < 2 ^ splitRounds P` while remaining `O((totDeg P + 1)^2)`, and includes `V ≠ 0` (and `F_poly ≠ 0`) in `IsSplitSysUSol` and `IsSplitSysESol` (matched by `SplitSysProg.lean`'s homogeneous kernel search).

---

### Scope Strengthening: Unconditional Small-Characteristic Sudan Decoding (`Section 3.3`, lines 397–398; `\label{thm:sudan-technical}`, line 417)

- **Context in compiled source**: Section 3.3 (`deterministicGS.tex`, lines 397–398) explicitly adopts the convenience assumption that `char F ≥ poly(n)`, noting that for smaller characteristic one can instead invoke Shoup's deterministic factorization algorithm. Under that large-characteristic assumption, Case II of `\label{thm:sudan-technical}` (line 501) validly deduces `Q^{(0,1)} ≠ 0` from `deg_Y(Q) > 1`.
- **Strengthening proved**: Rather than assuming large characteristic or appealing to Shoup's algorithm, the formalization proves `\label{thm:sudan-technical}` (`detSudanFactorProg`) and `\label{thm:intro-sudan}` (`detSudanDecodeProg`) unconditionally for every finite field `F` of arbitrary characteristic (`Sudan.lean`). Over small-characteristic fields (`char F ≤ deg_Y Q`), `Q^{(0,1)}` can vanish identically even when `deg_Y Q > 1` (witnessed by `sudan_small_char_inseparable_derivative_witness` in `Errata.lean` over `GaloisField 2 4`), so `detSudanFactorProg` detects `Q^{(0,1)} = 0` and invokes `insepReduceProg` (`SudanHelpers.lean`) to extract the Frobenius `p`-th root slice in `Y`, preserving `(1, k - 1)`-weighted degree while strictly lowering `deg_Y`.

---

### Minor Statement & Proof Notes

1. **Missing `deg_Y R ≥ 1` on `\label{obs:uselss}` (`deterministicGS.tex`, line 594 vs. line 602)**: Line 594 states that a useless bivariate `g` *"is not divisible [by] any bivariate polynomial that is monic in $Y$"* (which fails for `R = 1` since `1` is monic of `Y`-degree `0`), whereas the proof on line 602 explicitly supplies `deg_Y R ≥ 1`. `not_dvd_of_monic_of_isUselessAt` (`LocalSplit.lean`) includes `1 ≤ R.natDegree`, which holds automatically for `R = Y - C f` (`not_Y_sub_C_dvd_of_isUseless`).
2. **Notation in `\label{lem:hensel-degree-bounds}` (`deterministicGS.tex`, lines 915, 920, 958)**: Lines 915 and 920 write `deg(u_i) ≤ (d + D) 10^i` and `(1 + u_j)^{-1}` while the proof on line 958 writes `(d + D) 10^{i+1}` and `(1 - u_j)^{-1}`. `Polynomial.Bivariate.exists_henselQuadIter_unit_factors` (`PaperLib/Algebra/Polynomial/HenselLift.lean`) proves the clean bounded-degree unit-equivalence with `totDeg u_i ≤ (d + D) * 10 ^ (i + 1)` and explicit right-multiplier sequence `M i` satisfying `(∏ j ∈ range i, (1 + u j)) * M i - 1 ∈ bivarXIdeal α (2 ^ i)`.
3. **Parameter `D̂` in `\label{algo:split}` (`deterministicGS.tex`, line 1061)**: Line 1061 writes `D̂ ← 2 deg(P) · 10^{3 log deg(P)}` (which matches `(d + D) · 10^{t}` when `log` is base `2` and `t = 2 ⌈log₂ deg_Y P⌉ + 1 ≤ 3 log₂ deg P`). To accommodate the corrected round bound `splitRounds P` (`2 ^ splitRounds P ≤ 8 (totDeg P + 1)^2`), `splitDegBound P := 7 * (totDeg P + 1) * 50 ^ splitRounds P` (`SplitClaims.lean`) gives an explicit polynomial bound `≤ 1835008 * (totDeg P + 1) ^ 13`.
