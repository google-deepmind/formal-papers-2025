# Computing the Unitary Best Approximant to the Exponential Function (`arXiv:2504.10062`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tobias Jawecki, *"Computing the unitary best approximant to the exponential function"* (`arXiv:2504.10062`).

## Formalization Notes

The notes below record the mathematical statement discrepancies found in the compiled source `manuscript.tex` (`arXiv:2504.10062`) during formalization, together with their compiling counterexamples in [`Errata.lean`](Papers/arxiv_2504_10062/Errata.lean) and their adjusted formulations in [`Basic.lean`](Papers/arxiv_2504_10062/Basic.lean) and [`BrasilNodes.lean`](Papers/arxiv_2504_10062/BrasilNodes.lean), all proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Local extrema of the signed phase error (`prop:aprxandphaseerr`, Line 250)

* **Source claim (`manuscript.tex`, Line 250)**:
  > *"In particular, the approximation error of a unitary rational function attains local maxima at points of local extrema of its phase error."*
* **Note**: For `r ∈ 𝒰_n` with `‖r - exp(ω·)‖ < 2` and smooth phase `g(x)` (`|g(x) - ω x| < π`), the pointwise equivalence
  `|r₁(ix₁) - e^{iωx₁}| < |r₂(ix₂) - e^{iωx₂}| ↔ |g₁(x₁) - ωx₁| < |g₂(x₂) - ωx₂|`
  shows that local maxima of the approximation error correspond to local maxima of the **absolute** phase error `|g(x) - ω x|`, not arbitrary local extrema of the signed phase error `g(x) - ω x`. Whenever `g(x) - ω x` attains a strictly positive local minimum (or a strictly negative local maximum), `|g(x) - ω x|` and `|r(ix) - e^{iωx}|` attain a local **minimum** instead of a local maximum.
* **Compiling counterexample**: [`prop_aprxandphaseerr_localMax_counterexample`](Papers/arxiv_2504_10062/Errata.lean) constructs the non-degenerate degree-`1` unitary rational function
  `r(z) = e^i · (z + 1/2) / (1/2 - z) ∈ 𝒰_1` at `ω = 2 ∈ (0, 2π)` and interior point `x₀ = -1/2 ∈ (-1, 1)`. On `[-1, 1]`, the signed phase error `g(x) - 2 x = 1 + 2 arctan(2 x) - 2 x` stays strictly in `[2 - π/2, π/2] ⊂ (0, π)` (so `‖r - exp(2·)‖ < 2`), attains a strict positive local minimum at `x₀ = -1/2`, and causes `‖r(ix) - exp(i·2x)‖` to attain a strict local minimum (`IsLocalMin`) and **not** a local maximum (`¬ IsLocalMax`) at `x₀`.
* **Formalization**: [`prop_aprxandphaseerr_localMaxOn`](Papers/arxiv_2504_10062/Basic.lean) and [`prop_aprxandphaseerr_localMax`](Papers/arxiv_2504_10062/Basic.lean) establish the exact equivalence between local maxima of `x ↦ ‖r(ix) - exp(iωx)‖` and local maxima of the **absolute** phase error `x ↦ |phaseFun r x - ω * x|`.

### 2. Omitted affine rescaling in Algorithm 2 (`alg:BRASIL`, Line 6 / Line 734)

* **Source pseudocode (`manuscript.tex`, Line 734)**:
  `x_j ← ∑_{k=1}^j ℓ_k / ∑_{m=1}^{2n+2} ℓ_m,   j = 1, ..., 2n + 1.`
* **Note**: Because each rescaled subinterval length `ℓ_k = (1 - σ)^{γ_k} (x_k - x_{k-1})` is strictly positive (for `σ_max < 1`), the cumulative ratio in Line 734 always maps every node `x_j` into `(0, 1)` rather than `(-1, 1)`. In particular, this disagrees with Line 717 (*"ensures that the interpolation nodes remain in the interval `(-1, 1)`"*) and Subsection `subsec:brib:sym` (Line 686, preservation of mirror symmetry around zero, `x_{n+1} = 0` and `x_j = -x_{2n+2-j}`).
* **Compiling counterexamples**:
  * [`brasilStepUnrescaled_mem_Ioo_zero_one`](Papers/arxiv_2504_10062/Errata.lean) proves for every degree `n : ℕ` and strictly increasing `x` in `(-1, 1)` (with `σ_max < 1`) that `brasilStepUnrescaled n x ε σ_max κ j ∈ Set.Ioo 0 1`.
  * [`brasilStepUnrescaled_not_mirrored`](Papers/arxiv_2504_10062/Errata.lean) proves for every `n : ℕ` that `brasilStepUnrescaled` cannot satisfy mirror symmetry around zero (`Fin.rev j ↦ -u j`), as the midpoint `j = n` is strictly positive.
  * [`alg_BRASIL_unrescaled_counterexample`](Papers/arxiv_2504_10062/Errata.lean) exhibits the concrete `n = 1` mirrored witness `x = ![-1/2, 0, 1/2]`, `ε = ![1, 1/2, 1/2, 1]` (with strictly positive `ε̄ = 3/4` and `γ̄ = 1/4`), `σ_max = 1/2`, `κ = 2.2`, showing `brasilStepUnrescaled` maps `x` into `(0, 1)` with midpoint `1/2 ≠ 0`, whereas `brasilStep` preserves `(-1, 1)`, strict monotonicity, and mirror symmetry.
* **Formalization**: [`brasilStep`](Papers/arxiv_2504_10062/BrasilNodes.lean) applies the missing affine rescaling `-1 + 2 * (∑_{k=0}^j ℓ_k / ∑_{m=0}^{2n+1} ℓ_m)` from `[0, 1]` onto `[-1, 1]` (with explicit zero-denominator guards at `n · ε̄ = 0` and `γ̄ = 0`), verified by [`brasilStep_mem_Ioo`](Papers/arxiv_2504_10062/BrasilNodes.lean), [`brasilStep_strictMono`](Papers/arxiv_2504_10062/BrasilNodes.lean), [`brasilStep_eq_self_of_const_eps`](Papers/arxiv_2504_10062/BrasilNodes.lean), and [`brasilStep_sym`](Papers/arxiv_2504_10062/BrasilNodes.lean).

## Source & Attribution

- **Title**: *Computing the unitary best approximant to the exponential function*
- **Author(s)**: Tobias Jawecki
- **Copyright**: Copyright © 2025 Tobias Jawecki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.10062 (`arXiv:2504.10062v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2504_10062/` live strictly inside `namespace Papers.arxiv_2504_10062`, built on the canonical imaginary-axis unitary rational carrier (`RatFunc.IsImagUnitary`, `RatFunc.unitaryRatSet`) and canonical best-approximant selector (`RatFunc.unitaryBestApproximant`) from `PaperLib.NumericalAnalysis.Approximation.UnitaryRational.*`.

Every formalized mathematical theorem, lemma, proposition, corollary, remark, frequency estimate equivalence, and algorithmic property in Sections 1–4 (and the asymptotic/empirical switching rule in Section 5) is proved with zero `sorry`s strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), using no external custom axioms and no open-conjecture hypotheses.

* **Out of scope for theorem proving**: Section 5 empirical experiments, plots (Figures 1–7), floating-point behavior discussions, and experimental reference tables (Tables 2–3), as well as the external `ω → 0` Padé-asymptotic expansion cited from `[JS23u, Section 8]` (Section 3.2 formalizes the definitions of `asympErrorEstimate`, `omegaAsymp`, and `omegaAsympOverflowSafe` and proves their exact equivalence and inverse identity).
* **Repaired source discrepancies**: Two minor mathematical discrepancies in `manuscript.tex` are amended in the main theorems and refuted with compiling counterexamples in `Errata.lean` and `## Formalization Notes`.

## Module Map

| File | Sections / Content |
|:--- |:--- |
| [`../arxiv-2504.10062.lean`](Papers/arxiv_2504_10062/) | Root export module for `Papers.arxiv_2504_10062` |
| [`Basic.lean`](Papers/arxiv_2504_10062/Basic.lean) | Sec. 1–2: unitary best approximant, `rmk:approxww`, phase error (`eq:phaseerrangle`), `prop:convergence`, `prop:aprxandphaseerr` |
| [`ErrorSandwich.lean`](Papers/arxiv_2504_10062/ErrorSandwich.lean) | Sec. 2.1–2.2: `prop:ValleePoussin`, interpolatory setting, `prop:symmetry`, `uniformityError`, `cor:errsandwich` |
| [`Estimates.lean`](Papers/arxiv_2504_10062/Estimates.lean) | Sec. 3 & 5 (`L817`): frequency monotonicity/continuity/cutoff/transfer, `ω_e` (Table 1 & `(3.3)`), `ω_a` (`(3.4a)`–`(3.4b)`), `omegaSuggested` |
| [`BrasilNodes.lean`](Papers/arxiv_2504_10062/BrasilNodes.lean) | Sec. 4.1.1–4.1.5: Algorithm 1 stopping soundness, initial nodes `(4.1)`, repaired Algorithm 2 (`alg:BRASIL`) node step |
| [`Maehly.lean`](Papers/arxiv_2504_10062/Maehly.lean) | Sec. 4.1.5–4.2: Maehly system (`(4.4)`–`(4.5)`), Dunham–Schechter formula (`(4.7)`–`(4.8)`), hybrid rule, AAA-Lawson sandwich |
| [`Errata.lean`](Papers/arxiv_2504_10062/Errata.lean) | Compiling counterexamples & repairs for `prop:aprxandphaseerr` (Line 250) and `alg:BRASIL` Line 6 (Line 734) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2504_10062'
```
