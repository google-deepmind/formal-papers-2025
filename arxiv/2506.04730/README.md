# $J$-Class Weighted Translations on Locally Compact Groups

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"$J$-class weighted translations on locally compact groups"*
(`arXiv:2506.04730v2`, compiled source `jvectoronLCG-77-arxiv.tex`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s.

## Formalization Notes

The notes below document mathematical conventions and proof details for A. R. Imanzadeh Fard,
M. R. Azimi, and I. Akbarbaglu, *"$J$-class weighted translations on locally compact groups"*,
`arXiv:2506.04730v2` (`jvectoronLCG-77-arxiv.tex`).

### 1. Weight Boundedness ($\omega \in L^\infty(G, \mu)$) and Historical Context

- **Compiled location**: Section 1 (`jvectoronLCG-77-arxiv.tex:131-143`).
- **Note**: In `arXiv:2506.04730v2`, Section 1 defines a weight as a Borel measurable function
  $\omega : G \to (0, \infty)$ with $\omega \in L^\infty(G)$ when constructing the weighted
  translation operator $T_{a,\omega} : L^p(G) \to L^p(G)$ ($1 \le p < \infty$) by
  $(T_{a,\omega} f)(x) = \omega(x) f(x a^{-1})$. In Lean (`weightedTranslation` in
  `WeightedTranslation.lean`), this is encoded directly via `hω_meas : Measurable ω`,
  `hω_pos : ∀ x, 0 < ω x`, and `hω_bdd : MemLp ω ∞ μ`.
- **Historical context (initial draft Example 2.7, removed in `arXiv:2506.04730v2`)**: An earlier
  draft of the manuscript omitted $\omega \in L^\infty(G)$ in Section 1 and included an Example 2.7
  on $G = (\mathbb{R}^+, \times)$ with right Haar measure $dx / x$, $a = 1/2$, and
  $\omega(x) = \exp(x)$. Because $\exp$ is unbounded above, $T_{1/2, \exp}$ does not map
  $L^p(\mathbb{R}^+, dx / x)$ into itself (as witnessed by
  $f(x) = \exp(-x / 2) \mathbf{1}_{(1, \infty)}(x)$). Although `arXiv:2506.04730v2` removed that
  example, `Papers/arxiv_2506_04730/Examples.lean` retains both the formalized counterexample
  `Papers.arxiv_2506_04730.example27_unbounded_exp_not_memLp` and the bounded-weight
  realization `Papers.arxiv_2506_04730.example27Repaired_extendedLimitSet_zero_eq_univ_and_not_isHypercyclic`
  with $\omega(x) = 1 + x / (1 + x)$ as historical context.

### 2. Definition of $J$-Class and Proof Notes for Theorems 2.1 and 2.4

- **Theorem 2.1 (`jvectoronLCG-77-arxiv.tex:194-196, 254-270`)**: In Section 1
  (`jvectoronLCG-77-arxiv.tex:194-196`), the prose defines $T$ to be $J$-class whenever
  $J_T(x) = X$ for some $x \in X$, whereas Costakis–Manoussos and the proof of Theorem 2.1
  (`jvectoronLCG-77-arxiv.tex:268-270`, as well as Section 2 at `jvectoronLCG-77-arxiv.tex:241-243`)
  pick a nonzero $J$-vector $f \ne 0$, while treating $J_{T_{a,\omega}}(0) = L^p(G)$ separately in
  Theorems 2.4 and 2.6. In `AperiodicCriteria.lean`,
  `Papers.arxiv_2506_04730.isJClass_weightedTranslation_necessity` formalizes Theorem 2.1 for
  `PaperLib.Dynamics.IsJClass` ($\exists f \ne 0, J_T(f) = L^p(G)$), and
  `Papers.arxiv_2506_04730.isJVector_weightedTranslation_necessity` and
  `Papers.arxiv_2506_04730.exists_isJVector_weightedTranslation_necessity` additionally establish
  the same exhaustion conclusion for any $J$-vector (including $f = 0$, matching the literal
  Section 1 phrasing by handling $f = 0$ via `step_of_isJVector_zero` and $f \ne 0$ via
  `step_of_isJVector_ne_zero`).
- **Theorem 2.4 and Corollary 2.5 (`jvectoronLCG-77-arxiv.tex:435-448, 550-565`)**: Theorem 2.4
  assumes $\omega$ is continuous and $1/\omega \in L^\infty(G)$ so that the global inverse-shift
  operator $S_{a,\omega}(h)(x) = h(xa)/\omega(xa)$ is bounded on $L^p(G)$ in the reverse
  implication $\text{(ii)} \Rightarrow \text{(i)}$, and Corollary 2.5 inherits those standing
  hypotheses. Both `Papers.arxiv_2506_04730.extendedLimitSet_zero_eq_univ_iff_of_isOfFinOrder` and
  `Papers.arxiv_2506_04730.zero_mem_interior_extendedLimitSet_zero_iff_of_isOfFinOrder`
  (`TorsionCriteria.lean`) take the explicit `MemLp (fun x ↦ (ω x)⁻¹) ∞ μ` hypothesis 1:1 with
  the manuscript; internally, the reverse-implication proof constructs the approximating vectors
  directly on the compact subset $E \subseteq F$ where $\omega_\gamma(x)^q \ge 2$ almost everywhere
  without requiring the global lower bound on $\omega$.

## Source & Attribution

- **Title**: *$J$-class weighted translations on locally compact groups*
- **Author(s)**: A. R. Imanzadeh Fard, M. R. Azimi, I. Akbarbaglu
- **Copyright**: Copyright © 2025 A. R. Imanzadeh Fard, M. R. Azimi, I. Akbarbaglu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.04730 (`arXiv:2506.04730v2`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, theorems, corollaries, remarks, examples, and figure-based
constructions in Sections 1–3 of `arXiv:2506.04730v2`:

1. **General $J$-sets and $J$-class operators**: point limit sets $L_T(x)$, extended limit sets
   $J_T(x)$, $J$-vectors ($J_T(x) = X$), and $J$-class continuous linear operators on topological
   modules and normed spaces, including neighborhood characterizations on first-countable spaces,
   closedness, forward $T$-invariance, the implication from hypercyclicity to $J$-class, and the
   collapse $J_T(x) = L_T(x)$ for power-bounded operators.
2. **Weighted translations on $L^p(G, \lambda)$ ($1 \le p < \infty$)**: elements passing through
   compact subsets, forward and inverse backward weight products $\omega_m(x)$ and
   $\tilde{\omega}_m(x)$, the bounded linear weighted translation operator
   $T_{a,\omega} f(x) = \omega(x) f(x a^{-1})$ on $L^p(G, \lambda)$ for $\omega \in L^\infty(G, \lambda)$,
   iterate formulas, right-Haar inner regularity, and compactly supported simple-function density
   in $L^p(G, \lambda)$.
3. **Necessary and sufficient $J$-class criteria**:
   - Necessary exhaustion condition when $a$ passes through compact subsets (Theorem 2.1) and
     forward weight decay on level sets of nonzero $J$-vectors (Remark 2.2).
   - Sufficient condition for $\chi_K$ to be a $J$-vector and $T_{a,\omega}$ to be $J$-class
     (Theorem 2.3).
   - Equivalent criteria for $J_{T_{a,\omega}}(0) = L^p(G)$ and $0 \in J_{T_{a,\omega}}(0)^\circ$
     for torsion elements (Theorem 2.4 and Corollary 2.5) and for elements passing through compact
     subsets (Theorem 2.6 and Theorem 2.8).
4. **Concrete realizations**:
   - Example 2.9 on $(\mathbb{R}, +)$ with piecewise weight $w$, showing
     $J_{T_{a,w}}(0) = L^p(\mathbb{R})$ while $T_{a,w}$ is not hypercyclic.
   - Example 2.10 and Figure 1 (`a.pdf`) on $(\mathbb{R}, +)$, proving that
     $\chi_{[0, 1/4]}$ is a nonzero $J$-vector for the $2$-periodic sawtooth weighted translation
     $T_{2,\omega}$ while $T_{2,\omega}$ is not hypercyclic.
   - Non-separable realization on $\mathrm{Multiplicative}\,(\mathbb{R} \to_0 \mathbb{Z})$
     (Remark 2.7 and Section 3) and finite-order realization on $\mathbb{Z}/2\mathbb{Z}$
     (Section 3).
   - Historical initial-draft Example 2.7 counterexample on $(\mathbb{R}^+, \times)$ with Haar
     measure $dx / x$ (showing $\omega(x) = \exp(x)$ does not preserve $L^p(\mathbb{R}^+, dx / x)$)
     and bounded-weight realization with $\omega(x) = 1 + x / (1 + x)$ (see
     `## Formalization Notes`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `PaperLib.Dynamics.LinearDynamics.Chaos.JClass` | General $L_T(x)$, $J_T(x)$, `Dynamics.IsJVector`, `Dynamics.IsJClass`, neighborhood characterizations, closedness, invariance, hypercyclicity vs. power-boundedness |
| `PaperLib.MeasureTheory.Group.WeightedTranslation` | Upstream weighted right-translation operator `MeasureTheory.weightedTranslationLp` and cocycle products `MeasureTheory.forwardWeightProd`, `MeasureTheory.backwardWeightProd` |
| `Papers.arxiv_2506_04730.WeightedTranslation` | `PassesThroughCompacts`, `forwardWeightProd`, `invBackwardWeightProd`, `weightedTranslation`, iterate formulas, right-Haar inner regularity, compact simple-function density |
| `Papers.arxiv_2506_04730.AperiodicCriteria` | Theorem 2.1 (`isJClass_weightedTranslation_necessity`, `isJVector_weightedTranslation_necessity`, `exists_isJVector_weightedTranslation_necessity`) and Remark 2.2 (`forwardWeightProd_essSup_tendsto_zero_of_isJVector`) |
| `Papers.arxiv_2506_04730.AperiodicSufficiency` | Theorem 2.3 (`isJVector_indicator_of_weight_conditions`, `isJClass_of_weight_conditions`), Theorem 2.6 (`extendedLimitSet_zero_eq_univ_iff_of_passesThroughCompacts`), Theorem 2.8 (`zero_mem_interior_extendedLimitSet_zero_iff`) |
| `Papers.arxiv_2506_04730.TorsionCriteria` | Theorem 2.4 (`extendedLimitSet_zero_eq_univ_iff_of_isOfFinOrder`) and Corollary 2.5 (`zero_mem_interior_extendedLimitSet_zero_iff_of_isOfFinOrder`) |
| `Papers.arxiv_2506_04730.Examples` | Example 2.9, historical initial-draft Example 2.7 counterexample & bounded repair, non-separable $L^p$ realization (Remark 2.7), and $\mathbb{Z}/2\mathbb{Z}$ torsion realization (Section 3) |
| `Papers.arxiv_2506_04730.ExamplesSawtooth` | Example 2.10 and Figure 1 (`sawtoothWeight`, `example28_isJVector_indicator`, `example28_not_isHypercyclic`) |
