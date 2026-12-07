# The $\pi$-Property of a Banach Space Along a Filter (`arXiv:2508.21242v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tomasz Kania and Jarosław Swaczyna, *"The $\pi$-property of a Banach space along a filter"* (`arXiv:2508.21242v1`, `Filter_pi_bases.tex`).

## Formalization Notes

The notes below record minor statement discrepancies identified in the compiled LaTeX source (`Filter_pi_bases.tex`, `arXiv:2508.21242v1`) during Lean 4 formalization, together with compiling counterexamples on genuine carriers and the corresponding repairs in `Papers/arxiv_2508_21242/`.

---

### 1. Strict Norm Inequalities in Degenerate Zero-Dimensional Cases (Lemma 2.4 and Corollary 2.5)

- **Compiled location**: `Filter_pi_bases.tex`, Lemma 2.4 (`\label{L:pert}`, lines 279–285) and Corollary 2.5 (`\label{C:O poprawie operatorow}`, lines 287–294).
- **Source statement**:
  - In Lemma 2.4, for a finite-dimensional subspace $F \subseteq X$ with $k = \dim F \le \dim E = n$ and $\|T|_F - I_F\| < \varepsilon < 1$ satisfying $\varepsilon \cdot k / (1 - \varepsilon) < 1$, conclusions (i) and (ii) assert strict inequalities $\|S - T\| < \varepsilon \cdot k \cdot \|T\| / (1 - \varepsilon)$ and $\|S|_{T[X]} - I_{T[X]}\| < \varepsilon \cdot k / (1 - \varepsilon)$.
  - In Corollary 2.5, for a finite-rank projection $P \colon X \to X$ and $\varepsilon \in (0, 1)$, the third bullet asserts $\|P'|_{\operatorname{im} P} - I_{\operatorname{im} P}\| < \varepsilon \cdot \dim \operatorname{im} P / (1 - \varepsilon)$.
- **Note**: When $F = \{0\}$ in Lemma 2.4 ($k = \dim F = 0$) or $P = 0$ in Corollary 2.5 ($\dim \operatorname{im} P = 0$), all standing hypotheses hold for any $\varepsilon \in (0, 1)$, yet the right-hand sides evaluate to $0$. Because operator norms are always non-negative (`≥ 0`), strict inequality `< 0` cannot hold.
- **Repair in formalization**: In `Papers/arxiv_2508_21242/Perturbation.lean`, `exists_perturbation_clm` and `IsFiniteRankProjection.exists_approx_range_le_span` state non-strict `≤` upper bounds in full generality and provide the strict `<` upper bounds under `Nontrivial F` (respectively `P ≠ 0`), with `exists_perturbation_clm_strict` packaging the `[Nontrivial F]` case.
- **Compiling counterexample (`X = ℝ`, `E = ⊤`, `F = ⊥`, `T = id`, `ε = 1 / 2`)**:

```lean
import Papers.arxiv_2508_21242

example :
    let E : Submodule ℝ ℝ := ⊤
    let F : Submodule ℝ ℝ := ⊥
    let T : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let ε : ℝ := 1 / 2
    LinearMap.range (T : ℝ →ₗ[ℝ] ℝ) = E ∧
    ‖T.comp F.subtypeL - F.subtypeL‖ < ε ∧ ε < 1 ∧
    ε * (Module.finrank ℝ F : ℝ) / (1 - ε) < 1 ∧
    ∀ S : ℝ →L[ℝ] ℝ,
      ¬ (‖S - T‖ < ε * (Module.finrank ℝ F : ℝ) * ‖T‖ / (1 - ε)) ∧
      ¬ (‖S.comp E.subtypeL - E.subtypeL‖ <
        ε * (Module.finrank ℝ F : ℝ) / (1 - ε)) := by
  refine ⟨?_, ?_, by norm_num, ?_, fun S ↦ ?_⟩
  · ext x; simp
  · have h0 : (ContinuousLinearMap.id ℝ ℝ).comp (⊥ : Submodule ℝ ℝ).subtypeL -
        (⊥ : Submodule ℝ ℝ).subtypeL = 0 := by
      ext ⟨x, hx⟩; simp [(Submodule.mem_bot ℝ).mp hx]
    rw [h0, norm_zero]; norm_num
  · simp
  · simp only [finrank_bot, Nat.cast_zero, mul_zero, zero_mul, zero_div,
      not_lt_of_ge (norm_nonneg _), not_false_eq_true, and_self]
```

---

### 2. Subspace Membership Guard and Proper Free Analytic Filter Coding (Proofs of Theorems A and C)

- **Compiled location**: `Filter_pi_bases.tex`, Proof of Theorem A (`\label{Th:A}`, lines 599, 607, 629) and Proof of Theorem C (`\label{Th:C}`, lines 687–705 and line 729).
- **Source statements**:
  1. On line 599, the proof states that if $(X, (\lambda_n), \sigma, x, A) \in \mathbb{W}_r$, then $x \in X$. For a single fixed $r \in \mathbb{N}$ (or when $A = \emptyset$), membership in $\mathbb{W}_r$ only bounds $\operatorname{dist}(x, X)$ by $\frac{1}{12 r \lambda_n}$ for $n \in A$ and does not imply $x \in X$; membership $x \in X$ follows only after taking the intersection over all $r \ge 1$ using properness of $\mathcal{F}$ ($\emptyset \notin \mathcal{F}$).
  2. On lines 687–705, the proof of Theorem C defines $\mathbb{AF} = \mathbb{SUP} \cap \mathbb{INT}$ (closedness of $\Pi_{\{0,1\}^{\mathbb{N}}}[D]$ under supersets and binary intersections) and states that $\mathcal{F} \subseteq \{0,1\}^{\mathbb{N}}$ is an analytic filter if and only if $\mathcal{F} = \Pi_{\{0,1\}^{\mathbb{N}}}[D]$ for some $D \in \mathbb{AF}$. Under the standing convention on line 132 that all filters contain the Fréchet filter (and are proper, i.e. $\emptyset \notin \mathcal{F}$), $\mathbb{SUP} \cap \mathbb{INT}$ alone admits $D = \{0,1\}^{\mathbb{N}} \times \mathbb{N}^{\mathbb{N}}$ (whose projection is the improper power-set filter containing $\emptyset$, which would trivially witness $\mathbb{U}_r$ for every $X \in \mathsf{SB}$ via $A = \emptyset$) as well as $D = \emptyset$ and $D = \{\mathbb{N}\} \times \mathbb{N}^{\mathbb{N}}$ (whose projections do not contain the Fréchet filter).
- **Repair in formalization**:
  - `Papers/arxiv_2508_21242/TheoremA.lean` (`ballDenseGuardSet`) and `Papers/arxiv_2508_21242/TheoremC.lean` (`guardSet`) explicitly enforce $x \in X \cap B_{C(\Delta)}$ via a Borel density condition.
  - `Papers/arxiv_2508_21242/TheoremC.lean` (`analyticFreeFilterCodeSet`) conjoins $\forall b, (\emptyset, b) \notin D$ and $\forall m, \exists b, ([m, \infty), b) \in D$ to $\mathbb{INT} \cap \mathbb{SUP}$, preserving the $\boldsymbol{\Pi}^1_2$ complexity of $\mathbb{AF}$ and the $\boldsymbol{\Sigma}^1_3$ complexity of $\mathsf{SB}_{\mathrm{Filter}\text{-}\pi}$.
- **Compiling counterexample (`D_univ = ⊤ : CodeSpace` satisfies superset and intersection closure without belonging to `analyticFreeFilterCodeSet`)**:

```lean
import Papers.arxiv_2508_21242

example :
    let D_univ : Papers.arxiv_2508_21242.CodeSpace := ⊤
    (∀ (a₁ a₂ : ℕ → Bool) (b₁ b₂ : ℕ → ℕ),
      (a₁, b₁) ∈ (D_univ : Set ((ℕ → Bool) × (ℕ → ℕ))) →
      (a₂, b₂) ∈ (D_univ : Set ((ℕ → Bool) × (ℕ → ℕ))) →
      ∃ b₃ : ℕ → ℕ,
        ((fun n ↦ a₁ n && a₂ n), b₃) ∈ (D_univ : Set ((ℕ → Bool) × (ℕ → ℕ)))) ∧
    (∀ (a₁ a : ℕ → Bool) (b₁ : ℕ → ℕ),
      (a₁, b₁) ∈ (D_univ : Set ((ℕ → Bool) × (ℕ → ℕ))) →
      (∀ n : ℕ, a₁ n = true → a n = true) →
      ∃ b₂ : ℕ → ℕ, (a, b₂) ∈ (D_univ : Set ((ℕ → Bool) × (ℕ → ℕ)))) ∧
    D_univ ∉ Papers.arxiv_2508_21242.analyticFreeFilterCodeSet := by
  refine ⟨fun _ _ _ _ _ _ ↦ ⟨fun _ ↦ 0, trivial⟩,
    fun _ _ _ _ _ ↦ ⟨fun _ ↦ 0, trivial⟩, fun h ↦ ?_⟩
  exact (Papers.arxiv_2508_21242.mem_analyticFreeFilterCodeSet_iff.mp h).2.2.1
    (fun _ ↦ 0) trivial
```

## Source & Attribution

- **Title**: *The $\pi$-property of a Banach space along a filter*
- **Author(s)**: Tomasz Kania, Jarosław Swaczyna
- **Copyright**: Copyright © 2025 Tomasz Kania, Jarosław Swaczyna (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.21242 (`arXiv:2508.21242v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, preliminary results, and main theorems of `arXiv:2508.21242v1` (`Filter_pi_bases.tex`) over arbitrary real or complex scalar fields (`[RCLike 𝕜]`, and `[NontriviallyNormedField 𝕜] [SeparableSpace 𝕜]` where applicable) and arbitrary admissible Polish topologies on the Effros–Borel space $\mathsf{SB} = \mathrm{ClosedSubmodule}\;\mathbb{K}\;C(\mathbb{N} \to \mathrm{Bool}, \mathbb{K})$, proved entirely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s or additional axioms:

- **Section 1 (Definition 1.1 & Paradigmatic Examples)**: finite-rank projections (`IsFiniteRankProjection`), $\mathcal{F}$-$\pi$-bases (`IsFilterPiBasis`), the $\mathcal{F}$-$\pi$-property (`HasFilterPiProperty`), classical $\pi$-bases and $\pi$-property (`IsPiBasis`, `HasPiProperty`), automatic separability along proper filters, and bridges from filter bases (including the analytic-filter automatic continuity case), Schauder bases, and finite-dimensional decompositions (`IsFDD`).
- **Section 2 (Admissible Topologies, Selections, Perturbation & Casazza–Kalton Refinement)**: Godefroy–Saint-Raymond admissible Polish topologies (`IsAdmissibleTopology`), Borel coincidence with `effrosMeasurableSpace`, boldface projective invariance across admissible topologies, admissibility of the Wijsman topology, continuous dense selections via Michael's selection theorem (Theorem 2.1), Effros–Borel measurability of finite-dimensional subspaces and Borel dense linearly independent selections (Corollary 2.2), subsequence extraction for uniformly bounded $\mathcal{F}$-$\pi$-bases (Proposition 2.3), the Johnson–Rosenthal–Zippin finite-rank operator perturbation theorem (Lemma 2.4) and dense-span range alignment (Corollaries 2.5–2.6), and the Casazza–Kalton power-series projection refinement with continuous threshold $\Theta(\lambda, \varepsilon)$ (Lemma 2.7 and Corollary 2.8).
- **Section 3 (Matrix Characterization & Theorem A)**: row-bounded matrix sequence space $S$, Lemma 3.1 characterizing `HasFilterPiProperty` via matrix witnesses, and Theorem A proving that $\mathsf{SB}_{\mathcal{F}\text{-}\pi}$ is $\boldsymbol{\Sigma}^1_{s+2}$ when $\mathcal{F}$ is $\boldsymbol{\Sigma}^1_s$ ($s \ge 1$), $\boldsymbol{\Sigma}^1_3$ when $\mathcal{F}$ is analytic, and $\boldsymbol{\Sigma}^1_2$ when $\mathcal{F}$ is countably generated.
- **Section 4 (Theorems B and C)**: Theorem B constructing a coarsening analytic filter $\mathcal{F}' \subseteq \mathcal{F}$ (and a free analytic coarsening when $\mathcal{F}$ is free) preserving a given $\mathcal{F}$-$\pi$-basis, and Theorem C proving that $\mathsf{SB}_{\mathrm{Filter}\text{-}\pi}$ is $\boldsymbol{\Sigma}^1_3$ in every admissible Polish topology via a standard Borel Polish refinement of `LowerPowerspace ((ℕ → Bool) × (ℕ → ℕ))` and $\boldsymbol{\Pi}^1_2$ coding of free analytic filters.

Note: The two open research problems posed in Sections 1 and 5 of the paper (whether every separable Banach space with the $\mathcal{F}$-$\pi$-property admits an FDD, and whether dense linearly independent selections can be chosen continuously in an admissible topology) are open questions rather than proved results and are outside the proved theorem set. Minor statement discrepancies in degenerate zero-dimensional cases and proof-set definitions are documented with verified counterexamples in `## Formalization Notes`.

## Module Map

| Module | Source correspondence | Key declarations |
|:--- |:--- |:--- |
| [Papers/arxiv_2508_21242.lean](Papers/arxiv_2508_21242/) | Umbrella re-export | Re-exports all 9 submodules under `Papers.arxiv_2508_21242` |
| [Defs.lean](Papers/arxiv_2508_21242/Defs.lean) | Definition 1.1, Section 1 examples | `IsFiniteRankProjection`, `IsFilterPiBasis`, `HasFilterPiProperty`, `IsPiBasis`, `HasPiProperty`, `IsFilterPiBasis.separableSpace`, `hasFilterPiProperty_of_isFilterBasis`, `hasFilterPiProperty_of_isFilterBasis_of_isAnalytic`, `hasPiProperty_of_schauderBasis`, `IsFDD` |
| [AdmissibleTopologies.lean](Papers/arxiv_2508_21242/AdmissibleTopologies.lean) | Section 2 preliminaries, Theorem 2.1 | `IsAdmissibleTopology`, `IsAdmissibleTopology.borel_eq_effrosMeasurableSpace`, `isProjectiveSigma_iff_of_isAdmissibleTopology`, `isAdmissibleTopology_wijsmanTopology`, `exists_continuous_dense_selections`, `exists_continuous_dense_selections_cantor` |
| [BorelSelections.lean](Papers/arxiv_2508_21242/BorelSelections.lean) | Corollary 2.2 | `measurableSet_finiteDimensional`, `measurableSet_not_finiteDimensional`, `exists_measurable_dense_linearIndependent_selections`, `exists_measurable_dense_linearIndependent_selections_cantor` |
| [Perturbation.lean](Papers/arxiv_2508_21242/Perturbation.lean) | Proposition 2.3, Lemma 2.4, Corollaries 2.5–2.6 | `IsFilterPiBasis.exists_strictMono_isPiBasis_of_norm_le`, `exists_perturbation_clm`, `exists_perturbation_clm_strict`, `IsFiniteRankProjection.exists_approx_range_le_span`, `IsFilterPiBasis.exists_range_le_span` |
| [CasazzaKalton.lean](Papers/arxiv_2508_21242/CasazzaKalton.lean) | Lemma 2.7, Corollary 2.8 | `casazzaKaltonTheta`, `continuousOn_uncurry_casazzaKaltonTheta`, `casazzaKaltonSeries`, `casazzaKaltonProj`, `exists_projection_of_norm_sub_sq_le`, `exists_theta_projection_casazzaKalton`, `hasFilterPiProperty_of_casazzaKalton` |
| [FilterPiCharacterization.lean](Papers/arxiv_2508_21242/FilterPiCharacterization.lean) | Section 3 space $S$, Lemma 3.1 | `finiteRowMatrixSpace`, `measurableSet_finiteRowMatrixSpace`, `isProjectiveSigma_one_finiteRowMatrixSpace`, `HasMatrixNormBound`, `HasMatrixIdemBound`, `HasMatrixApproxProperty`, `hasFilterPiProperty_iff_exists_matrix_witness` |
| [TheoremA.lean](Papers/arxiv_2508_21242/TheoremA.lean) | Theorem A | `filterPiSet`, `isProjectiveSigma_filterPiSet_of_isProjectiveSigma`, `isProjectiveSigma_three_filterPiSet_of_isAnalytic`, `isProjectiveSigma_two_filterPiSet_of_isCountablyGenerated` |
| [TheoremB.lean](Papers/arxiv_2508_21242/TheoremB.lean) | Theorem B | `filterPiWitnessSubbase`, `isProjectiveSigma_one_filterPiWitnessSubbase`, `filterPiWitnessFilter`, `exists_isAnalytic_isFilterPiBasis`, `exists_isAnalytic_hasFilterPiProperty`, `exists_isFree_isAnalytic_isFilterPiBasis` |
| [TheoremC.lean](Papers/arxiv_2508_21242/TheoremC.lean) | Theorem C | `someFilterPiSet`, `CodeSpace`, `analyticFreeFilterCodeSet`, `isProjectivePi_two_analyticFreeFilterCodeSet`, `mem_analyticFreeFilterCodeSet_iff_exists_filter`, `isProjectiveSigma_three_someFilterPiSet` |
