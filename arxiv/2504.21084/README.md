# Lean 4 Formalization: Maximally Orthogonal Frames in Complex Space (`arXiv:2504.21084v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below concern compiled mathematical expressions in Sebastián Roca-Jerat and Juan
Román-Roche, *"A genetic algorithm to generate maximally orthogonal frames in complex space"*
(`arXiv:2504.21084v2` metadata / LaTeX source bundle `main_v2.tex`, DOI
`10.1088/2632-2153/adf53d`). Both issues are straightforward notation omissions in display
equations whose intended mathematical meaning is confirmed by the surrounding prose and proofs;
both have counterexamples formalized in their literal form and repaired throughout the formalization under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Case-1 Statement Discrepancies & Verified Repairs

1. **Missing exponent on `‖v‖` in Eq. (1) (`eq:framecondition`, `main_v2.tex:116`, `arXiv:2504.21084v2`)**:
   - *Printed text*:
     $$A \|v\| \leq \sum_{i=1}^n |\langle v \mid \phi_i \rangle|^2 \leq B \|v\| \qquad \forall |v\rangle \in \mathbb{C}^d \quad (0 < A \leq B).$$
   - *Discrepancy*: The exponent `2` on `‖v‖` is omitted on both outer bounds. Because the left- and
     right-hand sides scale linearly with `‖v‖` whereas the middle sum $\sum_{i=1}^n |\langle v \mid \phi_i\rangle|^2$ scales quadratically, no family $\Phi : \mathrm{Fin}\, n \to \mathbb{C}^d$ (`1 ≤ d`, `0 < A`) satisfies Eq. (1) verbatim.
   - *Counterexample & repair*: `Papers.arxiv_2504_21084.not_exists_unsquared_frameCondition`
     (`Papers/arxiv_2504_21084/Defs.lean`) proves under standard Lean axioms that no `Φ` satisfies
     the unsquared inequality for any `1 ≤ d`, `0 < A`, `n : ℕ`, and `B : ℝ` (including `d ≤ n`
     and `A ≤ B`) by rescaling a unit vector `e₀`. `Papers.arxiv_2504_21084.IsFiniteFrame`
     restores `‖v‖ ^ 2` in agreement with Duffin–Schaeffer frame theory and
     `FiniteFrame.HasBounds`.

2. **Missing unit-norm constraint and reversed index inequality in Eq. (20) (`eq:meshnorm`, `main_v2.tex:419`, `arXiv:2504.21084v2`)**:
   - *Printed text*:
     $$\rho(\Phi_{d,n}) = \min_{|\psi\rangle \in \mathbb{C}^d} \max_{k < 1 < N} |\langle \psi \mid \phi_k \rangle|.$$
   - *Discrepancy*: Two typographical omissions occur in Eq. (20):
     1. The minimization domain is printed as `|\psi\rangle \in \mathbb{C}^d` without the unit-norm
        condition `‖ψ‖ = 1`. Over all of `ℂ^d`, `|ψ⟩ = 0` gives `max_k |⟨0 | φ_k⟩| = 0`, making the
        infimum identically `0` for every configuration.
     2. The inner maximum subscript prints `k < 1 < N` (empty for natural-number vector indices)
        rather than `1 ≤ k ≤ n` (ranging over all `n` frame vectors in $\Phi_{d,n}$).
   - *Counterexample & repair*: `Papers.arxiv_2504_21084.sInf_unconstrained_meshNorm_eq_zero`
     (`Papers/arxiv_2504_21084/GeneticAlgorithmAndMetrics.lean`) proves under standard Lean axioms
     that omitting the unit-sphere constraint yields `sInf = 0` for every `Φ : Fin n → ℂ^d`
     (`1 ≤ n`). `Papers.arxiv_2504_21084.meshNorm` repairs both typos by minimizing over
     `Metric.sphere (0 : ComplexSpace d) 1` (`‖ψ‖ = 1`) and maximizing over all `k : Fin n`, which
     yields compactness attainment (`exists_unit_vector_eq_meshNorm`), unitary and phase
     invariance, the frame lower bound `√(A / n) ≤ ρ(Φ)`, and exact non-trivial values on Fig. 1
     (`meshNorm_degeneracyFamily_zero = 1 / √2` and `meshNorm_degeneracyFamily_pi_div_six = √((1 + 1 / √5) / 2)`).

## Source & Attribution

- **Title**: *A genetic algorithm to generate maximally orthogonal frames in complex space*
- **Author(s)**: Sebastián Roca-Jerat, Juan Román-Roche
- **Copyright**: Copyright © 2025 Sebastián Roca-Jerat, Juan Román-Roche (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.21084 (`arXiv:2504.21084v2`); DOI: https://doi.org/10.1088/2632-2153/adf53d; Mach. Learn.: Sci. Technol. 6 035022 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Version Note & Scope

The arXiv metadata record (`arxiv_metadata.json`) pins
`arXiv:2504.21084v2`, while the source LaTeX bundle (`00README.json`) compiles `main_v2.tex`
(internal bundle version `2`, corresponding to the published article DOI
`10.1088/2632-2153/adf53d`). All file/line citations in docstrings and `## Formalization Notes` refer to this
compiled `main_v2.tex` bundle.

All formalized definitions, constructions, theorems, propositions, lemmas, corollaries, and
counterexamples in `Papers.arxiv_2504_21084` are proved **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external axioms, and zero
megatheorems.

- **Formalized mathematical core**:
  - *Section 2.1* (`Defs.lean`, `MaximallyOrthogonalFrames.lean`): Finite frames, unit-norm frames,
    tight frames, bridges to `FiniteFrame.{HasBounds, IsUnitNorm, IsUnitNormFrame, IsTight,
    IsUnitNormTight, coherence, IsGrassmannian}` and `InnerProductSpace.IsHilbertFrame`,
    spanning/basis characterizations, overlap energy `E_W`, non-orthogonal neighbor lower bound
    (`≥ 3`), Proposition 2.1 (`prop:MOF`), compactness existence (including `ContinuousOn` and
    `ε`-truncated Riesz `s`-energy MOFs), `n = d` orthonormal basis characterization, and Case-1
    formalization note disproof/repair for Eq. (1).
  - *Section 2.2.1–2.2.4* (`Defs.lean`, `WelchAndDesigns.lean`, `CoherenceDegeneracy.lean`):
    `p`-frame potential, chordal distance `D(x)` (with factor-of-`2` bridge to
    `Projectivization.fubiniStudyChordalDist`), projective Riesz `s`-energy, general/first/second
    Welch bounds, complex projective `p`-designs (bridged to
    `Projectivization.IsComplexProjective{One,Two}Design`), `1`-design tightness equivalence,
    frame looseness `λ`, the Benedetto–Fickus local-minima characterization of `FP_1`, and a
    concrete tight non-`2`-design / non-Grassmannian witness (`repeatedOnbFour`).
  - *Section 2.2.5 & 3.2* (`CoherenceBounds.lean`, `BukhCoxPerron.lean`, `BukhCoxBound.lean`):
    Asymptotic limits recovering coherence from `(FP_p)^{1/(2p)}` and `(D(μ))⁻¹` from
    `(RE_s)^{1/s}`, Bukh–Cox, Welch–Rankin (bridged to `FiniteFrame.welchBound` and
    `FiniteFrame.welchBound_le_coherence`), orthoplex, and Levenstein coherence lower bounds, and
    bound-saturation Grassmannian corollaries.
  - *Section 2.2.6 & 3.1* (`BlochAndThomson.lean`, `CoherenceDegeneracy.lean`): Qubit Bloch
    sphere map (bridged to `Matrix.blochMap` and `Matrix.blochProjEquiv`), `ℂP^1 ≅ S^2`
    trace-distance isometry, Thomson energy equivalence (`RE_1` in `d = 2` on pairwise distinct
    configurations, including `isThomsonMinimizer_of_isMOF_truncatedRieszEnergy`), exact `N = 2`
    minimizer (`isThomsonMinimizer_antipodal_poles`), the `d = 2, n = 5` Grassmannian degeneracy
    family (Fig. 1), global `FP_6` degeneracy breaking (`framePotential_six_degeneracyFamily_le`),
    tightness contrast between `θ = π / 6` and `θ = 0`, and exact mesh norms `ρ(0) = 1 / √2` and
    `ρ(π / 6) = √((1 + 1 / √5) / 2)`.
  - *Section 2.2.7 & 4.3* (`UniversalFrames.lean`): Equiangular tight frames (bridged to
    `FiniteFrame.IsETF`, `FiniteFrame.coherence_eq_welchBound_iff_isETF`, and
    `FiniteFrame.IsETF.isGrassmannian`), Gerzon's bound `n ≤ d^2`, SIC-POVM `2`-design theorem,
    equivalence with `Projectivization.ZaunerConjecture` / `ZaunerConjectureFor`, explicit `d = 2`
    SIC-POVM instantiation (`Projectivization.zaunerConfigTwo`), mutually unbiased bases (bridged
    to `InnerProductGeometry.IsMutuallyUnbiased`), `M ≤ d + 1` bound, prime-power existence via
    `InnerProductGeometry.exists_complete_mub_of_isPrimePow`, `2`-design and Grassmannian
    optimality of maximal MUBs and `AUTO` subframes (`d^2 < n`), and explicit `qubitMaximalMUB`.
  - *Section 4, 4.2.1 & Appendix B* (`GeneticAlgorithmAndMetrics.lean`): Gauge-fixed frame canonical
    form and round-trip real coordinate encoding, GA fitness (`gaFitness`, `gaTruncatedFitness`),
    reference-overlap/chordal-distance sorting, ordered crossover, relative-phase mutation, elitist
    memetic generation step and monotonicity, mesh norm (with Case-1 formalization note disproof/repair for
    Eq. (20)), and projective Voronoi cells, normalized shares `β_j`, and empirical standard
    deviation `σ_β`.
- **Informal heuristic / empirical remarks and open conjectures (documented, not axiomatized)**:
  - The Hardin–Saff (2004) poppy-seed bagel theorem in §2.2.2 is used as qualitative physical
    motivation for choosing `s ≥ 2(d - 1)` rather than as a premise in any proved theorem.
  - Section 5, Table 1, and Appendices A–B also report empirical runtime benchmarks, SLSQP local
    optimization curves, stochastic Haar-sampled plots, and a `10^7`-sample Monte Carlo mesh-norm
    approximation `≈ 0.852` for Fig. 1c (whose stated resolution `~10^{-2}` in App. A.2 agrees
    with the exact formalized value `√((1 + 1 / √5) / 2) ≈ 0.85065`).
  - Section 2.2.7 discusses Zauner's conjecture (formalized as an equivalence with
    `Projectivization.ZaunerConjecture` without assuming it) and remarks that the maximal MUB bound
    `M ≤ d + 1` achieves equality "only if `d` is an integer power of a prime number" (the
    `IsPrimePow d → ...` constructive direction is proved via `ConstructiveFrames`, while the
    converse remains an open conjecture in quantum information theory for non-prime-power
    dimensions such as `d = 6`).

## Module Map

| Module | Role |
|:--- |:--- |
| `Papers/arxiv_2504_21084.lean` | Root umbrella re-exporting all modules below |
| `Papers/arxiv_2504_21084/Defs.lean` | Core frame/energy/coherence/looseness definitions, `FiniteFrame`/`fubiniStudyChordalDist` bridges, Eq. (1) formalization note |
| `Papers/arxiv_2504_21084/MaximallyOrthogonalFrames.lean` | Spanning characterizations, Proposition 2.1 (`prop:MOF`), compactness existence, truncated Riesz MOFs, `n = d` ONBs |
| `Papers/arxiv_2504_21084/WelchAndDesigns.lean` | Welch bounds, projective `p`-designs, `1`-design tightness, looseness, Benedetto–Fickus theorem |
| `Papers/arxiv_2504_21084/CoherenceBounds.lean` | `p → ∞` / `s → ∞` coherence limits, Welch–Rankin (`FiniteFrame.welchBound`), orthoplex, and Levenstein bounds + saturation |
| `Papers/arxiv_2504_21084/BukhCoxPerron.lean` | Symmetric-tensor quartic inequality and Perron energy bound (`bukh_cox_subcase2b`) |
| `Papers/arxiv_2504_21084/BukhCoxBound.lean` | Bukh–Cox coherence lower bound (`bukh_cox_bound`) and saturation corollary |
| `Papers/arxiv_2504_21084/BlochAndThomson.lean` | Bloch sphere isometry (`d = 2`, `blochMap`/`blochVector` bridges), Thomson problem (`RE_1`), `N = 2` minimizer |
| `Papers/arxiv_2504_21084/GeneticAlgorithmAndMetrics.lean` | Gauge fixing, real encoding, GA operators & elitism, mesh norm, Eq. (20) formalization note, Voronoi shares & `σ_β` |
| `Papers/arxiv_2504_21084/CoherenceDegeneracy.lean` | Fig. 1 `d = 2, n = 5` family, `FP_6` breaking, tightness contrast, exact mesh norms, `repeatedOnbFour` |
| `Papers/arxiv_2504_21084/UniversalFrames.lean` | ETFs (`FiniteFrame.IsETF`, `welchBound`, `IsGrassmannian`), SIC-POVMs, Zauner conjecture equivalences, MUBs & `AUTO` subframes |
| `## Formalization Notes` | Detailed Case-1 formalization notes for Eq. (1) and Eq. (20) |
