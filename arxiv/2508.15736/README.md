# Connecting Discrete Morse Functions via Birth-Death Transitions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Chong Zheng, *Connecting Discrete Morse Functions via Birth-Death Transitions* (`arXiv:2508.15736v2`, `birth-death_transitions.tex`).

## Formalization Notes

All compiled mathematical claims of Chong Zheng, *Connecting Discrete Morse Functions via Birth-Death Transitions* (`arXiv:2508.15736v2`, `birth-death_transitions.tex`), were audited against canonical simplicial-complex and discrete-Morse-theory definitions under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Each discrepancy found in the compiled text is paired below with a constructive counterexample on genuine finite simplicial complexes and discrete Morse functions in `Papers/arxiv_2508_15736/ErrataCounterexamples.lean` and with the sharp amended statement proved in the main development.

### 1. Critical-Cardinality Setup Without Single-Pair Inclusion (Section 3, `birth-death_transitions.tex:460-484, 495-530, 580-590`)

- **Compiled statement**: Section 3 assumes only that `#Cr_i(f₁) = #Cr_i(f₂) - 1`, `#Cr_{i-1}(f₁) = #Cr_{i-1}(f₂) - 1`, `Cr_q(f₁) = Cr_q(f₂)` for `q ≠ i, i - 1`, and `n^{f₂}(σ̃, α̃) = k`, without assuming that `V₁` is obtained from `V₂` by inserting a single primitive gradient pair `(α̃, σ̃)` (`V₁ = insert pair V₂` with `pair ∉ V₂.pairs`).
- **Counterexample**:
  - `Papers.arxiv_2508_15736.section3_cardinalityOnly_not_chainMap` exhibits a finite 2-dimensional complex `K` on `Fin 4` (two triangles sharing edge `{0, 1}`) and discrete Morse functions `f₁, f₂` whose induced gradient fields `V₁, V₂` satisfy every Section 3 critical-cell count, critical-set equality for `q ≥ 2`, `Cr_q(V₁) ⊆ Cr_q(V₂)` in every degree, and `n^{V₂}({1,3}, {1}) ≠ 0`, yet the connectedness homomorphism `h = connectednessLinear K ℚ V₁ V₂` fails to commute with the discrete Morse boundary on `{0, 1, 3}` in degree `1`.
  - `Papers.arxiv_2508_15736.section3_cardinalityOnly_not_criticalSubset` exhibits discrete Morse functions on `∂Δ²` (`Fin 3`) satisfying the same cardinality conditions for which neither `Cr₀(V₁) ⊆ Cr₀(V₂)` nor `Cr₁(V₁) ⊆ Cr₁(V₂)` holds, leaving literal Lemma 3.2 ill-typed without single-pair inclusion.
- **Repair formalized**: `BirthDeathPair K V₁ V₂ m` (`Papers.arxiv_2508_15736.BirthDeathPair` in `BirthDeath.lean`) imposes `V₁.pairs = insert pair V₂.pairs` with `pair ∉ V₂.pairs`, matching the structural setup used in Lemma 4.2, Example 3.8, and Section 5.

### 2. Degree-`(i - 1)` Death Transition Coefficient and Boundary Signs (Lemma 3.2 `birth-death_transitions.tex:519`, Lemma 3.3 `555-566`, Theorem 3.6 Proof `625-655`)

- **Compiled statement**:
  1. Lemma 3.2 (`birth-death_transitions.tex:519`) writes `g_{i-1}(α̃) = ∑_{α ∈ Cr_{i-1}(f₁)} n^{f₂}(α̃, α) α`. For `i ≥ 2`, `g_{i-1}` in Section 2.3 uses `V₂`-gradient paths `upDownCoeff`, which vanish identically on the `V₂`-critical cell `α̃`. The intended flow `P_{i-1}^{V₁} ∘ I_{i-1}^{V₂}` uses `n^{f₁}(α̃, α)` (`downUpCoeff R V₁ α̃ α`). Even for `i = 1` (`m = 0`), `downUpCoeff R V₂ α̃ α = 0`, whereas `deathTransition bd R 0 α̃` evaluates `downUpCoeff R V₁ α̃ α`.
  2. Lemma 3.3 Equations `(3)` and `(4)` (`birth-death_transitions.tex:555-562`) write `+` before the `n^{f₁}(σ, σ̃)` term in `(3)`, `+ k • ∑ ...` in `(4)`, and `n^{f₂}(α̃, α)` in both `(3)` and `(4)`, while Equation `(5)` (`565`) sums over `Cr_{i-1}(f₂)` using `n^{f₂}(α̃, α)` instead of `Cr_{i-1}(f₁)` with `n^{f₁}(α̃, α)`.
  3. Theorem 3.6's proof (`birth-death_transitions.tex:625-655`) writes `(h ∘ g)(α̃) = -α̃ - ∑ n^{f₂}(α̃, β) β` and `(h ∘ g)(x) = x` for all `x ∉ {σ̃, α̃}`; in fact `(h ∘ g)(α̃) = ∑_{α ∈ Cr_m(V₁)} n^{V₁}(α̃, α) α`, and for `σ ∈ Cr_{m+1}(V₁)` with `n^{V₁}(σ, σ̃) ≠ 0`, `(h ∘ g)(σ) = σ + n^{V₁}(σ, σ̃) σ̃`.
- **Counterexample**: `Papers.arxiv_2508_15736.lemma32_and_lemma33_literal_counterexamples` constructs explicit `BirthDeathPair` witnesses on `Δ²` (`m = 1` and `m = 0`) and `Δ¹` (`m = 0`) refuting literal Lemma 3.2 at `α̃`, literal Lemma 3.3 Equation `(4)` (both the `n^{V₂}` coefficient and the `+` sign flip), and both `(h ∘ g)(α̃)` and `(h ∘ g)(σ)` formulas in the proof of Theorem 3.6; `Papers.arxiv_2508_15736.lemma33_eq3_eq5_literal_counterexamples` explicitly refutes literal Lemma 3.3 Equations `(3)` and `(5)` on `Δ²`.
- **Repair formalized**: `deathTransition` (`P_q^{V₁} ∘ₗ I_q^{V₂}`), `deathTransition_single_lowerCrit`, `morseBoundaryLinear_snd_mid` (`(3)`), `morseBoundaryLinear_snd_upperCrit` (`(4)`), `morseBoundaryLinear_snd_lowerCrit` (`(5)`), and `birthDeathHomotopyEquiv` (using `s_m(α̃) = -(bd.sign R) • σ̃`, verifying `(h ∘ g - id)(σ) = upDownCoeff R V₁ σ σ̃ • σ̃ = s_m(∂_{m+1}^{V₂}(σ))` directly from repaired `(3)` and `(4)` over any `[Ring R]`).

### 3. Converse of Gradient-Field Equivalence (Lemma 3.7, `birth-death_transitions.tex:669-696`)

- **Compiled statement**: Lemma 3.7 states `V₁ = V₂ ↔ h = g = id`.
- **Counterexample**: `Papers.arxiv_2508_15736.lemma37_converse_false` realizes two distinct discrete gradient fields `V₁ ≠ V₂` on `Δ²` (`Fin 3`) by discrete Morse functions `f₁, f₂` sharing the exact same unique critical cell `{2}` in degree `0` (and empty critical sets in all degrees `q ≥ 1`), so both `h` and `g` act as identity maps over every `[Ring R]` while `V₁ ≠ V₂`.
- **Repair formalized**: Forward direction `connectednessLinear_self_eq_id` (`V₁ = V₂ → h = id`) and the sharp comparable-fields converse `eq_of_le_of_critical_subset` (`V₂ ≤ V₁ → (∀ σ, IsCriticalFace V₂ σ → IsCriticalFace V₁ σ) → V₁ = V₂`) in `Connectedness.lean`; downstream Theorem 5.6 relies solely on the forward direction.

### 4. Symmetry Proof Note for Definition 5.4 / Proposition 5.5 (`birth-death_transitions.tex:1405-1439`)

- **Compiled statement**: Definition 5.4 allows adjacent steps whose forward connectedness homomorphism `h^i_* : C_*^{f_i} → C_*^{f_{i+1}}` is a chain isomorphism, and Proposition 5.5 justifies symmetry of transitive connectedness by *"the invertibility of isomorphisms"*.
- **Counterexample**: `Papers.arxiv_2508_15736.prop55_iso_step_asymmetry` exhibits discrete Morse functions `f₁, f₂` on the 4-vertex path `0 — 1 — 2 — 3` (`Fin 4`) for which the forward connectedness homomorphism `h : C_*^{V₁} → C_*^{V₂}` is a chain-complex isomorphism, whereas the reverse connectedness homomorphism `g : C_*^{V₂} → C_*^{V₁}` vanishes identically in degree `1` (`dim C₁^{V₁} = 1`), so `(h⁻¹)` does not coincide with `g`.
- **Resolution formalized**: Proof line `1464` of Theorem 5.6 clarifies that isomorphism steps correspond to identical gradient vector fields (`V_i = V_{i+1}`, by Lemma 3.7's forward direction). `IsBirthDeathTransitionStep` (`V_1 = V_2 ∨ Nonempty (BirthDeathStep K V_1 V_2)`) makes both Proposition 5.5 (on arbitrary complexes) and Theorem 5.6 (on finite complexes) hold cleanly without ambiguity.

### 5. Omitted Finiteness Hypothesis on `K` (Theorems 5.1 and 5.6, `birth-death_transitions.tex:1293-1304, 1447-1455`)

- **Compiled statement**: Whereas Theorem 4.6 and Theorem 5.2 explicitly assume that `K` is a *finite* simplicial complex, the statements of Theorem 5.1 (discrete Morse homology isomorphism) and Theorem 5.6 (`ℱ / ~_T = {*}`) in `birth-death_transitions.tex` omit the word "finite" on `K`, even though both proofs invoke Theorem 4.6 to obtain a finite sequence of birth-death transitions. For an infinite simplicial complex admitting a discrete gradient vector field with infinitely many pairs, no finite sequence of single-pair birth-death transitions can connect it to the empty gradient vector field `V₀`, so Theorem 5.6 fails for infinite complexes (verified in `Papers.arxiv_2508_15736.theorem56_infinite_false` on an infinite disjoint union of edges over `ℕ`).
- **Clarification formalized**: Both `Papers.arxiv_2508_15736.morseHomologyIsoSimplicial` / `morseHomologyLinearEquivSimplicial` (Theorem 5.1) and `Papers.arxiv_2508_15736.transitivelyConnected_of_finite` / `unique_morseFunction_quotient` (Theorem 5.6) make the standing finiteness hypothesis `[Finite (TauCeti.SetLike.Face K)]` explicit, matching Theorem 4.6. By contrast, `transitivelyConnected_equivalence` (Proposition 5.5) and the poset/order-complex connectedness results of Corollary 5.7 are proved for arbitrary (including infinite) simplicial complexes.

## Source & Attribution

- **Title**: *Connecting Discrete Morse Functions via Birth-Death Transitions*
- **Author(s)**: Chong Zheng
- **Copyright**: Copyright © 2025 Chong Zheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.15736 (`arXiv:2508.15736v2`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizations are exported from [`Papers/arxiv_2508_15736/`](Papers/arxiv_2508_15736/) inside `namespace Papers.arxiv_2508_15736` and proven strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms, and zero open-conjecture assumptions.

- **Canonical shared carriers**: Simplicial complexes, discrete Morse functions, discrete gradient vector fields, gradient paths/flows, and discrete Morse chain complexes are built directly on `Mathlib` and `TauCeti` types (`AbstractSimplicialComplex`, `TauCeti.SetLike.Face`, `TauCeti.AbstractSimplicialComplex.RealizationCell`, `TauCeti.OrderedSimplicialChain`, `TauCeti.orderedSimplicialChainComplex`, `TauCeti.AbstractSimplicialComplex.orderComplex`, `TauCeti.AbstractSimplicialComplex.Realization`) via the reusable `PaperLib` discrete Morse chain complex library listed below.
- **Discrepancies and repairs**: Every formalizable definition, lemma, proposition, theorem, corollary, and figure-based example in Sections 2–5 is proved faithfully under the sharp single-pair birth-death hypothesis (`BirthDeathPair`), with concrete finite counterexamples on genuine discrete Morse realizations verifying all source discrepancies in [Formalization Notes](#formalization-notes).
- **Poset and geometric examples**: Figures 1–4 (`Example 3.8`, `Example 4.3`, and `Example 4.5`) are encoded combinatorially as finite `AbstractSimplicialComplex` instances with verified critical-cell counts, gradient pairs, and discrete Morse function realizations. Corollary 5.7 (poset connectedness of `M(K)`) is proved for arbitrary complexes in both the upper-set and lower-set Alexandrov topologies (`Topology.WithUpperSet`, `Topology.WithLowerSet`) as well as for the geometric realization of the order complex (`orderComplex K.DiscreteGradientField`).

## Reusable `PaperLib` Modules Added

- `PaperLib/AlgebraicTopology/SimplicialComplex/DiscreteGradientField.lean` — discrete Morse functions (`IsDiscreteMorse`), Forman's diamond exclusion, `PrimitiveVectorField`, `hasseGradientDigraph`, `DiscreteGradientField` (`PartialOrder`, `OrderBot`, `singleton`, `ofSubset`, `erase`, `SDiff`), and Forman's equivalence (`gradientFieldOfMorse`, `exists_isDiscreteMorse_of_discreteGradientField`).
- `PaperLib/AlgebraicTopology/SimplicialComplex/GradientPath.lean` — critical cells (`CriticalCell`), simplicial incidence numbers (`incidenceSign`), alternating gradient walks (`DownUpPath`, `UpDownPath`, `MorseBoundaryPath`), and weights.
- `PaperLib/AlgebraicTopology/SimplicialComplex/GradientFlow.lean` — gradient lift, unpaired boundary, step/flow linear operators (`downUpFlow`, `upDownFlow`), nilpotency on finite complexes, and gradient path-sum identities (`downUpCoeff`, `upDownCoeff`, `morseBoundaryCoeff`).
- `PaperLib/AlgebraicTopology/SimplicialComplex/DiscreteMorseComplex.lean` — Forman's discrete Morse chain complex (`discreteMorseChainComplex`), gradient-flow retraction (`morseChainProjection`, `morseChainInclusion`), `discreteMorseChainComplexHomotopyEquiv`, and `discreteMorseChainComplexBotIso`.

## Paper Module Overview

| Module | Sections / Results Covered |
|:--- |:--- |
| `Connectedness.lean` | Section 2.3 connectedness predicates (`IsConnectedCritical`, `IsStronglyConnected`), `connectednessLinear` (`h_q`), `P_q^{V₂} ∘ₗ I_q^{V₁}` correspondence (`connectednessLinear_eq_projection_comp_inclusion_of_le`), and Lemma 3.7 forward + comparable-fields converse. |
| `BirthDeath.lean` | Section 3 `BirthDeathPair K V₁ V₂ m`, critical cell identifications (`liftCrit`, `critEquivOfNe`) and counts, incidence sign `bd.sign`, and `morseBoundaryCoeff_pair`. |
| `BirthDeathTransitions.lean` | Definition 3.1 (`birthTransition`, repaired `deathTransition`), Lemma 3.2, Theorem 3.5 chain-map property, and amended Lemma 3.3 boundary equations `(1)`–`(5)`. |
| `BirthDeathHomotopy.lean` | Theorem 3.6 chain homotopy equivalence (`birthDeathHomotopyEquiv` over `[Ring R]` and `ℚ`, induced homology isomorphism) and Example 3.8 (Figure 1, `Fin 6`). |
| `MorseFunctionComplex.lean` | Section 4 Definition 4.1 (`tildeMorseComplex`, `augMorseComplexEquiv`), Lemma 4.2 (`cover_birthDeathTransition`), Example 4.3 (`∂Δ²`, Figure 2), Lemma 4.4 (`singleton_birthDeathTransition`), Example 4.5 (`Δ¹`, Figures 3–4), and Theorem 4.6 (`morse_birthDeathSequence`). |
| `FormanAndTopology.lean` | Section 5 Theorem 5.1 (`morseHomologyLinearEquivSimplicialRat` and arbitrary-ring/integral versions per Remark 5.3), Theorem 5.2 (`morse_equality_rat`), Definition 5.4 (`TransitivelyConnected`), Proposition 5.5, Theorem 5.6 (`unique_morseFunction_quotient`), and Corollary 5.7 (Alexandrov and order-complex connectedness). |
| `ErrataCounterexamples.lean` | Standard-Lean-axioms counterexamples for every source discrepancy logged in `## Formalization Notes`. |

## Related formalizations

- [https://github.com/ChongZheng-work/discrete-morse-lean](https://github.com/ChongZheng-work/discrete-morse-lean) — Independent Lean 4 formalization referencing arXiv:2508.15736.
