# `arXiv:2510.11061` — *A new description of uniformly spread discrete sets*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of Artem Dudko and Sergii Favorov, *A new description of uniformly spread discrete sets* (`arXiv:2510.11061v1`, *Proceedings of the American Mathematical Society*, DOI [10.1090/proc/17837](https://doi.org/10.1090/proc/17837)), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

- **Full formalization of Sections 1–5**: all definitions, propositions, theorems, and corollaries of the compiled source (`PPF63.tex`) are proved in full, including all external results invoked in Section 5—Meyer (2018) and Favorov (2024) on almost periodicity of nonnegative Fourier quasicrystals, Favorov–Kolbasina (2010) on almost periodicity of positive-mass discrete supports and multisets, and Favorov (2019, Lemmas 3–4 and Theorem 11) on uniformly discrete complex Fourier quasicrystals—via Bochner's precompactness theorem, Fourier inversion on discrete tempered distributions, smooth partition-of-unity cluster counting, and symmetric-relation Cantor–Schröder–Bernstein. Section 6 consists solely of two open questions and is not formalized as a theorem.

## Module Layout & Section Mapping

### Supporting `PaperLib` Modules

1. **`PaperLib.Combinatorics.Quiver.SkewFlow`** (`PaperLib/Combinatorics/Quiver/SkewFlow.lean`):
   - Skew-symmetric flows `Quiver.IsSkewFlow` and vertex divergences `Quiver.HasVertexDivergence` on arbitrary locally finite quivers with involutive reversal (`Quiver.HasInvolutiveReverse`), generalizing Theorem 3 to arbitrary locally finite quivers (`Quiver.exists_int_isSkewFlow_bounds`, `Quiver.exists_int_isSkewFlow_floor_or_floor_add_one`, `SimpleGraph.exists_int_skewFlow_neighborFinset`) via finite quotient collapse and Tychonoff compactness.
2. **`PaperLib.Analysis.Fourier.BohrAlmostPeriodic`** (`PaperLib/Analysis/Fourier/BohrAlmostPeriodic.lean`):
   - Multivariate Bohr almost periodic functions `Fourier.IsBohrAlmostPeriodic` on seminormed additive commutative groups, Bochner's precompactness characterization (`Fourier.isBohrAlmostPeriodic_iff_totallyBounded_translates`), simultaneous almost periods for finite families (`Fourier.isRelativelyDense_finset_almostPeriods`), closure under uniform limits and algebraic operations, and absolute exponential series (`Fourier.isBohrAlmostPeriodic_tsum_fourierChar`).
3. **`PaperLib.MeasureTheory.Measure.DiscreteComplex`** (`PaperLib/MeasureTheory/Measure/DiscreteComplex.lean`):
   - Locally finite discrete complex measures `MeasureTheory.HasDiscreteSupport`, total variation `MeasureTheory.discreteVariationMeasure`, tempered distribution embedding `MeasureTheory.discreteToTemperedDistribution`, discrete convolution `MeasureTheory.discreteConv`, Fourier-series representation (`MeasureTheory.discreteConv_eq_tsum_fourierChar`), Meyer–Favorov almost-periodicity criteria, and the self-dual `ℤ^d` Poisson Dirac comb (`MeasureTheory.intLatticeMass`).
4. **Shared canonical carriers reused directly**:
   - `ProbabilityTheory.IsLocallyFiniteSet` (`PaperLib.Probability.PointProcess.PointConfiguration.Basic`),
   - `Fourier.IsRelativelyDense` (`PaperLib.Analysis.Fourier.BohrAlmostPeriodic`),
   - `Metric.IsUniformlyDiscrete` (`PaperLib.Analysis.SeipSamplingInterpolation.BeurlingDensity.UniformlyDiscrete`).

### Paper Modules (`namespace Papers.arxiv_2510_11061`)

- **`Papers/arxiv_2510_11061/Defs.lean`** (Sections 1–2, Definition 1): `halfClosedCube`, `scaledIntLattice`, `IsUniformlySpread`, `IsRoughlyShiftInvariant`, norm-independence, verification on relatively dense sets, and scaling invariance.
- **`Papers/arxiv_2510_11061/CubeDensity.lean`** (Section 3, Propositions 1–4 and Theorem 1): `proposition_1`–`proposition_4`, `density`, `density_pos`, `tendstoUniformly_cube_density`, `tendstoUniformly_ball_density`, and `theorem_1`.
- **`Papers/arxiv_2510_11061/UniformlySpread.lean`** (Section 2, Eq. (2) & Corollary; Section 4, Theorems 2–3): `IsRoughlyShiftInvariant.isUniformlySpread`, `theorem_2`, direct Euclidean ball discrepancy (`isUniformlySpread_ball_discrepancy`, `isUniformlySpread_ball_annulus_discrepancy`, `corollary_ball_asymptotic`), and `theorem_3`.
- **`Papers/arxiv_2510_11061/Multiset.lean`** (Section 5, Part 1: Definitions 2–3, Theorems 4–5, Multiset Corollary): `IsDiscreteMultiset`, `multisetCard`, `IsUniformlySpreadMultiset`, `IsRoughlyShiftInvariantMultiset`, `exists_injective_perturbation`, `theorem_4`, `multisetDensity`, `theorem_5`, `corollary_multiset_ball_asymptotic`, `IsAlmostPeriodicMultiset`, and `IsAlmostPeriodicSet`.
- **`Papers/arxiv_2510_11061/AlmostPeriodicCluster.lean`** (Section 5 external criteria): symmetric-relation Cantor–Schröder–Bernstein (`exists_equiv_of_rel_embeddings`), `isLocallyFiniteSet_of_isUniformlyDiscrete`, Favorov (2019, Lemma 3), and Favorov–Kolbasina (2010) for discrete sets and positive-integer multisets.
- **`Papers/arxiv_2510_11061/FourierQuasicrystal.lean`** (Section 5, Part 2: Theorem 6 and generalizations): `IsFourierQuasicrystal`, `IsAlmostPeriodicMeasure`, Meyer–Favorov (`IsFourierQuasicrystal.isAlmostPeriodicMeasure_of_nonneg`), `theorem_6`, `theorem_6_posIntMasses`, `theorem_6_uniformlyDiscrete_complexMasses`, and the `ℤ^d` Dirac comb joint witness (`theorem_6_witness_intLattice`).
- **`Papers/arxiv_2510_11061/Counterexamples.lean`**: compiling Lean counterexamples backing `## Formalization Notes` alongside positive benchmark witnesses on `ℤ^d`, non-lattice perturbed sets, and multiplicity-2 multisets.

## Formalization Notes

The notes below refer to the compiled LaTeX source `PPF63.tex` of Artem Dudko and Sergii Favorov, *A new description of uniformly spread discrete sets* (`arXiv:2510.11061`, *Proceedings of the American Mathematical Society*, DOI `10.1090/proc/17837`).

---

### Discrepancy 1: Non-uniform `< ∞` shift bound in Definition 1 and Definition 2

1. **Source location**:
   - `PPF63.tex` (`arXiv:2510.11061`), Section 2, Definition 1 (Eq. (1), lines 145–150): *"there exist $L < \infty$ such that for any $x \in \mathbb{R}^d$ there is a bijection $\sigma_x : A \to A$ such that $\sup_{a \in A} |a + x - \sigma_x(a)| < \infty$."*
   - `PPF63.tex` (`arXiv:2510.11061`), Section 5, Definition 2 (lines 558–563): *"for any $x \in \mathbb{R}^d$ there is a bijection $\sigma_x : \mathbb{N} \to \mathbb{N}$ such that $\sup_{n \in \mathbb{N}} |a_n + x - a_{\sigma_x(n)}| < \infty$."*
2. **Explanation and counterexample**:
   - In Definition 1, the constant `L < ∞` is introduced on line 146, but Eq. (1) writes `< ∞` rather than `< L` (whereas Section 3, Eq. (3), line 204 writes `< L`). In Definition 2, the uniform constant `L` is omitted as well.
   - If the supremum bound may depend on `x` (`∀ x, ∃ σ_x, ∃ M_x, ∀ a, ‖a + x - σ_x(a)‖ < M_x`):
     - **Discrete sets (`d ≥ 1`)**: The nonempty discrete set `A = {0} ⊂ ℝ^d` satisfies the `x`-dependent condition with `σ_x = id` and `M_x = ‖x‖ + 1`, yet has asymptotic ball density `0` (so Theorem 1's `D > 0` fails) and admits no bijection onto `D^(-1/d) ℤ^d` (so Theorem 2 fails).
     - **Discrete multisets (`d ≥ 1`)**: Taking `σ_x = id` and `M_x = ‖x‖ + 1` makes every sequence `a : ℕ → ℝ^d` satisfy the non-uniform condition. In particular, the discrete multiset `a_n = n^2 e_0` (`‖a_n‖ = n^2 → ∞`) satisfies the non-uniform Definition 2, yet its origin-centered ball density converges to `0` (`#(a⁻¹(B(0, T))) / m_d(B(0, T)) ≤ (√T + 1) / (ω_d T^d) → 0`), giving a counterexample to Theorems 4 and 5 under that reading.
3. **Compiling Lean counterexamples (`Papers/arxiv_2510_11061/Counterexamples.lean`)**:
   - `Papers.arxiv_2510_11061.erratum_1a_singleton_nonuniform_shift` (built from `nonuniform_shift_singleton_zero`, `not_isRoughlyShiftInvariant_singleton_zero`, `not_exists_pos_ball_density_singleton_zero`, `not_exists_isUniformlySpread_singleton_zero`).
   - `Papers.arxiv_2510_11061.nonuniform_shift_multiset_trivial` and `Papers.arxiv_2510_11061.erratum_1b_multiset_nonuniform_shift` (for `sparseQuadMultiset d n = n^2 • e_0`).
4. **Amended statements**:
   - `Papers.arxiv_2510_11061.IsRoughlyShiftInvariant` (`Defs.lean`) and `Papers.arxiv_2510_11061.IsRoughlyShiftInvariantMultiset` (`Multiset.lean`) require a single uniform bound `L` independent of `x`, matching Eq. (3) (Section 3, line 204). All results (`proposition_1`–`proposition_4`, `theorem_1`, `theorem_2`, `theorem_4`, `theorem_5`, `corollary_ball_asymptotic`, `corollary_multiset_ball_asymptotic`) hold under this uniform bound.

---

### Discrepancy 2: Omitted nonemptiness hypothesis (`A.Nonempty`, `Λ.Nonempty`) in Propositions 3–4, Theorems 1–2, Corollary, and Theorem 6

1. **Source location**:
   - `PPF63.tex` (`arXiv:2510.11061`): Proposition 3 (lines 254–256, whose proof on line 257 begins *"Let $a$ be an arbitrary point of $A$"*), Proposition 4 (lines 260–265), Theorem 1 (lines 164–169), Theorem 2 (lines 171–176), Corollary (lines 185–190), Theorem 6 (lines 626–635), and the positive-integer and uniformly-discrete complex-mass generalizations (lines 639–645).
2. **Explanation and counterexample**:
   - The empty set `A = ∅ ⊂ ℝ^d` (`d ≥ 1`) is discrete (locally finite) and vacuously roughly shift-invariant (`L = 1`, `σ_x = id_∅`), yet every intersection `∅ ∩ Q(x, r)` is empty (contradicting Proposition 3), its asymptotic cube and ball densities equal `0` rather than a strictly positive `D > 0` (contradicting Proposition 4 and Theorem 1), it admits no bijection onto `D^(-1/d) ℤ^d` (contradicting Theorem 2), and `|0 - D · ω_d R^d| = D ω_d R^d` is not `O(R^(d - 1))` for any `D > 0` (contradicting the Corollary).
   - Similarly, the zero measure `μ = 0` (`a = 0`, `Λ = ∅`, `m = 0`) is a self-dual Fourier quasicrystal (`𝓕 0 = 0` with discrete support `∅` and temperate total variation `0`) that vacuously satisfies the unit-mass, positive-integer-mass, and uniformly-discrete lower-bound hypotheses of Section 5, yet `Λ = ∅` admits no bijection onto `D^(-1/d) ℤ^d`, admits no `ℕ`-indexed enumeration matching its zero counts, and fails the `O(R^(d - 1))` ball-counting asymptotic for every `D > 0`.
3. **Compiling Lean counterexamples (`Papers/arxiv_2510_11061/Counterexamples.lean`)**:
   - `Papers.arxiv_2510_11061.erratum_2a_empty_set_disproofs` (proving `isRoughlyShiftInvariant_empty` together with disproofs of Propositions 3–4, Theorems 1–2, and the Corollary).
   - `Papers.arxiv_2510_11061.erratum_2b_zero_fourier_quasicrystal_unit_mass`, `Papers.arxiv_2510_11061.erratum_3a_zero_fourier_quasicrystal_pos_int_mass`, and `Papers.arxiv_2510_11061.erratum_3b_zero_fourier_quasicrystal_uniformly_discrete` (covering the unit-mass, positive-integer-mass, and uniformly-discrete complex-mass cases of Theorem 6).
4. **Amended statements**:
   - `Papers.arxiv_2510_11061.proposition_3`, `proposition_4`, `theorem_1`, `theorem_2`, and `corollary_ball_asymptotic` include `(hA_ne : A.Nonempty)`; `theorem_6`, `theorem_6_posIntMasses`, and `theorem_6_uniformlyDiscrete_complexMasses` include `Λ.Nonempty` / `(Function.support m).Nonempty` / `(Function.support a).Nonempty`. (The intermediate almost-periodicity criteria `isAlmostPeriodicSet_of_unitMass_fourierQuasicrystal`, `isAlmostPeriodicMeasure_of_uniformlyDiscrete_fourierQuasicrystal`, and `isAlmostPeriodicSet_of_uniformlyDiscrete_fourierQuasicrystal` hold without nonemptiness.)

---

### Minor Typographical Notes

- **Theorem 2 (`PPF63.tex`, line 172)**: prints *"a bijection $\Theta$ from $\mathbb{N}$ onto $D^{-1/d} Z^d$"* before evaluating $\Theta(a)$ at $a \in A$ on line 174; the proof in Section 4 (lines 358–363) constructs a bijection $A \to D^{-1/d}\mathbb{Z}^d$, which is formalized in `Papers.arxiv_2510_11061.theorem_2`.
- **Proposition 3 (`PPF63.tex`, line 255)**: prints *"the set $Q(x, 2L)$ is nonempty"* while intending $A \cap Q(x, 2L) \neq \emptyset$ (proved on line 257), which is formalized in `Papers.arxiv_2510_11061.proposition_3`.
- **Section 5 multiset corollary (`PPF63.tex`, line 581)**: writes $n > 1$ and $n = 1$ for the ambient dimension $d$; `Papers.arxiv_2510_11061.corollary_multiset_ball_asymptotic` covers all $d \ge 1$ uniformly.

## Source & Attribution

- **Source paper**: Artem Dudko and Sergii Favorov, *A new description of uniformly spread discrete sets*, `arXiv:2510.11061` ([https://arxiv.org/abs/2510.11061](https://arxiv.org/abs/2510.11061)), *Proceedings of the American Mathematical Society* (DOI [https://doi.org/10.1090/proc/17837](https://doi.org/10.1090/proc/17837)).
- **Source license**: CC0 1.0 Universal Public Domain Dedication ([https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/); legal code: [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode)).
- **Adaptation & non-endorsement notice**: This directory contains an AI-generated Lean 4 formalization derived from the LaTeX source of `arXiv:2510.11061`. The original authors have not reviewed or endorsed this formalization. Under CC0 1.0 Section 4(b), the source work is provided as-is without warranties of any kind.
