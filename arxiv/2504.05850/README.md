# Graphical Functions with Spin (`arXiv:2504.05850v2`) — Lean 4 Formalization

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of Oliver Schnetz, *"Graphical functions with spin"*, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All entries below document typographical or mathematical discrepancies found in the compiled source text `gft2.tex` (`arXiv:2504.05850v2`). Each item is witnessed by a compiling counterexample under all standing assumptions in `Papers/arxiv-2504.05850/Errata.lean` and paired with the adjusted formulation verified under standard Lean axioms.

1. **Closing edge weight `nu01` (Section 5, Equation (31))**
   - **Printed statement**: Equation (31) prints
     $$\nu_{01} = -N_G + \frac{\lambda}{\lambda + 1},$$
     and remarks that $\nu_{01}$ is chosen so that $N(G_0) = 0$.
   - **Note**: Closing a two-point graph $G$ by adding an edge `01` of weight $\nu_{01}$ turns vertex `1` into an additional internal vertex ($|V_{G_0}^{\mathrm{int}}| = |V_G^{\mathrm{int}}| + 1$). By Equation (14) (Section 3), adding one internal vertex subtracts $\frac{\lambda + 1}{\lambda}$ from $N$, so using the printed weight yields $N(G_0) = -\frac{2\lambda + 1}{\lambda(\lambda + 1)} \neq 0$ for every $D > 2$ ($\lambda > 0$).
   - **Formalization**: $\nu_{01} = -N_G + \frac{\lambda + 1}{\lambda}$, formalized as `nu01` with `scalingWeight_onePointGraph_closeTwoPointGraph` in `Papers/arxiv-2504.05850/TwoPointSphereDuality.lean`.
   - **Lean counterexample**: `erratum_nu01_general` (all $D > 2$ and arbitrary `G`) and `erratum_nu01_counterexample` (explicitly $N(G_0) = -3/2 \neq 0$ for `yukawaG2Decompleted` at $D = 4$) in `Papers/arxiv-2504.05850/Errata.lean`.

2. **Spin-2 sphere moment (Section 5, Example 7)**
   - **Printed statement**: The first displayed equation of Example 7 (for spin $|\alpha| = 2$) prints
     $$\int_{S^{D-1}} \hat z_1^{\alpha_1} \hat z_1^{\alpha_2} \,\mathrm{d}^{D-1}\hat z_1 = \frac{1}{D}.$$
   - **Note**: The right-hand side omits the Euclidean metric tensor $g^{\alpha_1,\alpha_2}$; for $\alpha_1 \neq \alpha_2$ the integral vanishes by odd coordinate reflection symmetry.
   - **Formalization**: $\int_{S^{D-1}} \hat z_1^{\alpha_1} \hat z_1^{\alpha_2} \,\mathrm{d}^{D-1}\hat z_1 = \frac{g^{\alpha_1,\alpha_2}}{D}$, proved as `integral_uniformSphereMeasure_mul_two` in `Papers/arxiv-2504.05850/TwoPointSphereDuality.lean`.
   - **Lean counterexample**: `erratum_ex2pt_spin2_moment_counterexample` ($D = 4$, indices `0 ≠ 1 : Fin 4`, giving `0 ≠ 1 / 4`) in `Papers/arxiv-2504.05850/Errata.lean`.

3. **Spin-4 sphere period coefficient (Section 5, Example 7)**
   - **Printed statement**: The third displayed equation of Example 7 (for $|\alpha| = 4$) prints
     $$P_{G_0,\{12,34\}} = P_{G,(\{12,34\},\emptyset)} + \frac{P_{G,(\{12\},34)}}{D} + \frac{P_{G,(\emptyset,1234)}}{D(D+2)}.$$
   - **Note**: From the 10-element basis $\Pi_1^{\{1,2,3,4\}}$, both $(\{12\}, 34)$ and $(\{34\}, 12)$ contract with $\{12,34\}$ under the spin-2 sphere moments on their unpaired slots, so the right-hand side omits $+ \frac{P_{G,(\{34\},12)}}{D}$ (note that the displayed equation specializes properly when $G$ is symmetric or $P_{G,(\{34\},12)} = 0$, whereas the asymmetric example `spin4CounterGraph` has $P_{G,(\{34\},12)} \neq 0$).
   - **Formalization**: $P_{G_0,\{12,34\}} = P_{G,(\{12,34\},\emptyset)} + \frac{P_{G,(\{12\},34)}}{D} + \frac{P_{G,(\{34\},12)}}{D} + \frac{P_{G,(\emptyset,1234)}}{D(D+2)}$, proved as `twoPointSpherePeriodCoeff_fin4` (with specialization `twoPointSpherePeriodCoeff_fin4_of_p23_s01_zero`) in `Papers/arxiv-2504.05850/TwoPointSphereDuality.lean`.
   - **Lean counterexample**: `erratum_ex2pt_spin4_counterexample` on the two-edge spin-4 graph `spin4CounterGraph` in $D = 4$, giving `twoPointCoeff 4 spin4CounterGraph u₀ p23_s01 = -2` and `onePointCoeff = -1 / 6 ≠ 1 / 3` in `Papers/arxiv-2504.05850/Errata.lean`.

4. **Off-diagonal degree bound in Lemma 8 (Section 5)**
   - **Printed statement**: Inside the proof of Lemma 8, it is stated that for $\pi_1 \neq \pi_2$ with $\pi_1^0 \neq \emptyset \neq \pi_2^0$, the $D$-degree of $\langle \pi_1, \pi_2 \rangle_1 = D^{L(\pi_1,\pi_2)}$ is strictly smaller than $\min(|\pi_1^0|, |\pi_2^0|)$.
   - **Note**: When $|\pi_1^0| < |\pi_2^0|$, $\pi_1^0$ can consist entirely of pairs also present in $\pi_2^0$, giving $L(\pi_1, \pi_2) = |\pi_1^0| = \min(|\pi_1^0|, |\pi_2^0|)$ even though $\pi_1 \neq \pi_2$. Lemma 8 itself remains true because the strict inequality still holds against $\max(|\pi_1^0|, |\pi_2^0|)$ and against $\frac{1}{2}(|\pi_1^0| + |\pi_2^0|)$.
   - **Formalization**: $\deg_D \langle \pi_1, \pi_2 \rangle_1 < \max(|\pi_1^0|, |\pi_2^0|)$ and $2 \deg_D \langle \pi_1, \pi_2 \rangle_1 < |\pi_1^0| + |\pi_2^0|$, yielding `(pairBilinPolyMatrix1 I).det.Monic`, proved as `pairBilinPoly1_natDegree_lt_max_of_ne`, `two_mul_pairBilinPoly1_natDegree_lt_add_of_ne`, and `pairBilinPolyMatrix1_det_monic` in `Papers/arxiv-2504.05850/GramDeterminants.lean`.
   - **Lean counterexample**: `pairBilinPoly1_natDegree_eq_min_fin4` (`GramDeterminants.lean`) and `erratum_lemnondeg2_counterexample` (`Errata.lean`) on `Fin 4` with $\pi_1 = (\{01\}, \{2, 3\})$ and $\pi_2 = (\{01, 23\}, \emptyset)$, achieving `natDegree = 1 = min 1 2`.

5. **Yukawa-$\phi^4$ factor identity (Section 11)**
   - **Printed statement**: The unnumbered factorization equation accompanying the three-vertex split figure in Section 11 prints
     $$P_{\overline G} = P_{\overline{G_1}} \, P_{\overline{G_1}}.$$
   - **Note**: By the factorization figure (`Y4factor.pdf`) and the three-vertex split description in Section 11, the second factor is the period of the second subgraph $\overline{G_2}$, not a repeated factor of $\overline{G_1}$.
   - **Formalization**: $P_{\overline G} = P_{\overline{G_1}} \, P_{\overline{G_2}}$, proved on canonical two-point decompletions as `twoPointDecompletion_factor_split` in `Papers/arxiv-2504.05850/YukawaTheory.lean`.
   - **Lean counterexample**: `erratum_Y4factor_counterexample` on `factorDecompletedGraph yukawaG2Decompleted chain32Graph` in $D = 4$, giving period `1 * 4 = 4 ≠ 1 * 1` in `Papers/arxiv-2504.05850/Errata.lean`.

## Source & Attribution

- **Title**: *Graphical functions with spin*
- **Author(s)**: Oliver Schnetz
- **Copyright**: Copyright © 2025 Oliver Schnetz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.05850 (`arXiv:2504.05850v2`); arXiv hep-th (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Disclosures

- **Axioms**: Every declaration across `Papers/arxiv-2504.05850.lean` and all 39 submodules under `Papers/arxiv-2504.05850/` compiles cleanly under standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external `megatheorem` axioms.
- **Compiled source version**: Pinned to `gft2.tex` (`arXiv:2504.05850v2`), including the source figures referenced in Sections 8–11 (`axofig1.pdf`, `axofig4.pdf`, `axofig7.pdf`, `Yukawaphi4.pdf`, `Y4completion.pdf`, `Y4ids1.pdf`, `Y4ids2.pdf`, `Y4factor.pdf`, `Y4examples.pdf`, `G8_614.pdf`, and inline TikZ figures).
- **Open Section 8.3 asymptotic conjectures**: The three well-tested asymptotic-expansion conjectures at $z = 0, 1, \infty$ for log-divergent graphical functions with spin (`\label{0asympt}`, `\label{1asympt}`, `\label{inftyasympt}`, `gft2.tex:1364--1381`) are stated explicitly as `Prop` definitions (`AsymptoticExpansionAtZeroConjecture`, `AsymptoticExpansionAtOneConjecture`, `AsymptoticExpansionAtInftyConjecture`) in `StringAndIntegrateZ.lean` using canonical induced and contracted two-point subgraphs (`inducedTwoPtGraph`, `contractedTwoPtGraph`, `evalCanonicalCutSum`) and are not asserted as axioms.
- **CAS calculations in Section 11**: For the 8-loop Yukawa-$\phi^4$ completed graph `yukawaG8_614` (`\label{P8}`, `gft2.tex:2143--2148`, evaluated in the preprint by `HyperlogProcedures`), `YukawaTheory.lean` formalizes the exact 18-vertex, 27-edge graph, proves `IsYukawaValid` and completed/decompleted loop counts (`yukawaG8_614_structure`), constructs the exact $\pi$/zeta/multiple-zeta expression `g8_614PeriodRHS`, and states the matching predicate `G8_614PeriodFormula` without axiomatizing external CAS output. Similarly, for the 8 small graphs `yukawaG1`–`yukawaG8` (`Y4examples.pdf`), validity and internal weight-5 connectivity are proved for all 8 and `yukawaG2_decompleted_period_eq_one` evaluates $\overline{G_2}$ directly; the CAS-computed periods of the remaining small graphs are not asserted as axioms.
- **Dimension setting**: Position-space Feynman integrals are formalized over `EuclideanSpace ℝ (Fin D)` with dimension parameter `lambdaDim D = ((D : ℝ) - 2) / 2` (`D ≥ 2`, `3`, or `4` as required by convergence and stabilizer projections), alongside polynomial/rational-function spaces (`Polynomial ℚ`, `RatFunc ℚ`, `FractionRing (MvPolynomial (Fin 3) ℚ)`) for symbolic Gram determinants, dual partitions, and algebraic inversion formulas.
- **Repaired formalization notes**: Five compiled statement discrepancies in `arXiv:2504.05850v2` (`gft2.tex:592, 600, 610, 632, 2115`) are formally repaired and disproved via compiling counterexamples in `Papers/arxiv-2504.05850/Errata.lean`; see `## Formalization Notes`.

## Upstream Canonical Carriers Reused

- `TauCeti.Combinatorics.Enumerative.PerfectMatching` (perfect matchings / $\Pi_0^\alpha$)
- `TauCeti.GroupTheory.GroupAction.Closure` (dihedral/involution-pair closure for loop orbits)
- `TauCeti.Probability.Distributions.Uniform.Sphere.{Basic,Coordinate,Moments}` and `TauCeti.Probability.Distributions.Beta.Basic` (sphere integration & moments)
- `TauCeti.MeasureTheory.Integral.{NormRpow,RpowLaplace,DominatedConvergence}` and `TauCeti.Geometry.Euclidean.Volume.Polar`
- `TauCeti.Analysis.Complex.Wirtinger.Basic`, `TauCeti.Analysis.Calculus.{Gradient,ContDiffZPow,IteratedFDeriv.*}`
- `TauCeti.Analysis.InnerProductSpace.Laplacian.Basic`, `TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian`, `TauCeti.Analysis.Distribution.SchwartzSpace.{Basic,Fourier,Gaussian}`
- `TauCeti.LinearAlgebra.CliffordAlgebra.RealForm.Basic` (Euclidean Clifford algebras for Dirac-slash spin-1/2 propagators)
- `PaperLib.NumberTheory.MultipleZeta.Basic` (`MultipleZeta.multipleZeta` for $\zeta(5,3,3)$ in `g8_614PeriodRHS`)

## Module Map

Root umbrella: `Papers/arxiv-2504.05850.lean` exports all 39 modules below inside `namespace Papers.arxiv_2504_05850`.

### Combinatorics, Loop Orbits & Spin-Partition Bilinear Forms (Sections 4–6)

| Module | Summary | Source Correspondence |
|:--- |:--- |:--- |
| `PairPartitions.lean` | `ColoredPairPartition`, `PairPartition0` ($\Pi_0$), `PairPartition1` ($\Pi_1$), `PairPartition2` ($\Pi_2$) | `gft2.tex:471--474, 568--574, 713--718` |
| `PairPartitionCounts.lean` | Double-factorial and exact closed-form counts for $\Pi_0, \Pi_1, \Pi_2$ | Sections 4–6 |
| `LoopOrbits.lean` | Dihedral closure orbits, closed loops `loopCount`, open strings | Lemmas `lemnondeg1`, `lemnondeg2`, Sec 6 |
| `OpenStrings.lean` | Canonical open-string endpoint matching `openStringMatching` | Sections 5–6 |
| `LoopStringForms.lean` | Bilinear forms $\langle \cdot,\cdot \rangle_0$, $\langle \cdot,\cdot \rangle_1$, $\langle \cdot,\cdot \rangle_2$ over $\mathbb{Z}[D]$, $\mathbb{Q}[D,z,\bar z]$ | `gft2.tex:491, 616, 751` |
| `TensorContractions.lean` | Metric/vector tensor bases `pairTensor{0,1,2}` and contraction identities | `gft2.tex:475--774` |
| `BilinearPositivity.lean` | Symmetry and Gram matrix factorization for $\langle\cdot,\cdot\rangle_{0,1,2}$ | Sections 4–6 |
| `BilinearNondegeneracy.lean` | Nondegeneracy and positive definiteness of $\langle\cdot,\cdot\rangle_{0,1,2}$ | `lemnondeg1`, `lemnondeg2`, `gft2.tex:751` |
| `GramDeterminants.lean` | Monic determinant proofs, repaired `lemnondeg2` degree bounds, rational duals $\hat\pi$ | `lemnondeg1`, `lemnondeg2` (`gft2.tex:632`), `PGpihat*` |
| `BilinearDuals.lean` | Explicit small-spin dual partitions for $\|\alpha\| \le 4$ | `ex1pt`, `ex1pta`, `ex2pta`, `zz` |

### Propagators, Feynman Integrals & Weyl Invariant Expansions (Sections 2–6)

| Module | Summary | Source Correspondence |
|:--- |:--- |:--- |
| `Propagators.lean` | `lambdaDim`, `numPropagator`, `diffPropagator`, swap/product/derivative/Laplacian identities | Section 2 (`numform`, `partialQ`, `Qbb`, `ex1`, `ex2`) |
| `PropagatorConvolution.lean` | General-spin propagator chain convolution `integral_diffPropagator_chain_convolution` | `gft2.tex:337--343` (`\label{convolution}`) |
| `PropagatorIdentities.lean` | Transition matrix $T^k_\nu$, Fourier transform, distributional Green identity `Qdelta`, chains | `gft2.tex:315--398, 930--935, 1338--1474` |
| `FeynmanGraphs.lean` | `SpinEdge`, `SpinFeynmanGraph`, `scalingWeight`, `feynmanIntegral`, invariance & Fubini | Section 3 (`Adef`, `NGdef`), Sec 7.3 (`sectproduct`) |
| `OnePointIntegrals.lean` | `PeriodSpinGraph`, vertex promotion, and period shift invariance (`lem:period`) | Section 4 (`Pdef`, `lem:period`, `PGG'`) |
| `OrthogonalReflection.lean` | $O(D)$-invariance `IsODInvariant`, Householder reflections, hyperplane induction tools | Sections 4–6 |
| `WeylInvariantTensors.lean` | Weyl's First Fundamental Theorem for $O(D)$ on index tensors | `gft2.tex:475--478` (`\label{PGP}`) |
| `OnePointExpansions.lean` | One-point metric expansion `onePointIntegral_eq_sum_pairTensor0` & graph-algebra duals | Section 4 (`PGP`, `PGpi`, `PGpihat0`) |
| `TwoPointFunctions.lean` | `twoPointIntegral`, scaling (`AGNG`), $O(D-1)$ stabilizer Weyl theorem & real duals | Section 5 (`AGNG`, `AGP`, `PGpi1`) |
| `TwoPointSphereDuality.lean` | Repaired `nu01`, sphere 2-/4-moments, and repaired spin-4 `\label{ex2pt}` duality | Section 5 (`nu01`, `ex2pt`) |
| `TwoPointPeriodLift.lean` | Spin-0 closed period lifts $P_{G,\pi} = P_{G_{\hat\pi}}$ and small-spin examples | `gft2.tex:650--686` (`PGpi1`, `PGpihat`, `AGPhat`, `ex2pta`) |
| `CanonicalFrame.lean` | Three-point integrals, `frameZ1`, `frameZ2`, frame invariants, two-vector stabilizer | Section 6 (`eqzdef`, `eqinvs`, `zij`) |
| `TwoVecStabWeyl.lean` | Two-vector stabilizer $O(D-2)$ Weyl theorem in $\Pi_2$ tensor basis | Section 6 (`fGcomps`, `FG`) |
| `GraphicalFunctions.lean` | `graphicalFunction`, equivalence `fdef`, component uniqueness, explicit spin-1 dual | Section 6 (`fdef0`, `fdef`, `zz`) |

### Symmetries, Effective Laplace PDE, Inversion & Reductions (Sections 7–11)

| Module | Summary | Source Correspondence |
|:--- |:--- |:--- |
| `GraphicalIdentities.lean` | External-edge addition (`sectextedge`, `exextedge`) & `0 ↔ 1` reflection (`z ↦ 1-z`) | Sections 7.1–7.2 (`exextedge`) |
| `GraphicalSymmetries.lean` | Inversion `1 ↔ z` (`z ↦ 1/z`), spin-2 $5\times 5$ matrix (`expermext`), $S_3$, factorization | Sections 7.2–7.3 (`expermext`, `sectproduct`) |
| `EffectiveLaplace.lean` | Wirtinger derivatives, $(\delta_0,\delta_1,\delta_2)$ Lie algebra, invariant chain rule | Section 8.1 (`delta2`, `diffz_zz`, `diff01`) |
| `LaplaceInversion.lean` | Spin effective Laplacian `spinBox`, nilpotent operator split, bootstrap & spin-1/2 inverses | Sections 8.1–8.3 (`boxalpha`, `fF`, `matrix1`, `matrix2`) |
| `LaplaceSpin3Example.lean` | Worked 6D ($\lambda = 2$) spin-3 regular inversion verification (`exampleLong_verify`) | Section 8.2 (`\label{exlong}`, `\label{eqresultlong}`) |
| `AppendEdgeBridge.lean` | Appending weight-1 edges (`axofig4`), Green's identity bridge, first-order `pz2`/`pz0` laws | Section 8.1 (`gft2.tex:917--1011`) |
| `TensorSlotDerivatives.lean` | `z₁` coordinate derivative law (`pz1`) and tensor-slot contraction algebra | Section 8.1 (`gft2.tex:930--1027`) |
| `LaplaceBridgePDE.lean` | Proof of effective Laplacian identity `boxalpha` & append-edge PDE `eqF1fromf` | Section 8.1 (`boxalpha`, `eqF1fromf`) |
| `DarbouxKernel.lean` | Log-Laurent terms, pole regularity, Darboux conjugation, subtraction uniqueness | Section 8.2 (`01expansion`, `inftyexpansion`, `expole`) |
| `StringAndIntegrateZ.lean` | Canonical Sec 8.3 induced/contracted conjectures (`Prop`), weight-$(1-k/\lambda)$ strings, 3-star, $z$-integration | Sections 8.3–8.5 & Section 9 (`0asympt`, `eqappendk`, `fig:3star`, `intz`) |
| `ConstructibleGraphs.lean` | Wiring-preserving `SpinGraphIso`, `(R1)`–`(R4)` (`HasProductFactorization`, `insertTwoPtSubgraph`), `IsLogDivergentThreePt`, `catEye3Pt`, `k4PeriodGraph` | Section 10 (`fig:GFreduction`, `defconstructible`) |
| `YukawaTheory.lean` | Conformal inversion, Clifford Dirac-slash `Y4ids1`, completion, repaired `Y4factor`, `yukawaG1`–`G8`, `G8_614` | Section 11 (`spin0inv`, `spin12inv`, `Y4ids1`, `Y4examples`, `P8`) |
| `YukawaStarTriangle.lean` | 4D Clifford-valued Yukawa star-triangle uniqueness integral identity (`yukawa_starTriangle_identity`) | Section 11 (`fig:yukawaphi4`, `Yukawaphi4.pdf`) |
| `YukawaIdentities.lean` | Graphical spin-reduction identities (`y4ids2_left_triangle_reduction`, `y4ids2_right_house_reduction`) | Section 11 (`fig:Y4ids2`, `Y4ids2.pdf`) |
| `Errata.lean` | Compiling genuine-carrier counterexamples and adjusted formulations for all 5 formalization notes | `gft2.tex:592, 600, 610, 632, 2115` |

## Verification

All modules compile and verify under standard Lean axioms via:
- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2504_05850'`
- `lake exe axioms --module 'Papers.arxiv_2504_05850'`
