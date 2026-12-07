# Stabilizer Ranks, Barnes Wall Lattices and Magic Monotones

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Stabilizer Ranks, Barnes Wall Lattices and Magic Monotones*
by Amolak Ratan Kalra and Pulkit Sinha (`arXiv:2503.04101`, DOI `10.22331/q-2026-07-29-2179`).

All compiled definitions, lemmas, observations, propositions, theorems, and corollaries in
`main.tex` are formalized without `sorry` inside
`namespace Papers.arxiv_2503_04101` and proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom or megatheorem axioms. Two literal
statements in Section 4 that admit concrete counterexamples under the paper's definitions are
accompanied by compiling counterexamples and sharp repairs in `## Formalization Notes`.

## Source & Attribution

- **Title**: *Stabilizer Ranks, Barnes Wall Lattices and Magic Monotones*
- **Author(s)**: Amolak Ratan Kalra, Pulkit Sinha
- **Copyright**: Copyright © 2025 Amolak Ratan Kalra, Pulkit Sinha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.04101 (`arXiv:2503.04101`); DOI: https://doi.org/10.22331/q-2026-07-29-2179
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

Root export module: `Papers/arxiv_2503_04101.lean` (`Papers.arxiv_2503_04101`).

- `Papers/arxiv_2503_04101/Defs.lean`: Clifford and Barnes–Wall Clifford groups, stabilizer
  states, exact and approximate stabilizer rank (`stabilizerRank`, `approxStabilizerRank`),
  stabilizer fidelity (`stabilizerFidelity`), tensor products and powers, magic states
  `ketH` and `ketCS`, `gaussianField` ($\mathbb{Q}(i)$), Gaussian-integer arithmetic facts,
  and the $n$-qubit Barnes–Wall lattice `barnesWallLattice` ($BW_n$) and its dual
  `barnesWallDual` ($BW_n^*$).
- `Papers/arxiv_2503_04101/CliffordActions.lean`: Explicit gate actions, Clifford group
  induction, stabilizer closure under tensor products, and basic stabilizer rank inequalities.
- `Papers/arxiv_2503_04101/StabilizerNormalForm.lean`: Quadratic-affine normal form of
  stabilizer states and constant amplitude magnitude on their computational-basis support.
- `Papers/arxiv_2503_04101/BarnesWall.lean`: Self-duality $BW_n^* = (1+i)^n BW_n$, Clifford
  automorphism invariance, containment of stabilizer states up to phase, and the minimal vector
  bound $\Vert v\Vert \ge 1$ for nonzero $v \in BW_n$.
- `Papers/arxiv_2503_04101/BarnesWallMinimal.lean`: Characterization of unit vectors in $BW_n$
  as stabilizer states up to phase and exact stabilizer fidelity
  $F(\lvert H\rangle^{\otimes n}) = \cos^{2n}(\pi/8)$.
- `Papers/arxiv_2503_04101/LinearLowerBound.lean`: Minkowski lattice/Gram theorem (reusing
  `CslibFrontier.Foundations.Analysis.Lattice.Minimum`), Frobenius–Rayleigh determinant bound
  (reusing `PaperLib.LinearAlgebra.Matrix.FrobeniusRayleigh.GramRayleigh`), upper bound on
  stabilizer extent, lower bound on stabilizer fidelity, and the $\Omega(n / \log n)$ stabilizer
  rank lower bound for states with exponentially large overlap with $\lvert H\rangle^{\otimes n}$.
- `Papers/arxiv_2503_04101/PauliAlgebra.lean`: $n$-qubit Weyl–Pauli operators, symplectic sign
  character, Pauli expectation expansion, Pauli sixth-moment bias `pauliBias`, and the lower bound
  $F(\lvert \psi\rangle)^6 \le \mathrm{pauliBias}(\lvert \psi\rangle)$.
- `Papers/arxiv_2503_04101/PauliBellSampling.lean`: Explicit $8n$-gate, $6n$-qubit Bell difference
  sampling circuit `bellDiffCircuit` (all gates arity $\le 3$, zero ancillas) on
  `CslibFrontier.Computability.Circuit.Quantum.Basic` and exact acceptance probability
  $(1 + \mathrm{pauliBias}(\lvert \psi\rangle)) / 2$.
- `Papers/arxiv_2503_04101/HaarPauliMoments.lean`: Haar-random $n$-qubit state measure `haarQubits`
  (via `TauCeti.Probability.Distributions.Uniform.Sphere.Basic` and
  `TauCeti.Analysis.Complex.Euclidean.Space`), unitary invariance, and the Haar sixth-moment
  Pauli bias bound $\mathbb{E}_{\psi \sim \mu_{\mathrm{Haar}}}[\mathrm{pauliBias}(\psi)] = O(2^{-n})$.
- `Papers/arxiv_2503_04101/PseudorandomDistinguisher.lean`: Repeated independent Bell difference
  sampling circuit `repeatedBellDiffCircuit` and the polynomial-copy, polynomial-gate
  pseudorandomness distinguisher for states of stabilizer rank $O(\log n / \log \log n)$.
- `Papers/arxiv_2503_04101/MagicMonotone.lean`: Exact and approximate Barnes–Wall norms
  `bwNorm` ($\mathcal{N}$) and `approxBwNorm` ($\mathcal{N}_\delta$), proportional minimality,
  finiteness characterization (with counterexample and sharp repair), GCD characterization,
  Clifford invariance, multiplicativity, exponential growth, and $\mathbb{Z}[i]/(1+i)^n$ values.
- `Papers/arxiv_2503_04101/MagicMonotoneMeasure.lean`: Single-qubit Pauli measurement monotonicity
  (uniform-outcome divisibility, counterexample to the literal expectation claim, and sharp
  unweighted-sum and existing-outcome repairs), bundled `thm_magic_props`, lattice approximation
  lemmas, and $\mathcal{N}_{\delta + \delta_0}(\lvert \psi\rangle) \le 2 \chi_\delta(\lvert \psi\rangle) / \delta_0^2$.
- `Papers/arxiv_2503_04101/MagicMonotoneCS.lean`: Exact `CS`-gate count lower bounds via
  $\mathcal{N}$ for unitary circuits, clean-ancilla circuits, and adaptive Clifford + `CS` +
  Pauli-measurement protocols, plus tightness witnessed by $\lvert CS\rangle^{\otimes m}$.
- `Papers/arxiv_2503_04101/FidelityAmplification.lean`: Relative error `relError`, Clifford
  invariance, single-step and iterated fidelity amplification for $\lvert H\rangle^{\otimes n}$,
  decomposition composition, recovery of the $O(2^{0.23 n})$-rank decomposition, and even-Hadamard
  Barnes–Wall lattice approximations.
- `Papers/arxiv_2503_04101/ProductStates.lean`: Finite families of subspaces `VkSpaces` and
  `WkSpaces`, minimal $W_k$-subspace observations, and openness, density, and existence of
  $n$-qubit product states of maximal exact stabilizer rank $2^n$.

## Upstream Libraries Reused

- **Mathlib**: `GaussianInt`, `EuclideanSpace`, `Matrix.unitaryGroup`, `Subgroup.closure`,
  `Submodule.orthogonalProjectionOnto`, `ProbabilityTheory.stdGaussian`, and multivariate real
  Gaussian measures.
- **TauCeti**: `TauCeti.complexToRealEuclidean`, `TauCeti.Probability.uniformSphereMeasure`,
  `TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm`,
  `TauCeti.Probability.stdGaussian_map_norm`, `TauCeti.integrable_pow_gaussianReal`, and
  `TauCeti.integral_sub_pow_two_mul_gaussianReal`.
- **CslibFrontier**: `CslibFrontier.Computability.Circuit.Quantum.Basic` (`Qubits`, `Gate`,
  `PlacedGate`, `Circuit`, `place`, `unitaryEquiv`, `measureProb`, `Gate.hadamard`, `Gate.cnot`,
  `Gate.ofPerm`), `CslibFrontier.Computability.Circuit.Quantum.PhaseGates` (`Gate.cs`), and
  `CslibFrontier.Foundations.Analysis.Lattice.Minimum` (Minkowski's theorem for lattices).
- **PaperLib**: `PaperLib.LinearAlgebra.Matrix.FrobeniusRayleigh.GramRayleigh`
  (`det_le_exp_mul_minEigenval`).

## Main Results

All declarations live in `namespace Papers.arxiv_2503_04101`.

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Defs: $\chi, \chi_\delta, F$, Clifford group, stabilizer states (`main.tex:267-306`) | `Papers.arxiv_2503_04101.stabilizerRank`, `approxStabilizerRank`, `stabilizerFidelity`, `cliffordGroup`, `IsStabilizerState` | Pure state $\psi \in \mathbb{C}^{2^n}$ and error $\delta \in \mathbb{R}$; exact match on `Qubits n` with no extra typeclass restrictions. | Exact/approximate stabilizer rank via `sInf`, stabilizer fidelity via `sSup`, Clifford subgroup generated by $S, H, \mathrm{CNOT}$, and orbit of $\lvert 0^n\rangle$. | `Qubits`, `Matrix.unitaryGroup`, `place`, `Gate.hadamard`, `Gate.cnot`, `gateS`, `ketZero` | Non-vacuous on `ketZero`, `ketH`, `ketCS`; `sInf`/`sSup` boundedness and attainment proved in `CliffordActions` and `BarnesWallMinimal`. | `FAITHFUL` |
| Fact: $F(\lvert H\rangle^{\otimes n}) = \cos^{2n}(\pi/8)$ (`main.tex:313-315`) | `Papers.arxiv_2503_04101.stabilizerFidelity_ketHPow` | Any $n \in \mathbb{N}$; matches source identically. | `stabilizerFidelity (ketHPow n) = Real.cos (Real.pi / 8) ^ (2 * n)`. | `stabilizerFidelity`, `ketHPow`, `ketH` | Proved unconditionally from minimal-vector structure of $BW_n$; non-degenerate for all $n \ge 1$. | `FAITHFUL` |
| Defs & Facts: $\mathbb{Z}[i]$ divisibility, gcd, primes, UFD, Bézout (`main.tex:324-355`) | `Papers.arxiv_2503_04101.isUnit_gaussianInt_iff_norm_eq_one`, `gaussianInt_irreducible_dvd_mul`, `gaussianInt_uniqueFactorization`, `gaussianInt_bezout` | Arbitrary $a, b, p \in \mathbb{Z}[i]$ with `Irreducible p`; matches source identically. | Unit norm criterion, Euclid's lemma, unique factorization (`UniqueFactorizationMonoid`), and Bézout identity in `GaussianInt`. | Mathlib `GaussianInt` (`EuclideanDomain`) | Canonical Mathlib `GaussianInt` carrier; zero duplicate ring definitions. | `FAITHFUL` |
| Def & Facts: $BW_n$, $BW_n^*$, automorphisms, stabilizer inclusion, minimal vectors (`main.tex:360-411`) | `Papers.arxiv_2503_04101.barnesWallLattice`, `barnesWallDual`, `mem_barnesWallLattice_iff_dual`, `bwCliffordGroup_mapsTo_barnesWallLattice`, `isStabilizerState_mem_barnesWallLattice_upToPhase`, `norm_ge_one_of_mem_barnesWallLattice`, `norm_eq_one_iff_isStabilizerStateUpToPhase` | Arbitrary $n \in \mathbb{N}$, $v \in \mathbb{C}^{2^n}$ (nonzero for $\Vert v\Vert \ge 1$), $U \in \mathrm{BWClifford}_n$; matches source identically. | Self-duality $v \in BW_n \iff \forall a \in BW_n^*, \langle a \mid v\rangle \in \mathbb{Z}[i]$, automorphism invariance, stabilizer inclusion up to phase, and $\Vert v\Vert \ge 1$ with equality iff stabilizer state up to phase. | `ketTilde`, `barnesWallLattice`, `barnesWallDual`, `bwCliffordGroup`, `IsStabilizerStateUpToPhase` | Non-zero guard on $\Vert v\Vert \ge 1$ prevents the $v=0$ junk case; verified on `ketZero`, `ketCS`, and stabilizer states. | `FAITHFUL` |
| Thm `minkowski`: Minkowski's theorem (`main.tex:414-417`) | `Papers.arxiv_2503_04101.minkowski_lattice`, `minkowski_gram` | $d$ linearly independent generators $b_1, \dots, b_d$ of a $\mathbb{Z}$-lattice in $\mathbb{R}^d$ (or Gram matrix $G$ of real vectors). | Exists nonzero $v \in L$ with $\Vert v\Vert^2 \le d \cdot \lvert \det B\rvert^{2/d}$ (and $\Vert \sum a_i v_i\Vert^2 \le d \cdot (\det G)^{1/d}$). | `CslibFrontier.Foundations.Analysis.Lattice.Minimum`, `Matrix.det` | Reuses canonical upstream Minkowski theorem; non-vacuous on standard orthonormal lattice. | `FAITHFUL` |
| Claim: $\det(G) \le e \cdot \lambda_{2k}$ (`main.tex:457-459`) | `Papers.arxiv_2503_04101.det_le_exp_mul_minEigenval` | Real symmetric PSD Gram matrix $G$ with $\mathrm{tr}(G) \le 2k$ and unit diagonal / smallest eigenvalue $\lambda_{2k}$. | $\det G \le e \cdot \lambda_{2k}$ (via $\det G \le e^{\mathrm{tr}(G) - \lambda_{\min}} \lambda_{\min}$). | `PaperLib.LinearAlgebra.Matrix.FrobeniusRayleigh.GramRayleigh` | Directly instantiates canonical PaperLib Rayleigh–determinant theorem with exact constants. | `FAITHFUL` |
| Thm `thm_extent_vs_rank` / `thm_extent_vs_rank_restated` (`main.tex:177-180, 426-429`) | `Papers.arxiv_2503_04101.thm_extent_vs_rank`, `thm_extent_vs_rank_restated` | Unit state $\phi = \sum_{j=1}^k c_j s_j$ with linearly independent stabilizer states $s_j$ (and $\alpha \le \sum \lvert c_j\rvert$ in restated form). | $\sum_{j=1}^k \lvert c_j\rvert \le \sqrt{e} \cdot (2k)^{(2k+1)/2}$. | `IsStabilizerState`, `LinearIndependent`, `Qubits` | Linear independence matches the source statement's reduced decomposition; non-vacuous on `ketH`, `ketZero`. | `FAITHFUL` |
| Thm `thm_fid_vs_rank` (`main.tex:182-184, 470-474`) | `Papers.arxiv_2503_04101.thm_fid_vs_rank`, `thm_fid_vs_rank_asymptotic` | Unit pure states $\phi, \psi \in \mathbb{C}^{2^n}$ (and constant $\gamma > 0$ for the $\Omega(n / \log n)$ asymptotic consequence). | $\lvert \langle \phi \mid \psi\rangle\rvert / \sqrt{F(\phi)} \le \sqrt{e} \cdot (2 \chi(\psi))^{(2\chi(\psi)+1)/2}$; if $\ge 2^{\gamma n}$ then $\chi(\psi) \ge C n / \log n$. | `stabilizerFidelity`, `stabilizerRank`, `Qubits` | Zero extra hypotheses beyond unit norms; non-vacuous on $\phi = \psi = \lvert H\rangle^{\otimes n}$. | `FAITHFUL` |
| Cor: Linear-over-log lower bound (`main.tex:186-188`) | `Papers.arxiv_2503_04101.cor_linear_over_log_ketHPow` | Constant $c > \cos^2(\pi/8)$, unit state $\psi$ with $F(\psi, \lvert H\rangle^{\otimes n}) \ge c^n$. | Exists $C > 0, N_0$ such that $\chi(\psi) \ge C \cdot n / \log n$ for all $n \ge N_0$. | `pureFidelity`, `ketHPow`, `stabilizerRank` | Exact constant threshold $\cos^2(\pi/8)$; verified jointly satisfiable by $\psi = \lvert H\rangle^{\otimes n}$ for any $c \in (\cos^2(\pi/8), 1]$. | `FAITHFUL` |
| Cor: Pseudorandomness distinguisher (`main.tex:190-196`) | `Papers.arxiv_2503_04101.cor_pseudorandom_distinguisher`, `repeatedBellDiffCircuit`, `bellDiffCircuit`, `haarQubits`, `integral_pauliBias_haarQubits_le` | Constant $C > 0$; unit state $\psi$ with $\chi(\psi) \le C \log n / \log \log n$ vs. Haar-random $\psi \sim \mu_{\mathrm{Haar}}$. | Exists polynomial degree $D$ and $N_0$ such that the explicit $(8n \cdot 32 n^{2D+1})$-gate unitary circuit (`arity ≤ 3`, $0$ ancillas) on $6 \cdot 32 n^{2D+1}$ copies accepts low-rank states with prob $\ge 1 - 1/n$ and Haar-random states with average prob $\le 1/n$. | `Circuit`, `measureProb`, `haarQubits`, `uniformSphereMeasure`, `pauliBias`, `stabilizerRank` | Genuine unitary circuit carrier in `CslibFrontier` and genuine Haar measure via `TauCeti`; zero oracles or hidden ancillas. | `FAITHFUL` |
| Defs `def_bw_norm`, `def_approx_bw_norm`, Prop. minimality (`main.tex:203-205, 496-517`) | `Papers.arxiv_2503_04101.bwNorm`, `approxBwNorm`, `IsPropMinimal` | Arbitrary vector $\phi \in \mathbb{C}^{2^n}$ (unit $\phi$ for $\mathcal{N}_\delta$) and $\delta \in \mathbb{R}$. | $\mathcal{N}(\phi) = \inf \{ \Vert c \phi\Vert^2 \mid c \ne 0, c\phi \in BW_n\}$ in `ℝ≥0∞`, $\mathcal{N}_\delta$ with $\Vert \psi\Vert \le \delta \Vert \phi\Vert$, and proportional minimality predicate. | `barnesWallLattice`, `sInf` on `ENNReal` | Uses `ENNReal` so infinite norm is exact `⊤` with no junk real value; agrees with `bwNorm ketCS = 2`. | `FAITHFUL` |
| Lemma: Finiteness of $\mathcal{N}(\phi)$ (`main.tex:519-521`) | `Papers.arxiv_2503_04101.lem_bwNorm_fin_literal_counterexample`, `bwNorm_lt_top_iff_ratios_mem_gaussianField`, `bwNorm_lt_top_iff_comp_ratios_mem_gaussianField` | Nonzero $\phi \in \mathbb{C}^{2^n}$; literal statement tested across all stabilizer states, repaired to unit $BW_n$ stabilizer representatives (equivalently computational-basis ratios). | Literal statement refuted on $\lvert 0\rangle$ with $\lvert 0\rangle, \lvert +\rangle$ (ratio $\sqrt{2} \notin \mathbb{Q}(i)$); sharp iff proved for $BW_n$ stabilizer representatives and computational-basis ratios. | `bwNorm`, `gaussianField`, `IsStabilizerState`, `barnesWallLattice` | Concrete $n=1$ counterexample proved under standard Lean axioms; sharp repair supports all downstream proofs. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Lemma `lem_gcd_prop_min` (`main.tex:531-533`) | `Papers.arxiv_2503_04101.lem_gcd_prop_min` | Nonzero $\phi \in BW_n$. | `IsPropMinimal φ ↔ IsUnit (Finset.univ.gcd fun x ↦ bwDualCoord φ hφ x)` (gcd of $(1-i)^n \langle \tilde{\mathbf{x}} \mid \phi\rangle$ is a unit in $\mathbb{Z}[i]$). | `IsPropMinimal`, `bwDualCoord`, `Finset.gcd`, `GaussianInt` | `IsUnit` captures gcd $= 1$ up to units $\{\pm 1, \pm i\}$ in $\mathbb{Z}[i]$; non-vacuous on `ketZero`, `ketCS`. | `FAITHFUL` |
| Thm `thm_magic_props` / `propertiesofN` (i)–(v), (vii) (`main.tex:210-222, 548-561`) | `Papers.arxiv_2503_04101.bwNorm_clifford`, `approxBwNorm_clifford`, `one_le_bwNorm`, `bwNorm_eq_one_iff_isStabilizerStateUpToPhase`, `bwNorm_tensorState`, `bwNorm_tensorPower`, `bwNorm_tensorPower_exp_growth`, `bwNorm_uniform_pauli_measure`, `bwNorm_eq_top_or_gaussianInt_div` | Clifford $U$, unit/nonzero states $\phi, \psi$, finite norms for (iii), non-stabilizer for (iv), uniform Pauli measurement for (v). | Clifford invariance of $\mathcal{N}, \mathcal{N}_\delta$; $\mathcal{N} \ge 1$ with equality iff stabilizer state up to phase; multiplicativity; $2^{\Omega(k)}$ growth; uniform Pauli divisibility; values $\infty$ or $c / (1+i)^n$. | `bwNorm`, `approxBwNorm`, `cliffordGroup`, `tensorState`, `tensorPower`, `pauliMeasureUnnorm`, `GaussianInt` | Exact domain guards ($\phi \ne 0$, finite norms in (iii)); non-vacuous on `ketCS`, `ketZero`. | `FAITHFUL` |
| Thm `thm_magic_props` / `propertiesofN` (vi) (`main.tex:219, 558`) | `Papers.arxiv_2503_04101.thm_magic_props_vi_literal_counterexample`, `bwNorm_pauli_measure_sum_le`, `bwNorm_pauli_measure_exists_le`, `thm_magic_props` | Nonzero $\phi \in \mathbb{C}^{2^{n+1}}$, qubit $j$, Pauli basis $P \in \{X, Y, Z\}$. | Literal expectation bound $\mathbb{E}[\mathcal{N}(\psi)] \le \mathcal{N}(\phi)$ refuted on the normalized 2-qubit state proportional to $(1+i)^{-1}\lvert 00\rangle + \lvert 01\rangle + (1+i)^{-1}\lvert 10\rangle \in BW_2$ ($\mathcal{N} = 2$, $p_0 = 3/4, \mathcal{N}_0 = 3$, $p_1 = 1/4, \mathcal{N}_1 = 1$, $\mathbb{E}[\mathcal{N}] = 5/2 > 2$); sharp repair $\mathcal{N}(\phi_0) + \mathcal{N}(\phi_1) \le 2\mathcal{N}(\phi)$ and $\exists b, p_b > 0 \wedge \mathcal{N}(\phi_b) \le \mathcal{N}(\phi)$ proved. | `bwNorm`, `PauliBasis`, `pauliMeasureUnnorm`, `pauliMeasureProb` | Concrete counterexample verified under standard Lean axioms; sharp repair directly powers adaptive `CS`-count theorem. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Lemma & Cor `cor_vec_latt_approx` (`main.tex:599-646`) | `Papers.arxiv_2503_04101.lem_z_lattice_approx`, `cor_vec_latt_approx` | $k$ unit vectors $v_1, \dots, v_k$ in a real inner product space (resp. `Qubits n`) and coefficients $c$. | Exists integer (resp. `GaussianInt`) combination within Euclidean distance $\sqrt{k}$ (resp. $\sqrt{2k}$). | `InnerProductSpace`, `Qubits`, `GaussianInt`, `TauCeti.complexToRealEuclidean` | Universe-polymorphic real lemma; verified non-vacuous for arbitrary $k$. | `FAITHFUL` |
| Thm `thm_monotone_vs_rank` (`main.tex:236-238, 648-660`) | `Papers.arxiv_2503_04101.thm_monotone_vs_rank` | Unit $\phi \in \mathbb{C}^{2^n}$, $\delta \ge 0$, $\delta_0 > 0$ (generalizes source $\delta > 0$ to $\delta \ge 0$). | $\mathcal{N}_{\delta + \delta_0}(\phi) \le 2 \chi_\delta(\phi) / \delta_0^2$. | `approxBwNorm`, `approxStabilizerRank` | Handles $\delta = 0$ cleanly as well as $\delta > 0$; non-vacuous on `ketZero`, `ketCS`. | `GENERALIZES` |
| Thm `thm_monotone_CS_count` (`main.tex:226-232, 673-686`) | `Papers.arxiv_2503_04101.thm_monotone_CS_count_unitary`, `thm_monotone_CS_count_unitary_ancilla`, `thm_monotone_CS_count_adaptive`, `thm_monotone_CS_count_tight` | Exact preparation of $\phi$ from $\lvert 0^n\rangle$ by a unitary Clifford+`CS` circuit (with or without clean ancillas) or adaptive Clifford+`CS`+Pauli-measurement protocol with $m$ `CS` gates. | Unitary / clean-ancilla: $\mathcal{N}(\phi) = d \in \mathbb{N}$ with $d \mid 2^m$; adaptive: $\mathcal{N}(\phi) \le 2^m$; tightness witnessed by $\lvert CS\rangle^{\otimes m}$ achieving $\mathcal{N} = 2^m$. | `CliffordCSCircuit`, `AdaptiveCliffordCSProg`, `bwNorm`, `ketCS`, `gateCS` | Concrete inductive circuit/protocol semantics; tightness witness `thm_monotone_CS_count_tight` proves joint non-vacuity for all $m$. | `FAITHFUL` |
| Def `eqn_error` & Obs (`main.tex:695-705`) | `Papers.arxiv_2503_04101.relError`, `relError_eq_trace`, `obs_clifford_preserves_relError` | Unit state $\phi$ and approximation $\psi'$ with $\langle \phi \mid \psi'\rangle \ne 0$, Clifford $U$. | $\mathrm{relError}(\phi, \psi') = \mathrm{Tr}((I - \lvert \phi\rangle\langle\phi\rvert)\lvert\psi'\rangle\langle\psi'\rvert) / \lvert \langle \phi \mid \psi'\rangle\rvert^2$; Clifford transformation preserves relative error and rank. | `ketBra`, `Matrix.trace`, `cliffordGroup`, `stabilizerRank` | Matches trace formula verbatim (`relError_eq_trace`); guarded against zero overlap. | `FAITHFUL` |
| Lemma `lem_fid_amp` & Thm `thm_error_amp` (`main.tex:244-246, 707-738`) | `Papers.arxiv_2503_04101.lem_fid_amp`, `thm_error_amp` | Approximation $\psi'$ of $\lvert H\rangle^{\otimes n}$ with $\langle H^{\otimes n}\mid \psi'\rangle \ne 0$, $\chi(\psi') \le k$, relative error $\le \epsilon$, and factor $\alpha \ge 1$. | Single step gives rank $\le 2k$ and relative error $\le \epsilon / 2$; iterated gives rank $\le 2\alpha k$ and relative error $\le \epsilon / \alpha$. | `ketHPow`, `relError`, `stabilizerRank`, `hadamardMask` | Exact constant $2\alpha k$ matches ceiling power of $2$; non-vacuous on $\psi' = \lvert 0^n\rangle$. | `FAITHFUL` |
| Cor `cor_decomp_compose` & Bravyi–Gosset recovery (`main.tex:252-256, 741-750`) | `Papers.arxiv_2503_04101.cor_decomp_compose`, `cor_bravyi_gosset_recovery` | Unit $\phi \in \mathbb{C}^{2^m}$ with $\langle H^{\otimes m}\mid\phi\rangle \ne 0$, $\chi(\phi) \le k$, relative error $\le \delta$, target $\epsilon_0 > 0$. | Exists $\psi \in \mathbb{C}^{2^{mn}}$ with relative error $\le \epsilon_0$ and rank $\le \max(1, 2/\epsilon_0)(k(1+\delta))^n$; specializing to $\lvert 0\rangle$ yields rank $\le 2 \cdot 2^{0.23 n}$ with relative error $\le 1$. | `tensorPower`, `ketHPow`, `relError`, `stabilizerRank` | Explicit constant $\max(1, 2/\epsilon_0)$; recovery proved numerically without axioms. | `FAITHFUL` |
| Lemma (Informal): Lattice approximation of $\lvert H\rangle^{\otimes n}$ (`main.tex:764-783`) | `Papers.arxiv_2503_04101.evenHadamardIter`, `evenHadamardIter_mem_barnesWallLattice`, `evenHadamardIter_avg_norm_sq`, `lem_lattice_approx_ketHPow` | $n \ge 1$ (`n = 0` edge case noted in `## Formalization Notes`), $T = \lceil n \log_2 \sec^2(\pi/8)\rceil$. | Even-Hadamard iteration stays in $BW_n$, has exact average squared norm $4^T(\cos^{2n}(\pi/8)+\sin^{2n}(\pi/8)) + 2^T(1-\cos^{2n}(\pi/8)-\sin^{2n}(\pi/8))$, and yields $v \in BW_n$ with $\Vert v\Vert^2 \le 10 \cdot 2^{0.23 n}$ and relative error $\le 2$. | `EvenSubset`, `evenHadamardIter`, `barnesWallLattice`, `ketHPow`, `relError` | Explicit $n \ge 1$ hypothesis required because $\lvert H\rangle^{\otimes 0} = \lvert H^\perp\rangle^{\otimes 0}$; non-vacuous for all $n \ge 1$. | `FAITHFUL` |
| Obs 1–2, Lemmas 1–2, Thms `thm_product_state_exist` & `thm_product_state_dense` (`main.tex:259-261, 793-869`) | `Papers.arxiv_2503_04101.obs_Wk_eq_iInf`, `obs_minWkSpace`, `lem_ball_subset_minWkSpace`, `lem_subspace_eq_top_of_contains_open_product`, `thm_product_state_dense`, `thm_product_state_exist` | Arbitrary $n \in \mathbb{N}$ (and $k \le 2^n$ for subspace lemmas). | $W_k$-subspaces are intersections of containing $V_k$-subspaces; minimal $W_k$ subspace exists; open ball in product states forces containment/full span; product states of exact stabilizer rank $2^n$ form an open dense subset of `ProductStateSet n` and hence exist for every $n$. | `ProductStateSet`, `IsProductState`, `maxRankProductStates`, `VkSpaces`, `WkSpaces`, `minWkSpace`, `stabilizerRank` | Genuine subspace topology on `ProductStateSet n ⊆ Qubits n`; non-vacuous for every $n \in \mathbb{N}$. | `FAITHFUL` |

*Note*: Section 7 (`main.tex:872-915`) lists five open problems for future research rather than theorems, so they are outside the theorem inventory.

## Formalization Notes

Three minor precision adjustments arose when translating the compiled statements of
`arXiv:2503.04101` (`main.tex`) into Lean 4. All three are
resolved cleanly within the paper's own proof strategy, and all downstream results are proved
unconditionally under standard Lean axioms.

1. **Finiteness criterion for $\mathcal{N}$ (`main.tex:519-521`)**: The lemma states that
   $\mathcal{N}(\lvert \phi\rangle) < \infty$ if and only if the ratios of the inner products
   $\langle s_1 \mid \phi\rangle / \langle s_2 \mid \phi\rangle$ along any two stabilizer states
   lie in $\mathbb{Q}(i)$. Because stabilizer states are defined as orbits of the Clifford group
   generated by $S, H, \mathrm{CNOT}$ (`main.tex:286-306`), they lie in $BW_n$ only *up to a global
   phase* (`main.tex:406-408`): for $n = 1$, taking $\lvert \phi\rangle = \lvert 0\rangle$
   (which has $\mathcal{N}(\lvert 0\rangle) = 1 < \infty$), $\lvert s_1\rangle = \lvert 0\rangle$,
   and $\lvert s_2\rangle = \lvert +\rangle = H\lvert 0\rangle$ gives ratio
   $\langle 0 \mid 0\rangle / \langle + \mid 0\rangle = \sqrt{2} \notin \mathbb{Q}(i)$. This is
   recorded in `Papers.arxiv_2503_04101.lem_bwNorm_fin_literal_counterexample`. The proof at
   `main.tex:522-528` uses unit stabilizer representatives that belong to $BW_n$ itself (such as
   $e^{-i\pi/4}\lvert +\rangle$); under that convention—and equivalently for computational-basis
   amplitude ratios—the characterization holds verbatim and is proved in
   `Papers.arxiv_2503_04101.bwNorm_lt_top_iff_ratios_mem_gaussianField` and
   `Papers.arxiv_2503_04101.bwNorm_lt_top_iff_comp_ratios_mem_gaussianField`.

2. **Non-uniform Pauli measurement monotonicity (`main.tex:219, 558`)**: Item (vi) of Theorem
   `thm_magic_props` / `propertiesofN` states that for a non-uniform single-qubit Pauli
   measurement, $\mathbb{E}[\mathcal{N}(\lvert \psi\rangle)] \le \mathcal{N}(\lvert \phi\rangle)$.
   For $n = 2$, measuring qubit $0$ in the $Z$ basis on the normalized state $\lvert \phi\rangle$
   proportional to
   $\lvert \phi'\rangle = (1+i)^{-1}\lvert 00\rangle + \lvert 01\rangle + (1+i)^{-1}\lvert 10\rangle \in BW_2$
   gives $\mathcal{N}(\lvert \phi\rangle) = 2$, outcome probabilities $p_0 = 3/4$ and $p_1 = 1/4$,
   and post-measurement Barnes–Wall norms $\mathcal{N}(\lvert \phi_0\rangle) = 3$ and
   $\mathcal{N}(\lvert \phi_1\rangle) = 1$, so
   $p_0 \mathcal{N}(\lvert \phi_0\rangle) + p_1 \mathcal{N}(\lvert \phi_1\rangle) = 5/2 > 2 = \mathcal{N}(\lvert \phi\rangle)$.
   This counterexample is proved in
   `Papers.arxiv_2503_04101.thm_magic_props_vi_literal_counterexample`. Notably, the authors'
   proof at `main.tex:591-593` establishes the sharp unweighted-sum bound
   $\mathcal{N}(\lvert \phi_0\rangle) + \mathcal{N}(\lvert \phi_1\rangle) \le 2\mathcal{N}(\lvert \phi\rangle)$
   (proved as `Papers.arxiv_2503_04101.bwNorm_pauli_measure_sum_le`), which immediately yields
   the existence of a positive-probability outcome $b \in \{0, 1\}$ with
   $\mathcal{N}(\lvert \phi_b\rangle) \le \mathcal{N}(\lvert \phi\rangle)$
   (`Papers.arxiv_2503_04101.bwNorm_pauli_measure_exists_le`). This sharp repair is precisely
   what is needed to prove the adaptive `CS`-gate count lower bound
   `Papers.arxiv_2503_04101.thm_monotone_CS_count_adaptive` unconditionally.

3. **Zero-qubit edge case in Section 5.1 (`main.tex:764-783`)**: In the informal lattice
   approximation lemma for $\lvert H\rangle^{\otimes n}$, the exact average squared-norm identity
   `Papers.arxiv_2503_04101.evenHadamardIter_avg_norm_sq` and resulting bound
   `Papers.arxiv_2503_04101.lem_lattice_approx_ketHPow` take the natural hypothesis $n \ge 1$,
   because at $n = 0$ the two basis states $\lvert H\rangle^{\otimes 0}$ and
   $\lvert H^\perp\rangle^{\otimes 0}$ coincide rather than being distinct orthogonal vectors.
