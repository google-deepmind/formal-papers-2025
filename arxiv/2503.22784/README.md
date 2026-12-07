# Geometry and Stability of Species Complexes: Larger Species Speciate Less Often

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Amaury Lambert, Emmanuel Schertzer, and
Yannic Wenzel, *"Geometry and stability of species complexes: larger species speciate less often"*,
`arXiv:2503.22784v3`.

## Scope

- **Verified scope**: All mathematical definitions, constructions, intermediate lemmas, propositions,
  theorems, and corollaries compiled in `main.tex` (up to
  `\end{document}`) are formalized in `Papers/arxiv-2503.22784/` with zero `sorry`s, under
  **standard Lean axioms only** (`propext`, `Classical.choice`, `Quot.sound`).
- **Non-formalized heuristic / simulation sections**: Empirical simulation plots, numerical
  optimization searches (`L-BFGS-B`), and the unproved heuristic discussions in Sections 5, 7, and
  8 and Supplementary Information Section 3 (the Section 5 ring-species simulations, random
  Beta/expander heuristic, and piecewise-deterministic Markov fluctuating-migration simulations) are
  not formal mathematical theorems in the source preprint; deterministic results proved or
  analytically derived in Sections 5–7 and SI Section 2 (such as the large-$N$ collapse remarks and
  quantitative $O(1/N)$ homogenization under uniformly positive effective migration) are formalized
  in `SymmetryBreaking.lean`.
- **Compiled-source discrepancies**: Five self-contained discrepancies found in
  `arXiv:2503.22784v3` are documented with verified counterexamples and repaired statements in
  [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Geometry and stability of species complexes: larger species speciate less often*
- **Author(s)**: Amaury Lambert, Emmanuel Schertzer, Yannic Wenzel
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/2503.22784 (`arXiv:2503.22784v3`); arXiv q-bio.PE (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes)
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture (`Papers.arxiv_2503_22784`)

| Module | Contents | Source Sections / Labels |
| :--- | :--- | :--- |
| [Partitions.lean](Papers/arxiv_2503_22784/Partitions.lean) | Allelic partitions $\mathcal{P}_N$, Bell cardinality $B_N$, $s_i$, $\sigma_{j \to i}$, $f_\pi$, $P^L_{ij}$, $A(\vec{\rho})$, multi-locus generator $Q^L$, `PropGen`, `MajGen` integrand bound, Errata 1–2 counterexamples, and proximity projection | Sec. 2 (`chap:model`), SI Sec. 1.1 (`PropGen`, `MajGen`) |
| [AllelicTypes.lean](Papers/arxiv_2503_22784/AllelicTypes.lean) | Allelic type matrix $(A_{i,K})$ to partition map, `eq:def_genprox`, and exact $\pm 1/L$ single-event jump formulas | Sec. 2 (`chap:model`, `eq:def_genprox`), SI Sec. 1.1 |
| [EquilibriaStability.lean](Papers/arxiv_2503_22784/EquilibriaStability.lean) | Unordered pairs `SymPair N`, proximity drift `proximityDrift` / `pairDrift`, Jacobian `pairJacobian`, Fréchet differentiability, Poincaré–Lyapunov stability, 2-population reduction, instability vs. irreversibility, and bistability for $h(x) = x^a$ | Sec. 3 (`chap:ODE_Dual`, `eq:ODE`, `eq:ODE_dim2`), Sec. 4 (`sec:2pop`, `eq:FxPtPb_dim2`–`eq:irrev`), SI Sec. 2 |
| [DualGraphDecomposition.lean](Papers/arxiv_2503_22784/DualGraphDecomposition.lean) | Dual effective migration graph $M^{\mathrm{eq}}$, directed/bidirected/threshold-free transitivity, directed `Fin 3` Erratum 4 counterexamples, block-diagonal Hurwitz stability decomposition, and nonlinear local exponential decay | Sec. 5 (`chap:with_threshold`), SI Sec. 2 (`def:results`, `rem:transitivity`, `rem:glob_loc`, `prop:glob_loc`) |
| [SymmetryBreaking.lean](Papers/arxiv_2503_22784/SymmetryBreaking.lean) | Uniform equilibria stability, two-cluster subspecies equilibria, friendship-graph equilibria + Erratum 5 counterexample, continuous-`h` $N$-collapse + `Fin 5` joint witness, temporary-isolation trajectory, and $O(1/N)$ homogenization | Sec. 5–7, SI Sec. 2 (`prop:stabcplt`, `prop:sym_break_1`, `prop:sym_break_2`, `rem:sym_break`) |
| [UniformizedJumpPath.lean](Papers/arxiv_2503_22784/UniformizedJumpPath.lean) | Time-inhomogeneous Poisson-uniformized CTMC sample paths, measurability, càdlàg regularity, absorbing-set invariance, and step-integral identities | Infrastructure for SI Sec. 1.2 & Sec. 2 |
| [UniformizedJumpLaw.lean](Papers/arxiv_2503_22784/UniformizedJumpLaw.lean) | Forward transition semigroup law `markovEvolution`, hitting-time Laplace calculus, and coalescing pair generator | Infrastructure for SI Sec. 1.2 & Sec. 2 |
| [Duality.lean](Papers/arxiv_2503_22784/Duality.lean) | Nonlinear Moran flow, forward Kolmogorov ODE, backward coalescing lineages, dynamical duality, Erratum 3 counterexamples, and direct ODE projection | Sec. 3, SI Sec. 1.2 (`KolmForw`, `prop:DynDual`, `DualRel`, `cor:ODE`) |
| [DualityEquilibria.lean](Papers/arxiv_2503_22784/DualityEquilibria.lean) | Converse dual derivation of master ODE, canonical $\Lambda$-free & $C^1$ duality interfaces, coalescing equilibrium fixed-point equation, probabilistic transitivity, and $N=2$ Laplace formula | Sec. 4–5, SI Sec. 1.2 (`cor:ODE`), SI Sec. 2 (`thm:FixPtPb`, `app:FxPtPb`, `rem:transitivity`) |
| [UniformizedCtmc.lean](Papers/arxiv_2503_22784/UniformizedCtmc.lean) | General finite-state uniformized CTMC in `SkorokhodSpace`, càdlàg regularity, and single-law Skorokhod compactness/tightness | Infrastructure for SI Sec. 1.1 |
| [DynkinMartingale.lean](Papers/arxiv_2503_22784/DynkinMartingale.lean) | Natural uniformized filtration, Markov semigroup transition identity, Dynkin martingale, and predictable quadratic-variation martingale | Infrastructure for SI Sec. 1.1 |
| [DynkinStopping.lean](Papers/arxiv_2503_22784/DynkinStopping.lean) | Continuous-time Doob $L^2$ maximal inequality and bounded optional stopping quadratic-variation isometry | Infrastructure for SI Sec. 1.1 |
| [MeanFieldQuadVar.lean](Papers/arxiv_2503_22784/MeanFieldQuadVar.lean) | Canonical $L$-locus CTMC, `ConvQuadVar` martingale quadratic-variation bound $O(1/L)$, and pathwise Grönwall $L^2$-supremum coupling | SI Sec. 1.1 (`ConvQuadVar`, `GenMtg`, `MajGen`) |
| [MeanFieldTightness.lean](Papers/arxiv_2503_22784/MeanFieldTightness.lean) | Aldous–Rebolledo stopping-time second-moment increment estimates and unconditional Skorokhod $J_1$ tightness across all $L \ge 1$ | SI Sec. 1.1 (`CorConvSub`) |
| [MeanFieldLimit.lean](Papers/arxiv_2503_22784/MeanFieldLimit.lean) | ODE uniqueness for partition and proximity equations, weak convergence in `SkorokhodSpace` for $\vec{X}^L \Rightarrow \vec{X}$ and $P^L \Rightarrow P$, i.i.d. initial loci, and $C^1$ specializations | SI Sec. 1 (`thm:mast_eq`, `eq:EqSystemPij`, `thm:conv-L`, `ast`) |

## Formalization Notes

The items below record mathematical discrepancies found in the compiled text of Amaury Lambert,
Emmanuel Schertzer, and Yannic Wenzel, *"Geometry and stability of species complexes: larger
species speciate less often"*, `arXiv:2503.22784v3` (`main.tex`).
Each entry cites the exact compiled location, summarizes a Lean-verified counterexample satisfying
all standing assumptions of the model, and gives the repaired formulation formalized in
`Papers/arxiv-2503.22784/`.

---

### 1. Unsummed Transition Rate Clauses in SI Section 1.1

- **Source location**: `arXiv:2503.22784v3`, Supporting Information Section 1.1 (`chap:master_eq_part`,
  lines 1495–1500).
- **Statement in source**: The off-diagonal entries $A_{\pi, \pi'}(\vec{\rho})$ ($\pi \neq \pi'$) are
  specified by two existential clauses:
  - $A_{\pi, \pi'}(\vec{\rho}) = \mu$, if $\pi' = s_i(\pi)$ for some $i \in [N]$;
  - $A_{\pi, \pi'}(\vec{\rho}) = M_{ij} h(\vec{\rho}(i \sim j))$, if
    $\pi' = \sigma_{j \to i}(\pi)$ for some $i, j \in [N]$.
- **Discrepancy**: Distinct mutation sites $i$ or migration pairs $(i, j)$ can induce the same
  target partition $\pi' \neq \pi$. Assigning the value of a single witness instead of summing
  over all indices realizing $\pi'$ is inconsistent whenever $M_{ij} h(\vec{\rho}(i \sim j))$
  differs across two realizing pairs, and even in the symmetric case $N = 2$, $M_{01} = M_{10} = m$
  both transitions $\top \to \bot$ ($i=0,1$) and $\bot \to \top$ ($(0,1),(1,0)$) undercount by a
  factor of $2$, halving the $N=2$ ODE drift ($m h(p)(1 - p) - \mu p$ instead of
  $2 m h(p)(1 - p) - 2\mu p$).
- **Verified counterexamples (`Partitions.lean`)**:
  - `erratum_unsummed_bullet_inconsistent` ($N = 2$, $\mu = 1$, $M = !![0, 1; 2, 0]$,
    $h = \mathrm{id}$, $\rho = \delta_\top$): pairs $(0, 1)$ and $(1, 0)$ both map $\bot \to \top$
    but demand conflicting rates $1 \ne 2$.
  - `erratum_unsummed_symm_rate_mismatch`, `erratum_unsummed_symm_drift_mismatch`, and
    `erratum_unsummed_symm_propGen_mismatch` ($N = 2$, $M = !![0, m; m, 0]$): rate $\mu$ instead of
    $2\mu$, halved drift, and generator evaluation $-1 \ne -2$ at $L = 1$, $\sigma_0 = \top$.
- **Repaired formulation**: Sum over all $i \in [N]$ and $(i, j) \in [N]^2$ (`partitionOffDiagRate`
  and `partitionRateMatrix`), which satisfies `locusGenerator_empiricalPartitionFreq`.

---

### 2. Overly General Quantifier on Observables in Lemma A.3 (`PropGen`)

- **Source location**: `arXiv:2503.22784v3`, Supporting Information Section 1.1 (`chap:master_eq_part`,
  Lemma A.3 (`PropGen`), lines 1524–1531).
- **Statement in source**: Lemma A.3 (`PropGen`) states
  $Q^L f(\nu) = f(\nu) A(f(\nu))$ for **all** functions $f : \mathcal{P}_N^{\otimes L} \to \mathbb{R}$
  and $\nu \in \mathcal{P}_N^{\otimes L}$.
- **Discrepancy**: The right-hand side is matrix-vector multiplication on the empirical frequency
  profile $\vec{f}(\nu) = (f_\pi(\nu))_{\pi \in \mathcal{P}_N}$ (SI Section 1.1, `eq:MastEqGen`), so the
  identity is specifically for the coordinate family $(f_\pi)_{\pi \in \mathcal{P}_N}$ evaluated at
  $\pi$. Applying the formula literally to an arbitrary scalar observable $f(\nu)$ (interpreted as the
  constant vector $\pi \mapsto f(\nu)$) fails even for constant $f \equiv 1$ because rows of $A$ sum
  to zero while columns do not.
- **Verified counterexamples (`Partitions.lean`)**:
  - `erratum_scalar_propGen_const_counterexample` ($N = 2$, $L = 1$, $\mu = 1$,
    $M = !![0, 1; 1, 0]$, $h = \mathrm{id}$, $f \equiv 1$, $\nu = (\top)$): $Q^1 f(\nu) = 0$
    whereas $(f(\nu) \mathbf{1} \cdot A(f(\nu)\mathbf{1}))_\top$ (scalar broadcast term) gives
    $-2 \ne 0$.
  - `erratum_scalar_propGen_indicator_counterexample`: non-constant indicator
    $f(\sigma) = \mathbf{1}_{\{\sigma_0 = \bot\}}$ at $\nu = (\bot)$ gives $0 \ne -2$.
- **Repaired formulation**: Formulated for the empirical partition frequency vector
  `empiricalPartitionFreq · π` (`locusGenerator_empiricalPartitionFreq`).

---

### 3. Coalescence Time Definition (`sup` vs. `inf`) and Survival Exponent in Proposition A.6 (`prop:DynDual`)

- **Source location**: `arXiv:2503.22784v3`, Supporting Information Section 1.2 (Proposition A.6 `prop:DynDual`,
  duality relation `DualRel`, lines 1713 and 1720–1721).
- **Statement in source**:
  1. Line 1713 defines $T_{(i,j),t} := \sup\{u > 0 : \bar S_{(i,t)}(u) = \bar S_{(j,t)}(u)\}$.
  2. Line 1721 writes
     $\mathbb{E}[e^{-2\mu T_{(i,j),t}} ;\, \bar S_{(i,t)}(t) \sim_{\sigma_0} \bar S_{(j,t)}(t),\, T_{(i,j),t} > t]$
     in the second term of `DualRel`.
- **Discrepancy**:
  1. Because the diagonal $\{(a, a) : a \in [N]\}$ is absorbing for the coalescing lineage pair
     $(\bar S_{(i,t)}, \bar S_{(j,t)})$, once the two lineages meet they remain equal for all later
     times $u$. Consequently $\sup\{u > 0 : \bar S_{(i,t)}(u) = \bar S_{(j,t)}(u)\} = +\infty$ on the
     positive-probability coalescence event, making $\{T_{(i,j),t} \le t\}$ empty or null rather than
     the coalescence event before time $t$. (Contrast Theorem B.2 (`thm:FixPtPb`), line 1857, which
     uses $\inf$.)
  2. On the non-coalescence event $\{T_{(i,j),t} > t\}$, survival requires avoiding mutations on both
     lineages over $[0, t]$, giving deterministic factor $e^{-2\mu t}$; retaining $e^{-2\mu T_{(i,j),t}}$
     inside the expectation underestimates the survival contribution (e.g. giving $0$ when $M = 0$
     and $T_{(i,j),t} = \infty$, whereas $P_{01}(1) = e^{-2} > 0$).
- **Verified counterexamples (`Duality.lean`)**:
  - `erratum3_sup_counterexample` ($N = 2$, $\mu = 1$, $M = !![0, 1; 1, 0]$, $h = \mathrm{id}$,
    $\eta_0 = \delta_\top$, $t = 1$): the $\sup$-time evaluates to $\infty$ with $\mathbb{P}(\sup \le 1) = 0$
    and the printed `DualRel` RHS evaluates to $0 < e^{-2} = P_{01}(1)$ (with the survival
    indicator disjoint from $T^{\sup} > 1$ giving $0$).
  - `erratum3_second_term_counterexample` ($N = 2$, $\mu = 1$, $M = 0$, $h = \mathrm{id}$,
    $\eta_0 = \delta_\top$, $t = 1$): $T_{(0,1),1} = \infty$ almost surely, so the printed
    second term $\mathbb{E}[e^{-2 T} \mathbf{1}_{T > 1, \dots}]$ equals $0$ whereas
    $P_{01}(1) = e^{-2} > 0$.
- **Repaired formulation**: Define $T_{(i,j),t} := \inf\{u \ge 0 : \bar S_{(i,t)}(u) = \bar S_{(j,t)}(u)\}$
  (`coalescenceTime`) and use factor $e^{-2\mu t}$ on the second expectation (`moranProximityFlow_eq_dualRel`,
  `moranProximityFlow_eq_canonicalDualRel_of_contDiffOn`).

---

### 4. Transitivity of Positive Proximity in Directed Effective Migration Graphs

- **Source location**: `arXiv:2503.22784v3`, Supporting Information Section 2 (`sec:eq_stab`), Remark
  B.3 (`rem:transitivity`, lines 1866–1867) and proof of Proposition B.5 (`prop:glob_loc`,
  lines 1882–1915).
- **Statement in source**: Remark B.3 (`rem:transitivity`) asserts unconditionally that any two
  populations $i, j$ in the same species (connected component of the undirected / weakly connected
  dual effective migration graph $M^{\mathrm{eq}}$) have nonzero proximity $P^{\mathrm{eq}}_{ij} \ne 0$,
  because $T_{ij}(P^{\mathrm{eq}})$ is finite with positive probability; the proof of Proposition
  B.5 (`prop:glob_loc`) defines $i \sim_S j$ by $P^{\mathrm{eq},S}_{ij} \ne 0$ and invokes
  transitivity of $\sim_S$.
- **Discrepancy**: In the backward coalescing process on $M^{\mathrm{eq}}$, a lineage jumps from $i$ to
  $k$ at rate $M^{\mathrm{eq}}_{ik} = M_{ki} h(P^{\mathrm{eq}}_{ik})$ (Section 3 and Definition
  B.1 (`def:results`)). When the underlying migration matrix $M$ is asymmetric/directed, a weakly
  connected species complex ($i \leftarrow k \to j$ forward, so $i \to k \leftarrow j$ backward from
  a sink or conversely) can prevent backward lineages starting from $i$ and $j$ from ever reaching a
  common node, leaving $T_{ij}(P^{\mathrm{eq}}) = \infty$ almost surely and $P^{\mathrm{eq}}_{ij} = 0$
  even though $i$ and $j$ lie in the same weakly connected component and $P^{\mathrm{eq}}_{01} > 0$,
  $P^{\mathrm{eq}}_{02} > 0$. Consequently $P^{\mathrm{eq}}_{ij} \ne 0$ is not in general a transitive
  relation.
- **Verified counterexamples (`DualGraphDecomposition.lean`)**:
  - `erratum4_directed_intransitive_counterexample` ($N = 3$, $\mu = 1/16$, $h(x) = x^2$,
    $M_{10} = M_{20} = 1$, all other $M_{ab} = 0$, $P^{\mathrm{eq}}_{01} = P^{\mathrm{eq}}_{02} = 1/4$,
    $P^{\mathrm{eq}}_{12} = 0$): all standing hypotheses hold and $0, 1, 2$ form a single weakly
    connected component of `dualMigrationGraph M h P_eq`, yet $P^{\mathrm{eq}}_{12} = 0$.
  - `erratum4_nonzero_relation_not_transitive`: $P^{\mathrm{eq}}_{10} \ne 0$ and
    $P^{\mathrm{eq}}_{02} \ne 0$, yet $P^{\mathrm{eq}}_{12} = 0$.
- **Repaired formulation**:
  1. For arbitrary directed $M$, positive proximity holds under directed common-ancestor reachability
     (`pos_of_reflTransGen_dualMigrationGraph`) or under positive coalescence probability
     (`pos_of_equilibriumCoalescenceTime_lt_top_pos`), and under bidirected support
     (`0 < M_{ij} ↔ 0 < M_{ji}`) weak connectivity does imply $P^{\mathrm{eq}}_{ij} > 0$
     (`pos_of_weaklyConnected_of_bidirected`).
  2. Proposition B.5 (`prop:glob_loc`, `isHurwitzStable_pairJacobian_iff_forall_component`) holds
     verbatim in general when components $S$ are defined as weakly connected components of
     `dualMigrationGraph M h P_eq`.

---

### 5. Third Algebraic Equation of Friendship-Graph Equilibria (Proposition B.8, `prop:sym_break_2`)

- **Source location**: `arXiv:2503.22784v3`, Supporting Information Section 2 (`sec:eq_stab`),
  Proposition B.8 (`prop:sym_break_2`, lines 2013–2019).
- **Statement in source**: For odd $N \ge 5$, uniform migration $M_{ij} = m > 0$ ($i \ne j$), and
  friendship-graph parameters $(p_{\mathrm{ctr}}, p_{\mathrm{fr}}, p_{\mathrm{nofr}})$, the third
  equilibrium condition (for non-adjacent peripheral pairs with proximity $p_{\mathrm{nofr}}$) is
  printed as
  $$h(p_{\mathrm{ctr}})(p_{\mathrm{ctr}} - p_{\mathrm{nofr}}) + h(p_{\mathrm{nofr}})(1 - p_{\mathrm{fr}} + 2 p_{\mathrm{fr}}) - \frac{\mu}{m} p_{\mathrm{nofr}} = 0$$
  (and lines 2015–2016 also repeat $(p_1, p_2, p_{\mathrm{inter}})$ from Proposition
  B.7 (`prop:sym_break_1`)).
- **Discrepancy**: Expanding the master proximity ODE (`eq:LinSysGenProx`) for a non-friend peripheral pair
  $(i, j)$ (sharing the center as common neighbor, with $i$ adjacent to $p(i)$ and $j$ adjacent to
  $p(j)$, and $N - 5$ other non-friends having proximity $p_{\mathrm{nofr}}$ to both $i$ and $j$)
  gives:
  - direct migration terms: $2 m h(p_{\mathrm{nofr}})(1 - p_{\mathrm{nofr}})$;
  - center vertex $k = \mathrm{ctr}$: $2 m h(p_{\mathrm{ctr}})(p_{\mathrm{ctr}} - p_{\mathrm{nofr}})$;
  - friend partners $k = p(i), p(j)$:
    $m h(p_{\mathrm{fr}})(p_{\mathrm{nofr}} - p_{\mathrm{nofr}}) + m h(p_{\mathrm{nofr}})(p_{\mathrm{fr}} - p_{\mathrm{nofr}}) + m h(p_{\mathrm{fr}})(p_{\mathrm{nofr}} - p_{\mathrm{nofr}}) + m h(p_{\mathrm{nofr}})(p_{\mathrm{fr}} - p_{\mathrm{nofr}}) = 2 m h(p_{\mathrm{nofr}})(p_{\mathrm{fr}} - p_{\mathrm{nofr}})$;
  - remaining $N - 5$ vertices: zero contribution;
  - mutation term: $-2 \mu p_{\mathrm{nofr}}$.
  Dividing by $2m$ gives
  $$h(p_{\mathrm{ctr}})(p_{\mathrm{ctr}} - p_{\mathrm{nofr}}) + h(p_{\mathrm{nofr}})(1 + p_{\mathrm{fr}} - 2 p_{\mathrm{nofr}}) - \frac{\mu}{m} p_{\mathrm{nofr}} = 0.$$
  Compared to the printed third equation $1 - p_{\mathrm{fr}} + 2 p_{\mathrm{fr}} = 1 + p_{\mathrm{fr}}$,
  the coefficient of $p_{\mathrm{fr}}$ differs whenever $p_{\mathrm{nofr}} > 0$ and $h(p_{\mathrm{nofr}}) > 0$
  by residual $2 h(p_{\mathrm{nofr}}) p_{\mathrm{nofr}} > 0$.
- **Verified counterexamples (`SymmetryBreaking.lean`)**:
  - `erratum5_friendship_printed_eq_ne_zero`: exact residual $2 h(p) p > 0$ at any positive uniform
    equilibrium $p > 0$ with $h(p) > 0$.
  - `erratum5_friendship_counterexample_finFive` ($N = 5$, $h(x) = x^2$, $\mu = 1/4$, $m = 1$,
    $p_{\mathrm{ctr}} = p_{\mathrm{fr}} = p_{\mathrm{nofr}} = 1/2$): `friendshipProximity` is an
    exact `IsProximityEquilibrium` satisfying all three repaired equations, whereas the printed third
    equation evaluates to $1/4 \ne 0$.
- **Repaired formulation**: Exact characterization `isProximityEquilibrium_friendship_iff` using
  $h(p_{\mathrm{nofr}})(1 + p_{\mathrm{fr}} - 2 p_{\mathrm{nofr}})$.
