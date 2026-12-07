# Anti-Integrable Limits for Generalized Frenkel–Kontorova Models on Almost-Periodic Media

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2501.12142v1` (*Anti-integrable limits for generalized
Frenkel-Kontorova models on almost-periodic media* by Jianxing Du and Xifeng Su).

## Formalization Notes

The notes below record three statement discrepancies identified while formalizing **Jianxing Du and
Xifeng Su**, *"Anti-integrable limits for generalized Frenkel-Kontorova models on almost-periodic
media"* (`arXiv:2501.12142v1`, submitted 2025-01-21, `anti_integrable_limit5Su.tex`). Each entry
cites the exact compiled-source location in `arXiv:2501.12142v1`, explains the mathematical
discrepancy, points to a machine-checked counterexample satisfying all standing assumptions of the
paper, and summarizes the amended statement proved in Lean.

---

### 1. Missing Absolute Value in the Long-Range Cubic Lipschitz Constant

- **Source location (`arXiv:2501.12142v1`)**:
  - Section 2.1, Example "Long-range Frenkel-Kontorova models" (`anti_integrable_limit5Su.tex`,
    lines 178–191).
- **Note**:
  For $s = d = 1$, $\Delta(u)_i = \sum_{k \in \mathbb{Z}} 2^{-|k|} (u_i - u_{i+k})^3$, and
  $u, u' \in \{u \mid d(u, \rho) \le R\}$, the triangle inequality gives
  $\|u_i - u_{i+k}\| \le |k|\|\rho\| + 2R$ because $\rho(i) - \rho(i+k) = -k\rho(1)$ has norm
  $|k|\|\rho\|$. However, lines 187–190 omit the absolute value on $k$ in the numerator and write
  \[
    K(\rho, R) = \sum_{k \in \mathbb{Z}} \frac{6(k|\rho| + 2R)^2}{2^{|k|}}
  \]
  instead of $\sum_{k \in \mathbb{Z}} \frac{6(|k|\|\rho\| + 2R)^2}{2^{|k|}}$. For negative indices
  $k < 0$ with $|k|\|\rho\| > 2R$, $(k\|\rho\| + 2R)^2$ strictly underestimates
  $(|k|\|\rho\| + 2R)^2$, so the resulting sum can be smaller than the sharp Lipschitz constant on
  $\{u \mid d(u, \rho) \le R\}$.
- **Lean counterexample**:
  `Papers.arxiv_2501_12142.erratum_longRangeCubic_counterexample` and
  `Papers.arxiv_2501_12142.not_isOpLipschitzOn_longRangeCubicOp_wrong` in
  `Papers/arxiv_2501_12142/InvariantOperators.lean` verify on $\rho(i) = 2i$ and $R = 1$ that the
  unsigned formula evaluates to $K_{\mathrm{wrong}} = 360$, whereas explicit configurations
  $u, u' \in \overline{B}_1(\rho)$ at supremum distance $d(u, u') = 1/10$ satisfy
  $\|\Delta(u')_0 - \Delta(u)_0\| > 36 = 360 \cdot (1/10)$.
- **Formalized statement**:
  `Papers.arxiv_2501_12142.longRangeCubicLipConst` uses $|k|\|\rho\| + 2R$ in every summand,
  and `Papers.arxiv_2501_12142.isOpLipschitzOn_longRangeCubicOp` proves that
  `longRangeCubicOp` is Lipschitz continuous on `opClosedBall (⇑ρ) R` with constant
  `longRangeCubicLipConst ρ R` for all $\rho \in \mathrm{Hom}(\mathbb{Z}, \mathbb{R})$ and
  $R \ge 0$.

---

### 2. Overlapping Anchor Balls in the Uniqueness Clause of Theorem 3.1

- **Source location (`arXiv:2501.12142v1`)**:
  - Section 3, Theorem 3.1 (`anti_integrable_limit5Su.tex`, lines 383 and 436).
- **Note**:
  Theorem 3.1 asserts that the equilibrium $u \in \Pi = \{w \mid d(w, a(\rho)) \le r\}$ constructed
  by contraction mapping satisfies: *"if $(\Delta + \lambda\Psi)u' = 0$ and for all
  $i \in \mathbb{Z}^s$ there exists $x \in O$ such that $u_i, u'_i \in \overline{B}_r(x)$, then
  $u = u'$."* In the proof (line 436), this hypothesis is used to deduce $u, u' \in \Pi$. When
  two distinct closed balls $\overline{B}_r(a_i)$ and $\overline{B}_r(x)$ ($a_i, x \in O$) overlap,
  $u_i$ can lie in $\overline{B}_r(a_i) \cap \overline{B}_r(x)$ while $u'_i \in \overline{B}_r(x)
  \setminus \overline{B}_r(a_i)$, so $u'$ need not belong to $\Pi$ and can be a distinct
  equilibrium.
- **Lean counterexample**:
  `Papers.arxiv_2501_12142.erratum_unrestricted_uniqueness_counterexample` in
  `Papers/arxiv_2501_12142/MainTheorem.lean` constructs $s = d = 1$, $\rho = 0$, $O = 2\mathbb{Z}$,
  $R = 2$, $r = 1$, $m = 1$, and $\lambda = 6 \ge (K(0, 3) \cdot 3 + \|\Delta|_{\mathrm{Hom}}(0)\|)/(rm)$,
  together with an invariant Lipschitz operator $\Delta$ and a continuous site function $\psi$
  satisfying the Aubry criterion, and exhibits two distinct configurations $u_i = 3(-1)^i$ and
  $u'_i = 5(-1)^i$ solving $(\Delta + 6\Psi)w = 0$ such that for every $i \in \mathbb{Z}$,
  $u_i \in \overline{B}_1(2(-1)^i)$, $u'_i \in \overline{B}_1(6(-1)^i)$, and both
  $u_i, u'_i \in \overline{B}_1(4(-1)^i)$ with $4(-1)^i \in O$, yet $u \neq u'$.
- **Formalized statement**:
  `Papers.arxiv_2501_12142.exists_antiIntegrable_equilibrium` proves uniqueness among all
  equilibria $u' \in \overline{B}_r(a(\rho))$, and
  `Papers.arxiv_2501_12142.main_antiIntegrable_theorem` proves uniqueness under the site-wise
  condition $\forall i,\, \exists x \in O,\, u_i, u'_i \in \overline{B}_r(x)$ whenever the closed
  balls $\{\overline{B}_r(z)\}_{z \in O}$ are pairwise disjoint.

---

### 3. Cluster-Subset Repetitivity vs. Ball-Patch Repetitivity in Theorem 4.4

- **Source location (`arXiv:2501.12142v1`)**:
  - Section 4.2, "Pattern-equivariant functions", Theorem 4.4 (`anti_integrable_limit5Su.tex`, lines 581–596).
- **Note**:
  Section 4.2 defines a cluster of $\Lambda \subset \mathbb{R}^d$ as $K \cap \Lambda$ for compact
  $K \subset \mathbb{R}^d$, calls $\Lambda$ *repetitive* if for every cluster $P \subset \Lambda$
  there exists $R > 0$ such that every ball of radius $R$ contains a translate $P + v \subseteq
  \Lambda$, and deduces in the proof of Theorem 4.4 (lines 594–595)
  that every ball of radius $R'$ contains a point $x$ whose full ball neighborhood satisfies
  $(\Lambda - x) \cap B_{2R}(0) = (\Lambda - z) \cap B_{2R}(0)$. Because cluster translation
  $P + v \subseteq \Lambda$ only requires $P + v$ to be a *subset* of $\Lambda$ rather than the
  entire local patch of $\Lambda$ inside the surrounding ball, $\Lambda$ can contain an isolated
  gap or defect that never reappears as a full ball patch elsewhere.
- **Lean counterexample**:
  `Papers.arxiv_2501_12142.erratum_clusterRepetitive_counterexample` in
  `Papers/arxiv_2501_12142/Examples.lean` exhibits the punctured half-integer lattice
  $\Lambda = \{k/2 \mid k \in \mathbb{Z} \setminus \{-1, 1\}\} \subset \mathbb{R}^1$ and the
  compactly supported $C^2$ potential $f(x) = \max(1 - 100 x^2, 0)^4$, showing that $f$ has a
  non-degenerate critical point at $0$, $\Lambda$ has finite local complexity and is
  cluster-repetitive, and $f$ is $\Lambda$-equivariant, yet $\nabla f$ fails the Aubry criterion
  for all $(O, R, r, m)$ because $\nabla f(x) = 0$ for all $|x| > 1/4$ while any relatively dense
  set $O$ must contain points $z > 1 + r$.
- **Formalized statement**:
  `Papers.arxiv_2501_12142.IsBallPatchRepetitive` requires that for every $r > 0$ and
  $z \in \mathbb{R}^d$, there exists $R > 0$ such that for every $y \in \mathbb{R}^d$ the ball
  $B_R(y)$ contains a point $x$ with $(\Lambda - x) \cap B_r(0) = (\Lambda - z) \cap B_r(0)$.
  Once ball-patch repetitivity around $z$ is assumed directly, finite local complexity is no longer
  needed, and `Papers.arxiv_2501_12142.patternEquivariant_aubry` proves that $\nabla f$ satisfies
  the Aubry criterion (while `HasFiniteLocalComplexity` and `IsClusterRepetitive` remain formalized
  and verified in `erratum_clusterRepetitive_counterexample`).

## Source & Attribution

- **Title**: *Anti-integrable limits for generalized Frenkel-Kontorova models on almost-periodic media*
- **Author(s)**: Jianxing Du, Xifeng Su
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2501.12142 (`arXiv:2501.12142v1`, submitted 2025-01-21); arXiv math.DS (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2501_12142.lean` and `Papers/arxiv_2501_12142/*.lean`) and companion documentation (`README.md`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every mathematical definition, lemma, proposition, theorem, and example in the compiled manuscript
(`anti_integrable_limit5Su.tex`, Sections 1–5) is formalized under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorems,
and zero unproven conjecture hypotheses:

- **Invariant operators and the Aubry criterion (Section 2)**:
  Configuration space $\mathcal{C} = (\mathbb{Z}^s \to \mathbb{R}^d)$ endowed with the extended
  supremum metric $d(u, u') = \sup_{i \in \mathbb{Z}^s} \|u_i - u'_i\|$, horizontal shifts $S^k$
  and vertical translations $T^c$, constancy of invariant operators $\Delta$ on
  $\mathrm{Hom}(\mathbb{Z}^s, \mathbb{R}^d)$, closed-ball Lipschitz estimates including the
  long-range cubic Frenkel–Kontorova interaction, pointwise operators $\Psi$, compact-domain
  interior/frontier preservation via Brouwer's invariance of domain, and the quantitative
  $m^{-1}$-Lipschitz local inverse $\varphi_z : \overline{B}_{rm}(0) \to \overline{B}_r(z)$
  (`PaperLib.Analysis.InvertibleMap.QuantitativeGlobalInverse`). Figure 1 in Section 2.2 is an
  illustrative sketch of a one-dimensional Aubry site function; explicit analytical witnesses are
  proved alongside the general theory.
- **Anti-integrable limit existence and local uniqueness (Section 3)**:
  Construction of the anchor configuration $a(\rho) \in O^{\mathbb{Z}^s}$ within $R$ of $\rho$,
  completeness of the closed ball $\Pi = \{u \in \mathcal{C} : d(u, a(\rho)) \le r\}$, contraction
  property of $\Phi(u)_i = \varphi_{a_i}(-\lambda^{-1}\Delta(u)_i)$ for
  $\lambda \ge (K(\rho, r + R)(r + R) + \|\Delta|_{\mathrm{Hom}}(\rho)\|) / (rm)$, existence of
  an equilibrium $(\Delta + \lambda\Psi)u = 0$, uniqueness within $\overline{B}_r(a(\rho))$, and
  site-wise ball uniqueness under pairwise disjointness of $\{\overline{B}_r(z)\}_{z \in O}$.
- **Periodic, pattern-equivariant, and almost-periodic potentials (Section 4)**:
  Proofs that $\nabla f$ satisfies the Aubry criterion whenever $f \in C^2(\mathbb{R}^d; \mathbb{R})$
  has a non-degenerate critical point and is periodic with respect to a full-rank lattice,
  $\Lambda$-equivariant over a ball-patch repetitive point set $\Lambda$, or almost-periodic of
  class $C^2$ (proved via Brouwer degree persistence under small $C^2$ perturbations).
- **Hyperbolicity of equilibria and twist-map orbits (Section 5 & Section 1)**:
  Two-sided rotation vectors $\lim_{i \to \pm\infty} \frac{u_i - \rho_i}{i} = 0$ and the
  finite-distance sufficient condition $d(u, \rho) < +\infty$, cone hyperbolicity of
  anti-integrable equilibrium configurations of nearest-neighbor generating functions
  $S_\lambda(x, y) = I(x - y) + \lambda V(x)$, global $C^1$-diffeomorphism structure of the
  associated twist map $F_\lambda$ via Hadamard's global inverse function theorem, transfer of
  cone fields through the discrete Legendre transform using Alekseev's discrete bi-infinite
  cone-field splitting theorem (`PaperLib.Dynamics.Hyperbolic.DiscreteConeSplitting`), and the
  Section 1 application to the short-range almost-periodic Frenkel–Kontorova model.

## Section-to-Module Mapping

| Paper Section (`arXiv:2501.12142v1`) | Lean Module | Key Formalized Contents |
|:--- |:--- |:--- |
| General prerequisite (Closed-ball local inverse & Hadamard global inverse) | `PaperLib.Analysis.InvertibleMap.QuantitativeGlobalInverse` | `Analysis.interior_image_subset_image_interior`, `Analysis.frontier_image_subset_image_frontier`, `Analysis.closedBallLocalInverse`, `Analysis.exists_closedBall_localInverse`, `Analysis.hadamardHomeomorph` |
| General prerequisite (Alekseev discrete cone-field splitting) | `PaperLib.Dynamics.Hyperbolic.DiscreteConeSplitting` | `Dynamics.HasDiscreteConeField`, `Dynamics.IsHyperbolicSubspaceSplitting`, `Dynamics.exists_isHyperbolicSubspaceSplitting_of_hasDiscreteConeField`, `Dynamics.IsHyperbolicSubspaceSplitting.conj` |
| Section 2.1 (Definitions 2.2, 2.4; Lemma 2.3; Long-range FK example) | `Papers.arxiv_2501_12142.InvariantOperators` | `Config`, `configEDist`, `configDist`, `shiftOp`, `transOp`, `IsInvariantOp`, `invariantOp_apply_hom_eq`, `IsOpLipschitzOn`, `longRangeCubicOp`, `isOpLipschitzOn_longRangeCubicOp`, Note 1 counterexample |
| Section 2.2 (Definitions 2.5–2.6; Proposition 2.8; Lemma 2.9) | `Papers.arxiv_2501_12142.AubryCriterion` | `pointwiseOp`, `SatisfiesAubryCriterion`, `compact_interior_subset_interior_image`, `compact_frontier_image_subset_image_frontier`, `aubryLocalInv`, `exists_aubryLocalInv` |
| Section 3 (Theorem 3.1) | `Papers.arxiv_2501_12142.MainTheorem` | `aubryAnchorConfig`, `AubryBallConfig`, `antiIntegrableMap`, `contractingWith_antiIntegrableSelfMap`, `exists_antiIntegrable_equilibrium`, `main_antiIntegrable_theorem`, Note 2 counterexample |
| Section 4 (Theorems 4.1, 4.4, 4.7; Definitions 4.2–4.3, 4.5–4.6) | `Papers.arxiv_2501_12142.Examples` | `periodSet`, `IsLattice`, `IsNonDegenerateCriticalPoint`, `periodic_aubry`, `HasFiniteLocalComplexity`, `IsBallPatchRepetitive`, `IsPatternEquivariant`, `patternEquivariant_aubry`, `IsC2AlmostPeriodic`, `almostPeriodic_aubry`, Note 3 counterexample |
| Section 5 (Definition 5.1; Theorem 5.3; Lemmas 5.4–5.6) | `Papers.arxiv_2501_12142.Hyperbolicity` | `genFun`, `HasRotationVector`, `hasRotationVector_of_configEDist_lt_top`, `IsEquilibrium`, `IsLinearizedAt`, `IsHyperbolicEquilibrium`, `maxSingularValue`, `minSingularValue`, `variationalDiffOp_invariant_and_lipschitz`, `maxSingularValue_hessian_le`, `minSingularValue_hessian_ge`, `hyperbolic_of_antiIntegrable` |
| Section 5 (Theorem 5.7) | `Papers.arxiv_2501_12142.TwistMapHyperbolicity` | `discreteLegendre`, `negGradHomeo`, `twistMap`, `twistMapEquiv`, `IsHyperbolicOrbit`, `twistMap_orbit_isHyperbolic` |
| Section 1 (Theorem 1.1) | `Papers.arxiv_2501_12142.TwistMapHyperbolicity` | `IsC2AlmostPeriodicReal`, `standardMap`, `shortRange_almostPeriodic_fk_theorem`, `cos_shortRange_fk_witness` |
| Top-level paper export | `Papers.arxiv_2501_12142` | Re-exports all six paper modules |
