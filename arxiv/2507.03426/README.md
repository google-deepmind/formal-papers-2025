# Nonlinear Resistance Forms (`arXiv:2507.03426v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Nonlinear resistance forms* by Simon Puchert and Marcel Schmidt
(`arXiv:2507.03426v1`). Every theorem, proposition, lemma, corollary, example, and remark in the
compiled manuscript is formalized in `namespace Papers.arxiv_2507_03426` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no
conjecture or unrefereed-preprint hypotheses.

## Source & Attribution

- **Title**: *Nonlinear resistance forms*
- **Author(s)**: Simon Puchert, Marcel Schmidt
- **Copyright**: Copyright © 2025 Simon Puchert, Marcel Schmidt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.03426 (`arXiv:2507.03426v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: Pinned to `arXiv:2507.03426v1`
  (`25_nonlinear_resistance_forms_2.tex`).
- **Formalization notes**: Three minor statement discrepancies in `arXiv:2507.03426v1`
  (Proposition 3.3(a), Lemma 4.8, and Remark 5.12(a)) are documented below under
  `## Formalization Notes`, together with formalized counterexamples/disproofs and sharp repairs
  under standard Lean axioms.

## Module Map

| Module | Source Sections | Key Contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2507_03426.Defs` | Sections 2, 3 | `SeqLowerSemicontinuous`, `IsReflexiveModular`, `LuxemburgQuotient`, `FormDomainModule`, `finsuppPairing`, `elementaryResistance`, `elementaryResistanceInfty`, `boundaryExtension`, `approxForm` |
| `Papers.arxiv_2507_03426.ResistanceDefs` | Sections 4, 5 | `tResistance`, `tResistanceInfty`, `IsNonlinearResistanceForm`, `dirichletRestriction`, `serialCircuitGlued`, `serialCircuitResistor`, `graphEnergy`, `hypergraphForm`, `HasGenPContraction`, `PFormSeminorm`, `IsPResistanceForm` |
| `Papers.arxiv_2507_03426.ConvexAnalysis` | Section 2.1 | Fenchel--Moreau biconjugation, convexity estimate (Lemma 2.9), Luxemburg seminorm properties, radial left-continuity, and $\Delta_2$-duality |
| `Papers.arxiv_2507_03426.LowerSemicontinuity` | Section 2.2 | Reflexivity via local Luxemburg completion, weak vs. norm lower semicontinuity, completeness of the form topology (Theorem 2.12), sequential lower semicontinuity, and two-imply-third quotient continuity (Theorem 2.14) |
| `Papers.arxiv_2507_03426.ElementaryResistance` | Sections 3.1--3.2 | Elementary resistance inequalities, Luxemburg kernel dichotomy, metrizability of `FormDomainModule`, lower semicontinuity characterizations for constant and trivial kernels (Theorems 3.10--3.11), and Proposition 3.3(a) counterexample and repair |
| `Papers.arxiv_2507_03426.IntervalCounterexample` | Section 3.2 (Ex. 3.13) | Non-reflexive total-variation functional on $[-1, 1]$ with complete modular space failing pointwise lower semicontinuity |
| `Papers.arxiv_2507_03426.FiniteApproximation` | Sections 3.3, 4.2 | Finite-subset Moreau--Yosida approximants (Theorem 3.15), Lemma 4.8 counterexample and repair, nonlinear Beurling--Deny contraction reductions (Theorem 4.9), quadratic contraction criterion, and Dirichlet boundary restrictions (Remark 4.12(b)) |
| `Papers.arxiv_2507_03426.ResistanceMetric` | Sections 4.1, 4.3 | $t$-resistance duality, monotonicity and convexity in $t$, triangle inequality (Theorem 4.13), homogeneous power laws (Theorem 4.6, Remark 4.7, Corollary 4.15), induced pseudometrics, and constant-shift invariance (Lemma 4.19) |
| `Papers.arxiv_2507_03426.SerialCircuits` | Section 4.3 | Additivity of $t$-resistances for glued serial circuits (Theorem 4.17) and quadratic-resistor serial circuits (Theorem 4.20) |
| `Papers.arxiv_2507_03426.GraphHypergraphExamples` | Sections 5.1--5.2 | Nonlinear graph energies, variable-exponent graph $p$-energies (Example 5.1, Propositions 5.2--5.3), and hypergraph oscillation forms (Proposition 5.5) |
| `Papers.arxiv_2507_03426.PResistanceExamples` | Sections 3.1, 4.2, 5.3 | Asymmetric Luxemburg kernel classification (Remark 3.7 after Corollary 3.6), Lemma 5.10, Clarkson inequalities, uniform convexity and Milman--Pettis reflexivity for $p$-resistance forms (Proposition 5.11), Kigami quadratic resistance forms (Remark 4.12(a)), Remark 5.12(a) counterexample and sharp repair, and 3-vertex path joint non-vacuity witness |

## Reusable Upstream Additions

Two paper-independent modules were added to `PaperLib`:
- `PaperLib.Analysis.Convex.ModularFunctional` — grounded convex functionals on real vector
  spaces, modular domains and cones, Luxemburg gauges and seminorms, radial left-continuity,
  Fenchel conjugates, and Fenchel--Moreau duality.
- `PaperLib.Analysis.Convex.NormalContraction` — normal contractions, operating contractions on
  extended-nonnegative functionals, and finite-dimensional reduction from upper truncations and
  shifted-modulus contractions to all normal contractions.

## Formalization Notes

Three minor statement discrepancies were identified in `25_nonlinear_resistance_forms_2.tex`
(`arXiv:2507.03426v1`). Each is repairable; for each one we formalize a counterexample/disproof
under standard Lean axioms together with the sharp repaired statement and all downstream results.

### 1. Proposition 3.3(a) (`25_nonlinear_resistance_forms_2.tex:1003`, `arXiv:2507.03426v1`)

- **Printed claim**: For an arbitrary grounded convex functional $\mathcal{E} : \mathcal{F}(X) \to [0,\infty]$ (not assumed symmetric),
  $R(x, z) \le R_\infty(x) + R_\infty(z)$ for all $x, z \in X$.
- **Note**: In the asymmetric case, $f(x) - f(z) = f(x) + (-f)(z)$, so bounding $-f(z)$
  requires $R_\infty$ of the reflected functional $\tilde{\mathcal{E}}(g) = \mathcal{E}(-g)$ (or
  symmetry of $\mathcal{E}$). Without symmetry, $R_\infty(x)$ and $R_\infty(z)$ can both be finite
  while $R(x, z) = \infty$.
- **Formalized counterexample & disproof**: On $X = \mathrm{Bool}$, the continuous grounded convex
  functional $\mathcal{E}(f) = \max(f(\mathrm{true}), 0)^2 + \max(f(\mathrm{false}), 0)^2$
  (`Papers.arxiv_2507_03426.boolAsymForm`) satisfies $R_\infty(\mathrm{true}) = R_\infty(\mathrm{false}) = 1$
  while $R(\mathrm{true}, \mathrm{false}) = \infty$, proved in
  `Papers.arxiv_2507_03426.proposition3_3a_printed_counterexample` and
  `Papers.arxiv_2507_03426.not_elementaryResistance_le_add_elementaryResistanceInfty`
  (`Papers/arxiv_2507_03426/ElementaryResistance.lean`).
- **Sharp repair**: Assuming symmetry $\mathcal{E}(-f) = \mathcal{E}(f)$ (or using the reflected
  functional on the second term), $R(x, z) \le R_\infty(x) + R_\infty(z)$ holds unconditionally,
  proved in `Papers.arxiv_2507_03426.elementaryResistance_le_add_elementaryResistanceInfty` and
  `Papers.arxiv_2507_03426.elementaryResistance_le_add_elementaryResistanceInfty_neg`.

### 2. Lemma 4.8 (`25_nonlinear_resistance_forms_2.tex:1638-1639`, `arXiv:2507.03426v1`)

- **Printed claim**: "Assume that $C$ is lower semicontinuous and let $C : \mathbb{R} \to \mathbb{R}$
  be a normal contraction. Then (i) $C$ operates on $\mathcal{E}$ iff (ii) for all $\alpha > 0$
  and finite $K \subset X$, $C$ operates on $\mathcal{E}^{(\alpha, K)}$."
- **Note**: Every normal contraction is $1$-Lipschitz and hence continuous, so "Assume that
  $C$ is lower semicontinuous" is a typographical slip for "Assume that $\mathcal{E}$ is lower
  semicontinuous" (used in the proof via $\mathcal{E} = \sup_{(\alpha, K)} \mathcal{E}^{(\alpha, K)}$
  from Theorem 3.15). Without pointwise lower semicontinuity of $\mathcal{E}$, implication
  `(ii) ⇒ (i)` fails.
- **Formalized counterexample**: On $X = \mathbb{N}$, the grounded convex indicator functional
  $\mathcal{E}(u) = 0$ if $u(2n) + u(2n + 1) = 0$ eventually and $\infty$ otherwise
  (`Papers.arxiv_2507_03426.tailAntisymForm`) has $\mathcal{E}_p^{(\alpha, K)} \equiv 0$ for all
  $p \ge 1$, $\alpha > 0$, and finite $K \subset \mathbb{N}$, so the continuous normal contraction
  $C(t) = |t|$ operates on every $\mathcal{E}_1^{(\alpha, K)}$ but does not operate on
  $\mathcal{E}$, proved in `Papers.arxiv_2507_03426.lemma4_8_printed_counterexample`
  (`Papers/arxiv_2507_03426/FiniteApproximation.lean`).
- **Sharp repair**: Assuming `LowerSemicontinuous ℰ`, the equivalence holds for every normal
  contraction $C$ and every $p \ge 1$, proved in
  `Papers.arxiv_2507_03426.operatesOn_iff_forall_operatesOn_approxForm`. All downstream results
  (including Theorem 4.9) assume lower semicontinuity of $\mathcal{E}$ and follow unchanged.

### 3. Remark 5.12(a) (`25_nonlinear_resistance_forms_2.tex:2243`, `arXiv:2507.03426v1`)

- **Printed claim**: "Under the summability condition of Proposition 5.5, it can be verified that
  the hypergraph form $\mathcal{E}_\mu$ discussed in the previous subsection is a $2$-resistance
  form."
- **Note**: Although $\mathcal{E}_\mu$ is a $2$-homogeneous nonlinear resistance form
  satisfying $(\mathrm{RF1})_2$--$(\mathrm{RF4})_2$ whenever $G_\mu$ is connected and locally
  summable, hyperedges of cardinality $|K| \ge 3$ violate the generalized $2$-contraction property
  $(\mathrm{RF5})_2$ of Definition 5.8 (Definition 5.7).
- **Formalized counterexample & disproof**: On $X = \mathrm{Fin}\, 3$, the single $3$-vertex
  hyperedge with weight $\mu(\{0, 1, 2\}) = 1$ (`Papers.arxiv_2507_03426.threeHyperedgeWeight`)
  is connected, locally summable, and defines a nonlinear resistance form, yet violates
  $(\mathrm{RF5})_2$ for $q_1 = q_2 = 2$, $d_1 = d_2 = 2$, the orthogonal rotation
  $T(a, b) = 2^{-1/2}(a + b, a - b)$, and $f_0 = (1, 1, 0)$, $f_1 = (0, 1, 1)$ (giving
  $\|\mathcal{E}_\mu^{1/2}(T(f))\|_2^2 = 5/2 > 2 = \|\mathcal{E}_\mu^{1/2}(f)\|_2^2$). Proved in
  `Papers.arxiv_2507_03426.not_hasGenPContraction_threeHyperedgeWeight` and
  `Papers.arxiv_2507_03426.not_forall_hypergraphForm_isPResistanceForm`
  (`Papers/arxiv_2507_03426/PResistanceExamples.lean`).
- **Sharp repair**: When every positively weighted hyperedge has cardinality at most $2$
  (`∀ K, 0 < μ K → K.card ≤ 2`), the hypergraph form $\mathcal{E}_\mu$ satisfies
  $(\mathrm{RF5})_2$ and is a $2$-resistance form, proved in
  `Papers.arxiv_2507_03426.hasGenPContraction_two_hypergraphForm_of_card_le_two` and
  `Papers.arxiv_2507_03426.isPResistanceForm_hypergraphForm_of_card_le_two`.
