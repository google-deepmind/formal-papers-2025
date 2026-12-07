# Generalizations of Certain Classes of Single-Valued Mappings to Multivalued Cases

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Emirhan Hacioğlu, *Generalizations of Certain Classes of Single-Valued Mappings to Multivalued Cases* (`arXiv:2505.02063v1`, dated `2025-05-04`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Formalization Notes

The following formalization note and proof/typographical slips were identified while formalizing Emirhan Hacioğlu, *Generalizations of Certain Classes of Single-Valued Mappings to Multivalued Cases* (`arXiv:2505.02063v1`, `main.tex`).

### 1. Forward Implication of Corollary 3 (`Section 3`, `main.tex` lines 397–400)

- **Compiled claim**: For a multivalued mapping $T : X \to \mathrm{CB}(X)$ contracting perimeters of triangles, "$T$ has a fixed point if and only if there are no periodic points of period 2."
- **Note**: On a complete metric space with $\lvert X\rvert \ge 3$, the backward implication ($\Leftarrow$) holds unconditionally (`exists_isMultivaluedFixedPoint_of_forall_not_primePeriod_two` in [`PairwiseDistances.lean`](Papers/arxiv_2505_02063/PairwiseDistances.lean)), as an immediate consequence of Theorem 2 at $n = 3$. However, the forward implication ($\Rightarrow$) is false for multivalued mappings: in the single-valued proof (Corollary 2), a fixed point $z = Tz$ and a prime-period-$2$ point $x \ne Tx$ with $T(Tx) = x$ yield $d(Tz, Tx) + d(Tx, T^2 x) + d(Tz, T^2 x) = d(z, Tx) + d(Tx, x) + d(z, x)$, which contradicts contraction. In the multivalued setting, $z \in Tz$ does not force $Tz = \{z\}$; one can have $Tz = \{z, x\}$ and $Tx = \{z\}$ with $x \ne z$, so $z$ is a fixed point while $x \notin Tx$ and $x \in T(Tx)$ is a periodic point of prime period $2$.
- **Counterexample and formalization**:
  - `exists_fixedPoint_and_primePeriod_two_of_multivaluedContractsTrianglePerimeters` in [`PairwiseDistances.lean`](Papers/arxiv_2505_02063/PairwiseDistances.lean) constructs `equilateralFourMultivaluedMap` on the $4$-point unit equilateral complete metric space `EquilateralFourPoint` ($\lvert X\rvert = 4 > 3$) with $T(a) = \{a, b\}$ and $T(b) = T(c) = T(d) = \{a\}$, showing that $T$ multivalued contracts triangle perimeters with $\alpha = 2/3$ while admitting both the fixed point $a$ and the prime-period-$2$ point $b$.
  - `exists_isMultivaluedFixedPoint_iff_of_singleton_at_fixed` in [`PairwiseDistances.lean`](Papers/arxiv_2505_02063/PairwiseDistances.lean) restores the full equivalence when $Tz = \{z\}$ at every fixed point $z \in Tz$.

### 2. Proof-Step & Typographical Slips Resolved in Formalization

- **Corollary 2 minimal-period convention (`Section 3`, `main.tex` lines 392–395)**: The statement writes "no periodic points of period 2"; in the single-valued setting every fixed point $Tx = x$ also satisfies $T^2 x = x$, so the intended condition (following Petrov (2023)) is the absence of periodic points of *minimal (prime)* period $2$ (`Function.minimalPeriod T x ≠ 2`), formalized on nonempty complete metric spaces in `exists_isFixedPt_iff_forall_minimalPeriod_ne_two` (and specialized to $\lvert X\rvert > 3$ in `exists_isFixedPt_iff_forall_minimalPeriod_ne_two_of_three_lt_card`) in [`Preliminaries.lean`](Papers/arxiv_2505_02063/Preliminaries.lean).
- **Proposition 2 diagonal $\delta$-distance (`Section 3`, `main.tex` line 278)**: The proof writes $S(Tx_i, \dots, Tx_i) = 0$. For multivalued $T$, $\delta(Tx_i, Tx_i) = \mathrm{diam}(Tx_i) \ge 0$ need not vanish; because $S(Tx_i, \dots, Tx_i) \ge 0$ appears on the left-hand side of the contraction inequality, dropping these nonnegative terms preserves the inequality (`multivaluedContractsTotalPairwiseDist_of_card_range_eq` in [`PairwiseDistances.lean`](Papers/arxiv_2505_02063/PairwiseDistances.lean)).
- **Theorem 2 limit-step tuple indexing (`Section 3`, `main.tex` lines 365–372)**: The proof writes $(n + 2)$-tuples $(x_*, x_{n-1}, x_{n-2}, \dots, x_{2n-1})$ when invoking the $n$-point contraction condition. Using $n$-tuples $(x_*, x_m, \dots, x_{m+n-2})$ when $\{m \mid x_m = x_*\}$ is finite (and direct closure when it is infinite) completes the proof under the exact hypotheses of Theorem 2 (`exists_isMultivaluedPrimePeriodicPt_of_totalPairwiseDist` in [`PairwiseDistances.lean`](Papers/arxiv_2505_02063/PairwiseDistances.lean)).
- **Theorem 3 unverified orbit conditions (`Section 4`, `main.tex` lines 431–479)**: The proof applies Definition 7 at $(x_n, x_{n+2})$ and $(x_n, x_*)$ without proving $x_{n+2} \notin T(x_n)$ or $x_* \notin T(x_n)$. Evaluating Definition 7 instead at $(x_{n+1}, x_n)$ and $(x_*, x_n)$—where $x_n \notin T(x_{n+1})$ holds from the absence of prime-period-$2$ points and $x_n \notin T(x_*)$ holds eventually when $x_* \notin T(x_*)$—proves Theorem 3 unconditionally across the entire range $\alpha \in [0, 1)$ under its exact stated hypotheses (`exists_isMultivaluedFixedPoint_of_genOrbitalTriangular` in [`OrbitalTriangular.lean`](Papers/arxiv_2505_02063/OrbitalTriangular.lean)).
- **Theorem 4 contraction ratio & unverified orbit conditions (`Section 5`, `main.tex` lines 520–625)**: The proof writes $\alpha = \frac{\beta}{2 - \beta}$ when dividing $(2 - 2\beta)\,d(x_{n+1}, x_{n+2}) \le \beta\,d(x_n, x_{n+1})$ (`main.tex` lines 556, 566); the exact ratio is $\alpha = \frac{\beta}{2 - 2\beta} < 1$ for $\beta \in [0, 2/3)$. Evaluating Remark 3 at $(x_{n+1}, x_n)$ and $(x_*, x_n)$ proves Theorem 4 unconditionally across all $\beta \in [0, 2/3)$ under its exact stated hypotheses (`exists_isMultivaluedFixedPoint_of_genOrbitalTriangularKannan` in [`KannanChatterjea.lean`](Papers/arxiv_2505_02063/KannanChatterjea.lean)).
- **Theorem 5 unverified orbit conditions (`Section 6`, `main.tex` lines 667–752)**: Evaluating Remark 4 at $(x_{n+1}, x_n)$ and $(x_*, x_n)$ together with telescoping the resulting step bound proves Theorem 5 unconditionally across the entire range $\gamma \in [0, 1/2)$ under its exact stated hypotheses (`exists_isMultivaluedFixedPoint_of_genOrbitalTriangularChatterjea` in [`KannanChatterjea.lean`](Papers/arxiv_2505_02063/KannanChatterjea.lean)).
- **Corollary 7 statement label (`Section 6`, `main.tex` line 756)**: At the end of Section 6 (*Generalized Orbital Triangular Chatterjea Contractions*), Corollary 7 repeats `"Kannan contraction"` from Corollary 6 instead of `"Chatterjea contraction"`; formalized for Chatterjea contractions in `exists_isFixedPt_of_isGenOrbitalTriangularChatterjeaContraction` ([`KannanChatterjea.lean`](Papers/arxiv_2505_02063/KannanChatterjea.lean)).

## Source & Attribution

- **Title**: *Generalizations of Certain Classes of Single-Valued Mappings to Multivalued Cases*
- **Author(s)**: Emirhan Hacioğlu
- **Copyright**: Copyright © 2025 Emirhan Hacioğlu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.02063 (`arXiv:2505.02063`, version `arXiv:2505.02063v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

Every compiled definition, remark, proposition, theorem, and corollary in `main.tex` (Sections 2–6, lines 94–758) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2505_02063` on canonical `Metric.ClosedBoundeds` and `PseudoMetricSpace`/`MetricSpace` carriers:

- All definitions, remarks, propositions, theorems, and corollaries (Definitions 1–11; Remarks 1–4; Propositions 1–3; Theorems 1–5; Corollaries 1–2, 4–7) are proved unconditionally under their exact stated hypotheses (with Corollary 7 proved for the intended Chatterjea contractions of Section 6).
- For Corollary 3 (Section 3), the fixed-point existence implication (`←`) holds unconditionally, whereas the forward implication (`→`) is false for multivalued mappings because $\delta(Tz, Tz)$ need not vanish at a fixed point $z \in Tz$; both a $4$-point complete metric space counterexample and the repaired equivalence when $Tz = \{z\}$ at fixed points are formalized. See `## Formalization Notes` for full details.

## Module Map

| Module | Source Coverage (`main.tex`) | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2505_02063.lean`](Papers/arxiv_2505_02063/) | Root export | Re-exports all four submodules |
| [`Preliminaries.lean`](Papers/arxiv_2505_02063/Preliminaries.lean) | Section 2 (lines 94–153), Section 3 Corollaries 2 & 4 (lines 392–395, 402–405) | `CB`, `edistSup`, `supDistSet`, `supDist`, `ptDist`, `multivaluedIterSet`, `IsMultivaluedPrimePeriodicPt`, `injective_orbit_window`, `ContractsTrianglePerimeters`, `continuous_of_contractsTrianglePerimeters`, `exists_fixedPt_and_card_le_two_of_contractsTrianglePerimeters`, `exists_isFixedPt_iff_forall_minimalPeriod_ne_two`, `existsUnique_isFixedPt_of_isContractionMapping` |
| [`PairwiseDistances.lean`](Papers/arxiv_2505_02063/PairwiseDistances.lean) | Section 3 (lines 216–400, excluding Corollaries 2 & 4) | `totalPairwiseDist`, `totalPairwiseSupDist`, `ContractsTotalPairwiseDist`, `MultivaluedContractsTotalPairwiseDist`, `MultivaluedContractsTrianglePerimeters`, `multivaluedContractsTotalPairwiseDist_of_card_range_eq`, `multivaluedContractsTotalPairwiseDist_of_lt`, `exists_isMultivaluedPrimePeriodicPt_of_totalPairwiseDist`, `exists_minimalPeriod_lt_of_contractsTotalPairwiseDist`, `exists_isMultivaluedFixedPoint_of_forall_not_primePeriod_two`, `exists_fixedPoint_and_primePeriod_two_of_multivaluedContractsTrianglePerimeters`, `exists_isMultivaluedFixedPoint_iff_of_singleton_at_fixed` |
| [`OrbitalTriangular.lean`](Papers/arxiv_2505_02063/OrbitalTriangular.lean) | Section 4 (lines 407–485) | `IsGenOrbitalTriangularContraction`, `IsMultivaluedGenOrbitalTriangularContraction`, `exists_isMultivaluedFixedPoint_of_genOrbitalTriangular`, `existsUnique_isFixedPt_of_isGenOrbitalTriangularContraction` |
| [`KannanChatterjea.lean`](Papers/arxiv_2505_02063/KannanChatterjea.lean) | Sections 5–6 (lines 487–758) | `IsGenOrbitalTriangularKannanContraction`, `IsMultivaluedGenOrbitalTriangularKannanContraction`, `exists_isMultivaluedFixedPoint_of_genOrbitalTriangularKannan`, `exists_isFixedPt_of_isGenOrbitalTriangularKannanContraction`, `IsGenOrbitalTriangularChatterjeaContraction`, `IsMultivaluedGenOrbitalTriangularChatterjeaContraction`, `exists_isMultivaluedFixedPoint_of_genOrbitalTriangularChatterjea`, `exists_isFixedPt_of_isGenOrbitalTriangularChatterjeaContraction` |

## Statement Correspondence

| Source Label (`main.tex`) | Lean Declaration(s) | Summary |
|:--- |:--- |:--- |
| Section 2, $\mathrm{CB}(X)$ & $\delta$ (`96–103`) | `CB`, `supDistSet`, `supDist`, `ptDist` | Closed-bounded hyperspace and supremum/point-to-set distances |
| Definition 1 (`105–113`) | `ContractsTrianglePerimetersWith`, `ContractsTrianglePerimeters` | Single-valued triangle-perimeter contraction ($\alpha \in [0, 1)$) |
| Remark 1 (`115–119`) | `forall_perimeter_le_mul_iff_forall_dist_le_mul`, `contractsTrianglePerimeters_and_not_contraction_equilateralFourTwoFixedMap` | Collapse to Banach contractions without pairwise distinctness; 4-point separating witness |
| Proposition 1 (`121–124`) | `continuous_of_contractsTrianglePerimeters` | Continuity of triangle-perimeter contractions |
| Theorem 1 (`126–138`) | `exists_fixedPt_and_card_le_two_of_contractsTrianglePerimeters` | Existence and $\lvert\mathrm{Fix}(T)\rvert \le 2$ bound on complete spaces with $\lvert X\rvert > 3$ |
| Remark 2 (`140–143`) | `unique_fixedPt_of_tendsto_iterate_not_fixed` | Uniqueness of non-stationary convergent Picard limit |
| Definition 2 (`145–152`) | `IsContractionMappingWith`, `IsContractionMapping` | Single-valued contraction mapping |
| Section 3, $S$ (`221–225`, `236–240`) | `totalPairwiseDist`, `totalPairwiseSupDist` | Total pairwise distances on $X$ and $\mathrm{CB}(X)$ |
| Definition 3 (`227–234`) | `ContractsTotalPairwiseDistWith`, `ContractsTotalPairwiseDist` | Single-valued $n$-point total pairwise distance contraction |
| Definition 4 (`242–250`) | `MultivaluedContractsTotalPairwiseDistWith`, `MultivaluedContractsTotalPairwiseDist` | Multivalued $n$-point total pairwise distance contraction |
| Proposition 2 (`252–299`) | `multivaluedContractsTotalPairwiseDist_of_card_range_eq` | Downward monotonicity from image cardinality $k$ to $k$-point contraction |
| Proposition 3 (`301–309`) | `multivaluedContractsTotalPairwiseDist_of_lt` | Upward monotonicity from $m$-point to $n$-point contraction ($2 \le m < n$) |
| Theorem 2 (`311–374`) | `exists_isMultivaluedPrimePeriodicPt_of_totalPairwiseDist` | Existence of prime periodic point of period $k \in \{1, \dots, n - 1\}$ |
| Definition 5 (`375–383`) | `MultivaluedContractsTrianglePerimetersWith`, `MultivaluedContractsTrianglePerimeters` | Multivalued triangle-perimeter contraction ($n = 3$ case of Definition 4) |
| Corollary 1 (`385–390`) | `exists_minimalPeriod_lt_of_contractsTotalPairwiseDist` | Single-valued prime periodic point existence |
| Corollary 2 (`392–395`) | `exists_isFixedPt_iff_forall_minimalPeriod_ne_two` | Single-valued triangle-perimeter fixed-point equivalence with no prime period $2$ |
| Corollary 3 (`397–400`) | `exists_isMultivaluedFixedPoint_of_forall_not_primePeriod_two`, `exists_fixedPoint_and_primePeriod_two_of_multivaluedContractsTrianglePerimeters`, `exists_isMultivaluedFixedPoint_iff_of_singleton_at_fixed` | Valid `←` existence direction, $4$-point complete counterexample to `→`, and repaired equivalence |
| Corollary 4 (`402–405`) | `existsUnique_isFixedPt_of_isContractionMapping` | Banach contraction principle |
| Definition 6 (`409–418`) | `IsGenOrbitalTriangularContractionWith`, `IsGenOrbitalTriangularContraction` | Single-valued generalized orbital triangular contraction ($\alpha \in [0, 1)$) |
| Definition 7 (`420–429`) | `IsMultivaluedGenOrbitalTriangularContractionWith`, `IsMultivaluedGenOrbitalTriangularContraction` | Multivalued generalized orbital triangular contraction ($\alpha \in [0, 1)$) |
| Theorem 3 (`431–479`) | `exists_isMultivaluedFixedPoint_of_genOrbitalTriangular` | Unconditional multivalued fixed-point theorem across all $\alpha \in [0, 1)$ |
| Corollary 5 (`481–485`) | `existsUnique_isFixedPt_of_isGenOrbitalTriangularContraction` | Single-valued existence and uniqueness without prime period $2$ |
| Definition 8 (`489–498`) | `IsGenOrbitalTriangularKannanContractionWith`, `IsGenOrbitalTriangularKannanContraction` | Single-valued generalized orbital triangular Kannan contraction ($\beta \in [0, 2/3)$) |
| Definition 9 (`500–509`) | `IsMultivaluedGenOrbitalTriangularKannanContractionWith`, `IsMultivaluedGenOrbitalTriangularKannanContraction` | Multivalued generalized orbital triangular Kannan contraction ($\beta \in [0, 2/3)$) |
| Remark 3 (`511–518`) | `IsMultivaluedGenOrbitalTriangularKannanContractionWith.rearranged_bound` | Rearranged multivalued Kannan contraction inequality |
| Theorem 4 (`520–625`) | `exists_isMultivaluedFixedPoint_of_genOrbitalTriangularKannan` | Unconditional multivalued Kannan fixed-point theorem across all $\beta \in [0, 2/3)$ |
| Corollary 6 (`627–631`) | `exists_isFixedPt_of_isGenOrbitalTriangularKannanContraction` | Single-valued Kannan existence without prime period $2$ |
| Definition 10 (`635–645`) | `IsGenOrbitalTriangularChatterjeaContractionWith`, `IsGenOrbitalTriangularChatterjeaContraction` | Single-valued generalized orbital triangular Chatterjea contraction ($\gamma \in [0, 1/2)$) |
| Definition 11 (`647–656`) | `IsMultivaluedGenOrbitalTriangularChatterjeaContractionWith`, `IsMultivaluedGenOrbitalTriangularChatterjeaContraction` | Multivalued generalized orbital triangular Chatterjea contraction ($\gamma \in [0, 1/2)$) |
| Remark 4 (`658–665`) | `IsMultivaluedGenOrbitalTriangularChatterjeaContractionWith.rearranged_bound` | Rearranged multivalued Chatterjea contraction inequality |
| Theorem 5 (`667–752`) | `exists_isMultivaluedFixedPoint_of_genOrbitalTriangularChatterjea` | Unconditional multivalued Chatterjea fixed-point theorem across all $\gamma \in [0, 1/2)$ |
| Corollary 7 (`754–758`) | `exists_isFixedPt_of_isGenOrbitalTriangularChatterjeaContraction` | Single-valued Chatterjea existence without prime period $2$ |
