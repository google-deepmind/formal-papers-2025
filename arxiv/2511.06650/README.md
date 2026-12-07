# Polynomial Extensions of Raimi's Theorem

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Norbert Hegyvári, János Pach, and Thang Pham, *"Polynomial extensions of Raimi's theorem"* (`arXiv:2511.06650v3`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies observed while formalizing Norbert Hegyvári, János Pach, and Thang Pham, *"Polynomial extensions of Raimi's theorem"* (`arXiv:2511.06650v3`, `Submitted_version__1_.tex`).

### 1. Section 3, Lemma [Weyl] (lines 528–534 of `arXiv:2511.06650v3`)

- **Compiled source statement**:
  > Let $\beta \notin \mathbb{Q}$ and $P(x) \in \mathbb{Z}[x]$. Let $J \subseteq (0, 1)$ be a finite union of intervals. Then the asymptotic density of the set $H = \{n \in \mathbb{N} : \{\beta P(n)\} \in J\}$ exists and $d(H) = \mu(J)$. Here $\mu$ is the Lebesgue measure.
- **Note**: The lemma omits the hypothesis that $P(x)$ is non-constant ($\deg P \ge 1$). When $P$ is a constant integer polynomial, the sequence $\{\beta P(n)\}$ is constant and not equidistributed modulo $1$. In particular, taking $\beta = \sqrt{2} \notin \mathbb{Q}$, $P(x) = 0$ (which even satisfies the paper's $P(0) = 0$ convention), and $J = (1/4, 3/4) \subseteq (0, 1)$ yields $\{\beta P(n)\} = 0 \notin J$ for every $n$, so $H = \emptyset$ has asymptotic density $d(H) = 0 \ne 1/2 = \mu(J)$. Similarly, $P(x) = 1$ with $\beta = \sqrt{2}$ gives $d(H) = 1 \ne 1/2$.
- **Lean counterexample**: `Papers.arxiv_2511_06650.weyl_poly_intervals_counterexample` in [`TorusEquidistribution.lean`](Papers/arxiv_2511_06650/TorusEquidistribution.lean) proves under standard Lean axioms that $\beta = \sqrt{2}$, $P = 0$, and $J = (1/4, 3/4)$ satisfy $\beta \notin \mathbb{Q}$, $P(0) = 0$, and that $J$ is an interval inside $(0, 1)$, yet $\{n \ge 1 : \{\beta P(n)\} \in J\}$ has asymptotic density $0 \ne \mu(J)$.
- **Formalized statement**: `Papers.arxiv_2511_06650.weyl_poly_intervals_repaired` in [`TorusEquidistribution.lean`](Papers/arxiv_2511_06650/TorusEquidistribution.lean) adds the missing hypothesis `0 < P.natDegree` and proves `HasAsymptoticDensity {n | 1 ≤ n ∧ Int.fract (β * P(n)) ∈ J} (volume J).toReal`. Downstream results in Section 3 (`Lemma \ref{prop:weyl-H}`, `Theorem \ref{lm2.2'}`) apply Weyl's criterion only to non-constant linear combinations `combPoly P m ≠ 0` vanishing at $0$, so their proofs are unaffected.

## Source & Attribution

- **Title**: *Polynomial extensions of Raimi's theorem*
- **Author(s)**: Norbert Hegyvari, Janos Pach, Thang Pham
- **Copyright**: Copyright © 2025 Norbert Hegyvari, Janos Pach, Thang Pham (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.06650 (`arXiv:2511.06650v3`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable definitions, lemmas, propositions, and theorems from compiled Sections 1–5 of `arXiv:2511.06650v3` (`Submitted_version__1_.tex`, lines 191–1146) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with one statement discrepancy in Section 3 (Lemma [Weyl]) documented in `## Formalization Notes` alongside a compiling counterexample and amended statement.

### Statement Precision & Generalizations

- **`theorem_HD`** (Theorem `\ref{HD}`): strengthens the finite-sum sequence $\{x_n\}_{n \ge 1}$ in $\mathbb{N}_+$ to a strictly increasing sequence (`StrictMono x`).
- **`theorem_lm2_2'`** (Theorem `\ref{lm2.2'}`): omits the unused non-constancy hypothesis on individual $P^{(j)}$, because any constant polynomial vanishing at $0$ is identically $0$, which still lies within distance $\varepsilon$ of $0 \in \mathbb{T}$ on a set of density $1$.
- **`theorem_polynomial_main`** (Theorem `\ref{thmpolynomial-main}`):
  - Quantifies all partition pieces (`∀ i : Fin r`) explicitly in the conclusion; the displayed equation in Section 1 omits $\forall i$, whereas the abstract and Section 3 proof specify all $i \in \{1, \dots, r\}$.
  - Omits the redundant hypothesis `0 < (P j).natDegree`, which follows from `(P j).eval 0 = 0` and `0 < (P j).leadingCoeff` (`natDegree_pos_of_eval_zero_of_leadingCoeff_pos`), and generalizes `f` to arbitrary `ℕ`.
- **`theorem_3_2`** (Theorem `\ref{thm3.2}`): proves the bound for every finite field $F$ of cardinality $q > q_0(r, t)$ (including all odd prime powers $q > q_0$), matching the paper's proof for odd prime powers and resolving the $v_2 = 0$ case via $\mathrm{diag}(v_1, v_1^{-1})$.
- **Finite coverings**: `theorem_raimi`, `theorem_HD`, `theorem_polynomial_main`, `theorem_3_1`, and `theorem_3_2` prove the conclusion for every finite covering `⋃ j, F j = Set.univ`, which strictly generalizes pairwise-disjoint finite colorings.

## Section-to-Module Mapping

| Paper Section | Source Items | Lean Module |
|:--- |:--- |:--- |
| Top-level export | All compiled results (`arXiv:2511.06650v3`) | [`Papers/arxiv_2511_06650.lean`](Papers/arxiv_2511_06650/) |
| Sections 1 & 2 | `Theorem \ref{raimithm}`, `Theorem \ref{HD}`, $\alpha_i = \log_2 p_{i+1}$, bands $S_j$, tiles $T_{j,i}$, `Lemma \ref{lm2.1}`, `Lemma \ref{lm2.2}`, `Lemma \ref{lm2.3}` | [`DiagonalRaimi.lean`](Papers/arxiv_2511_06650/DiagonalRaimi.lean) |
| Section 3 (prerequisites) | `Theorem \ref{pro31}` (1D Weyl), Section 3 Lemma [Weyl] counterexample & repair, `Proposition \ref{lem:annihilator-ker}` (Pontryagin annihilator biduality), `\eqref{WEC}` (subtorus Weyl criterion), Urysohn hitting density | [`TorusEquidistribution.lean`](Papers/arxiv_2511_06650/TorusEquidistribution.lean) |
| Section 3 & Section 1 main theorem | `polyOrbit`, `relationLattice`, `relationSubtorus`, `orbitClosureSubgroup`, `Proposition \ref{lm3.11}`, `Lemma \ref{lem:H=Hprime}`, `Lemma \ref{prop:weyl-H}`, `Theorem \ref{lm2.2'}`, `Theorem \ref{thmpolynomial-main}` | [`PolynomialShifts.lean`](Papers/arxiv_2511_06650/PolynomialShifts.lean) |
| Section 4 & Section 1 | `cyclicN0`, `cyclicAlpha`, `equiv_zmod_exponent_prod`, `Theorem \ref{thm3.1}` (cyclic, abelian, and multiplicative forms) | [`FiniteAbelian.lean`](Papers/arxiv_2511_06650/FiniteAbelian.lean) |
| Section 5 & Section 1 | `Lemma \ref{lm3.22}` (Chebyshev), `Lemma \ref{lm5.22}` (heavy-line direction), `Theorem \ref{thm3.2}` ($\mathrm{SL}_2(\mathbb{F}_q)$) | [`SpecialLinear.lean`](Papers/arxiv_2511_06650/SpecialLinear.lean) |

## Key Formalized Results & Non-Vacuity Witnesses

- **`Papers.arxiv_2511_06650.theorem_raimi`**: classical 1-dimensional Raimi partition theorem on $\mathbb{N}_+$.
- **`Papers.arxiv_2511_06650.theorem_HD`**: higher-dimensional diagonal Raimi theorem on $(\mathbb{N}_+)^k$ with FS-set shifts.
- **`Papers.arxiv_2511_06650.theorem_lm2_2'`**: simultaneous small fractional parts $\|\{\beta P^{(j)}(h)\}\| < \varepsilon$ on a positive lower asymptotic density subset of $\mathbb{N}_+$.
- **`Papers.arxiv_2511_06650.theorem_polynomial_main`**: polynomial-shift Raimi theorem on $(\mathbb{N}_+)^k$; verified jointly non-vacuous on a proper nontrivial subtorus $⊥ < H < ⊤$ for $P = (X, 2X)$ in dimension $k = 2$ by `nonvacuity_polynomial_main`.
- **`Papers.arxiv_2511_06650.theorem_3_1`**: quantitative Raimi theorem for finite cyclic and general finite abelian groups (`thm3_1_cyclic`, `thm3_1_abelian`, `thm3_1_mul_cyclic`, `thm3_1_mul_abelian`); verified on a genuinely non-cyclic group `ZMod (2 * cyclicN0 2 2) × ZMod 2` by `nonvacuity_thm3_1_noncyclic`.
- **`Papers.arxiv_2511_06650.theorem_3_2`**: quantitative Raimi theorem for $\mathrm{SL}_2(\mathbb{F}_q)$ (`slAlpha r t = (128 r t^2)^{-1}`, `slQ0 r t = 32 r t`); verified on the non-abelian group $\mathrm{SL}_2(\mathbb{Z}/131\mathbb{Z})$ over the odd-order finite field $\mathbb{Z}/131\mathbb{Z}$ by `nonvacuity_thm3_2_nonabelian`.
