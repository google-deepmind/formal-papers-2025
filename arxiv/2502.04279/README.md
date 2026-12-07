# On Random Locally Flat-Foldable Origami (`arXiv:2502.04279v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On random locally flat-foldable origami* by Thomas C. Hull, Marcus
Michelen, and Corrine Yap (`arXiv:2502.04279v1`, submitted 2025-02-06).

## Source & Attribution

- **Title**: *On random locally flat-foldable origami*
- **Author(s)**: Thomas C. Hull, Marcus Michelen, Corrine Yap
- **Copyright**: Copyright © 2025 Thomas C. Hull, Marcus Michelen, Corrine Yap (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.04279 (`arXiv:2502.04279v1`); arXiv math.PR
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every numbered and unnumbered definition, observation, lemma, proposition, and theorem in Sections
1–5 of `arXiv:2502.04279v1` is formalized across `Papers/arxiv_2502_04279/` (in namespace
`Papers.arxiv_2502_04279`), supported by shared Markov-chain results in
`PaperLib.Probability.MarkovChain` — including Wilson's $O(n^3 \log n)$ adjacent-transposition
mixing theorem (`ProbabilityTheory.lazy_adjTransposition_mixing`,
`PaperLib.Probability.MarkovChain.AdjacentTransposition`), the Peres–Sousi hitting-time and
mixing-time equivalence (`PaperLib.Probability.MarkovChain.hittingTime_mixingTime_equiv`,
`PaperLib.Probability.MarkovChain.HittingTimeMixing`), and the Goldberg–Martin–Paterson
$O(m^4 n^9)$ single-site Glauber dynamics mixing bound for proper $3$-colorings of the $m \times n$
rectangular grid (`PaperLib.Probability.MarkovChain.GlauberGridColoring`; *Random Structures
Algorithms* **24** (2004), no. 3, 279–302, Theorem 3.1).

Section 6 discusses open directions:
- **Section 6.1 Conjecture 33 (`main.tex:750-752`)**: the triangle-lattice crease pattern $T_{m,n}$
  ($2 m n$ equilateral-triangle faces and degree-$6$ interior vertices) and its conjectured
  $O(m n \log(m n))$ face-flip mixing bound are formalized in
  `PaperLib.Combinatorics.OrigamiFlatFold.TriangleLattice` as
  `OrigamiFlatFold.TriangleLatticeMixingConjecture` and re-exported in
  `Papers.arxiv_2502_04279.MainResults` as `Papers.arxiv_2502_04279.TriangleLatticeMixingConjecture`,
  alongside exact crease/face counts, Maekawa equivalence at $60^\circ$ vertices, and exact mixing
  time $1$ on $T_{1,1}$. Figure 7 (`main.tex:756-762`) illustrates an empirical simulation run on
  $T_{50,50}$ without an associated analytical claim.
- **Section 6.2 Questions 34–37 (`main.tex:764-806`)**: pose four open computational-complexity
  questions on kite tilings and general locally/globally flat-foldable sampling without theorem
  statements.

Minor clarifications to intermediate conditions and proof constants in `arXiv:2502.04279v1` are
documented in `## Formalization Notes` below alongside counterexamples and repaired statements;
none affect any main theorem of the paper.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `OrigamiFlatFold.TriangleLatticeMixingConjecture` (`Papers.arxiv_2502_04279.TriangleLatticeMixingConjecture`, `PaperLib.Combinatorics.OrigamiFlatFold.TriangleLattice`) is defined as a `Prop` for Conjecture 33 (`main.tex:750-752`) on $T_{m,n}$.

## Formalization Notes

Every item below notes a minor typographical or side-condition clarification in `arXiv:2502.04279v1`
(`main.tex`), verified via a counterexample theorem in `namespace Papers.arxiv_2502_04279` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) together with the repaired
statement and downstream proofs:

1. **Theorem 3 (`main.tex:224-226`, `arXiv:2502.04279v1`) — alternating sign index**: the
   displayed sum uses $(-1)^n$ rather than the summation index $(-1)^i$. For odd $n$ (e.g., $n = 3$
   with six $60^\circ$ sectors summing to $360^\circ$), the vertex is flat-foldable with
   $\sum_{i=1}^6 (-1)^i \alpha_i = 0$ while $\sum_{i=1}^6 (-1)^3 \alpha_i = -360^\circ \ne 0$.
   Verified in `Papers.arxiv_2502_04279.kawasaki_printed_exponent_counterexample`; repaired in
   `Papers.arxiv_2502_04279.kawasaki_iff` and
   `Papers.arxiv_2502_04279.kawasaki_exists_valid_mv_iff`.
2. **Lemma 13 (`main.tex:378-380`, `arXiv:2502.04279v1`) — boundary shielding in the domain Markov
   property**: shielding $S$ from $E(C) \setminus (S \cup T)$ requires $T$ to contain the
   vertex-interaction boundary $N(S) \setminus S$ (as in the full-complement case
   $T = E(C) \setminus S$). On $S_{2,3}$, taking $S$ to be the three outer creases at $(0, 0)$ and
   $T$ to be the three outer creases at $(0, 1)$ (omitting the shared horizontal crease) gives
   $T \cap N(S) = \emptyset$ and $\mathbb{P}(\sigma|_T = -1) > 0$, yet conditional probabilities
   $0$ versus $1 / 8$. Verified in
   `Papers.arxiv_2502_04279.dlr_unshielded_stampGrid_counterexample`; repaired in
   `Papers.arxiv_2502_04279.FinCreasePattern.dlr_domain_markov` and
   `Papers.arxiv_2502_04279.FinCreasePattern.dlr_domain_markov_uniformDist` with the explicit
   shielding condition `C.boundaryEdges S ⊆ T`.
3. **Section 3.2 Square-Grid Observation (`main.tex:472`, `arXiv:2502.04279v1`) — uniqueness up to
   complementation**: on $S_{m,n}$ ($m, n \ge 1$), flipping all $m n$ faces reverses every interior
   crease twice and acts as the identity, so the set of flipped faces transforming $\sigma_1$ to
   $\sigma_2$ is unique up to complementation in $\{0, 1\}^{m \times n}$ (matching the quotient
   $\mathbb{Z}_2^{mn} / \langle (1, \dots, 1) \rangle$ in Proposition 18, `main.tex:478-485`).
   Verified in `Papers.arxiv_2502_04279.stampMultiFlip_not_unique_counterexample`; repaired in
   `Papers.arxiv_2502_04279.stampMultiFlip_eq_iff` and
   `Papers.arxiv_2502_04279.stampFlipGraphIsoCayley`.
4. **Lemma 21 (`main.tex:512-514`, `arXiv:2502.04279v1`) — base-face normalization and $1 \times n$
   path case**: under the base-pinned bijection $\psi$ of Lemma 20 (with $v_0 = (0, 0)$ fixed at
   color $0$), flipping $F = (0, 0)$ shifts every vertex $u \ne (0, 0)$ by a nonzero constant in
   $\mathbb{Z}/3\mathbb{Z}$ after re-normalizing $v_0$ back to $0$; additionally, on a $1 \times n$
   path ($n \ge 3$), flipping an interior face disconnects the path and can shift an entire
   component. Verified in `Papers.arxiv_2502_04279.miura_faceFlip_base_counterexample` and
   `Papers.arxiv_2502_04279.miura_faceFlip_path_counterexample`; repaired in
   `Papers.arxiv_2502_04279.coloringToMiuraRaw_faceFlip_iff`,
   `Papers.arxiv_2502_04279.miura_faceFlip_iff`, and
   `Papers.arxiv_2502_04279.miura_faceFlip_iff_of_ne_base` (and Theorem 23 holds for all
   $m, n \ge 1$ via the unpinned $3$-to-$1$ Glauber lumping map `miuraGlauberLumpingMap`).
5. **Lemma 25 (`main.tex:548-551`, `arXiv:2502.04279v1`) — prefix-sum consistency and positivity**:
   the equality between the prefix-conditioned marginal and the sum-conditioned binomial ratio
   requires $r = \sum_{i < j} \sigma(i)$ and positive probability for the conditioning event
   $\sum_{i < j} \sigma(i) = r$ (even when the displayed binomial denominator is nonzero, e.g. at
   $n = 2$, $0$-indexed $j = 0$, $r = 2$, where the binomial ratio is $3 / 7 \ne 1 / 2$). Verified
   in `Papers.arxiv_2502_04279.fact_single_marginal_unconstrained_r_counterexample` and
   `Papers.arxiv_2502_04279.validPrefixCount_eq_zero_counterexamples`; repaired in
   `Papers.arxiv_2502_04279.fact_single_marginal` and
   `Papers.arxiv_2502_04279.pr_single_vertex_uniform`.
6. **Section 4.2 Entry Probability (`main.tex:613`, `arXiv:2502.04279v1`) — $1 / 2$ laziness
   factor**: in the proof of Theorem 26, the lazy holding probability $1 / 2$ gives each of the
   $2 n$ faces weight $\frac{1}{4 n}$, so at least two $VV$ faces in $\Omega_V$ yield the sharp
   lower bound $2 \cdot \frac{1}{4 n} = \frac{1}{2 n}$ rather than $\frac{1}{n}$ (at $n = 2$ on
   $(+1, -1, -1, -1)$, the exact transition probability into $\Omega_M$ is $1 / 4 < 1 / 2$).
   Verified in `Papers.arxiv_2502_04279.exit_prob_one_div_n_counterexample`; repaired in
   `Papers.arxiv_2502_04279.one_div_two_mul_le_sum_omegaMFinset_faceFlipMatrix`, yielding the
   same $O(n^5 \log n)$ mixing order in `Papers.arxiv_2502_04279.prop_single_vertex_MC`.
7. **Section 5 Seam Factor and Block Probability (`main.tex:706, 716`, `arXiv:2502.04279v1`)**:
   splitting $S_{m+m', n}$ leaves $n$ horizontal interior seam creases, so literal
   submultiplicativity $a_{m+m', n} \le a_{m,n} a_{m',n}$ fails at $m = m' = n = 1$
   ($a_{2,1} = 2 > 1 = a_{1,1}^2$) and is restored with the seam factor $2^n$
   ($a_{m+m', n} \le 2^n a_{m,n} a_{m',n}$), making $2^{m+n} a_{m,n}$ submultiplicative in both
   coordinates; additionally, on `main.tex:706`, a fixed $2 \times 5$ locally valid configuration
   has probability $2^{-9}$ rather than $2^{-10}$. Verified in
   `Papers.arxiv_2502_04279.stampGridFoldCount_literal_submultiplicativity_counterexample`;
   repaired in `Papers.arxiv_2502_04279.stampGridFoldCount_add_left_le`,
   `Papers.arxiv_2502_04279.stampGridFoldCount_add_right_le`,
   `Papers.arxiv_2502_04279.lem_globalff`, and
   `Papers.arxiv_2502_04279.thm_globalff_square`.

## Module Overview

### Paper Modules (`Papers/arxiv_2502_04279/`)

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2502_04279.Prelims` | Section 2: Kawasaki's theorem, Maekawa's theorem, Big-Little-Big theorem, finite crease-pattern DLR domain Markov property, face-flip reversibility/stationarity, and lazy hypercube mixing. |
| `Papers.arxiv_2502_04279.SquareTwistAndGrid` | Sections 3.1–3.2: `SquareTwistPattern`, hypercube flip-graph isomorphism and $5 N \log N$ mixing; $m \times n$ square-grid antipodal Cayley-graph isomorphism, Markov lumping, and $5 m n \log(m n)$ mixing. |
| `Papers.arxiv_2502_04279.MiuraOri` | Section 3.3: row-alternating Miura-ori local flat-foldability, bijection with grounded proper $3$-colorings of $G_{m,n}$ up to global sign flip, local face-flip characterization, and $3$-to-$1$ Glauber lumping map. |
| `Papers.arxiv_2502_04279.MiuraOriMixing` | Section 3.3: grid $3$-coloring height-function connectivity/primitivity, induced-chain and Dirichlet-form spectral comparison, and $O(m^4 n^9)$ face-flip mixing on the $m \times n$ Miura-ori. |
| `Papers.arxiv_2502_04279.SingleVertexSampler` | Section 4.1: binomial prefix/suffix counting on $C_{2n}$, conditional marginal probabilities, and explicit $2n$-step `Fin.foldl` sequential perfect sampler (`singleVertexPerfectSampler`) with uniform `[0, 1)^{2n}` pushforward law. |
| `Papers.arxiv_2502_04279.SingleVertexChain` | Section 4.2: $\Omega_M \cup \Omega_V$ mountain-count partition of $C_{2n}$, $1 / (2n)$ transition bound into $\Omega_M$, and $S_{2n}$ adjacent-transposition lumping onto $\Omega_M$. |
| `Papers.arxiv_2502_04279.SingleVertexMixing` | Section 4.2: induced chain $P_M$ on $\Omega_M$, Dirichlet comparison with lumped adjacent transpositions, Peres–Sousi hitting-time bound, and $O(n^5 \log n)$ mixing on $C_{2n}$ (plus exact $n = 1$ mixing time $1$). |
| `Papers.arxiv_2502_04279.GlobalFlatFoldability` | Section 5: Justin's $2 \times 5$ locally valid non-foldable pattern, subgrid restriction and neighborhood extension, exponential upper bound $e^{-c m n}$, 2D Fekete subadditivity with seam factor $2^n$, and asymptotic decay rate $e^{-c m n (1 + o(1))}$. |
| `Papers.arxiv_2502_04279.MainResults` | Unified Theorem 1 (`thm_main_lff`), general 2D $(2m + 1) \times (2n + 1)$ `squareTwistGrid` family, square-grid complement-nonuniqueness witness and $S_{1,1}$ base case, and `TriangleLatticeMixingConjecture`. |

### Supporting `PaperLib` Modules

| Module | Contents |
| :--- | :--- |
| `PaperLib.Combinatorics.OrigamiFlatFold.FaceFlip` | General face-flip involutions, origami flip graph $\mathrm{OFG}$, lazy face-flip Markov chain, and coupon-collector coupling on $\{0, 1\}^d$. |
| `PaperLib.Combinatorics.OrigamiFlatFold.TriangleLattice` | Triangle-lattice crease pattern $T_{m,n}$, degree-$6$ Maekawa equivalence, $T_{1,1}$ mixing time, and `OrigamiFlatFold.TriangleLatticeMixingConjecture`. |
| `PaperLib.Probability.MarkovChain.DirichletComparison` | Two-measure Dirichlet spectral-gap comparison, strong Markov lumping, bijection invariance of mixing times, superharmonic hitting-time bounds, and censored (induced) Markov chains. |
| `PaperLib.Probability.MarkovChain.AdjacentTransposition` | Adjacent-transposition walk on $S_n$, Wilson's $O(n^3 \log n)$ mixing theorem (proved under standard Lean axioms), and relaxation-time corollaries. |
| `PaperLib.Probability.MarkovChain.GlauberGridColoring` | Single-site Glauber dynamics on proper $q$-colorings of $G_{m,n}$ and Goldberg–Martin–Paterson's $O(m^4 n^9)$ $3$-coloring mixing pillar. |
| `PaperLib.Probability.MarkovChain.HittingTimeMixing` | Worst-case large-set hitting time $\mathrm{hit}_\alpha(P)$ and Peres–Sousi mixing-hitting equivalence (proved under standard Lean axioms). |

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2502_04279` |
| :--- | :--- |
| **Theorem 1** (`main.tex:168-170`) | `thm_main_lff` |
| **Theorem 2** (`main.tex:177-179, 714-721`) | `thm_globalff_square`, `globalff_square_limit` |
| **Theorem 3** (Kawasaki's Theorem, `main.tex:224-226`) | `kawasaki_iff`, `kawasaki_exists_valid_mv_iff` |
| **Theorem 4** (Maekawa's Theorem, `main.tex:229-232`) | `maekawa_sum_toInt` |
| **Theorem 5** (Big-Little-Big, `main.tex:249-251`) | `big_little_big` |
| **Definitions 6–7** (Face flip & $\mathrm{OFG}(C)$, `main.tex:257-268`) | `OrigamiFlatFold.faceFlip`, `OrigamiFlatFold.IsFlippableFace`, `OrigamiFlatFold.origamiFlipGraph` |
| **Definition 8** ($\varepsilon$-mixing time, `main.tex:308-313`) | `Matrix.mixingTime` |
| **Theorem 9** (`main.tex:328-331`) | `mixingTime_spectral_bounds` |
| **Lemma 10** (`main.tex:340-343`) | `dirichlet_spectralGap_comparison` |
| **Definition 11** (`main.tex:347-349`) | `Matrix.inducedChain` |
| **Theorem 12** (`main.tex:357-360`) | `peres_sousi_hitting_mixing` |
| **Lemma 13** (`main.tex:378-380`) | `FinCreasePattern.dlr_domain_markov`, `FinCreasePattern.dlr_domain_markov_uniformDist` |
| **Lemma 14** (Face-flip chain reversibility, `main.tex:392-394`) | `faceFlip_reversible_uniform`, `faceFlip_stationary_uniform` |
| **Theorem 15** (`main.tex:411-414`) | `hypercube_lazy_walk_mixing` |
| **Proposition 16** (Square-twist flip graph $\cong Q_d$, `main.tex:436-438`) | `SquareTwistPattern.flipGraphIsoHypercube`, `SquareTwistPattern.nonempty_flipGraphIsoHypercube`, `squareTwistGrid` |
| **Theorem 17** (`main.tex:460-462`) | `mixingTime_squareTwist_le`, `mixingTime_squareTwistGrid_le` |
| **Proposition 18** (Square-grid flip graph $\cong \mathbb{Z}_2^{mn}/\langle\mathbf{1}\rangle$, `main.tex:478-480`) | `stampFlipGraphIsoCayley`, `nonempty_stampFlipGraphIsoCayley` |
| **Theorem 19** (`main.tex:490-492`) | `mixingTime_squareGrid_le`, `mixingTime_squareGrid_one_one` |
| **Lemma 20** (`main.tex:508-510`) | `miuraColoringEquiv` |
| **Lemma 21** (`main.tex:512-514`) | `coloringToMiuraRaw_faceFlip_iff`, `miura_faceFlip_iff`, `miura_faceFlip_iff_of_ne_base` |
| **Lemma 22** (`main.tex:518-520`) | `glauber_three_coloring_grid_mixing` |
| **Theorem 23** (`main.tex:524-526`) | `miura_faceFlip_mixing` |
| **Proposition 24** (`main.tex:542-544`) | `pr_single_vertex_uniform`, `singleVertexPerfectSampler`, `measure_pi_singleVertexPerfectSampler_eq` |
| **Lemma 25** (`main.tex:548-551`) | `fact_single_marginal`, `fact_single_marginal_sum` |
| **Theorem 26** (`main.tex:571-573`) | `prop_single_vertex_MC`, `singleVertex_mixingTime_one` |
| **Observation 27** (`main.tex:577-579`) | `obs_number_mountains`, `c2nValid_iff_mountainCount_eq` |
| **Lemma 28** (`main.tex:589-591`) | `lem_adj_transposition` |
| **Remark 29** (Justin's $2 \times 5$ pattern, Figure 4, `main.tex:646-648`) | `justinPattern`, `isLocallyMaekawaGrid_justinPattern`, `not_isFoldableStampGrid_justinPattern` |
| **Lemma 30** (`main.tex:666-674`) | `extendingLFF` |
| **Lemma 31** (`main.tex:694-696`) | `prob_isFoldableStampGrid_le_exp`, `lem_globalff` |
| **Remark 32** (Extension to other lattices, `main.tex:723-725`) | Prose discussion of analogous extension/non-foldability argument (e.g. Miura-ori). |
| **Conjecture 33** (Triangle lattice $T_{m,n}$, `main.tex:750-752`) | `TriangleLatticeMixingConjecture`, `triangleLatticeMixingConjecture_iff_paper` |
| **Questions 34–37** (Open complexity questions, `main.tex:784-805`) | Open computational complexity questions in Section 6.2 (no theorem statements). |
