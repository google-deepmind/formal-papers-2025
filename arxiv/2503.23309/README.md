# Fixed points theorems for $b$-enriched multivalued nonexpansive mappings and *-$b$-enriched nonexpansive mappings

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ioan Trifoi, *"Fixed points theorems for $b$-enriched multivalued nonexpansive mappings and *-$b$-enriched nonexpansive mappings"* (`arXiv:2503.23309`, submitted 2025-03-30).

## Formalization Notes

All references below cite the compiled text in `main.tex` (`arXiv:2503.23309`, submitted 2025-03-30). Each item documents a statement or proof step whose hypotheses as printed require refinement for universal validity, together with the verified Lean counterexample and amended theorem.

### 1. Averaged Fixed-Point Invariance at $\mu = 0$ (Lemma 2, `main.tex` lines 159–167)

- **Note**: Lemma 2 writes $F(T_\lambda) = F(T)$ for $T_\lambda x = (1 - \lambda)x + \lambda T x$ without explicitly stating $\lambda \ne 0$. When $\lambda = 0$ and $T(x)$ is nonempty for every $x \in M$, $T_0(x) = \{x\}$ for all $x \in M$, so $F(T_0) = M$ even when $F(T) \subsetneq M$.
- **Lean counterexample**: `exists_counterexample_fpTTl_zero` (`Papers/arxiv_2503_23309/Preliminaries.lean`), taking $M = [0, 1] \subseteq \mathbb{R}$ and $T(x) = \{0\}$, where $1 \in F(T_0)$ while $1 \notin F(T)$.
- **Formalized statement**: `multivaluedFixedPtsOn_averagedSetMap` (`Preliminaries.lean`) under the hypothesis $\mu \ne 0$.

### 2. Step-Size Range $\theta \in (0, 1/(b + 1))$ in Krasnoselskii Convergence (Theorems 2–4 & Corollary 1, `main.tex` lines 224–347)

- **Note**: Theorem 2, Theorem 3, Corollary 1, and Theorem 4 quantify over an arbitrary parameter $\theta \in (0, 1)$. Inside the proof of Theorem 2 (`main.tex` lines 233–245), $\theta$ is factored as $\theta = \lambda \mu$ with $\mu = 1/(b + 1)$ and $\lambda \in (0, 1)$, which forces $0 < \theta < 1/(b + 1)$. When $b > 0$ and $\theta \ge 1/(b + 1)$, the effective Krasnoselskii parameter $\lambda = (b + 1)\theta \ge 1$ for the averaged mapping $T_\mu$, and asymptotic regularity as well as weak/strong convergence can fail even on compact convex subsets of $\mathbb{R}$.
- **Lean counterexamples**: `exists_counterexample_convbenm_theta_eq_inv` (at $\theta = 1/(b + 1) = 1/2$ with $x_0 = 1/3$) and `exists_counterexample_convbenm_theta_gt_inv` (at $\theta = 3/4 \in (1/(b + 1), 1)$ with $x_0 = 3/5$) in `Papers/arxiv_2503_23309/EnrichedMultivalued.lean`. Both use $C = [-1, 1] \subseteq \mathbb{R}$, $b = 1$, and $T(x) = \{\max(-1, \min(1, -3x))\}$, which is compact-valued, Hausdorff continuous, $1$-enriched multivalued nonexpansive, hemicompact, and satisfies $F(T) = \{0\}$ and $T(0) = \{0\}$, yet $x_n = (-1)^n x_0$ satisfies $d(x_n, T x_n) \not\to 0$ and neither converges weakly nor strongly.
- **Amended statements**: `tendsto_infDist_zero_of_enrichedMultivaluedKrasnoselskii`, `exists_fixedPt_tendsto_of_hemicompact`, `exists_fixedPt_tendsto_of_isCompact`, and `exists_fixedPt_tendsto_weak_of_weakCompact` (`EnrichedMultivalued.lean`), with `0 < θ` and `θ < 1 / (b + 1)`.

### 3. Nonemptiness of $F(T)$ Under Hemicompactness (Theorem 3, `main.tex` lines 289–301)

- **Note**: Theorem 3 omits $F(T) \ne \emptyset$ from its hypotheses (present in Theorem 2) while invoking Theorem 2 on line 298. On an unbounded closed convex set $C$, hemicompactness and Hausdorff continuity of $T : C \to CB(C)$ do not imply $F(T) \ne \emptyset$. (In Corollary 1, compactness of $K$ yields $F(T) \ne \emptyset$ via Theorem 1.)
- **Lean counterexample**: `exists_counterexample_strongconvbemnm_nonempty` (`EnrichedMultivalued.lean`), taking $C = [0, \infty) \subseteq \mathbb{R}$ and $T(x) = \{x + 1\}$, which is $0$-enriched multivalued nonexpansive, Hausdorff continuous, and vacuously hemicompact (as $d(x_n, T x_n) = 1$), satisfies $Tp = \{p\}$ vacuously on $F(T) = \emptyset$, and diverges for all $\theta \in (0, 1)$.
- **Formalized statement**: `exists_fixedPt_tendsto_of_hemicompact` (`EnrichedMultivalued.lean`), explicitly assuming `(multivaluedFixedPtsOn C T).Nonempty`.

### 4. Codomain and Enrichment Constant in Example 1 (`main.tex` lines 351–362)

- **Note**:
  1. Example 1 states $C = [1/2, 1]$ and $T : C \to K(C)$ defined by $T(x) = [1/x, 1/x^2]$. However, $T(1/2) = [2, 4] \nsubseteq [1/2, 1]$ (its values lie in $K([1, 4]) \subset K(\mathbb{R})$ rather than $K(C)$).
  2. The calculation in `main.tex` lines 354–359 (Equation (17)) concludes that $T$ is $5/2$-enriched multivalued nonexpansive on $[1/2, 1]$. Near $x = 1/2$, $(x + y)/(x^2 y^2)$ approaches $16$, and when $x < y$ the inequality $|b(x - y) + (y^2 - x)/(x y^2)| \le |b(x - y) + (y^2 - x^2)/(x^2 y^2)|$ can fail because $(y^2 - x)/(x y^2)$ may share the negative sign of $b(x - y)$ (for example at $x = 1/2, y = 3/5$, where $y^2 - x = 9/25 - 1/2 < 0$). In addition, line 354 computes the Hausdorff distance of intervals via cross-endpoints $\max\{|a_1 - b_2|, |a_2 - b_1|\}$ rather than $\max\{|a_1 - a_2|, |b_1 - b_2|\}$. Explicitly at $x = 1/2, y = 3/5$ and $b = 5/2$, we have $(5/2)x + Tx = [13/4, 21/4]$ and $(5/2)y + Ty = [19/6, 77/18]$, so $H((5/2)x + Tx, (5/2)y + Ty) = \max(|13/4 - 19/6|, |21/4 - 77/18|) = \max(1/12, 35/36) = 35/36 > 7/20 = (5/2 + 1)|x - y|$ (and even the cross-endpoint difference $|13/4 - 77/18| = 37/36 > 7/20$). Since $(x + y)/(x^2 y^2) \le 16$ on $[1/2, 1]$, the bound $|b - (x+y)/(x^2y^2)| \le b + 1$ holds for $b = 15/2$.
- **Lean verification**: `example_enriched_not_nonexpansive` (`EnrichedMultivalued.lean`) proves `¬ IsCompactValuedOn C T`, `T x ⊆ [1, 4]`, failure of nonexpansiveness and quasi-nonexpansiveness, `IsEnrichedMultivaluedNonexpansiveWithOn (15 / 2) C T`, and `¬ IsEnrichedMultivaluedNonexpansiveWithOn (5 / 2) C T`.

### 5. Boundedness of $C$ in \*-$b$-Enriched Existence and Convergence (Theorems 6, 7 & 9, `main.tex` lines 465–652, 730–820)

- **Note**: Theorems 6, 7, and 9 state $C$ as a nonempty closed convex subset of a Hilbert space $H$ without assuming $C$ is bounded. The proof of Theorem 6 (line 490) uses weak compactness of $C$ (which holds for closed convex sets in a Hilbert space iff $C$ is bounded), and Theorems 7 and 9 rely on Theorem 6 to obtain $F(T) \ne \emptyset$. Without boundedness of $C$, fixed points need not exist.
- **Lean counterexample**: `exists_counterexample_starEnriched_unbounded` (`Papers/arxiv_2503_23309/StarEnriched.lean`), taking $C = [0, \infty) \subseteq \mathbb{R}$ and $T(x) = \{x + 1\}$, which satisfies $T : C \to CC(C)$, \*-$0$-enriched nonexpansiveness, and hemicompactness on the closed convex set $C$, yet $F(T) = \emptyset$ and every best-approximation Krasnoselskii sequence diverges.
- **Amended statements**: `exists_fixedPt_starEnriched_hilbert`, `exists_fixedPt_tendsto_starEnriched_hemicompact` / `exists_theta_fixedPt_tendsto_starEnriched_hemicompact`, and `exists_fixedPt_tendsto_weak_starEnriched` / `exists_theta_fixedPt_tendsto_weak_starEnriched` (`StarEnriched.lean`) explicitly assume `IsBounded C`. Additionally, `exists_fixedPt_tendsto_starEnriched_of_nonempty` and `exists_fixedPt_tendsto_weak_starEnriched_of_nonempty` remove boundedness of $C$ in favor of `(multivaluedFixedPtsOn C T).Nonempty`.

### 6. Intermediate Singleton Claim in the Proof of Theorem 8 (`main.tex` line 677)

- **Note**: Theorem 8 assumes there exists $p \in F(T)$ such that $Tp = \{p\}$. On line 677 of the proof, it is deduced that $F(T) = F(P_T) = F(P_{T_\mu}) = F(T_\mu) = \{p\}$. In fact, a singleton value at one fixed point does not preclude other fixed points (nor do all fixed points have to be endpoints).
- **Lean counterexample**: `exists_counterexample_weak_convergence1_proof_singleton_claim` (`StarEnriched.lean`), taking $C = [0, 1] \subseteq \mathbb{R}$, $T(0) = \{0\}$, and $T(x) = [0, 1]$ for $x \ne 0$, where $T : C \to CC(C)$ is \*-$0$-enriched nonexpansive, $0 \in F(T)$ satisfies $T(0) = \{0\}$, and $1 \in F(T)$ so $F(T) \ne \{0\}$.
- **Amended proof & statement**: Theorem 8 holds as stated (and more generally whenever $F(T) \ne \emptyset$, for all $0 < \theta < 1/(b + 1)$ without requiring boundedness of $C$ or $Tp = \{p\}$) by combining Opial's property with Fejér monotonicity in `exists_fixedPt_tendsto_weak_starEnriched_of_nonempty` and `exists_theta_fixedPt_tendsto_weak_starEnriched_of_nonempty` (`StarEnriched.lean`).

## Source & Attribution

- **Title**: *Fixed points theorems for $b$-enriched multivalued nonexpansive mappings and *-$b$-enriched nonexpansive mappings*
- **Author(s)**: Ioan Trifoi
- **Copyright**: Copyright © 2025 Ioan Trifoi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.23309 (`arXiv:2503.23309v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, auxiliary results, fixed-point existence theorems, structural theorems, strong and weak Krasnoselskii convergence theorems, remarks, and examples of `arXiv:2503.23309`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) over canonical real normed, uniformly convex Banach, and Hilbert space structures.

Several statements require clarified side conditions documented and disproved in `## Formalization Notes`:

- **Lemma 2**: fixed-point invariance $F(T_\mu) = F(T)$ holds for $\mu \ne 0$ and fails at $\mu = 0$.
- **Theorem 1**: $C(D)$ is formalized as nonempty compact subsets $K(D)$ (`IsCompactValuedOn D T`, without requiring convexity of values) via the Goebel--Lim asymptotic-center theorem; **Lemma 1** is formalized both for $CB(D)$ (`IsClosedBoundedValuedOn`) in strictly convex normed spaces and for $K(D)$ (`IsCompactValuedOn`) in Hilbert spaces.
- **Theorems 2–4 & Corollary 1**: Krasnoselskii asymptotic regularity and strong/weak convergence hold for step sizes $0 < \theta < 1/(b+1)$, and fail for $\theta = 1/(b+1)$ and $\theta \in (1/(b+1), 1)$; Theorem 3 also requires $F(T) \ne \emptyset$ when the domain $C$ is unbounded.
- **Example 1** (including Equation (17)): $T(x) = [1/x, 1/x^2]$ maps $[1/2, 1]$ into $K([1, 4])$ rather than $K([1/2, 1])$, fails nonexpansiveness and quasi-nonexpansiveness, fails $5/2$-enriched nonexpansiveness, and is $15/2$-enriched nonexpansive.
- **Theorems 6, 7 & 9**: boundedness of the closed convex subset $C \subseteq H$ is required to guarantee weak compactness of $C$ and existence of fixed points; Theorem 7 and Theorem 9 also hold on arbitrary closed convex sets (even unbounded) provided $F(T) \ne \emptyset$.
- **Theorem 8**: the theorem itself holds whenever $F(T) \ne \emptyset$ (for all $0 < \theta < 1/(b+1)$), while the intermediate claim in its proof that $Tp = \{p\}$ forces $F(T) = \{p\}$ fails in general.

## Modules

| Module | Source correspondence | Summary of formalized results |
|:--- |:--- |:--- |
| [PreliminariesCore.lean](Papers/arxiv_2503_23309/PreliminariesCore.lean) | Lemma 3, Defs 3–6, Lemma 4, Remark 1 | `multivaluedFixedPtsOn`, `IsClosedBoundedValuedOn`, `IsCompactValuedOn`, `IsClosedConvexValuedOn`, `averagedSetMap`, Hausdorff scaling laws, `norm_combo_sq_hilbert`, `IsMultivaluedHemicompactOn`, `bestApproxOp`, selectors, Chebyshev properties of reflexive strictly convex and weakly compact convex sets, weak norm bounds |
| [Preliminaries.lean](Papers/arxiv_2503_23309/Preliminaries.lean) | Defs 1–2, Thm 1, Lemmas 1–2 | $b$-enriched single-valued and multivalued nonexpansive maps, reduction to $T_{1/(b+1)}$, `multivaluedFixedPtsOn_averagedSetMap` and `exists_counterexample_fpTTl_zero`, Goebel--Lim fixed-point existence `exists_fixedPt_of_isEnrichedMultivaluedNonexpansiveOn`, closedness and convexity of $F(T)$ |
| [EnrichedMultivalued.lean](Papers/arxiv_2503_23309/EnrichedMultivalued.lean) | Thms 2–4, Cor 1, Example 1 | Krasnoselskii sequences, `tendsto_infDist_zero_of_enrichedMultivaluedKrasnoselskii`, $\theta \ge 1/(b+1)$ sharpness counterexamples, strong convergence under hemicompactness and compactness, `F(T) ≠ ∅` counterexample, weak convergence on weakly compact convex sets, `example_enriched_not_nonexpansive`, joint 2D Hilbert witness |
| [StarEnriched.lean](Papers/arxiv_2503_23309/StarEnriched.lean) | Def 7, Obs 1, Lemma 5, Thms 5–9, Remarks 2–4 | `IsStarEnrichedNonexpansiveWithOn`, `IsStarNonexpansiveOn`, $F(P_{T_\mu}) = F(P_T)$, best-approximation selectors, closedness/convexity and existence of $F(T)$, non-uniqueness witness, unbounded-domain counterexample, strong and weak convergence of best-approximation Krasnoselskii iterations, Picard equivalence, Theorem 8 proof counterexample, joint 2D Hilbert witness |
| [../arxiv_2503_23309.lean](Papers/arxiv_2503_23309/) | Full paper umbrella | Publicly re-exports all four modules under `Papers.arxiv_2503_23309` |

## Non-Vacuity & Sharpness Witnesses

- `exists_witness_enriched_multivalued_hilbert`: constructs a compact-valued Hausdorff continuous $2$-enriched multivalued nonexpansive mapping on the closed ball `Metric.closedBall 0 3` in `EuclideanSpace ℝ (Fin 2)` with genuine non-singleton values, $F(T) = \{0\}$, $T(0) = \{0\}$, and failure of Hausdorff nonexpansiveness ($b = 0$).
- `exists_witness_starEnriched_not_starNonexpansive`: constructs a hemicompact \*-$1$-enriched nonexpansive mapping $T : C \to CC(C)$ on `Metric.closedBall 0 3` in `EuclideanSpace ℝ (Fin 2)` with non-singleton convex values, $p \in F(T)$ with $T p \ne \{p\}$, and failure of \*-nonexpansiveness ($b = 0$).
- `exists_two_fixedPts_starEnriched_hilbert`: witnesses non-uniqueness in Theorem 6 (Remark 3).
