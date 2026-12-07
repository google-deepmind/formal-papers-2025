# An Elementary Expository Study: From Metric Spaces to Hilbert Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ismail Gemaledin and Iusuf Gemaledin, *An Elementary Expository Study: From Metric Spaces to Hilbert Spaces* (`arXiv:2510.24997`, submitted 2025-10-28, `main.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *An Elementary Expository Study: From Metric Spaces to Hilbert Spaces*
- **Author(s)**: Ismail Gemaledin, Iusuf Gemaledin
- **Copyright**: Copyright © 2025 Ismail Gemaledin, Iusuf Gemaledin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.24997 (`arXiv:2510.24997v1`); arXiv math.GN (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable compiled definition, theorem, lemma, corollary, and illustrative example in Sections 2–10 of `main.tex` (lines 63–2075, ending at `\end{document}` at line 2202) is formalized unconditionally under standard Lean axioms, using canonical Mathlib metric, topological, sequence, and inner-product structures together with [`PaperLib/Topology/UniformSpace/Premetric.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/UniformSpace/Premetric.lean) (`QuasiUniformity.IsPseudometric`, `QuasiUniformity.IsMetricDist`) and [`PaperLib/Topology/Compactness/MooreSmithNet.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/Compactness/MooreSmithNet.lean) for Moore–Smith net convergence.

Notes on formalization conventions and errata:

- For the distance-to-a-subset characterization of closed sets in Section 8 (`main.tex` line 1358), where Section 7 (`main.tex` lines 1096–1098) defines point-to-set distance $d(a, A)$ for non-empty sets $A$, both the extended-distance characterization (`isClosed_iff_forall_infEDist_eq_zero`, valid for all sets including $\emptyset$) and the real-valued `Metric.infDist` characterization (`isClosed_iff_forall_infDist_eq_zero`, requiring `F.Nonempty` because Mathlib totalizes `Metric.infDist x ∅ = 0`) are formalized.
- Two discrepancies in the source text — the unqualified remark on $D(A, x) = 0$ in strict metric spaces in Section 4 (`main.tex` lines 541–543) and the missing complex conjugate in an intermediate Cauchy–Schwarz expansion in Section 10 (`main.tex` line 1992) — are documented with compiling Lean counterexamples and repairs in [Formalization Notes](#formalization-notes).

## Section-to-Module Map

| Source section(s) (`main.tex`) | Lean module | Contents |
| :--- | :--- | :--- |
| Umbrella export | [`Papers/arxiv_2510_24997.lean`](Papers/arxiv_2510_24997/) | Public re-export of all five section modules |
| Sections 2–3 (L63–460): *Metrics*, *Metric Spaces* | [`Metrics.lean`](Papers/arxiv_2510_24997/Metrics.lean) | Metric/pseudometric axioms via canonical `QuasiUniformity.IsPseudometric`/`IsMetricDist`, standard examples ($\mathbb{R}$, $\mathbb{R}^2$, scaled, discrete, Euclidean $\mathbb{R}^n$, $\ell^\infty$ square, $\ell^1$ Manhattan, bounded quotient $d/(1+d)$, $\mathbb{Q}$), boundedness & diameter, standard bounded metric $\min(d, 1)$, ball comparison of topologies, equivalence of $\ell^2$/$\ell^\infty$/$\ell^1$ and product topologies, unit-ball geometries, countable product metric on $\mathbb{N} \to \mathbb{R}$ |
| Section 4 (L483–609): *Pseudo-Metric Spaces* | [`PseudoMetrics.lean`](Papers/arxiv_2510_24997/PseudoMetrics.lean) | Pseudometric axioms via `QuasiUniformity.IsPseudometric`, zero/single-coordinate/string pseudometrics, distance to subsets (with `exists_notMem_infDist_zero_real_open` counterexample and closure characterization), first/second countability and separability, Moore–Smith net convergence, diameter & non-topological-invariance witness, bounded pseudometrics, countable product pseudometric, pseudometric isometries (and non-injective examples), metric quotient |
| Sections 5–7 (L614–1110): *Continuity and Convergence*, *Open Balls and Neighborhoods*, *Limits* | [`ContinuityLimits.lean`](Papers/arxiv_2510_24997/ContinuityLimits.lean) | Sequence convergence, $\varepsilon$-$\delta$ continuity on $\mathbb{R}$ and metric spaces, constant/identity/linear/quadratic/$\sin(x^2)$ examples, composition, open-ball and neighborhood continuity characterizations, neighborhood filter axioms $N_1$–$N_5$, neighborhood bases, sequential continuity, step-function discontinuity, $\sup$/$\inf$ approximation, point-to-set distance sequences |
| Sections 8–9 (L1112–1733): *Open Sets and Closed Sets*, *Subspaces and Equivalent Metrics* | [`OpenClosedSubspaces.lean`](Papers/arxiv_2510_24997/OpenClosedSubspaces.lean) | Open sets as unions of balls, open/closed topological axioms $O_1$–$O_4$ and $C_1$–$C_4$, countable intersection/union counterexamples, open/closed preimage continuity, clopen/connected characterization, limit points & isolated points, sequential and distance characterizations of closed sets, normality of pseudometric spaces, metric subspaces ($\mathbb{Q}$, $I^n$, $S^n$, hyperplane), isometric vs. topological equivalence, Lipschitz criteria, 4-way homeomorphism characterization |
| Section 10 (L1735–2075): *An Infinite-Dimensional Euclidean Space* | [`HilbertSpace.lean`](Papers/arxiv_2510_24997/HilbertSpace.lean) | Finite Euclidean $E^m$, real sequence space $\ell^2$ (`lp _ 2`) with direct Cauchy–Schwarz, triangle inequality, finite-dimensional embeddings, and right-shift self-isometry onto $\{u \mid u_0 = 0\}$; first-linear complex/real inner product spaces `FirstLinearInnerProduct` (with bridges to `InnerProductSpace`, induced metric `toNormedAddCommGroup_dist`, and examples $\mathbb{C}^N$, $\ell^2(\mathbb{C})$, $\mathcal{C}([a,b])$ with infinite-dimensionality and non-vacuity witnesses, $\mathbb{R}^n$, $L^2[a,b]$), Cauchy–Schwarz with linear-dependence equality characterization, induced norm, Parallelogram Law, and Pythagorean Theorem |

## Formalization Notes

Source checked: `main.tex` (Ismail Gemaledin and Iusuf Gemaledin, *An Elementary Expository Study: From Metric Spaces to Hilbert Spaces*, `arXiv:2510.24997`, 2025-10-28, ending at `\end{document}` at line 2202).

### Statement & Proof Discrepancies

1. **Missing complex conjugate in the Cauchy–Schwarz quadratic expansion** (`arXiv:2510.24997`, `main.tex` Section 10, line 1992):
   - **Printed claim**: Using the paper's first-argument-linear complex inner product convention ($\langle \alpha x + \beta y, z \rangle = \alpha \langle x, z \rangle + \beta \langle y, z \rangle$ and $\langle x, y \rangle = \overline{\langle y, x \rangle}$, Definition at lines 1891–1903), the proof of the Cauchy–Schwarz inequality expands $\|x - \lambda y\|^2$ for any scalar $\lambda \in \mathbb{C}$ as:
     $$\|x - \lambda y\|^2 = \langle x - \lambda y, x - \lambda y \rangle = \|x\|^2 - 2 \operatorname{Re}(\lambda \langle x, y \rangle) + |\lambda|^2 \|y\|^2.$$
   - **Discrepancy**: Expanding $\langle x - \lambda y, x - \lambda y \rangle$ with linearity in the first slot and conjugate-linearity in the second slot gives
     $$\langle x, x \rangle - \langle \lambda y, x \rangle - \langle x, \lambda y \rangle + \lambda \overline{\lambda} \langle y, y \rangle = \|x\|^2 - \lambda \overline{\langle x, y \rangle} - \overline{\lambda} \langle x, y \rangle + |\lambda|^2 \|y\|^2 = \|x\|^2 - 2 \operatorname{Re}(\overline{\lambda} \langle x, y \rangle) + |\lambda|^2 \|y\|^2.$$
     Because $\overline{\lambda}$ is missing in the printed cross term, the displayed equality fails over $\mathbb{C}$ whenever $\operatorname{Im}(\lambda) \neq 0$ and $\operatorname{Im}(\langle x, y \rangle) \neq 0$. Moreover, with the substitution $\lambda = \frac{\langle x, y \rangle}{\|y\|^2}$ on line 1994, the un-conjugated product $\lambda \langle x, y \rangle$ yields $\operatorname{Re}(\langle x, y \rangle^2) / \|y\|^2$ rather than $|\langle x, y \rangle|^2 / \|y\|^2$ as needed for line 1996, whereas the conjugated term $\overline{\lambda} \langle x, y \rangle = \frac{|\langle x, y \rangle|^2}{\|y\|^2}$ yields line 1996 directly. (Over $\mathbb{R}$, $\overline{\lambda} = \lambda$, so the printed identity holds in the real case.)
   - **Lean counterexample**: `Papers.arxiv_2510_24997.cauchy_schwarz_printed_expansion_counterexample` in [`HilbertSpace.lean`](Papers/arxiv_2510_24997/HilbertSpace.lean) proves in `EuclideanSpace ℂ (Fin 1)` with $x = (i)$, $y = (1)$, and $\lambda = i$ (satisfying every standing hypothesis of Section 10) that $\|x - \lambda y\|^2 = 0$ whereas $\|x\|^2 - 2 \operatorname{Re}(\lambda \langle x, y \rangle) + |\lambda|^2 \|y\|^2 = 4 \neq 0$.
   - **Repaired statement**: `Papers.arxiv_2510_24997.ipNorm_sub_smul_sq` in [`HilbertSpace.lean`](Papers/arxiv_2510_24997/HilbertSpace.lean) proves the exact identity for all scalars $\alpha \in \mathbb{R}$ or $\mathbb{C}$:
     $$\|x - \alpha y\|^2 = \|x\|^2 - 2 \operatorname{Re}(\overline{\alpha} \langle x, y \rangle) + |\alpha|^2 \|y\|^2,$$
     and `Papers.arxiv_2510_24997.ip_cauchy_schwarz` completes the Cauchy–Schwarz proof from this repaired identity.

2. **Unqualified point-to-set distance remark in strict metric spaces** (`arXiv:2510.24997`, `main.tex` Section 4, lines 541–543):
   - **Printed claim**: "In pseudo-metric spaces, a point $x$ with $D(A,x) = 0$ might not belong to $A$, unlike in strict metric spaces."
   - **Discrepancy**: Even in a strict metric space, $D(A, x) = 0$ does not imply $x \in A$ for non-closed subsets $A$; for any non-empty subset $A$ of a pseudometric (or metric) space, $D(A, x) = 0$ holds if and only if $x \in \overline{A}$. The genuine distinction between pseudometric and metric spaces holds for closed sets and in particular for singletons $A = \{y\}$, which are closed in metric spaces (so $d(x, y) = 0 \implies x = y$) but need not be closed in pseudometric spaces.
   - **Lean counterexample**: `Papers.arxiv_2510_24997.exists_notMem_infDist_zero_real_open` in [`PseudoMetrics.lean`](Papers/arxiv_2510_24997/PseudoMetrics.lean) proves in the strict metric space $\mathbb{R}$ that $0 \notin (0, 1)$ while `Metric.infDist (0 : ℝ) (Set.Ioo (0 : ℝ) 1) = 0`.
   - **Repaired statement**: `Papers.arxiv_2510_24997.infDist_zero_iff_mem_closure` in [`PseudoMetrics.lean`](Papers/arxiv_2510_24997/PseudoMetrics.lean) establishes `Metric.infDist x A = 0 ↔ x ∈ closure A` for any non-empty subset $A$, `Papers.arxiv_2510_24997.exists_notMem_infDist_zero_fstCoord2` exhibits the genuine singleton distinction in `(Fin 2 → ℝ, |x 0 - y 0|)`, and `Papers.arxiv_2510_24997.isClosed_iff_forall_infDist_eq_zero` in [`OpenClosedSubspaces.lean`](Papers/arxiv_2510_24997/OpenClosedSubspaces.lean) characterizes closed subsets via $d(x, F) = 0 \implies x \in F$.
