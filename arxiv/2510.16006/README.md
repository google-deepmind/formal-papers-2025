# Generic Extensions Are Recurrent for Aperiodic Probability Automorphisms (`arXiv:2510.16006`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of D. K. Kozyreva and V. V. Ryzhikov, *"Generic extensions are recurrent for aperiodic probability automorphisms"* (*Типичные расширения рекуррентны для апериодического автоморфизма вероятностного пространства*).

## Source & Attribution

- **Title**: *Generic extensions are recurrent for aperiodic probability automorphisms*
- **Author(s)**: D. K. Kozyreva, V. V. Ryzhikov
- **Copyright**: Copyright © 2025 D. K. Kozyreva, V. V. Ryzhikov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.16006 (`arXiv:2510.16006v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas (Lemmas 1–3), main theorems (Theorems 1–2), and the Section 1 ergodic corollaries of `kr.tex` (`arXiv:2510.16006v1`) are formalized and proved in Lean 4 under standard Lean axioms. An intermediate continuity claim for the recurrence measure functional $\varphi(R)$ in the proof of Lemma 2 (`kr.tex:157`) is refuted by an explicit counterexample and repaired via lower semicontinuity (see `## Formalization Notes`), leaving Lemma 2, Theorem 1, and Theorem 2 intact.

## Formalization Notes

### 1. Lower Semicontinuity vs. Continuity of the Recurrence Measure Functional (Section 3, Proof of Lemma 2)

- **Source location**: `kr.tex` (`arXiv:2510.16006v1`), Section 3, proof of Lemma 2 (`kr.tex:155-157`).
- **Source statement**: For fixed integers $m, n \ge 1$, the proof defines
  $$U_{m, n} = \{R \in \mathrm{Ext}(S) : \varphi(R) = \mu(\{x : \rho(C(x, n, R), \mathrm{Id}) < 1/m\}) > 0\}$$
  and states that $U_{m, n}$ is open because $\varphi(R)$ depends continuously on $R$.
- **Mathematical note**: Because the sublevel condition $\rho(C(x, n, R), \mathrm{Id}) < 1/m$ is strict, the functional $\varphi(R)$ is **lower semicontinuous** rather than continuous on $\mathrm{Ext}(S)$ in the weak topology. Along a convergent sequence $R_k \to R_0$, $\varphi(R_k)$ can jump strictly downward at the limit when $\rho(C(x, n, R_0), \mathrm{Id})$ attains the threshold value $1/m$ on a set of positive $\mu$-measure. Lower semicontinuity of $\varphi$ still implies that the strict superlevel set $U_{m, n} = \varphi^{-1}((0, \infty))$ is open, so Lemma 2, Theorem 1, and Theorem 2 hold without change to their statements.
- **Formalization**:
  - **Counterexample**: `Papers.arxiv_2510_16006.not_continuous_recurrenceMeasure` (`Papers/arxiv-2510.16006/RecurrenceGDelta.lean`) constructs an explicit counterexample on `(UnitAddCircle, AddCircle.haarAddCircle)` with aperiodic irrational rotation $S(x) = x + \sqrt{2} \pmod 1$, a dense sequence $\{a_i\}$, $m = 1$, $n = 1$, and $A = X$: choosing direct-product rotations $R_{\theta_k} = S \times T_{\theta_k} \to S \times T_{\theta_0} = R_{\theta_0}$ where the Halmos distance from $T_\theta$ to $\mathrm{Id}$ increases continuously from $0$ to $1$, one has $\varphi(R_{\theta_k}) = 1$ for every $k$ while $\varphi(R_{\theta_0}) = 0$.
  - **Sharp repair (lower semicontinuity)**: `Papers.arxiv_2510_16006.lowerSemicontinuous_recurrenceMeasure` (`Papers/arxiv-2510.16006/RecurrenceGDelta.lean`) proves that `recurrenceMeasure a s m n A` ($\varphi(R)$) is lower semicontinuous in the weak topology on `skewExtensions S` by upward monotone approximation, tail truncation of the Halmos distance, Markov's inequality, and the $L^1$ fiber-distance identities for skew-product cocycles.
  - **Direct proof of openness**: `Papers.arxiv_2510_16006.isOpen_recurrenceLevelSet` (`Papers/arxiv-2510.16006/RecurrenceGDelta.lean`) deduces openness of `recurrenceLevelSet a s m n A S` ($U_{m, n}(A) = \varphi^{-1}((0, \infty))$) directly from `lowerSemicontinuous_recurrenceMeasure`.

## Module Overview

### Paper Formalization (`Papers.arxiv_2510_16006`)

- [`Papers/arxiv-2510.16006.lean`](Papers/arxiv_2510_16006/): Top-level export module for the paper.
- [`Papers/arxiv-2510.16006/Defs.lean`](Papers/arxiv_2510_16006/Defs.lean): Baire genericity (`IsGeneric`), vertical cohomology (`IsCohomologous`, `trivialCohomologyClass`), fiber cocycles (`fiberAut`, `extensionCocycle`), recurrence sublevel sets (`recurrenceFiberSet`, `recurrenceMeasure`, `recurrenceLevelSet`), recurrent extension classes (`recurrentExtensionsOn`, `recurrentExtensions`), and independence of the dense Halmos sequence and base point realization.
- [`Papers/arxiv-2510.16006/CohomologyDensity.lean`](Papers/arxiv_2510_16006/CohomologyDensity.lean): Section 2 and Lemma 1 (`lemma_1_dense_trivialCohomologyClass`), proving density of the vertical cohomology class of `S × Id` in `Ext(S)` for any aperiodic measure-algebra automorphism `S` on a standard probability space via Rokhlin towers and finite rectangle approximation.
- [`Papers/arxiv-2510.16006/RecurrenceGDelta.lean`](Papers/arxiv_2510_16006/RecurrenceGDelta.lean): Section 3 and Lemma 2 (`lowerSemicontinuous_recurrenceMeasure`, `isOpen_recurrenceLevelSet`, `isGδ_recurrentExtensionsOn`, `lemma_2_isGδ_recurrentExtensions`), establishing lower semicontinuity of `φ(R)`, openness of `U_{m,n}(A)`, and the $G_\delta$ property of `Rec(S, A)` and `Rec(S)`, along with a compiling counterexample (`not_continuous_recurrenceMeasure`) to the intermediate continuity claim for `φ(R)` at `kr.tex:157`.
- [`Papers/arxiv-2510.16006/RecurrenceGeneric.lean`](Papers/arxiv_2510_16006/RecurrenceGeneric.lean): Section 3, Lemma 3, Theorem 2, Theorem 1, and Section 1 ergodic corollaries (`dense_recurrentExtensionsOn`, `lemma_3_dense_recurrentExtensions`, `theorem_2_recurrentOn_generic`, `theorem_1_recurrent_generic`, `isAperiodic_of_ergodic`, `theorem_1_recurrent_generic_of_ergodic`, `theorem_2_recurrentOn_generic_of_ergodic`), establishing density and Baire genericity of `Rec(S, A)` and `Rec(S)` in `Ext(S)` for aperiodic and ergodic base automorphisms.
- [`Papers/arxiv-2510.16006/Witnesses.lean`](Papers/arxiv_2510_16006/Witnesses.lean): Intended-domain non-vacuity and proper-subset separation witnesses on `(UnitAddCircle, AddCircle.haarAddCircle)` with irrational rotation (aperiodic and ergodic) and on the two-sided Bernoulli shift `(ℤ → Bool)`.

### Reusable Ergodic-Theory Foundations (`PaperLib.Dynamics.Ergodic`)

- `PaperLib.Dynamics.Ergodic.HalmosMetric`: Complete Halmos metric on `MeasureTheory.MeasureAlgebraAut μ`, metrization of the weak topology, Boolean aperiodicity, and Rokhlin's lemma.
- `PaperLib.Dynamics.Ergodic.SkewExtension.Basic`: Product measure-algebra embeddings, the closed Polish subspace `skewExtensions S` (`Ext(S)`), the vertical subgroup `verticalAutomorphisms μ`, direct products `prodHom`, and skew-product automorphisms `skewProdAut`.
- `PaperLib.Dynamics.Ergodic.SkewExtension.Disintegration`: Rokhlin fiber disintegration of skew-product extensions, skew-product cocycles `skewCocycle`, and $L^1$ fiber-distance identities.
