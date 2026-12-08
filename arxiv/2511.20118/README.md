# Formalization of Brownian motion in Lean (`arXiv:2511.20118v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

While formalizing *Formalization of Brownian motion in Lean* (`arXiv:2511.20118v2`) under standard Lean axioms, three minor statement discrepancies in `main.tex` were identified and repaired; machine-checked counterexamples to the unamended literal phrasings appear in `Papers/arxiv_2511_20118/ErrataCounterexamples.lean`.

1. **Finiteness hypothesis in continuity at $\emptyset$ for inner-regular additive contents (`main.tex`, lines 494–496, Lemma 4.11, `l:stetigcompact`)**
   - *Compiled statement*: For an additive set function $\mu$ on a set ring $\mathcal{R}$ containing a compact system $\mathcal{C}$ (where Definition 4.4, `def:content`, lines 397–408 allows values in $[0, \infty]$), if $\mu$ is inner regular with respect to $\mathcal{C}$, then $\mu$ is continuous at $\emptyset$.
   - *Observation*: Continuity from above at $\emptyset$ requires finiteness ($\mu(A) < \infty$ for $A \in \mathcal{R}$). On $E = \mathbb{R}$ with the Borel $\sigma$-algebra $\mathcal{R} = \mathcal{B}(\mathbb{R})$ and compact system $\mathcal{C} = \{K \subseteq \mathbb{R} : K \text{ compact}\}$, Lebesgue measure $\mu = \lambda$ is an $[0, \infty]$-valued additive content inner regular with respect to $\mathcal{C}$, yet the decreasing sequence $A_n = [n, \infty) \in \mathcal{R}$ satisfies $\bigcap_{n \in \mathbb{N}} A_n = \emptyset$ while $\mu(A_n) = \infty$ for all $n$ (`not_tendsto_zero_lebesgue_innerRegular_compact`).
   - *Resolution*: `tendsto_zero_of_regular_addContent` in `CaratheodoryKolmogorov.lean` includes the finiteness condition `∀ A ∈ R, μ A ≠ ∞`, matching the finite-measure setting of Theorem 4.13 (`T1`).

2. **Pair-domain typo in item (2) of the pair reduction lemma (`main.tex`, lines 823–831, Lemma 4.24, `lem:pair_reduction`)**
   - *Compiled statement*: Item (2) of Lemma 4.24 (`lem:pair_reduction`) writes "for all $(s, t) \in J^2$, $d_T(s, t) \le c n$".
   - *Observation*: Because $J \subseteq T$ is an arbitrary finite subset with $|J| \le a^n$ and $c \ge 0$ is independent of $\mathrm{diam}(J)$, $(s, t) \in J^2$ cannot satisfy $d_T(s, t) \le c n$ in general: for $T = \mathbb{R}$, $J = \{0, 2\}$, $c = 1$, $a = 2$, and $n = 1$, we have $|J| = 2 \le 2^1 = a^n$, while $(0, 2) \in J^2$ has $d_T(0, 2) = 2 > 1 = c n$ (`not_pair_reduction_forall_mem_product`). As confirmed by the authors' application at `main.tex` line 920 ($\sup_{(s, t) \in K} d_T(s, t) \le 8 n \varepsilon_m$) and `EMetric.pair_reduction`, item (2) is intended to quantify over $(s, t) \in K$.
   - *Resolution*: `pair_reduction` in `CoveringChaining.lean` states item (2) for all $(s, t) \in K$.

3. **Transpose order in affine pushforward covariance matrix (`main.tex`, line 630; cf. Equation `(eq:gausslin)`, lines 205–208)**
   - *Compiled statement*: Line 630 states that for an $n \times n$ matrix $A$, $b \in E$, and a Gaussian measure $\mu = N(m, C)$, the pushforward $(x \mapsto A x + b)_* \mu$ is Gaussian with mean $A m + b$ and covariance matrix $A^\top C A$ (compare also Equation `(eq:gausslin)` at lines 205–208).
   - *Observation*: Under left matrix multiplication $x \mapsto A x + b$, the dual functional evaluates $(A^\top t)^\top C (A^\top t) = t^\top (A C A^\top) t$, so the pushforward covariance matrix is $A C A^\top$ rather than $A^\top C A$ when $A$ is non-symmetric. On $\mathbb{R}^2$ with $C = I_2$, $m = b = 0$, and $A = E_{0, 1}$, $(x \mapsto A x)_* N(0, I_2) = N(0, \mathrm{diag}(1, 0)) \neq N(0, \mathrm{diag}(0, 1)) = N(0, A^\top I_2 A)$ (`not_multivariateGaussian_map_affine_transpose_left`). Note that in the immediately following square-root construction ($A = S^\top S$ at lines 631–632), choosing the symmetric positive semidefinite square root $S = S^\top$ makes $S I_n S^\top = S^\top S = A$ simultaneously (`exists_sqrt_stdGaussian_map_eq_multivariateGaussian`).
   - *Resolution*: `multivariateGaussian_map_affine` in `GaussianProcessLaw.lean` states the pushforward covariance matrix as `A * C * A.transpose`.

## Source & Attribution

- **Title**: *Formalization of Brownian motion in Lean*
- **Author(s)**: Rémy Degenne, David Ledvinka, Etienne Marion, Peter Pfaffelhuber
- **Copyright**: Copyright © 2025 Rémy Degenne, David Ledvinka, Etienne Marion, Peter Pfaffelhuber (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.20118 (`arXiv:2511.20118v2`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical definitions, lemmas, propositions, theorems, and constructions of Rémy Degenne, David Ledvinka, Etienne Marion, and Peter Pfaffelhuber, *"Formalization of Brownian motion in Lean"* (`arXiv:2511.20118v2`) inside `namespace Papers.arxiv_2511_20118` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), stated on canonical `Mathlib` and `PaperLib` measure-theoretic, topological, and probabilistic carriers.

## Module Map

- `Papers/arxiv_2511_20118/CaratheodoryKolmogorov.lean`: Measurable and almost-everywhere measurable stochastic processes (including Vitali-set strict separation from coordinatewise a.e. measurability), modifications, indistinguishability, finite-dimensional law characterization (`identDistrib_iff_forall_finset_identDistrib_process`), set semi-rings and rings, additive and $\sigma$-additive contents, the Carathéodory extension theorem from $\sigma$-additivity on a set semi-ring via the generated disjoint-union ring, inner regularity with respect to compact systems, non-vacuity witnesses, and Kolmogorov's projective limit extension theorem for dependent families of complete second-countable extended pseudo-metric spaces (Sections 4.1–4.2).
- `Papers/arxiv_2511_20118/GaussianProcessLaw.lean`: Random-variable laws (`HasLaw`, `HasGaussianLaw`), mutual independence of jointly Gaussian Banach-space random variables and processes from vanishing cross-covariances, tuple characterizations of Gaussian processes, characteristic-function characterizations of Gaussian measures on Hilbert spaces via `covarianceBilin`, Fernique's theorem and moment finiteness, Euclidean affine Gaussian pushforwards, $L^2(\mathbb{R})$ Gram-matrix positive semidefiniteness of $(t_i \wedge t_j)$, and the Brownian projective family (Sections 3 and 4.3).
- `Papers/arxiv_2511_20118/CoveringChaining.lean`: Bounded internal covering numbers (`HasBoundedInternalCoveringNumber`), subset covering stability, metric interval bounds on $\mathbb{R}_+$, multi-scale minimal covers and chaining scale-change inequalities, uniform pair reduction on extended pseudo-metric spaces, and the finite-set restricted-diameter supremum moment bound with explicit constants $2^{2p+4q+1} M c \delta^{q-d}(4^d \max(0, \log_2(c 4^d \delta^{-d}))^q + R_p)$ for all $p > 0$ and $q > d > 0$ (Sections 4.4.1, 4.4.3–4.4.4).
- `Papers/arxiv_2511_20118/KolmogorovChentsov.lean`: Countable-subset Hölder seminorm moment inequality $M L(T, c, d, p, q, \beta)$, indicator-limit and distance-zero modifications in complete extended pseudo-metric spaces, simultaneous $\beta$-Hölder modifications for all $\beta \in (0, (q - d)/p)$, the classical $[0, 1]$ specialization and non-vacuity witness (`kolmogorov_chentsov_unitInterval_nnreal`, `exists_kolmogorov_chentsov_witness`), and the localized Kolmogorov–Chentsov theorem over increasing open covers and exponent sequences (Sections 2.3, 4.4.2, and 4.4.5).
- `Papers/arxiv_2511_20118/BrownianProperties.lean`: Projective-limit measure `gaussianLimit` on $\mathbb{R}^{\mathbb{R}_+}$, canonical pre-Brownian process, Gaussian even-moment double-factorial bounds $(2n - 1)!!$ and Kolmogorov moment conditions, multivariate normal tuple characterization of `IsBrownianReal`, covariance and independent-increment characterizations, scaling, weak Markov shift independence, and Blumenthal's zero-one law on the canonical filtration $\bigcap_{t > 0} \mathcal{F}_t$ (Sections 1 and 5).
- `Papers/arxiv_2511_20118/BrownianWiener.lean`: Construction of standard Brownian motion on $\mathbb{R}_+$ (`preBrownianMk` and `constructedBrownian`) with everywhere locally $\gamma$-Hölder paths for all $\gamma \in (0, 1/2)$ via the localized Kolmogorov–Chentsov theorem, fourth-moment $[0, 1]$ specialization (`exists_holder_modification_canonicalProcess_Icc_one`), time-inversion Brownian motion $t B_{1/t}$, almost-sure strong law $B_t / t \to 0$ at infinity, and Wiener measure on $C(\mathbb{R}_+, \mathbb{R})$ together with its identification `wienerMeasureReal_eq_canonicalWienerMeasure` with `ProbabilityTheory.canonicalWienerMeasure` (Sections 1, 2.3–2.4, and 5).
- `Papers/arxiv_2511_20118/ErrataCounterexamples.lean`: Counterexamples on canonical carriers illustrating the three minor statement discrepancies documented in `## Formalization Notes`.

## Related formalizations

- **brownian-motion (Lean 4 formalization by Degenne, Ledvinka, et al.)** ([https://github.com/RemyDegenne/brownian-motion](https://github.com/RemyDegenne/brownian-motion)) — Authors' original Lean 4 formalization of Brownian motion described in arXiv:2511.20118.
