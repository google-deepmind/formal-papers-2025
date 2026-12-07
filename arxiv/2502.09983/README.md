# Formalization of *Toeplitz Operators on Fock Space $F_{\alpha}^{\infty}$* (`arXiv:2502.09983v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Sui Huang and Xin Hu, *Toeplitz Operators on Fock Space $F_{\alpha}^{\infty}$* (`arXiv:2502.09983v1`, 2025-02-14), based on the compiled English source `main.tex` (which contains no figures and lists `\author{Sui Huang}` at line 17, while arXiv metadata lists Sui Huang and Xin Hu).

All formalized definitions, theorems, lemmas, and counterexamples live in `namespace Papers.arxiv_2502_09983` and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Every compiled mathematical claim in Sections 1–4 is formalized on canonical planar Lebesgue, BMO, and Bargmann–Fock spaces; several literal statements containing missing uniformity, integrability, or local-radius hypotheses are paired with sharp amended formulations and constructive counterexamples documented in `## Formalization Notes`.

## Formalization Notes

During the formalization of Sui Huang and Xin Hu, *Toeplitz Operators on Fock Space $F_{\alpha}^{\infty}$* (`arXiv:2502.09983v1`, `main.tex`), several compiled statements and auxiliary inequalities required sharpened hypotheses or local repairs relative to the literal preprint text. Each discrepancy below is accompanied by a constructive counterexample theorem verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2502_09983` together with the amended theorem.

### 1. Definition 1.1 (`main.tex:134-140`) — Half-Radius Disjointness for Planar $r$-Lattices

Condition `(2)` of Definition 1.1 (`main.tex:137`) asks for the full-radius open balls $\{B(a_k, r)\}_{k=1}^\infty$ to be pairwise disjoint while simultaneously covering $\mathbb{C} = \bigcup_{k=1}^\infty B(a_k, r)$ (`main.tex:136`). Because $\mathbb{C}$ is connected and unbounded, no radius $r > 0$ and sequence $\{a_k\}$ can satisfy both conditions (`Papers.arxiv_2502_09983.not_exists_paper_rLattice`). Following Zhu [1], the formalization replaces pairwise disjointness of $\{B(a_k, r)\}$ by pairwise disjointness of the half-radius balls $\{B(a_k, r/2)\}$ (and uses $B(a_k, \delta)$ in condition `(3)`, `main.tex:139`) via `Complex.IsPlanarLattice` / `Papers.arxiv_2502_09983.IsRLattice`.

### 2. Lemma 1.2 (`main.tex:141-144`) and Lemma 1.4 (`main.tex:150-156`) — Radius Locality and Lattice Sequence Typo

Lemma 1.2 states that for $\alpha > 0$, $p > 0$, and an entire function $f$, there exists a single constant $C > 0$ such that
$$|f(a) e^{-\alpha |a|^2 / 2}|^p \le \frac{C}{r^2} \int_{B(a, r)} |f(z) e^{-\alpha |z|^2 / 2}|^p\,\mathrm{d}A(z)$$
holds for all $r > 0$. Evaluating at $f \equiv 1$ and $a = 0$ makes the left-hand side equal $1$, while $\int_{B(0, r)} e^{-p\alpha |z|^2 / 2}\,\mathrm{d}A(z)$ is bounded uniformly by $\frac{2\pi}{p\alpha}$, so the right-hand side tends to $0$ as $r \to \infty$ (`Papers.arxiv_2502_09983.counterexample_lemma1_2`). On any bounded radius range $0 < r \le r_0$, the inequality holds with $C = \frac{1}{\pi} \exp(p\alpha r_0^2 / 2)$ (`Papers.arxiv_2502_09983.submean_norm_apply_mul_exp_rpow_le`).

In Lemma 1.4 (`main.tex:156`), condition `(5)` prints $\mu(B(z, \delta)) \in l^{s'}$, $r > 0$ instead of the lattice ball sequence $\{\mu(B(a_k, r))\}_{k=1}^\infty \in \ell^{s'}$ for a planar $r$-lattice $\{a_k\}$ (compare Lemma 1.3 condition `(3)` at `main.tex:149`); `Papers.arxiv_2502_09983.isPQFockCarleson_tfae` formalizes the intended lattice sequence condition.

### 3. Theorems 2.1 and 2.4 / 2.5 and 2.8 (`main.tex:229-232`, `main.tex:333-336`) — Uniformity Across $p \ge 1$

Section 2 numbers its four theorems 2.1–2.4 under `\newtheorem{theorem}{Theorem}[section]` (while `main.tex:421` refers to the fourth theorem as Theorem 2.8, counting consecutively after Definitions 2.1–2.3 and Lemma 2.4). The first theorem (`main.tex:229-232`) asserts that a positive Borel measure $\mu$ on $\mathbb{C}$ is an $(\infty, q)$ Fock-Carleson measure if and only if $\mu$ is a $(p, q)$ Fock-Carleson measure ($p \ge 1$), and the fourth theorem (`main.tex:333-336`) asserts that $\mu$ is an $(\infty, q)$ vanishing Fock-Carleson measure if and only if $\mu$ is a $(p, q)$ vanishing Fock-Carleson measure. Neither statement explicitly stipulates a uniform constant $C > 0$ across $p \ge 1$ (used in `main.tex:244`) or uniform vanishing convergence across $p \ge 1$ (and note `main.tex:346` writes $\lim_{n \to \infty} \|f_n\|_{p,\alpha} = \|f_n\|_{\infty,\alpha}$ for $\lim_{p \to \infty}$).

For every $\alpha > 0$ and $q > 0$, the positive locally finite Borel measure $\mathrm{d}\mu(z) = (1 + |z|^2)^{-1}\,\mathrm{d}A(z)$ has infinite total mass (hence fails to be $(\infty, q)$ Fock-Carleson and $(\infty, q)$ vanishing Fock-Carleson), yet is both a $(p, q)$ vanishing Fock-Carleson measure and a $(p, q)$ Fock-Carleson measure for every individual $p \ge 1$ (`Papers.arxiv_2502_09983.counterexample_theorem2_8`, `Papers.arxiv_2502_09983.counterexample_theorem2_5`). Requiring uniformity across $p \ge 1$ yields the faithful equivalences `Papers.arxiv_2502_09983.isInftyQFockCarleson_iff_uniform_isPQFockCarleson` and `Papers.arxiv_2502_09983.isInftyQVanishingFockCarleson_iff_uniform_isPQVanishing`.

### 4. Theorem 3.2 / 3.3 (`main.tex:415-422`) — Uniformity Across $q \ge p$ for $(p, \infty)$ Vanishing Measures

Section 3 numbers its two theorems 3.1 (`main.tex:396-414`) and 3.2 (`main.tex:415-422`) under `\newtheorem{theorem}{Theorem}[section]` (or 3.2 and 3.3 consecutively after Lemma 3.1). While the literal fixed-exponent $(p, \infty) \leftrightarrow (p, q)$ Fock-Carleson equivalence holds for any finite positive Borel measure (`Papers.arxiv_2502_09983.isPInftyFockCarleson_iff_isPQFockCarleson`), the vanishing theorem (`main.tex:415-422`) states that a finite positive Borel measure $\mu$ on $\mathbb{C}$ is a $(p, \infty)$ vanishing Fock-Carleson measure if and only if it is a $(p, q)$ vanishing Fock-Carleson measure for every $q \ge p \ge 1$. While $(p, \infty)$ vanishing implies $(p, q)$ vanishing for every $q \ge p$ (`Papers.arxiv_2502_09983.isPQVanishingFockCarlesonMeasure_of_isPInftyVanishing`), the converse fails without uniformity across $q \ge p$: for every $\alpha > 0$ and $p \ge 1$, the finite atomic measure $\mu = \sum_{k=0}^\infty 2^{-k} \delta_{k+1}$ is a $(p, q)$ vanishing Fock-Carleson measure for every $q \ge p$, yet fails to be a $(p, \infty)$ vanishing Fock-Carleson measure along the normalized reproducing kernels $k_{n+1}$ (`Papers.arxiv_2502_09983.counterexample_theorem3_3`). Replacing individual $(p, q)$ vanishing by uniform convergence $\lim_{n \to \infty} \sup_{q \ge p} \|f_n\|_{q, \mu} = 0$ yields the sharp equivalence `Papers.arxiv_2502_09983.isPInftyVanishingFockCarleson_iff_uniform_isPQVanishing`.

### 5. Section 4 (`main.tex:424`, referencing `main.tex:95-102`) — Integrability Domain for $T_\mu$ on $F_\alpha^\infty$

Section 4 (`main.tex:424`) assumes condition $(\mathrm{M})$ ($\widetilde{\mu}_2(z) < \infty$, `Complex.SatisfiesConditionM α μ`) as the standing domain condition for defining $T_\mu$ on $F_\alpha^\infty$. However, for $\mathrm{d}\mu(\omega) = e^{\frac{3\alpha}{4} |\omega|^2}\,\mathrm{d}A(\omega)$ and $f_0(\omega) = e^{\frac{\alpha}{2} \omega^2} \in F_\alpha^\infty$, $\mu$ satisfies condition $(\mathrm{M})$ while $\omega \mapsto f_0(\omega) \overline{K_0(\omega)} e^{-\alpha |\omega|^2}$ is not $\mu$-integrable (`Papers.arxiv_2502_09983.counterexample_conditionM_toeplitz_integrability`). Assuming finite $1$-Berezin transform (`Complex.HasFiniteBerezinMeasure α 1 μ`, i.e. $\widetilde{\mu}_1(z) < \infty$, matching the upper bound in `main.tex:439` and implied by $\widetilde{\mu}_t \in L^\infty$) ensures $\mu$-integrability and analyticity of $T_\mu f$ for all $f \in F_\alpha^\infty$.

### 6. Theorem 4.7 (`main.tex:592-599`) — Kernel Integral Estimate in the Compactness Proof

In the proof of Theorem 4.7, `main.tex:592-593` asserts that $\varphi \in \mathrm{BMO}$ implies the existence of a constant $C > 0$ independent of $z \in \mathbb{C}$ such that
$$\int_{\mathbb{C}} |\varphi(\omega)|\, |K_z(\omega)|\,\mathrm{d}\lambda_\alpha(\omega) \le C.$$
Even for the constant $\mathrm{BMO}$ symbol $\varphi \equiv 1$, direct Gaussian integration yields $\int_{\mathbb{C}} |K_z(\omega)|\,\mathrm{d}\lambda_\alpha(\omega) = e^{\frac{\alpha}{4} |z|^2}$, which is unbounded in $z$ (`Papers.arxiv_2502_09983.counterexample_theorem4_7_kernel_integral`). The theorem statement itself remains true and is proved in `Papers.arxiv_2502_09983.isCompactToeplitzSymbol_of_tendsto_cocompact_berezinFun_norm_of_memFockBMO` (and its `TauCeti.MemBMO` corollary `isCompactToeplitzSymbol_of_tendsto_cocompact_berezinFun_norm_of_memBMO`) by keeping the factor $e^{-\alpha |z|^2 / 2}$ together with $|K_z(\omega)|$ on the compact inner disk $|\omega| \le R$.

### 7. Lemma 1.5 (`main.tex:159-160`) and Theorems 4.5–4.7 (`main.tex:539-611`) — Fixed-Radius Fock-Space $\mathrm{BMO}^1$

Following Zhu [1] (cited at `main.tex:159, 543`), the space $\mathrm{BMO}^1$ used in Fock-space Toeplitz theory consists of locally integrable functions on $\mathbb{C}$ whose mean oscillation over *fixed-radius* Euclidean balls $B(z, r)$ is uniformly bounded in $z \in \mathbb{C}$ (`Papers.arxiv_2502_09983.MemFockBMO`, shown independent of $r > 0$ via `Papers.arxiv_2502_09983.memFockBMOOn_iff_memFockBMO`). This space strictly contains classical scale-invariant $\mathrm{BMO}(\mathbb{C}, \mathrm{d}A)$ (`TauCeti.MemBMO`, via `Papers.arxiv_2502_09983.MemFockBMO.of_memBMO` and the Lipschitz witness `z ↦ (z.re : ℂ)` in `Papers.arxiv_2502_09983.memFockBMO_re_and_not_memBMO`). `Papers/arxiv_2502_09983/FockBMO.lean` establishes the Berezin/$C_0(\mathbb{C})$/$L^\infty$/$(\mathrm{I}_1)$ theory for `MemFockBMO`, Lemma 1.5 and Theorems 4.5–4.7 are formalized at full `MemFockBMO` generality (`berezin_c0_iff_of_memFockBMO` and `*_of_memFockBMO`), and the classical `TauCeti.MemBMO` versions (`berezin_c0_iff_of_memBMO` and `*_of_memBMO`) are retained as immediate corollaries.

## Source & Attribution

- **Title**: *Toeplitz Operators on Fock Space $F_{\alpha}^{\infty}$*
- **Author(s)**: Sui Huang, Xin Hu
- **Copyright**: Copyright © 2025 Sui Huang, Xin Hu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.09983 (`arXiv:2502.09983v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- `Papers/arxiv_2502_09983/FockBMO.lean` — Fixed-radius Fock-space $\mathrm{BMO}^1$ (`MemFockBMO`), radius independence (`memFockBMOOn_iff_memFockBMO`), strict containment of classical `TauCeti.MemBMO` (`MemFockBMO.of_memBMO`, `memFockBMO_re_and_not_memBMO`), Berezin $L^\infty$ / $C_0(\mathbb{C})$ scale invariance, and condition $(\mathrm{I}_1)$ (`satisfiesConditionI1_of_memFockBMO`).
- `Papers/arxiv_2502_09983/ReproducingKernel.lean` — Gaussian inner product `fockInner`, reproducing kernel identities for normalized and raw kernels, planar $r$-lattices (`IsRLattice`), local sub-mean-value inequality (`submean_norm_apply_mul_exp_rpow_le`), Berezin $L^p$ and $C_0$ equivalences (Lemmas 1.3 and 1.5, `berezin_c0_iff_of_memFockBMO` and `berezin_c0_iff_of_memBMO`), weighted spaces and Carleson/vanishing definitions (Definitions 2.1–2.3), high-exponent Fock norm limit (Lemma 2.4), Rademacher–Khintchine lattice lower bound (`rademacher_lattice_lower_bound`), and counterexamples `not_exists_paper_rLattice` and `counterexample_lemma1_2`.
- `Papers/arxiv_2502_09983/PQFockCarleson.lean` — Pointwise weighted bound on $F_\alpha^p$ (`0 < p \le \infty`), vanishing-implies-bounded criterion (`isFockCarlesonMeasure_of_isPQVanishing`), and Lemma 1.4 (`isPQFockCarleson_tfae`, $0 < q < p < \infty$).
- `Papers/arxiv_2502_09983/CarlesonMeasures.lean` — Section 2 characterizations of $(\infty, q)$ Fock-Carleson and vanishing Fock-Carleson measures (Theorems 2.1–2.4 / 2.5–2.8) together with counterexamples `counterexample_theorem2_5` and `counterexample_theorem2_8`.
- `Papers/arxiv_2502_09983/WeightedCarleson.lean` — Section 3 high-exponent weighted $L_\alpha^p(\mathrm{d}\mu)$ limit (Lemma 3.1), $(p, \infty)$ Fock-Carleson and vanishing Fock-Carleson theorems (Theorems 3.1–3.2 / 3.2–3.3, including `isPInftyFockCarleson_iff_isPQFockCarleson` and `isPInftyFockCarleson_iff_uniform_isPQFockCarleson`), and counterexample `counterexample_theorem3_3`.
- `Papers/arxiv_2502_09983/ToeplitzMeasure.lean` — Measure-induced Toeplitz operators $T_\mu$ on $F_\alpha^\infty$, Montel compactness equivalence (`isCompactToeplitzMeasure_iff_isCompactOperator`), boundedness and compactness criteria (Theorems 4.1–4.2), and condition-(M) counterexample `counterexample_conditionM_toeplitz_integrability`.
- `Papers/arxiv_2502_09983/ToeplitzSymbol.lean` — Symbol-induced Toeplitz operators $T_\varphi$ on $F_\alpha^\infty$ for nonnegative $(\mathrm{I}_1)$ symbols (Theorems 4.3–4.4) and $\mathrm{BMO}^1$ / $\mathrm{BMO}(\mathbb{C}, \mathrm{d}A)$ symbols (Theorems 4.5–4.7), Montel compactness equivalence (`isCompactToeplitzSymbol_iff_isCompactOperator`), and counterexample `counterexample_theorem4_7_kernel_integral`.

Shared background modules imported from `PaperLib`:

- `PaperLib/Analysis/FockSpace/BerezinBMO.lean` — Condition $(\mathrm{I}_1)$, Gaussian heat and Berezin transforms, and $\mathrm{BMO}$ $L^\infty$ / $C_0$ invariance (`Complex.SatisfiesConditionI1`, `Complex.berezinFun`).
- `PaperLib/Analysis/FockSpace/BerezinMeasure.lean` — Planar $r$-lattices (`Complex.IsPlanarLattice`), condition $(\mathrm{M})$ (`Complex.SatisfiesConditionM`), and $t$-Berezin transforms of measures (`Complex.berezinMeasure`).
- `PaperLib/Analysis/FockSpace/BanachFock.lean` — Weighted Lebesgue spaces $L_\alpha^p(\mathrm{d}\mu)$ (`Complex.MemWeightedFockLp`), planar Banach Fock spaces $F_\alpha^p$ (`Complex.MemFockLp`, `Complex.FockSpaceLp`), reproducing kernels (`Complex.fockNormKernelFun`), and radial dilations (`Complex.fockRadialDilate`).

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2502_09983` | Notes |
|:--- |:--- |:--- |
| Section 1 inner product & kernel (`52-63`) | `fockInner`, `fockInner_fockNormKernelFun_right`, `fockInner_fockRawKernel_right`, `norm_fockInner_fockNormKernelFun_le`, `norm_fockInner_le_two_mul` | Formalized on $F_\alpha^\infty \supseteq F_\alpha^2$ |
| Definition 1.1 (`134-140`) | `IsRLattice`, `not_exists_paper_rLattice` | Uses half-radius disjointness; literal full-radius disjointness refuted |
| Lemma 1.2 (`141-144`) | `submean_norm_apply_mul_exp_rpow_le`, `counterexample_lemma1_2` | Sharp for bounded radii $0 < r \le r_0$; global uniform $C$ refuted |
| Lemma 1.3 (`145-149`) | `berezin_memLp_tfae` | Holds for $1 \le p \le \infty$ |
| Lemma 1.4 (`150-156`) | `isPQFockCarleson_tfae` | Full 5-way equivalence for $0 < q < p < \infty$ |
| Lemma 1.5 (`159-160`) | `berezin_c0_iff_of_memFockBMO`, `berezin_c0_iff_of_memBMO` | Scale invariance of $C_0(\mathbb{C})$ for $\mathrm{BMO}^1$ (`MemFockBMO`) symbols (with `TauCeti.MemBMO` corollary) |
| Definitions 2.1–2.3 (`166-203`) | `IsWeightedFockLp`, `weightedFockENorm`, `weightedFockNorm`, `IsFockCarlesonMeasure`, `IsInftyQFockCarlesonMeasure`, `IsPInftyFockCarlesonMeasure`, `BoundedLocallyNull`, `IsPQVanishingFockCarlesonMeasure`, `IsInftyQVanishingFockCarlesonMeasure`, `IsPInftyVanishingFockCarlesonMeasure` | Canonical `PaperLib` carriers |
| Lemma 2.4 (`205-207`) | `tendsto_fockNorm_atTop_of_memFockLp` | $\lim_{p \to \infty} \|f\|_{p, \alpha} = \|f\|_{\infty, \alpha}$ |
| Theorem 2.1 / 2.5 (`229-250`) | `isInftyQFockCarleson_iff_uniform_isPQFockCarleson`, `counterexample_theorem2_5` | Uniform across $p \ge 1$; non-uniform version refuted |
| Theorem 2.2 / 2.6 (`257-313`) | `isInftyQFockCarleson_tfae` | Four-way equivalence |
| Theorem 2.3 / 2.7 (`314-332`) | `memLp_top_berezinMeasure_of_isInftyQFockCarleson` | Finiteness of $\mu$ and $\widetilde{\mu}_t \in L^\infty(\mathbb{C}, \mathrm{d}A)$ |
| Theorem 2.4 / 2.8 (`333-350`) | `isInftyQVanishingFockCarleson_iff_isInftyQFockCarleson`, `isInftyQVanishingFockCarleson_iff_uniform_isPQVanishing`, `counterexample_theorem2_8` | Uniform across $p \ge 1$; non-uniform version refuted |
| Lemma 3.1 (`364-395`) | `tendsto_weightedFockENorm_atTop`, `tendsto_weightedFockNorm_atTop` | $[0, \infty]$-valued for $L_\alpha^{p_0}$, $\mathbb{R}$-valued for $L_\alpha^\infty$ |
| Theorem 3.1 / 3.2 (`396-414`) | `isPInftyFockCarlesonMeasure_of_ne_zero`, `isPQFockCarlesonMeasure_of_isPInftyFockCarleson`, `isPInftyFockCarleson_iff_isPQFockCarleson`, `isPInftyFockCarleson_iff_uniform_isPQFockCarleson` | Literal equivalence for $p, q > 0$ and uniform characterization across $q \ge p \ge 1$ |
| Theorem 3.2 / 3.3 (`415-422`) | `isPQVanishingFockCarlesonMeasure_of_isPInftyVanishing`, `isPInftyVanishingFockCarleson_iff_uniform_isPQVanishing`, `counterexample_theorem3_3` | Uniform across $q \ge p$; non-uniform version refuted |
| Section 4 $T_\mu$ domain (`78-80, 424-427`) | `toeplitzMeasureFun`, `toeplitzMeasureCLM`, `isCompactToeplitzMeasure_iff_isCompactOperator`, `counterexample_conditionM_toeplitz_integrability` | Uses $1$-Berezin finiteness; condition-(M) counterexample proved |
| Theorem 4.1 (`429-453`) | `isBoundedToeplitzMeasure_iff_memLp_top_berezinMeasure` | Boundedness of $T_\mu$ on $F_\alpha^\infty$ |
| Theorem 4.2 (`454-481`) | `isCompactToeplitzMeasure_iff_tendsto_cocompact_berezinMeasure` | Compactness of $T_\mu$ on $F_\alpha^\infty$ |
| Theorem 4.3 (`488-514`) | `isBoundedToeplitzSymbol_iff_memLp_top_berezinFun_of_nonneg` | Boundedness of $T_\varphi$ for $\varphi \ge 0$ |
| Theorem 4.4 (`515-538`) | `isCompactToeplitzSymbol_iff_tendsto_cocompact_berezinFun_of_nonneg` | Compactness of $T_\varphi$ for $\varphi \ge 0$ |
| Theorem 4.5 (`539-565`) | `isBoundedToeplitzSymbol_iff_memLp_top_berezinFun_of_memFockBMO`, `isBoundedToeplitzSymbol_iff_memLp_top_berezinFun_of_memBMO` | Boundedness of $T_\varphi$ for $\varphi \in \mathrm{BMO}^1$ (`MemFockBMO`, with `TauCeti.MemBMO` corollary) |
| Theorem 4.6 (`566-576`) | `tendsto_cocompact_berezinFun_of_isCompactToeplitzSymbol_of_memFockBMO`, `tendsto_cocompact_berezinFun_of_isCompactToeplitzSymbol_of_memBMO` | Necessity for compactness of $T_\varphi$ with $\varphi \in \mathrm{BMO}^1$ (`MemFockBMO`, with `TauCeti.MemBMO` corollary) |
| Theorem 4.7 (`578-611`) | `isCompactToeplitzSymbol_of_tendsto_cocompact_berezinFun_norm_of_memFockBMO`, `isCompactToeplitzSymbol_of_tendsto_cocompact_berezinFun_norm_of_memBMO`, `counterexample_theorem4_7_kernel_integral` | Sufficiency for $\mathrm{BMO}^1$ without uniform kernel integral; counterexample proved |
