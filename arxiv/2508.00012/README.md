# Formalization of `arXiv:2508.00012`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Molla Basir Ahamed and Taimur Rahman, *"Bohr inequality and Bohr-Rogosinski inequality for $K$-Quasiconformal harmonic mappings"*, `arXiv:2508.00012` (submitted `2025-07-21`; compiled source `Aha-Rah-P3-21-07-2025.tex`, 1,006 lines, 0 figures).

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing Molla Basir Ahamed and Taimur Rahman, *"Bohr inequality and Bohr-Rogosinski inequality for $K$-Quasiconformal harmonic mappings"* (`arXiv:2508.00012`, dated `2025-07-21`, compiled source `Aha-Rah-P3-21-07-2025.tex`), together with the corresponding compiling counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2508_00012/ErrataCounterexamples.lean) and repaired formalizations in [`ConcaveBohr.lean`](Papers/arxiv_2508_00012/ConcaveBohr.lean), [`Janowski.lean`](Papers/arxiv_2508_00012/Janowski.lean), and [`MaMindaConvex.lean`](Papers/arxiv_2508_00012/MaMindaConvex.lean).

---

### 1. Subordination tail majorant inequality (`\label{lem-2.1}`, lines 375–380)

- **Compiled claim**: If $h(z) = \sum_{n=0}^{\infty} a_n z^n$ and $g(z) = \sum_{n=0}^{\infty} b_n z^n$ are analytic in $\mathbb{D}$ with $h \prec g$, then for every $N \in \mathbb{N}$ (positive integers),
  $$\sum_{n=N}^{\infty} |a_n| r^n \le \sum_{n=N}^{\infty} |b_n| r^n \qquad (|z| = r \le 1/3).$$
- **Note**: The inequality holds for $N = 0$ and $N = 1$, but fails at $r = 1/3$ for every $N \ge 2$. Taking $g(z) = z$ and $h(z) = z^N = g(z^N)$ gives $h \prec g$, while at $r = 1/3$ the $N$-tail of $g$ is $0$ whereas the $N$-tail of $h$ is $(1/3)^N > 0$. (Only $N = 1$ is used elsewhere in the paper.)
- **Counterexample and formalization**:
  - `erratum_lemma_2_1_ge_two` ([`ErrataCounterexamples.lean`](Papers/arxiv_2508_00012/ErrataCounterexamples.lean)) proves that for every `N ≥ 2` there exist holomorphic `h, g` on `Metric.ball 0 1` with `IsSubordinate h g` and `bohrTailSum g N (1 / 3) < bohrTailSum h N (1 / 3)`.
  - `lemma_2_1` ([`ConcaveBohr.lean`](Papers/arxiv_2508_00012/ConcaveBohr.lean)) proves the valid range `N ≤ 1`.

---

### 2. Sharpness of Theorems 2.1 and 2.2 uses a meromorphic extremal (`\label{thm-2.1}`, lines 388–503)

- **Compiled claim**: Theorems 2.1 and 2.2 are stated for sense-preserving $K$-quasiconformal harmonic mappings $f = h + \overline{g}$ defined in $\mathbb{D}$. Their sharpness proofs (lines 441–449 and 494–502) take $h(z) = \phi(z) = k_p(z)$ and $g(z) = k \lambda k_p(z)$ ($|\lambda| = 1$, $k = (K-1)/(K+1)$) as an extremal mapping in $\mathbb{D}$, where
  $$k_p(z) = \frac{z}{(1 - z/p)(1 - pz)}.$$
- **Note**: For every $p \in (0, 1)$, $k_p$ has a simple pole at $z = p \in \mathbb{D}$, so $f = k_p + \overline{k \lambda k_p}$ is not analytic/harmonic on all of $\mathbb{D}$; it is a meromorphic $K$-quasiconformal harmonic mapping on $\mathbb{D} \setminus \{p\}$. Moreover, when $h$ is restricted to be holomorphic on all of $\mathbb{D}$ with $h \prec \phi \in \widehat{C_p}$, the image condition $h(\mathbb{D}) \subset \phi(\mathbb{D}) \subset \mathbb{C}$ prevents the Schwarz map $\omega$ in $h = \phi \circ \omega$ from attaining $p$. At least for $p = 1/5$, the Schwarz–Pick bound forces a strict contraction $|\omega'(0)| \le 35/52 < 1$ and strict holomorphic slack past both $r_{k, 1/5}$ and $r^*_{k, 1/5}$.
- **Counterexample and formalization**:
  - `erratum_concaveExtremal_not_differentiableOn_ball` ([`ErrataCounterexamples.lean`](Papers/arxiv_2508_00012/ErrataCounterexamples.lean)) proves `¬ DifferentiableOn ℂ (concaveExtremal p) (Metric.ball 0 1)` for every `p ∈ (0, 1)`.
  - `erratum_thm_2_1_2_2_holomorphic_tail_contraction`, `erratum_thm_2_1_2_2_holomorphic_strict_slack_extremal`, and `erratum_thm_2_1_2_2_holomorphic_strict_slack` ([`ErrataCounterexamples.lean`](Papers/arxiv_2508_00012/ErrataCounterexamples.lean)) prove strict Bohr and Bohr–Rogosinski slack beyond `concaveBohrRadius K (1 / 5)` and `concaveBohrRogosinskiRadius K (1 / 5)` for holomorphic $K$-quasiconformal harmonic mappings on `Metric.ball 0 1`.
  - `theorem_2_1_sharp`, `problem_2_1_resolution`, `theorem_2_2_sharp`, and `problem_2_2_resolution` ([`ConcaveBohr.lean`](Papers/arxiv_2508_00012/ConcaveBohr.lean)) explicitly state sharpness for the meromorphic $K$-quasiconformal harmonic extremal on `Metric.ball 0 1 \ {(p : ℂ)}`.

---

### 3. Omitted `|\phi(0)| +` term in Theorem 2.2 (`\label{thm-2.2}`, line 463)

- **Compiled claim**: Line 463 states
  $$|h(z)| + \sum_{n=1}^{\infty}(|a_n| + |b_n|) r^n \le d(\phi(0), \partial\phi(\mathbb{D})) \qquad (r \le r^*_{k,p}),$$
  omitting `|\phi(0)| +` on the right-hand side (which is present in the introductory definition at line 319 and in the proof at lines 478 and 492, though omitted again at line 500 because $k_p(0) = 0$).
- **Note**: For general $\phi \in \widehat{C_p}$ with $\phi(0) \neq 0$, the literal bound fails at $z = 0$ even when $K = 1$.
- **Counterexample and formalization**:
  - `erratum_thm_2_2_missing_abs_phi_zero` ([`ErrataCounterexamples.lean`](Papers/arxiv_2508_00012/ErrataCounterexamples.lean)) exhibits `φ z = concaveExtremal (1 / 2) z + 1`, `h z = φ (z / 2)`, `g = 0`, `K = 1` at `z = 0`, where `harmonicBohrRogosinskiSum h g 0 = 1 > 2 / 9 = Metric.infDist (φ 0) (frontier (φ '' (Metric.ball 0 1 \ {(1/2 : ℂ)})))`.
  - `theorem_2_2` ([`ConcaveBohr.lean`](Papers/arxiv_2508_00012/ConcaveBohr.lean)) establishes the amended inequality with right-hand side `‖φ 0‖ + Metric.infDist (φ 0) (frontier (φ '' (Metric.ball 0 1 \ {(p : ℂ)})))`.

---

### 4. Omitted `1 / n!` and shifted product index in Janowski convex formulas (Remark L612 & `\label{cor-3.1}` L622)

- **Compiled claim**: In the $B \neq 0, A \neq 0$ branch, the Remark at line 612 writes $\hat{k}_\phi(r) = r + \sum_{n=2}^\infty \prod_{m=2}^n |A - (m-1)B| r^n$, and Corollary 3.1 at line 622 defines $P_{A,B,k}(r)$ using $r + \sum_{n=2}^\infty \prod_{m=0}^{n-2} |A - (m-1)B| r^n$.
- **Note**: Because $k_\phi(z) = \frac{1}{A}[(1 + Bz)^{A/B} - 1]$ has $n$-th Taylor coefficient $\frac{1}{n!}\prod_{m=2}^n (A - (m-1)B)$ for $n \ge 1$, both formulas omit the factorial denominator $1/n!$, and line 622 also shifts the product range from $2 \le m \le n$ to $0 \le m \le n - 2$. Consequently:
  1. For valid Janowski parameters such as $A = 1$, $B = -1/2$, both literal series diverge for every $r > 0$.
  2. For $A = 1$, $B = 1/2$, $K = 3$, the literal $P_{1,1/2,3}(r)$ evaluates to $-3/4$ at $r = 0$ and $+7/72 > 0$ at $r = 1/3$, creating a spurious root $r_0 \in (0, 1/3)$, whereas every harmonic mapping in Corollary 3.1 satisfies the Bohr inequality strictly on all of $[0, 1/3]$ (with sum $\le 13/24 < 3/4 \le d(h(0), \partial h(\mathbb{D}))$).
- **Counterexample and formalization**:
  - `erratum_rem612_cor31_diverges` and `erratum_cor31_wrong_root_at_half` ([`ErrataCounterexamples.lean`](Papers/arxiv_2508_00012/ErrataCounterexamples.lean)) verify both failures under the valid Janowski parameter constraints `-1 ≤ B < A ≤ 1`.
  - `taylorCoeffZero_janowskiConvexExtremal`, `bohrTailSum_maMindaConvexExtremal_janowskiPhi` ([`Janowski.lean`](Papers/arxiv_2508_00012/Janowski.lean)), `janowskiConvexBohrFn`, and `corollary_3_1` ([`MaMindaConvex.lean`](Papers/arxiv_2508_00012/MaMindaConvex.lean)) restore the `1 / n!` factor and `Finset.Icc 2 n` product range.

---

### 5. Convex extremal misprint and right-hand-side typo in Corollary 3.3 (Remark L665 & `\label{cor-3.3}` L673)

- **Compiled claim**: At line 665, for $\phi(z) = (1+z)/(1-z)$ and the convex class $\mathcal{C}(\phi) = \mathcal{C}$, the paper writes $k_\phi(z) = z/(1-z)^2$ and $\hat{k}_\phi(r) = r/(1-r)^2$; and at line 673, Corollary 3.3 writes the right-hand side of the inequality as $d(\phi(0), \partial\phi(\mathbb{D}))$ while claiming $(K+1)/(5K+1)$ is sharp.
- **Discrepancies**:
  1. $z/(1-z)^2$ is the Koebe function, which is starlike but not convex (at $z = -1/2$, $\mathrm{Re}(1 + z k''(z)/k'(z)) = -1 < 0$). The true convex extremal solving $1 + z k''(z)/k'(z) = (1+z)/(1-z)$ is $k_\phi(z) = z/(1-z)$, with $\hat{k}_\phi(r) = r/(1-r)$ (giving $r = (K+1)/(5K+1)$).
  2. For $\phi(z) = (1+z)/(1-z)$, $\phi(\mathbb{D}) = \{w \in \mathbb{C} : \mathrm{Re}(w) > 0\}$ gives $d(\phi(0), \partial\phi(\mathbb{D})) = 1$, whereas $d(h(0), \partial h(\mathbb{D})) \ge 1/2$ for $h \in \mathcal{C}$ (with equality for $h(z) = z/(1-z)$). Thus at $K = 3$ and $r = 1/3 > (K+1)/(5K+1) = 1/4$, every harmonic mapping in Corollary 3.3 still satisfies $\sum_{n=1}^\infty (|a_n| + |b_n|) r^n \le 3/4 < 1$, so $(K+1)/(5K+1)$ is sharp for the intended boundary distance $d(h(0), \partial h(\mathbb{D}))$ rather than the literal $d(\phi(0), \partial\phi(\mathbb{D}))$.
- **Counterexample and formalization**:
  - `erratum_rem665_koebe_not_convex` and `erratum_cor33_literal_rhs_not_sharp` ([`ErrataCounterexamples.lean`](Papers/arxiv_2508_00012/ErrataCounterexamples.lean)) verify both points.
  - `eqOn_maMindaConvexExtremal_cayleyCaratheodoryKernel` ([`Janowski.lean`](Papers/arxiv_2508_00012/Janowski.lean)), `corollary_3_3`, `corollary_3_3_isConvexAnalytic`, and `corollary_3_3_sharp` ([`MaMindaConvex.lean`](Papers/arxiv_2508_00012/MaMindaConvex.lean)) establish the exact result and sharpness on $z/(1-z)$ with right-hand side `Metric.infDist (h 0) (frontier (h '' Metric.ball 0 1))`.

## Source & Attribution

- **Title**: *Bohr inequality and Bohr-Rogosinski inequality for $K$-Quasiconformal harmonic mappings*
- **Author(s)**: Molla Basir Ahamed, Taimur Rahman
- **Copyright**: Copyright © 2025 Molla Basir Ahamed, Taimur Rahman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.00012 (`arXiv:2508.00012v1`); arXiv math.CV (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Library Architecture

All paper-specific definitions, theorems, and counterexamples reside strictly inside `namespace Papers.arxiv_2508_00012` and build on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (including `PaperLib.Analysis.Complex.BohrPhenomenon.SubordinationMajorant`, `PaperLib.Analysis.UnivalentFunctions.{ConcaveUnivalent,MaMindaExtremal,MaMindaGrowth,MaMindaDistortion,MaMindaMajorant}`, `PaperLib.Analysis.HarmonicMapping.Elliptic`, `PaperLib.Analysis.SchlichtSubclasses.Subclasses`, and `PaperLib.Analysis.Complex.UnivalentDistortion.DeBranges`).

## Module Map

- [`Papers/arxiv_2508_00012.lean`](Papers/arxiv_2508_00012/): Umbrella module re-exporting all seven submodules below.
- [`Defs.lean`](Papers/arxiv_2508_00012/Defs.lean): Harmonic Bohr sum (`harmonicBohrSum`), harmonic Bohr–Rogosinski sum (`harmonicBohrRogosinskiSum`), $K$-quasiconformal/quasiregular derivative and Bohr-tail majorization bridges, sharpness homeomorphism constructors (`isQuasiconformalHarmonicOn_add_conj_smul`), affine normalization (`affineNormalize`) and frontier-distance scaling, and the Section 2 concave Bohr and Bohr–Rogosinski equations and radii (`concaveBohrRadius`, `concaveBohrRogosinskiRadius`).
- [`Intro.lean`](Papers/arxiv_2508_00012/Intro.lean): Section 1 introductory theorems — classical Bohr inequality and sharpness (`theorem_A`, `theorem_A_sharp`), Kayumov–Ponnusamy Bohr–Rogosinski inequality and sharpness (`bohrRogosinskiPoly`, `bohrRogosinskiRadius`, `theorem_B`, `theorem_B_sharp`), Liu–Ponnusamy convex $K$-quasiconformal harmonic Bohr inequality and sharpness (`theorem_C`, `theorem_C_sharp`), and Liu–Ponnusamy univalent $K$-quasiconformal harmonic Bohr inequality (`univalentHarBohrPoly`, `univalentHarBohrRadius`, `theorem_D`).
- [`ConcaveBohr.lean`](Papers/arxiv_2508_00012/ConcaveBohr.lean): Section 2 subordination and derivative-ratio tail bounds (`lemma_2_1`, `lemma_2_1_of_ball`, `lemma_2_2`), concave extremal majorant (`bohrTailSum_one_le_concaveExtremal`), sharp concave $K$-quasiconformal harmonic Bohr inequality and $K = 1$ closed form (`theorem_2_1`, `theorem_2_1_sharp`, `problem_2_1_resolution`, `remark_K_eq_one_closed_form`), repaired Bohr–Rogosinski inequality (`theorem_2_2`, `theorem_2_2_sharp`, `problem_2_2_resolution`), and joint unit-disk witness (`exists_harmonicConcaveSubordinate_witness`).
- [`Janowski.lean`](Papers/arxiv_2508_00012/Janowski.lean): Section 3 Ma–Minda kernel specializations (`janowskiPhi`, `orderAlphaPhi`, `cayleyCaratheodoryKernel`), closed-form convex and starlike extremals (`janowskiConvexExtremal`, `janowskiStarlikeExtremal`), negative real-axis boundary limits (`negOneExtremalLimit_*`), exact and repaired Taylor coefficients (`taylorCoeffZero_*`), Bohr majorant sums (`bohrTailSum_*`), and geometric equivalences (`IsConvexAnalytic`, `IsStarlikeOfOrder`, `IsStarlikeUnivalent`).
- [`MaMindaConvex.lean`](Papers/arxiv_2508_00012/MaMindaConvex.lean): Section 3 convex Ma–Minda results — `lemma_3_1_convex`, `lemma_3_2`, `lemma_3_5`, Theorem 3.1 (`maMindaConvexBohrFn`, `maMindaConvexBohrRadius`, `not_tendsto_maMindaConvexBohrFn_zero`, `theorem_3_1`, `theorem_3_1_dichotomy`, `theorem_3_1_sharp`, `problem_3_1_resolution`), amended Corollary 3.1 (`janowskiConvexBohrFn`, `janowskiConvexBohrRadius`, `corollary_3_1`, `corollary_3_1_dichotomy`, `corollary_3_1_sharp`, `corollary_3_1_sharp_of_nonpos`), Corollary 3.2 and Remark L660 (`orderAlphaConvexBohrFn`, `orderAlphaConvexBohrRadius`, `corollary_3_2`, `corollary_3_2_sharp`, `remark_L660`), and amended Corollary 3.3 and Remark L678 (`corollary_3_3`, `corollary_3_3_isConvexAnalytic`, `corollary_3_3_sharp`, `remark_L678`).
- [`MaMindaStarlike.lean`](Papers/arxiv_2508_00012/MaMindaStarlike.lean): Section 3 starlike Ma–Minda results — `lemma_3_1_starlike`, `lemma_3_3`, `lemma_3_4`, Theorem 3.2 and Remark L809 (`maMindaStarlikeBohrFn`, `maMindaStarlikeBohrRadius`, `not_tendsto_maMindaStarlikeBohrFn_zero`, `theorem_3_2`, `theorem_3_2_dichotomy`, `theorem_3_2_sharp`, `remark_L809`, `problem_3_2_resolution`), Corollary 3.1 and Remark L759 (`janowskiStarlikeBohrFn`, `janowskiStarlikeBohrRadius`, `corollary_3_1_starlike`, `corollary_3_1_starlike_dichotomy`, `corollary_3_1_starlike_sharp`, `remark_L759`), Corollary 3.2 and Remarks L784/L786/L789 (`orderAlphaStarlikeBohrFn`, `orderAlphaStarlikeBohrRadius`, `corollary_3_2_starlike`, `corollary_3_2_starlike_sharp`, `remark_L784_threshold`, `remark_L786`, `remark_L789`), and Corollary 3.3 and Remark L806 (`starlikeBohrRadius`, `corollary_3_3_starlike`, `corollary_3_3_maMinda`, `corollary_3_3_starlike_sharp`, `remark_L806`).
- [`ErrataCounterexamples.lean`](Papers/arxiv_2508_00012/ErrataCounterexamples.lean): Compiling counterexamples and strict-slack proofs for every discrepancy documented in `## Formalization Notes`.
