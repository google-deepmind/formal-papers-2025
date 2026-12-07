# Bohr Inequalities for Holomorphic Mappings in Higher-Dimensional Complex Banach Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vasudevarao Allu, Raju Biswas, and Rajib Mandal, *Bohr inequalities for holomorphic mappings in higher-dimensional complex Banach spaces* (`arXiv:2511.18953`), built on canonical complex analysis carriers from `Mathlib` and `PaperLib` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). As literally stated under the uniform initial-modulus hypothesis alone, **Theorem 3.1** (for dimension $m \ge 2$) and **Theorem 3.2** (for $p = 2$ and dimension $m \ge 3$) are formally refuted by explicit counterexamples (`theorem1_counterexample_fin2`, `theorem1_counterexample_of_two_le`, `theorem2_p_two_counterexample_fin3`, `theorem2_p_two_counterexample_of_three_le`; see [Formalization Notes](#formalization-notes)), while all definitions, background lemmas, the $m = 1$ / componentwise / common-maximizer repairs, Theorem 3.2 ($p = 1$), Theorem 3.3, and Examples 3.1–3.3 hold and are formalized in full.

## Source & Attribution

- **Title**: *Bohr inequalities for holomorphic mappings in higher-dimensional complex Banach spaces*
- **Author(s)**: Vasudevarao Allu, Raju Biswas, Rajib Mandal
- **Copyright**: Copyright © 2025 Vasudevarao Allu, Raju Biswas, Rajib Mandal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.18953 (`arXiv:2511.18953v1`); arXiv math.CV (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source scope**: Covers every compiled definition, lemma, theorem, repair, counterexample, and example in `P14_Allu_Biswas_Mandal.tex` (`arXiv:2511.18953`):
  - **Section 1–2**: Supporting functional set `T(x)`, homogeneous Taylor polynomial expansions on `Metric.ball (0 : X) 1` into the closed unit polydisc `Metric.closedBall (0 : Fin m → ℂ) 1` (equipped with the sup-norm), Kayumov–Khammatova–Ponnusamy Theorem A (`bohrRogosinskiRadius`, `theoremA_bohrRogosinski`, `theoremA_bohrRogosinski_sharp`), and Lemmas 2.1–2.5 (`lem1`–`lem4`).
  - **Theorem 3.1 & Example 3.1**: For $m \ge 2$, the statement in Theorem 3.1 fails as written under the uniform initial modulus assumption alone (`theorem1_counterexample_fin2`, `theorem1_counterexample_of_two_le`; see [Formalization Notes](#formalization-notes)). We formalize the sharp componentwise bound (`theorem1_componentwise`), the scalar-codomain $m = 1$ theorem (`theorem1_fin1`), the general-$m$ repair assuming a common maximizing coordinate across $P_n(z)$ (`theorem1_commonMaxCoord`), sharpness of $\sqrt{11/27}$ (`theorem1_sharpness`), joint non-vacuity (`theorem1_joint_nonvacuity`), and Example 3.1 (`antitoneOn_one_sub_sq_mul_pow`, `example_3_1`).
  - **Theorem 3.2 & Example 3.2**: For $p = 1$ and $r_1 = 1/5$, the inequality holds unconditionally for all $m : \mathbb{N}$ (`theorem2_p_one`) via a direct componentwise bound bypassing `(\ref{c5})`. For $p = 2$ and $r_2 = 1/3$, the statement fails for $m \ge 3$ under the stated assumptions alone (`theorem2_p_two_counterexample_fin3`, `theorem2_p_two_counterexample_of_three_le`; see [Formalization Notes](#formalization-notes)), and is repaired via `theorem2_p_two_componentwise`, `theorem2_p_two_fin1`, and `theorem2_p_two_commonMaxCoord`, together with sharpness for $p \in \{1, 2\}$ (`theorem2_sharpness`), joint non-vacuity (`theorem2_joint_nonvacuity`), and Example 3.2 (`example_3_2`).
  - **Theorem 3.3 & Example 3.3**: The composition Bohr inequality holds unconditionally for all $m : \mathbb{N}$ and $k \ge 1$ up to `bohrCompositionRadius k` (`theorem3_composition_bohr`, proved without invoking `(\ref{c5})`), together with sharpness (`theorem3_sharpness`), joint non-vacuity (`theorem3_joint_nonvacuity`), and Example 3.3 (`example_3_3`).

## Module Inventory

| Module | Declarations & Role |
| :--- | :--- |
| [Papers/arxiv_2511_18953.lean](Papers/arxiv_2511_18953/) | Root export umbrella re-exporting all paper modules |
| [KeyLemmas.lean](Papers/arxiv_2511_18953/KeyLemmas.lean) | `supportingSet`, `coordSlice`, `rankOnePolydiscMap`, `bohrRogosinskiRadius`, `theoremA_bohrRogosinski`, `theoremA_bohrRogosinski_sharp`, and `lemma_2_1_*`–`lemma_2_5_*` |
| [PoweredBohr.lean](Papers/arxiv_2511_18953/PoweredBohr.lean) | `theorem1_counterexample_fin2`, `theorem1_counterexample_of_two_le`, `theorem1_componentwise`, `theorem1_fin1`, `theorem1_commonMaxCoord`, `theorem1_sharpness`, `theorem1_joint_nonvacuity`, `antitoneOn_one_sub_sq_mul_pow`, `example_3_1` |
| [RefinedBohr.lean](Papers/arxiv_2511_18953/RefinedBohr.lean) | `theorem2_p_one`, `theorem2_p_two_counterexample_fin3`, `theorem2_p_two_counterexample_of_three_le`, `theorem2_p_two_componentwise`, `theorem2_p_two_fin1`, `theorem2_p_two_commonMaxCoord`, `theorem2_sharpness`, `example_3_2`, `theorem2_joint_nonvacuity` |
| [SchwarzCompositionBohr.lean](Papers/arxiv_2511_18953/SchwarzCompositionBohr.lean) | `bohrCompositionRadius` (`_mem_Ioo`, `_spec`, `_lt_one_third`, `_unique`, `_le_iff`), `theorem3_composition_bohr`, `theorem3_sharpness`, `example_3_3`, `theorem3_joint_nonvacuity` |

## Upstream Infrastructure

Reusable Banach-space holomorphic Taylor polynomial expansions, functoriality, and arbitrary-radius convergence, Banach-space Schwarz–Pick estimates and closed-ball sharpness, Graham–Kohr higher-order Schwarz bounds, and constructive rank-one higher-order Schwarz self-maps (`Complex.rankOneSchwarzMap`) reside in `PaperLib.Analysis.BanachHolomorphic.Analyticity`, `PaperLib.Analysis.BanachHolomorphic.Schwarz`, and `PaperLib.Analysis.BanachHolomorphic.RankOneSchwarz` (with `PaperLib.Analysis.HomogeneousPoly.AronBerner` for linear post-composition), alongside one-variable Maclaurin coefficients and Bohr–Schwarz–Pick foundations in `PaperLib.Analysis.Prestarlike.Basic`, `PaperLib.Analysis.Complex.Bohr.SchwarzPick`, `PaperLib.Analysis.Complex.Bohr.RefinedCoeff`, and `PaperLib.Analysis.Complex.BohrInequality.KayumovPonnusamy`. Paper-specific supporting functionals (`supportingSet`), polydisc slices (`coordSlice`), and rank-one polydisc pullback helpers (`piCompDual`, `rankOnePolydiscMap`) live in `KeyLemmas.lean`.

## Formalization Notes

Minor typographical discrepancies in the source LaTeX (such as `|g(z)| ≤ 1` in the statements of Lemmas 2.2–2.3 at lines 137 and 140, "monotonically decreasing" for $\partial G_1 / \partial r \ge 0$ at line 179, `a^2` for `a_2^2` at line 307 of Example 3.2, and `((a_2 + r)/(1 + a_2 r))^2` at line 380 of Example 3.3 where `(a_2 + r^k)/(1 + a_2 r^k)` was intended) are handled transparently in the Lean proofs without altering the true conclusions of those lemmas and examples. The substantive statement and proof-step discrepancies affecting Theorems 3.1 and 3.2 are detailed below; downstream results not formalized (depending on the literal `\label{Th1}` / `\label{Th2}` statements): None (all downstream items—Example 3.1, Theorem 3.2 for $p = 1$, Example 3.2, Theorem 3.3, and Example 3.3—hold independently of the fixed-index step and are formalized in full).

Source inspected: `P14_Allu_Biswas_Mandal.tex` (`arXiv:2511.18953`, *"Bohr inequalities for holomorphic mappings in higher-dimensional complex Banach spaces"* by Vasudevarao Allu, Raju Biswas, and Rajib Mandal).

### 1. Theorem 3.1 (`\label{Th1}`, `P14_Allu_Biswas_Mandal.tex:152–197`): Statement discrepancy at `(\ref{a2})` and counterexamples for `m ≥ 2`

- **Compiled claim (`arXiv:2511.18953`, `P14_Allu_Biswas_Mandal.tex:152–158`)**: For any complex Banach space $X$, dimension $m$, and holomorphic map $F : \mathbb{B}_X \to \overline{\mathbb{D}^m}$ satisfying $\lvert a_i \rvert = \Vert a \Vert_\infty$ for all $1 \le i \le m$ (where $a = F(0)$),
  $$
  \Vert F(z) \Vert_\infty^2 + \sum_{n=1}^\infty \Vert P_n(z) \Vert_\infty^2 \le 1 \quad \text{for } \Vert z \Vert_X \le \sqrt{11/27}.
  $$
- **Proof-step discrepancy (`P14_Allu_Biswas_Mandal.tex:166–167`, Eq. `(\ref{a2})`)**: The proof chooses a single coordinate index $k \in \{1, \dots, m\}$ satisfying $\lvert (P_n)_k(z_0) \rvert = \Vert P_n(z_0) \Vert_\infty$ and moves this index outside $\sum_{n=1}^\infty$, implicitly assuming the maximizing coordinate $k$ is independent of $n$. In general, different homogeneous terms $P_n(z_0)$ can attain their supremum norms at different coordinates, so $\sum_{n=1}^\infty \Vert P_n(z_0) \Vert_\infty^2 r^{2n}$ can exceed $\sum_{n=1}^\infty \lvert (P_n)_k(z_0) \rvert^2 r^{2n}$ for every fixed $k$. (Additionally, line 179 establishes $\frac{\partial G_1}{\partial r} \ge 0$ and refers to $G_1$ as "monotonically decreasing" rather than monotonically increasing when concluding $G_1(x,r) \le G_1(x,\sqrt{11/27})$.)
- **Counterexamples (`m ≥ 2`)**:
  - For $X = \mathbb{C}$, $m = 2$, $z = \frac{5}{8}$ (which satisfies $\left(\frac{5}{8}\right)^2 = \frac{25}{64} < \frac{11}{27}$), and
    $$
    F(w) = \left( \frac{1/2 + w}{1 + w/2},\; \frac{1/2 + w^2}{1 + w^2/2} \right),
    $$
    every standing assumption holds ($F(\mathbb{D}) \subseteq \overline{\mathbb{D}^2}$ and $\lvert a_1 \rvert = \lvert a_2 \rvert = \frac{1}{2} = \Vert a \Vert_\infty$), while $F(5/8) = (6/7, 38/51)$, $P_1(5/8) = (15/32, 0)$, and $P_2(5/8) = (-75/512, 75/256)$, giving
    $$
    \Vert F(5/8) \Vert_\infty^2 + \Vert P_1(5/8) \Vert_\infty^2 + \Vert P_2(5/8) \Vert_\infty^2 = \frac{36}{49} + \frac{225}{1024} + \frac{5625}{65536} = \frac{3340521}{3211264} > 1.
    $$
  - Formalized in [PoweredBohr.lean](Papers/arxiv_2511_18953/PoweredBohr.lean) as `Papers.arxiv_2511_18953.theorem1_counterexample_fin2` (for $X = \mathbb{C}$, $m = 2$) and `Papers.arxiv_2511_18953.theorem1_counterexample_of_two_le` (pullback via a supporting functional $l \in T(z_0)$ for every nontrivial complex normed space $X$ and every $m \ge 2$), with standing-hypothesis joint non-vacuity verified in `Papers.arxiv_2511_18953.theorem1_joint_nonvacuity`.
- **Repairs formalized in [PoweredBohr.lean](Papers/arxiv_2511_18953/PoweredBohr.lean)**:
  - `Papers.arxiv_2511_18953.theorem1_componentwise`: coordinatewise inequality for all $m : \mathbb{N}$.
  - `Papers.arxiv_2511_18953.theorem1_fin1`: the scalar-codomain case $m = 1$ (`Fin 1 → ℂ`).
  - `Papers.arxiv_2511_18953.theorem1_commonMaxCoord`: the general-$m$ statement restored under the additional assumption that there exists a single coordinate index $i_0$ maximizing $\Vert P_n(z) \Vert_\infty$ for all $n \ge 1$.

### 2. Theorem 3.2 (`\label{Th2}`, `P14_Allu_Biswas_Mandal.tex:221–288`): Statement discrepancy at `(\ref{c5})` and counterexamples for `p = 2`, `m ≥ 3`

- **Compiled claim (`arXiv:2511.18953`, `P14_Allu_Biswas_Mandal.tex:221–228`)**: Under the same standing assumptions on $F : \mathbb{B}_X \to \overline{\mathbb{D}^m}$ with $\lvert a_i \rvert = \Vert a \Vert_\infty$ for all $i$ and $p \in \{1, 2\}$,
  $$
  \Vert F(z) - F(0) \Vert_\infty + \Vert F(0) \Vert_\infty^p + \sum_{n=1}^\infty \Vert P_n(z) \Vert_\infty + \left( \frac{1}{1 + \Vert a \Vert_\infty} + \frac{\Vert z \Vert_X}{1 - \Vert z \Vert_X} \right) \sum_{n=1}^\infty \Vert P_n(z) \Vert_\infty^2 \le 1
  $$
  for $\Vert z \Vert_X \le r_p$, where $r_1 = 1/5$ and $r_2 = 1/3$.
- **Proof-step discrepancy (`P14_Allu_Biswas_Mandal.tex:238–242`, Eq. `(\ref{c5})`)**: The proof again replaces $\sum_{n=1}^\infty \Vert P_n(z_0) \Vert_\infty r^n$ and $\sum_{n=1}^\infty \Vert P_n(z_0) \Vert_\infty^2 r^{2n}$ by $\sum_{n=1}^\infty \lvert (P_n)_k(z_0) \rvert r^n$ and $\sum_{n=1}^\infty \lvert (P_n)_k(z_0) \rvert^2 r^{2n}$ for a single fixed index $k$ independent of $n$.
  - **Validity of `p = 1` (`r₁ = 1/5`) for all `m`**: Even though the proof in lines 249–262 uses `(\ref{c5})`, the statement for $p = 1$ and $r_1 = 1/5$ holds unconditionally for every $m : \mathbb{N}$ by bounding the linear and quadratic tails separately via `tsum_norm_taylorHomogPoly_le` and `tsum_norm_taylorHomogPoly_sq_le` (`Papers.arxiv_2511_18953.theorem2_p_one` in [RefinedBohr.lean](Papers/arxiv_2511_18953/RefinedBohr.lean)).
  - **Validity of Theorem 3.3 (`\label{Th3}`, lines 312–369) for all `m`**: Although line 327 invokes `(\ref{c5})`, the statement of Theorem 3.3 likewise holds unconditionally for every $m : \mathbb{N}$ and $k \ge 1$ by the same direct tail bounds (`Papers.arxiv_2511_18953.theorem3_composition_bohr` in [SchwarzCompositionBohr.lean](Papers/arxiv_2511_18953/SchwarzCompositionBohr.lean)).
- **Counterexamples for `p = 2` (`r₂ = 1/3`, `m ≥ 3`)**:
  - For $X = \mathbb{C}$, $m = 3$, $F(w) = (w, w^2, w^3)$ (so $a = F(0) = (0, 0, 0)$ satisfies $\lvert a_i \rvert = \Vert a \Vert_\infty = 0$ for all $i$), and $z = \frac{1}{3}$, we have $\Vert F(1/3) - F(0) \Vert_\infty = \frac{1}{3}$, $\sum_{n=1}^\infty \Vert P_n(1/3) \Vert_\infty = \frac{1}{3} + \frac{1}{9} + \frac{1}{27} = \frac{13}{27}$, and $\sum_{n=1}^\infty \Vert P_n(1/3) \Vert_\infty^2 = \frac{1}{9} + \frac{1}{81} + \frac{1}{729} = \frac{91}{729}$, yielding
    $$
    \frac{1}{3} + 0 + \frac{13}{27} + \left(1 + \frac{1/3}{2/3}\right)\frac{91}{729} = \frac{487}{486} > 1.
    $$
  - Formalized in [RefinedBohr.lean](Papers/arxiv_2511_18953/RefinedBohr.lean) as `Papers.arxiv_2511_18953.theorem2_p_two_counterexample_fin3` (exact equality `487 / 486` for $X = \mathbb{C}$, $m = 3$) and `Papers.arxiv_2511_18953.theorem2_p_two_counterexample_of_three_le` (pullback to every nontrivial complex normed space $X$ and every $m \ge 3$), with standing-hypothesis joint non-vacuity verified in `Papers.arxiv_2511_18953.theorem2_joint_nonvacuity`.
- **Repairs for `p = 2` formalized in [RefinedBohr.lean](Papers/arxiv_2511_18953/RefinedBohr.lean)**:
  - `Papers.arxiv_2511_18953.theorem2_p_two_componentwise`: coordinatewise inequality for all $m : \mathbb{N}$.
  - `Papers.arxiv_2511_18953.theorem2_p_two_fin1`: the scalar-codomain case $m = 1$ (`Fin 1 → ℂ`).
  - `Papers.arxiv_2511_18953.theorem2_p_two_commonMaxCoord`: the general-$m$ statement for $p = 2$ restored under the additional assumption of a common maximizing coordinate index $i_0$ for all $P_n(z)$ ($n \ge 1$).
