# Formalization of `arXiv:2510.15605v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This file records differences from the source statements found in the compiled LaTeX source
`Paperlatex.tex` of Yelda Gülfırat and Mehmet Ünver, *New
generalizations of circular complex fuzzy sets and Gaussian weighted aggregation operators*
(`arXiv:2510.15605v1`), together with compiling counterexamples (proved under standard Lean axioms)
and adjusted formulations formalized in `Papers/arxiv-2510.15605/`.

### Note 1 — Archimedean Condition and Pseudo-Inverse in Section 2 (`Paperlatex.tex:253-254, 266-282`)

- **Source location**: Section 2 prose (`Paperlatex.tex:253-254`), Definition 6
  (`Paperlatex.tex:241-251`), Definition 7 (`Paperlatex.tex:266-272`), and Theorem 1
  (`Paperlatex.tex:274-282`).
- **Note**:
  1. Line 253–254 states that a continuous t-norm $\tau$ is Archimedean if $\tau(x, x) \le x$ for
     all $x \in \mathcal{I}$. Since $\tau(x, x) \le \tau(x, 1) = x$ holds for every t-norm, this
     includes non-Archimedean continuous t-norms such as the Gödel (minimum) t-norm
     $T_M(x, y) = \min(x, y)$, which admits no continuous additive generator. The standard
     condition (Klement–Mesiar–Pap 2004) is the strict inequality $\tau(x, x) < x$ for all
     $x \in (0, 1)$.
  2. Definition 7 and Theorem 1 write the ordinary inverse $g^{-1}(g(x) + g(y))$ (with display
     typos $g^{-1}(g(x), g(y))$ at line 270 and $\tau(1) = 0$ instead of $g(1) = 0$ at line 279).
     For nilpotent continuous Archimedean t-norms such as the Łukasiewicz t-norm
     $T_L(x, y) = \max(0, x + y - 1)$, every continuous additive generator satisfies
     $g(0) < \infty$, so $g(x) + g(y)$ can exceed the range $[0, g(0)]$ of $g$; the representation
     requires the pseudo-inverse $g^{(-1)}(y) = \inf \{x \in [0, 1] : g(x) \le y\}$.
  3. Additionally, Definition 6(3) (`Paperlatex.tex:246-247`) writes
     $\rho(x, \tau(y, z)) = \rho(\tau(x, y), z)$ instead of
     $\rho(x, \rho(y, z)) = \rho(\rho(x, y), z)$ for associativity of a t-conorm $\rho$.
- **Formal counterexamples** (`Papers/arxiv-2510.15605/Archimedean.lean`):
  - `Papers.arxiv_2510_15605.godel_continuous_and_diag_le`: proves that `TNorm.godel` is
    continuous and satisfies `TNorm.godel x x ≤ x` for all `x : I`.
  - `Papers.arxiv_2510_15605.godel_not_exists_additiveGenerator`: proves that `TNorm.godel`
    admits no continuous additive generator.
  - `Papers.arxiv_2510_15605.lukasiewicz_generator_zero_lt_top`: proves that any continuous
    additive generator `g` of `TNorm.lukasiewicz` satisfies `g 0 < ⊤`, so `g x + g y` leaves the
    image of `g` and requires the pseudo-inverse.
- **Formalization**: `Papers.arxiv_2510_15605.IsArchimedeanTNorm` uses `∀ x : I, 0 < x → x < 1 → T x x < x`,
  and `Papers.arxiv_2510_15605.theorem1_continuous_archimedean_iff_exists_generator` proves the
  equivalence using `tnormPseudoInv g (g x + g y)`.

### Note 2 — Misplaced $q$-th Powers and Radius Term in Definition 9, Remark 2, and Proposition 1 (`Paperlatex.tex:392-584`)

- **Source location**: Definition 9 (`Paperlatex.tex:392-509`), Remark 2
  (`Paperlatex.tex:511-574`), and Proposition 1 (`Paperlatex.tex:580-584`).
- **Note**: The $q$-rung Gaussian t-norm and t-conorm generators are
  $g_q(x) = -\log(\operatorname{erf}(x^q)/\operatorname{erf}(1))$ and
  $h_q(x) = -\log(\operatorname{erf}(1 - x^q)/\operatorname{erf}(1))$, with inverses
  $g_q^{-1}(y) = (\operatorname{erf}^{-1}(\operatorname{erf}(1)e^{-y}))^{1/q}$ and
  $h_q^{-1}(y) = (1 - \operatorname{erf}^{-1}(\operatorname{erf}(1)e^{-y}))^{1/q}$.
  In Definition 9:
  1. In $A_1 \oplus_q A_2$ (`Paperlatex.tex:398-408`) and $A_1 \otimes_q A_2$
     (`Paperlatex.tex:439-448`), the conorm-side coordinates contain an extraneous $q$-th power
     $(\operatorname{erf}^{-1}(\cdots))^q$ inside $[1 - (\cdots)]^{1/q}$.
  2. In $\lambda_q A_1$ (`Paperlatex.tex:462-469`) and $A_1^{\lambda_q}$
     (`Paperlatex.tex:498-504`), the conorm-side coordinates write $(1 - \mu)^q$ (or $(1 - \nu)^q$)
     instead of $1 - \mu^q$ (or $1 - \nu^q$).
  3. Across all four formulas, $\operatorname{erf}(t)^q$ is typeset ambiguously (either
     $\operatorname{erf}(t^q)$ or $(\operatorname{erf}(t))^q$). Under **both** readings, all four
     literal formulas violate the $q$-rung orthopair condition $(\mu^{\mathrm{Re}})^q + (\nu^{\mathrm{Re}})^q \le 1$
     at $q = 2$ (and $\lambda = 1 \ge 0$) on valid `CCQROFV 2` inputs, so Proposition 1 does not
     hold for the literal Definition 9 formulas.
  4. In $\lambda_q A_1$ (`Paperlatex.tex:477, 556`) and $A_1^{\lambda_q}$
     (`Paperlatex.tex:505, 570`), the radius coordinate is written $Z(r_1, r_2)$ (and
     $Z^{-1}(Z(r_1) + Z(r_2))$ in Remark 2) with an unbound second radius $r_2$, rather than the
     unary scaling $Z^{-1}(\lambda Z(r_1))$ required for the weighted aggregation formulas in
     Theorems 2 and 3.
- **Formal counterexamples** (`Papers/arxiv-2510.15605/ErrataCounterexamples.lean`, all proved at
  $q = 2$ and $\lambda = 1$ under standard Lean axioms):
  - `Papers.arxiv_2510_15605.literalAddPowInside_violates_rung` and
    `Papers.arxiv_2510_15605.literalAddPowOutside_violates_rung`
  - `Papers.arxiv_2510_15605.literalMulPowInside_violates_rung` and
    `Papers.arxiv_2510_15605.literalMulPowOutside_violates_rung`
  - `Papers.arxiv_2510_15605.literalSmulPowInside_violates_rung` and
    `Papers.arxiv_2510_15605.literalSmulPowOutside_violates_rung`
  - `Papers.arxiv_2510_15605.literalPowPowInside_violates_rung` and
    `Papers.arxiv_2510_15605.literalPowPowOutside_violates_rung`
- **Formalization**: `Papers/arxiv-2510.15605/GaussianOps.lean` defines the exact $q$-rung Gaussian
  generators `qGaussianGen` and `qGaussianDualGen` and the four repaired operations `ccAdd`,
  `ccMul`, `ccSmul`, `ccPow` (with radius `Z.scale l A.r` for unary operations), proves their
  generator representations (`remark2_ccAdd`, `remark2_ccMul`, `remark2_ccSmul`, `remark2_ccPow`),
  their closed-form `erf`/`erfInv` coordinate expressions (`coe_ccAdd_*`, `coe_ccMul_*`,
  `coe_ccSmul_*`, `coe_ccPow_*`), and closure in `CCQROFV q` (`proposition1_closure`).

### Note 3 — Misplaced $q$-th Powers and Omitted $1/q$ Exponents in Theorems 2 and 3 (`Paperlatex.tex:608-681`)

- **Source location**: Theorem 2 (`Paperlatex.tex:608-636`), Definition 11
  (`Paperlatex.tex:638-648`), and Theorem 3 (`Paperlatex.tex:652-681`).
- **Note**:
  1. In Theorem 2 (`CCq-ROFWA`, `Paperlatex.tex:616-634`), the membership coordinates write
     $(1 - (\operatorname{erf}^{-1}(\prod_i \operatorname{erf}(1 - \mu_i)^{\omega_i} / \operatorname{erf}(1)^{\omega_i - 1/n}))^q)^{1/q}$
     (missing the $q$-th power on $\mu_i$ and adding an extraneous $q$-th power on
     $\operatorname{erf}^{-1}(\cdots)$), while the non-membership coordinates write
     $\operatorname{erf}^{-1}(\prod_i \operatorname{erf}(\nu_i)^{\omega_i} / \operatorname{erf}(1)^{\omega_i - 1/n})$
     (missing both the inner $q$-th power on $\nu_i$ and the outer $(\cdot)^{1/q}$ power).
  2. Symmetrically, in Theorem 3 (`CCq-ROFWG`, `Paperlatex.tex:660-678`), the membership
     coordinates omit $\mu_i^q$ and $(\cdot)^{1/q}$, while the non-membership coordinates omit
     $\nu_i^q$ and include an extraneous $(\operatorname{erf}^{-1}(\cdots))^q$.
  3. At $q = 2$, $n = 2$, and equal weights $\omega_1 = \omega_2 = 1/2$, both literal formulas
     produce $(\mu^{\mathrm{Re}})^2 + (\nu^{\mathrm{Re}})^2 = 21/16 > 1$ on strictly interior
     valid `CCQROFV 2` inputs (`μ = 1/2, ν = 3/4` for Theorem 2 and `μ = 3/4, ν = 1/2` for
     Theorem 3), violating the $q$-rung orthopair condition and idempotency.
  4. Definition 11 (`Paperlatex.tex:645`) also has a display typo writing `CCq-ROFWA` and `(z)` in
     place of `CCq-ROFWG` and `(Z)`.
- **Formal counterexamples** (`Papers/arxiv-2510.15605/ErrataCounterexamples.lean`):
  - `Papers.arxiv_2510_15605.literalThm2_violates_rung`
  - `Papers.arxiv_2510_15605.literalThm3_violates_rung`
- **Formalization**: `Papers/arxiv-2510.15605/Aggregation.lean` proves the repaired closed-form
  formulas in `theorem2_ccqrofwa` and `theorem3_ccqrofwg` (retaining the exact normalized factor
  `(erf 1) ^ (ω i - 1 / n)`), together with their denominator-free simplifications
  `theorem2_ccqrofwa_simplified` and `theorem3_ccqrofwg_simplified`, idempotency
  (`ccqrofwa_const`, `ccqrofwg_const`), and instantiation on Example 1.

## Source & Attribution

- **Title**: *New generalizations of circular complex fuzzy sets and Gaussian weighted aggregation operators*
- **Author(s)**: Yelda Gülfırat, Mehmet Ünver
- **Copyright**: Copyright © 2025 Yelda Gülfırat, Mehmet Ünver (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.15605 (`arXiv:2510.15605v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory contains a Lean 4 formalization of every definition, remark, example, proposition,
and theorem in `Paperlatex.tex` (`arXiv:2510.15605v1`), proved
completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no
external axioms or `sorry`s.

All declarations live in `namespace Papers.arxiv_2510_15605` and are built on canonical shared
carriers:
- `unitInterval` (`Mathlib.Topology.UnitInterval`),
- `IntuitionisticFuzzy.AIFS` (`PaperLib.Logic.ManyValued.IntuitionisticFuzzy.Basic`),
- `TNorm`, `SNorm`, `TNorm.toSNorm`, `TNorm.godel`, `TNorm.product`, `TNorm.lukasiewicz`
  (`PaperLib.Order.Lattice.{TriangularNorm,TriangularNormDuality}`),
- `ProbabilityTheory.ling_mostert_shields_tnorm`, `ProbabilityTheory.negLogUnit`,
  `ProbabilityTheory.expNegUnit` (`PaperLib.Probability.ProbabilisticMetric.{LingMostertShields,TConormDuality}`),
- `TauCeti.Real.erf`, `Real.erfInv`, `Real.erfOrderIso` (`TauCeti.Analysis.SpecialFunctions.Erf`).

Three differences from the source statements in the compiled preprint source (Section 2 Archimedean/pseudo-inverse
conditions, Definition 9 / Proposition 1 misplaced $q$-th powers and unary radius terms, and
Theorems 2–3 misplaced $q$-th powers and omitted $1/q$ exponents) are documented in
[Formalization Notes](#formalization-notes), proved false in their literal form by compiling counterexamples in
`ErrataCounterexamples.lean` and `Archimedean.lean`, and proved in their sharp amended form in
`Archimedean.lean`, `GaussianOps.lean`, and `Aggregation.lean`.

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv-2510.15605.lean` | Umbrella export for the entire formalization |
| `Papers/arxiv-2510.15605/Defs.lean` | Definitions 1–4 (`IntuitionisticFuzzy.AIFS`, `QROFS`, `aifsEquivQROFSOne`, `CIFS`, `CCIFS`), Definition 8 (`CCQROFV`, `CCQROFS`, `piRe`/`piIm`, `CCPFS`/`CCFFS`), Example 1 (`example1`), and interior non-vacuity witness |
| `Papers/arxiv-2510.15605/Archimedean.lean` | Archimedean t-norm/t-conorm predicates, continuous additive generators and pseudo-inverses, Theorem 1 (repaired), Remark 1, `ArchimedeanGenerator`, `algebraicTNormGen`, and Note 1 counterexamples |
| `Papers/arxiv-2510.15605/GaussianOps.lean` | Ünver Gaussian t-norm/t-conorm, $q$-rung Gaussian generators and orthopair duality, amended Definition 9 (`ccAdd`, `ccMul`, `ccSmul`, `ccPow`), monoid/scaling laws, Remark 2, and Proposition 1 (`proposition1_closure`) |
| `Papers/arxiv-2510.15605/Aggregation.lean` | Definitions 10–11 (`ccqrofwa`, `ccqrofwg`), general generator coordinate formulas, amended Theorems 2–3 (`theorem2_ccqrofwa`, `theorem3_ccqrofwg`, plus simplified forms), idempotency, and instantiation on Example 1 |
| `Papers/arxiv-2510.15605/ErrataCounterexamples.lean` | Formal counterexamples to the literal Definition 9 / Proposition 1 formulas (both exponent-precedence readings) and literal Theorems 2–3 at $q = 2$ |

## Correspondence with `Paperlatex.tex` (`arXiv:2510.15605v1`)

| Source Item (`Paperlatex.tex`) | Lean Declaration(s) in `Papers.arxiv_2510_15605` | Notes |
|:--- |:--- |:--- |
| Definition 1 (`L144-158`) | `IntuitionisticFuzzy.AIFS` (reused from `PaperLib.Logic.ManyValued.IntuitionisticFuzzy.Basic`) | Canonical carrier |
| Definition 2 (`L160-175`) | `QROFS`, `PFS`, `FFS`, `aifsEquivQROFSOne`, `QROFS.castRung` | Faithful |
| Definition 3 (`L183-195`) | `CIFS` (extending `IntuitionisticFuzzy.AIFS`) | Faithful |
| Definition 4 (`L197-224`) | `CCIFS` | Faithful |
| Definition 5 (`L229-239`) | `TNorm`, `IsTNorm` (reused from `PaperLib.Order.Lattice.TriangularNorm`) | Canonical carrier |
| Definition 6 (`L241-251`) | `SNorm`, `IsSNorm` (reused from `PaperLib.Order.Lattice.TriangularNorm`) | Canonical carrier (associativity typo noted in `## Formalization Notes`) |
| Definition 7 (`L266-272`) | `IsTNormGenerator`, `tnormPseudoInv` | Repaired with pseudo-inverse (Note 1) |
| Theorem 1 (`L274-282`) | `theorem1_continuous_archimedean_iff_exists_generator` | Repaired with strict Archimedean condition and pseudo-inverse (Note 1; counterexamples `godel_not_exists_additiveGenerator`, `lukasiewicz_generator_zero_lt_top`) |
| Remark 1 (`L284-296`) | `remark1_dual_tconorm_generator`, `IsTConormGenerator`, `tconormPseudoInv` | Faithful |
| Definition 8 (`L312-357`) | `CCQROFV`, `CCQROFS`, `CCPFV`, `CCFFV`, `CCPFS`, `CCFFS`, `CCQROFV.piRe`, `CCQROFV.piIm`, `CCQROFS.toCCIFS` | Faithful |
| Example 1 (`L361-385`) | `example1` | Faithful |
| Definition 9 (`L392-509`) | `ccAdd`, `ccMul`, `ccSmul`, `ccPow`, `coe_ccAdd_*`, `coe_ccMul_*`, `coe_ccSmul_*`, `coe_ccPow_*` | Repaired (Note 2; 8 counterexamples in `ErrataCounterexamples.lean`) |
| Remark 2 (`L511-574`) | `remark2_ccAdd`, `remark2_ccMul`, `remark2_ccSmul`, `remark2_ccPow` | Repaired unary radius `Z.scale l A.r` (Note 2) |
| Proposition 1 (`L580-584`) | `proposition1_closure` | Repaired (Note 2) |
| Definition 10 (`L592-604`) | `ccqrofwa`, `ccqrofwa_def` | Faithful |
| Theorem 2 (`L608-636`) | `theorem2_ccqrofwa`, `theorem2_ccqrofwa_simplified`, `ccqrofwa_const`, `ccqrofwa_example1_nonvacuous` | Repaired (Note 3; counterexample `literalThm2_violates_rung`) |
| Definition 11 (`L638-648`) | `ccqrofwg`, `ccqrofwg_def` | Faithful (display typo noted in `## Formalization Notes`) |
| Theorem 3 (`L652-681`) | `theorem3_ccqrofwg`, `theorem3_ccqrofwg_simplified`, `ccqrofwg_const`, `ccqrofwg_example1_nonvacuous` | Repaired (Note 3; counterexample `literalThm3_violates_rung`) |
