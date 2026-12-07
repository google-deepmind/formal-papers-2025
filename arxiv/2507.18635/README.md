# Noncommutative Equiangular Lines: van Lint-Seidel Relative and Gerzon Universal Bounds (`arXiv:2507.18635v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Noncommutative Equiangular Lines: van Lint-Seidel Relative and Gerzon Universal Bounds*
- **Author(s)**: K. Mahesh Krishna
- **Copyright**: Copyright © 2025 K. Mahesh Krishna (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.18635 (`arXiv:2507.18635v1`, preprint `arXiv:2507.18635`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers Section 1 and Section 2 of `MODEQU.tex` (`arXiv:2507.18635v1`) in Lean 4 strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms or external megatheorems.

- All sound definitions, classical bounds, commutative modular relative bounds, noncommutative special modular `γ`-norm-equiangular relative bounds, rank-one operator `A`-linear independence over general unital `C*`-algebras, commutative modular Gerzon bounds, and the `A = ℂ` equivalence between the modular Zauner problem (Problem 2.11) and `Projectivization.ZaunerConjecture` are proved directly.
- **Negated general bounds (disproved under standard Lean axioms)**: the two general noncommutative Modular Gerzon Universal Bounds (Theorem 2.7 / Eq. (4), `MODEQU.tex:257-262`, and Theorem 2.10, `MODEQU.tex:320-325`) fail for general noncommutative unital `C*`-algebras with invariant basis number (IBN) and are formally disproved using five pairwise anticommuting Dirac matrices in `M₄(ℂ)²` (`d = 2`, `n = 5 > 4`); see [Formalization Notes](#formalization-notes).
- **Repaired local discrepancies**: the classical Gerzon bounds (Theorem 1.4, `MODEQU.tex:123-139`) require `γ < 1`, the fractional modular van Lint–Seidel bound (Theorem 2.3, `MODEQU.tex:181-184`) requires positivity `0 ≤ 1 - d • a` (`IsStrictlyPositive (1 - d • a)`), and the modular `(a, b)` relative bound (Theorem 2.9, `MODEQU.tex:309-319`) requires `d • (b ^ 2 - a)` in place of `d • (b - a)` together with `IsStrictlyPositive (b ^ 2 - d • a)` in the fractional part; see [Formalization Notes](#formalization-notes).
- **Standard non-degeneracy hypotheses**: `IsModularEquiangular.isModularNormEquiangular` assumes `2 ≤ n` (or `‖a‖ ≤ 1`), the commutative/noncommutative relative bounds use `1 ≤ n` (or `[Nontrivial A]`), and the commutative Gerzon specializations use `[Nontrivial A]`.

## Canonical Carriers & Module Map

- **Classical lines**: `EuclideanSpace 𝕜 (Fin d)` (`[RCLike 𝕜]`), bridged to `Matrix.IsEquiangular` (`PaperLib.Analysis.EquiangularTightFrame.Basic`).
- **Standard left Hilbert `C*`-module**: `C⋆ᵐᵒᵈ(A, Fin d → A)` (`WithCStarModule A (Fin d → A)` from `Mathlib.Analysis.CStarAlgebra.Module.Constructions`), equipped with `modInner x y := ⟪y, x⟫_A = ∑ i, x i * star (y i)`.
- **Zauner conjecture**: `Projectivization.ZaunerConjectureFor` and `Projectivization.ZaunerConjecture` (`PaperLib.Geometry.SpherePacking.ComplexEquiangular`).

| Module | `MODEQU.tex` coverage | Key declarations |
| :--- | :--- | :--- |
| [Papers/arxiv_2507_18635.lean](Papers/arxiv_2507_18635/) | Root export | Exports all five modules |
| [Papers/arxiv_2507_18635/Defs.lean](Papers/arxiv_2507_18635/Defs.lean) | `96-99`, `150-173`, `230-240`, `301-307` | `toFrameMatrix`, `IsEquiangularLines`, `modInner`, `IsModularEquiangular`, `IsModularNormEquiangular`, `IsSpecialModularNormEquiangular`, `IsModularABEquiangular` |
| [Papers/arxiv_2507_18635/Classical.lean](Papers/arxiv_2507_18635/Classical.lean) | `108-139` | `vanLintSeidel_bound`, `vanLintSeidel_bound_div`, `gerzon_complex_bound`, `gerzon_real_bound`, `not_gerzon_at_gamma_one`, `exists_equiangularLines_nondegenerate` |
| [Papers/arxiv_2507_18635/ModularRelative.lean](Papers/arxiv_2507_18635/ModularRelative.lean) | `174-255`, `309-319` | `IsModularEquiangular.isModularNormEquiangular`, `modularVanLintSeidel_bound`, `modularVanLintSeidel_bound_inv`, `not_modularVanLintSeidel_div_of_isUnit`, `comm_modularNorm_vanLintSeidel_bound`, `noncomm_vanLintSeidel_bound`, `modularAB_vanLintSeidel_bound`, `modularAB_vanLintSeidel_bound_inv`, `not_modularAB_vanLintSeidel_literal`, `not_modularAB_vanLintSeidel_div_of_isUnit`, `exists_specialModularNorm_noncomm`, `exists_modularAB_noncomm` |
| [Papers/arxiv_2507_18635/ModularGerzonLinear.lean](Papers/arxiv_2507_18635/ModularGerzonLinear.lean) | `263-298`, `257-262` (comm.), `320-325` (comm.), `327-330` | `rankOneOp`, `isUnit_pred_mul_add_one`, `linearIndependent_rankOneOp`, `linearIndependent_rankOneOp_ab`, `commutative_modularGerzonBound`, `commutative_modularABGerzonBound`, `ModularZaunerFor`, `modularZaunerFor_complex_iff_zaunerConjectureFor`, `modularZauner_complex_iff_zaunerConjecture` |
| [Papers/arxiv_2507_18635/ModularGerzonRefutation.lean](Papers/arxiv_2507_18635/ModularGerzonRefutation.lean) | `257-262` (Theorem 2.7 / Eq. (4)), `320-325` (Theorem 2.10) | `diracGamma`, `diracLines`, `isModularEquiangular_diracLines`, `not_modularGerzonBound`, `not_modularABGerzonBound`, `standing_hypotheses_nonvacuous_noncomm`, `standing_hypotheses_nonvacuous_comm` |

## Formalization Notes

These notes document statement discrepancies observed while formalizing K. Mahesh Krishna, *Noncommutative Equiangular Lines: van Lint-Seidel Relative and Gerzon Universal Bounds*, `arXiv:2507.18635v1` (`MODEQU.tex`), under standard Lean axioms.

### Noncommutative Modular Gerzon Universal Bounds

### 1. Theorem 2.7 / Eq. (4): Modular Gerzon Universal Bound (`MODEQU.tex:257-262`, `arXiv:2507.18635v1`)

- **Compiled claim**: Let $\mathcal{A}$ be a unital $C^*$-algebra with the invariant basis number (IBN) property, and let $\{\tau_j\}_{j=1}^n$ be modular $a$-equiangular lines in $\mathcal{A}^d$. If $1 - a$ is invertible, then $n \le d^2$ (Eq. (4)).
- **Discrepancy**: The conclusion $n \le d^2$ fails in general when $\mathcal{A}$ is noncommutative, even when $1 - a$ is both invertible and strictly positive.
- **Formal counterexample & non-vacuity**:
  - `Papers.arxiv_2507_18635.not_modularGerzonBound` (`Papers/arxiv_2507_18635/ModularGerzonRefutation.lean`) disproves the universal statement under all standing and local hypotheses (unital `C*`-algebra with IBN, `1 ≤ d`, `1 ≤ n`, modular `a`-equiangular lines, `IsUnit (1 - a)`, and `0 ≤ 1 - a`): it constructs $\mathcal{A} = M_4(\mathbb{C})$ (which satisfies `InvariantBasisNumber`), $d = 2$, $n = 5$, five pairwise anticommuting Hermitian unitary Dirac matrices `diracGamma j` ($0 \le j \le 4$), and `diracLines` in `C⋆ᵐᵒᵈ(Matrix (Fin 4) (Fin 4) ℂ, Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)` given by
    $$\tau_j = \left(\tfrac{3}{5} I_4,\; \tfrac{4}{5} \gamma_j\right) \in M_4(\mathbb{C})^2.$$
    Then $\langle \tau_j, \tau_j \rangle = I_4$ and for $j \neq k$,
    $$\langle \tau_j, \tau_k \rangle \langle \tau_k, \tau_j \rangle = \left(\tfrac{9}{25} I_4 + \tfrac{16}{25} \gamma_j \gamma_k\right)\left(\tfrac{9}{25} I_4 + \tfrac{16}{25} \gamma_k \gamma_j\right) = \tfrac{337}{625} I_4 = a \ge 0,$$
    since $\gamma_j \gamma_k + \gamma_k \gamma_j = 0$ and $\gamma_j \gamma_k \gamma_k \gamma_j = I_4$. Moreover $1 - a = \tfrac{288}{625} I_4$ is both invertible and strictly positive, yet $n = 5 > 4 = d^2$.
  - `Papers.arxiv_2507_18635.standing_hypotheses_nonvacuous_noncomm` verifies that $M_4(\mathbb{C})$ is genuinely noncommutative with IBN, $a \neq 0$, and `IsStrictlyPositive (1 - a)`.
- **Scope note on the paper's proof (`MODEQU.tex:263-299`)**: Using right multiplication by $(1 - a)^{-1}$ in place of left multiplication in `MODEQU.tex:283`, left $\mathcal{A}$-linear independence of the rank-one operators $x \mapsto \langle x, \tau_j\rangle \tau_j$ (`Papers.arxiv_2507_18635.linearIndependent_rankOneOp`) holds over every unital $C^*$-algebra $\mathcal{A}$. However, representing $\sum_j c_j (\tau_j \otimes \tau_j)$ as a single matrix linear combination $\sum_j c_j (\tau_j^* \tau_j)$ in $M_d(\mathcal{A})$ requires the coefficients $c_j$ to commute with vector coordinates $x_r \in \mathcal{A}$. When $\mathcal{A}$ is commutative and nontrivial, that identification yields an injective $\mathcal{A}$-linear map $\mathcal{A}^n \to \mathcal{A}^{d \times d}$ and hence $n \le d^2$ (`Papers.arxiv_2507_18635.commutative_modularGerzonBound`).

### 2. Theorem 2.10: Modular `(a, b)` Gerzon Universal Bound (`MODEQU.tex:320-325`, `arXiv:2507.18635v1`)

- **Compiled claim**: Under the same setting for modular $(a, b)$-equiangular lines in $\mathcal{A}^d$, if $b^2 - a$ and $(n - 1)a + b^2$ are invertible, then $n \le d^2$.
- **Discrepancy**: For $b = 1$, this reduces to the bound above and likewise fails for noncommutative unital $C^*$-algebras with IBN.
- **Formal counterexample & commutative specialization**:
  - `Papers.arxiv_2507_18635.not_modularABGerzonBound` (`Papers/arxiv_2507_18635/ModularGerzonRefutation.lean`) disproves the universal statement while retaining every hypothesis (including `IsUnit b`, `IsUnit (b ^ 2 - a)`, `0 ≤ b ^ 2 - a`, and `IsUnit ((n - 1 : ℕ) • a + b ^ 2)`), paired with standing non-vacuity witness `Papers.arxiv_2507_18635.standing_hypotheses_nonvacuous_noncomm`.
  - `Papers.arxiv_2507_18635.linearIndependent_rankOneOp_ab` proves the left $\mathcal{A}$-linear independence step over arbitrary unital $C^*$-algebras, and `Papers.arxiv_2507_18635.commutative_modularABGerzonBound` proves $n \le d^2$ when $\mathcal{A}$ is commutative and nontrivial.

Downstream results omitted: None (every subsequent compiled item in `MODEQU.tex` is formalized in full; Problem 2.11 at `MODEQU.tex:327-330` mentions equality in Eq. (4) only when phrasing its open existence question and is formalized directly via `Papers.arxiv_2507_18635.ModularZaunerFor`).

---

### Repaired Local Statement Discrepancies

### 3. Theorem 1.4: Classical Gerzon Universal Bound — Missing `γ < 1` Hypothesis (`MODEQU.tex:123-139`, `arXiv:2507.18635v1`)

- **Compiled statement**: Theorem 1.4 states that for any $\gamma$-equiangular lines $\{\tau_j\}_{j=1}^n$ in $\mathbb{R}^d$ (respectively $\mathbb{C}^d$), where $\gamma \in [0, 1]$ (`MODEQU.tex:96`), $n \le d(d+1)/2$ (respectively $n \le d^2$), without excluding $\gamma = 1$.
- **Discrepancy & counterexample**: At $\gamma = 1$, two identical unit vectors in $\mathbb{R}^1$ ($d = 1$, $n = 2$) satisfy $|\langle \tau_j, \tau_k \rangle| = 1$, violating both $2 \le 1(1+1)/2 = 1$ and $2 \le 1^2 = 1$ (`Papers.arxiv_2507_18635.not_gerzon_at_gamma_one` in `Papers/arxiv_2507_18635/Classical.lean`).
- **Repair**: Adding the standard distinct-lines hypothesis $\gamma < 1$ yields the repaired theorems `Papers.arxiv_2507_18635.gerzon_real_bound` and `Papers.arxiv_2507_18635.gerzon_complex_bound`.

### 4. Theorem 2.3: Modular van Lint–Seidel Fractional Bound — Missing Positivity of `1 - d a` (`MODEQU.tex:181-184`, `arXiv:2507.18635v1`)

- **Compiled statement**: Theorem 2.3 states that if $1 - da$ is invertible (over a commutative unital $C^*$-algebra $\mathcal{A}$), then $n \le d(1-a)/(1-da) \le d \| (1-a)/(1-da) \|$.
- **Discrepancy & counterexample**: Invertibility alone without positivity $0 \le 1 - da$ does not preserve the inequality direction when dividing $n(1 - da) \le d(1 - a)$ by $1 - da$. For $\mathcal{A} = \mathbb{C}$, $d = 2$, $n = 2$, $\tau_1 = (1, 0)$, $\tau_2 = (4/5, 3/5)$, and $a = 16/25$, the element $1 - 2a = -7/25$ is invertible, yet $d(1-a)/(1-2a) = -18/7 < 2 = n$ (`Papers.arxiv_2507_18635.not_modularVanLintSeidel_div_of_isUnit` in `Papers/arxiv_2507_18635/ModularRelative.lean`).
- **Repair**: Strengthening `IsUnit (1 - d • a)` to `IsStrictlyPositive (1 - d • a)` (i.e., $0 \le 1 - d a$ and invertible) proves both inequalities in `Papers.arxiv_2507_18635.modularVanLintSeidel_bound_inv` and the scalar norm corollary `Papers.arxiv_2507_18635.modularVanLintSeidel_bound_norm_inv`.

### 5. Theorem 2.9: Modular `(a, b)` van Lint–Seidel Relative Bound — `d(b - a)` vs `d(b^2 - a)` and Missing Positivity (`MODEQU.tex:309-319`, `arXiv:2507.18635v1`)

- **Compiled statement**: States $n(b^2 - d a) \le d(b - a)$, and if $b^2 - d a$ is invertible, $n \le d(b - a)/(b^2 - d a) \le d \|(b - a)/(b^2 - d a)\|$.
- **Discrepancies & counterexamples**:
  1. For $\langle \tau_j, \tau_j \rangle = b$, expanding the proof (`MODEQU.tex:188-204`) gives $B = n b^2 + (n^2 - n) a \ge n^2 b^2 / d$, which rearranges to $n(b^2 - d a) \le d(b^2 - a)$ rather than $d(b - a)$. For $\mathcal{A} = \mathbb{C}$, $d = 2$, $n = 2$, $a = 0$, $b = 4$, and orthogonal vectors $(2, 0), (0, 2) \in \mathbb{C}^2$, we have $b^2 - d a = 16 > 0$, yet $n(b^2 - d a) = 32 \not\le 8 = d(b - a)$ and $2 \not\le 8/16 = 1/2$ (`Papers.arxiv_2507_18635.not_modularAB_vanLintSeidel_literal`).
  2. Even with $b^2 - a$ on the right-hand side, the fractional bound requires $0 \le b^2 - d a$ in addition to invertibility (`Papers.arxiv_2507_18635.not_modularAB_vanLintSeidel_div_of_isUnit`).
- **Repair**: Replacing $d(b - a)$ by $d(b^2 - a)$ and requiring `IsStrictlyPositive (b ^ 2 - d • a)` in the fractional bound yields `Papers.arxiv_2507_18635.modularAB_vanLintSeidel_bound`, `Papers.arxiv_2507_18635.modularAB_vanLintSeidel_bound_inv`, and `Papers.arxiv_2507_18635.modularAB_vanLintSeidel_bound_norm_inv`.

### Minor Proof Typographical Note

- In `MODEQU.tex:253` (proof of Theorem 2.6, the noncommutative relative bound for special modular $\gamma$-norm-equiangular lines), the rightmost bound omits a factor of $d$, writing $n^2 \le d \sum_{j,k} \langle \tau_j, \tau_k\rangle \langle \tau_k, \tau_j\rangle \le (n^2 - n)\gamma^2 + n$ instead of $d((n^2 - n)\gamma^2 + n)$. The theorem statement (`MODEQU.tex:241-250`) is unaffected and is proved cleanly in `Papers.arxiv_2507_18635.noncomm_vanLintSeidel_bound` and `Papers.arxiv_2507_18635.noncomm_vanLintSeidel_bound_div`.
