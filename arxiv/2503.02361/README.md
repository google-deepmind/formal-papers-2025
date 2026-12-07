# Formalization of Masoudi & Salkuyeh (`arXiv:2503.02361v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the Positive semidefinite / Positive semidefinite Splitting (PPS)
iteration method and its convergence, shift-selection, splitting, and block-preconditioner
theory, formalized directly against `NMTA0134.tex` (`arXiv:2503.02361v2`).

## Formalization Notes

The notes below record three mathematical statement discrepancies identified while formalizing
`NMTA0134.tex` (`arXiv:2503.02361v2`, CC0 1.0). Every item is backed by a compiling Lean
counterexample on genuine matrices satisfying all assumptions of the source and a sharp amended
theorem proved under standard Lean axioms. (For completeness, `ConvergenceBounds.lean`,
`Convergence.lean`, and `ExamplesAndErrata.lean` also retain `test1_*`/`erratum1_*` and
`rem39_similarity_counterexample`/`erratum2_*` witnesses from an earlier preprint draft, where
Example `test1` was later omitted and Remark 3.2 in `NMTA0134.tex` already states spectrum equality
rather than similarity.)

---

### 1. Saddle-point splittings (21)–(22): invocation of Remark 3.2(iv)

- **Source location**: `NMTA0134.tex` (`arXiv:2503.02361v2`), Section 3, Equations (20)–(22)
  and Remark 3.2(iv).
- **Note**: For the PD saddle-point matrix $\mathcal{A} =
  \begin{bmatrix} A & B^* \\ -B & C \end{bmatrix}$ ($A$ and $C$ both PD), the discussion after
  Equations (21)–(22) invokes condition `(iv)` of Remark 3.2
  ($\mathrm{null}(\mathcal{P}_1) \cup \mathrm{null}(\mathcal{P}_2 + \mathcal{P}_2^*) =
  \mathbb{C}^{n+m}$ or $\mathrm{null}(\mathcal{P}_2) \cup \mathrm{null}(\mathcal{P}_1 +
  \mathcal{P}_1^*) = \mathbb{C}^{n+m}$) to conclude convergence for (21) and (22). When both
  block dimensions $n, m \ge 1$ are positive, $\mathrm{null}(\mathcal{P}_1) = \mathbb{C}^n \times
  \{0\}$ and $\mathrm{null}(\mathcal{P}_2 + \mathcal{P}_2^*) = \{0\} \times \mathbb{C}^m$ are
  proper subspaces whose union never equals $\mathbb{C}^{n+m}$ (e.g., vectors with nonzero entries
  in both blocks belong to neither kernel).
- **Lean counterexample**: `saddlePoint_eqqA_not_rem39_iv` (`Convergence.lean`, for all nonempty
  index types `ι₁`, `ι₂` and any PD `spMatrix A B C`) and `erratum3_saddlePoint_counterexample`
  (`ExamplesAndErrata.lean`, explicit `Fin 1 ⊕ Fin 1` witness with $A = B = C = 1$ and $v = [1, 1]$).
- **Amended statements**: Unconditional convergence $\rho(\Gamma_{\mathrm{PPS}}) < 1$ holds for
  both (21) and (22) by swapping $(\mathcal{P}_1, \mathcal{P}_2)$ via Remark 3.2
  (`spectralRadius_ppsIterMatrix_swap`) and applying Theorem 3.3 part `(1)` to the resulting
  second factor, since $\mathrm{null}(\mathcal{P}_1 + \mathcal{P}_1^*) = \mathrm{null}(\mathcal{P}_1)$
  for (21) and (22): `saddlePoint_eqqA_convergent`, `saddlePoint_eqqB_convergent`
  (`Convergence.lean`), and `erratum3_eqqA_repair` (`ExamplesAndErrata.lean`).

---

### 2. Non-convergent positive semidefinite example: sign of $\Gamma_{\mathrm{PPS}}$

- **Source location**: `NMTA0134.tex` (`arXiv:2503.02361v2`), Section 3 (immediately following
  Equation (22)).
- **Note**: For $\mathcal{A} = \left[\begin{smallmatrix} 0 & -1 \\ 1 & 0 \end{smallmatrix}\right]$
  with splitting $\mathcal{P}_1 = \mathcal{A}$, $\mathcal{P}_2 = 0$, and $\Sigma = \mathcal{I}$,
  the text states $\Gamma_{\mathrm{PPS}} = \mathcal{A}$. Since $\mathcal{A}^2 = -I$, direct
  evaluation gives $\Gamma_{\mathrm{PPS}} = (I + \mathcal{A})^{-1}(I - \mathcal{A}) =
  \frac{1}{2}(I - \mathcal{A})^2 = -\mathcal{A} \neq \mathcal{A}$ (the spectrum $\{i, -i\}$,
  spectral radius $1$, and non-convergence remain unchanged).
- **Lean counterexample**: `nonconvergentPsd_props` (`Convergence.lean`) and
  `erratum4_nonconvergentPsd_counterexample` (`ExamplesAndErrata.lean`), verifying
  `ppsIterMatrix 1 nonconvergentPsdA 0 = -nonconvergentPsdA` and `≠ nonconvergentPsdA`.
- **Formalized statement**: `nonconvergentPsd_props` verifies the exact iteration matrix
  $-\mathcal{A}$, its spectrum $\{i, -i\}$, $\rho(\Gamma_{\mathrm{PPS}}) = 1$, and non-convergence
  of the iteration from $u_0 = [1, 0]^T$.

---

### 3. Example 6.3: regularization parameter exponent in the saddle-point block system

- **Source location**: `NMTA0134.tex` (`arXiv:2503.02361v2`), Section 6, Example 6.3, Equation
  (39).
- **Note**: The Tikhonov image-restoration objective (39) minimizes
  $\|K X - F\|_F^2 + \mu \|G X\|_F^2$ ($\mu > 0$), whose first-order optimality (normal) equation
  is $(K^* K + \mu G^* G) X = K^* F$. However, the displayed saddle-point matrix below (39)
  prints $\mu^2 I_q \otimes (G^* G)$ in its $(2,2)$ block, which instead enforces
  $(K^* K + \mu^2 G^* G) X = K^* F$. When $\mu \neq 1$ and $G^* G \neq 0$, the saddle-point
  system with $\mu^2$ selects a strictly suboptimal matrix for (39). (The prose after (39) also
  writes $D$ where $G$ is intended.)
- **Lean counterexample**: `erratum5_test6_mu_sq_counterexample` (`ExamplesAndErrata.lean`),
  demonstrating for $K = G = I_2$, $F = [1; 1]$, and $\mu = 1/2$ that the $\mu^2$ saddle-point
  system selects $X_{\mathrm{sq}} = (1 + \mu^2)^{-1} F$ with strictly larger objective
  ($18/25 > 2/3$) than $X_* = (1 + \mu)^{-1} F$.
- **Formalized statement**: `rest_saddlePoint_iff_normalEq` and
  `rest_saddlePoint_iff_isMinOn_restObjective` (`ExamplesAndErrata.lean`) prove the exact
  equivalence between the saddle-point system with $(2,2)$ block $\mu I_q \otimes (G^* G)$ and
  global minimization of `restObjective K G F μ` (Equation (39)) for all $\mu > 0$.

## Source & Attribution

- **Title**: *Positive semidefinite and positive semidefinite splitting iteration methods for solving nonsingular positive semidefinite systems* (published title: *Positive semidefinite/positive semidefinite splitting iteration methods for solving nonsingular non-Hermitian positive semidefinite systems*)
- **Author(s)**: Mohsen Masoudi, Davod Khojasteh Salkuyeh
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2503.02361 (`arXiv:2503.02361v2`); DOI: https://doi.org/10.4208/nmtma.OA-2025-0134; Numerical Mathematics: Theory, Methods and Applications, Vol. 19, No. 3, 2026, pp. 815-838
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate constructions, theorems, corollaries, algorithms, and algebraic
examples from `NMTA0134.tex` (`arXiv:2503.02361v2`) are proved inside namespace
`Papers.arxiv_2503_02361` under **standard Lean axioms** (`propext`, `Classical.choice`, and
`Quot.sound`), with zero `sorry`s and no extra axioms.

Every result is stated directly on canonical shared carriers from `Mathlib`, `TauCeti`, and
`PaperLib` (`CFC.sqrt`, `Matrix.eigenvectors`, `Matrix.vec`, `Matrix.vecLinearEquiv`,
`Matrix.IsAccretive`, `Matrix.IsStrictlyAccretive`, `Matrix.accretiveCayley`,
`Matrix.IsMatrixSplitting`, `Matrix.splittingStep`, `Matrix.diagPart`, `Matrix.strictLowerNegPart`,
`Matrix.strictUpperNegPart`, `Matrix.nnz`, `Matrix.toeplitz`, `Matrix.IsToeplitz`,
`Matrix.symTridiag`, `Matrix.dirichletLaplacian1D`, and
`NumericalAnalysis.dirichletLaplacian2DMatrix`).

**Out of formal scope (empirical evaluations):** Numerical floating-point experiments reported in
Tables 1–4 (MATLAB FGMRES(30)/CG/GMRES timings, iteration counts, and condition numbers), the
IFISS finite-element assembly of Example 6.2, and the `cameraman` image SNR/PSNR measurements in
Example 6.3 are empirical computations outside the formal theorem scope; the structural,
positivity, splitting, sparsity, and variational equivalence theorems underlying Examples 6.1, 6.2,
and 6.3 are all proved formally.

## Module Architecture

| File | Source sections & items (`NMTA0134.tex`) | Core formal contents |
|:--- |:--- |:--- |
| [`Method.lean`](Papers/arxiv_2503_02361/Method.lean) | Sec. 1–2 (Eqs. (2)–(10)), Sec. 3 (normalized similarity) | `IsPPSplitting`, `ppsHalfStep`, `ppsStep`, `ppsIterMatrix`, `tildeMat` (via `CFC.sqrt`), `ppsM`, `ppsN`, `ppsPrecond`, global convergence equivalence, and PHSS/EPSS/SS/HSS/PSS/NSS/GHSS specializations |
| [`ConvergenceBounds.lean`](Papers/arxiv_2503_02361/ConvergenceBounds.lean) | Sec. 3 (Eq. (11), Remark 3.1, Theorem 3.1, Eqs. (12)–(16), Lemma 3.1) | `ppsCayleyNorm`, all 4 parts of Remark 3.1, `ppsM1`, `ppsM2`, eigenvalue/spectral-radius bounds on `Matrix.eigenvectors`, skew-Hermitian/normal specializations, and Example `test1` from an earlier preprint draft |
| [`Convergence.lean`](Papers/arxiv_2503_02361/Convergence.lean) | Sec. 2 (i)–(vi), Sec. 3 (Theorem 3.2, `1 - min` formula, Corollaries 3.1–3.2, Theorem 3.3, Corollary 3.3, Remark 3.2, Comments (1)–(3), Eqs. (20)–(23)) | `ppsR1`, `ppsR2`, `sSup` and `1 - sInf` spectral-radius formulas, iff convergence criterion, `ppsK` and eigenvector commuting bounds, kernel-inclusion criteria, swap spectrum/similarity analysis, saddle-point splittings, non-convergent PSD witness, and damped PPS convergence |
| [`ChoicesAndPreconditioners.lean`](Papers/arxiv_2503_02361/ChoicesAndPreconditioners.lean) | Sec. 4–5, Sec. 6 (Eq. (28), splittings (1)–(4), `SPPS1`/`SPPS2`, Algorithms 6.1–6.2) | Ideal shift $\Sigma = \mathcal{P}_1$ (`ppsStep_self_left`), Eqs. (24)–(26) (`phiOptAlpha`, `optAlphaStar`), splitting choices (i)–(ii) and skew-shift reduction, triangular/block splittings, Schur inverses, algorithm equivalences, and approximate shifts |
| [`ExamplesAndErrata.lean`](Papers/arxiv_2503_02361/ExamplesAndErrata.lean) | Sec. 6 (Examples 6.1–6.3, Eq. (39), Table 1), plus formalization notes witnesses/repairs | Real block equivalence & PD for Example 6.1 (on `dirichletLaplacian2DMatrix`), SPPS1/SPPS2 splittings for Example 6.2, Toeplitz blur, Frobenius variational equivalence (on `Matrix.vec`/`vecLinearEquiv`) & `nnz(A) < nnz(D)` for Example 6.3, and compiling counterexamples/repairs |

## Verification

Verified on Lean `v4.36.0` via:
```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2503_02361.Method Papers.arxiv_2503_02361.ConvergenceBounds Papers.arxiv_2503_02361.Convergence Papers.arxiv_2503_02361.ChoicesAndPreconditioners Papers.arxiv_2503_02361.ExamplesAndErrata
lake exe axioms --module Papers.arxiv_2503_02361.ExamplesAndErrata
```
