# Second Cohomology Groups and Left-Symmetric Algebraic Structures of the Generalized Loop Heisenberg-Virasoro Algebra

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the preprint `arXiv:2511.10970v1` by Qingyan Ren and Liming Tang, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero custom axioms.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Qingyan Ren and Liming Tang, *"Second cohomology groups and left-symmetric algebraic structures of the generalized loop Heisenberg-Virasoro algebra"*, `arXiv:2511.10970v1` (`renqingyan1105.tex`). Each item cites the compiled source location in `arXiv:2511.10970v1`, provides a compiling counterexample on genuine carriers satisfying the paper's standing assumptions in `Papers/arxiv_2511_10970/`, and points to the amended theorem proved under standard Lean axioms.

---

### 1. Sign in the $\alpha = 0$ Heisenberg Normalization Cochain (Section 2, line 170)

- **Source location**: `renqingyan1105.tex` (`arXiv:2511.10970v1`), Section 2, unnumbered display on lines 168–171 vs. equation `(2.5)` on line 190.
- **Note**: For a $2$-cocycle $\psi$, the normalization linear map $f : \mathcal{L}(\Gamma) \to \mathbb{C}$ is printed for $\alpha = 0$ as $f(H_{0,i}) = -\psi(L_{1,0}, H_{-1,i})$. Because $[L_{1,0}, H_{-1,i}] = -(-1) H_{0,i} = H_{0,i}$, setting $\phi = \psi - \psi_f$ with $\psi_f(x, y) = f([x, y])$ yields
  $$\phi(L_{1,0}, H_{-1,i}) = \psi(L_{1,0}, H_{-1,i}) - f(H_{0,i}) = 2\psi(L_{1,0}, H_{-1,i}),$$
  which is nonzero whenever $\psi(L_{1,0}, H_{-1,i}) \neq 0$, rather than $0$ as stated in equation `(2.5)`.
- **Counterexample**: `Papers.arxiv_2511_10970.printedNormCochain_counterexample` (`SecondCohomology.lean`), on $\Gamma = \mathbb{Z}$ (`intAddSubgroup`, $1 \in \Gamma$) with $\psi = \psi_g$ the $2$-coboundary of $g = H_{0,0}^*$, where $\phi_{\mathrm{printed}}(L_{1,0}, H_{-1,0}) = 2 \neq 0$.
- **Formalized statement**: Setting $f(H_{0,i}) = +\psi(L_{1,0}, H_{-1,i})$ (`normCochain`) preserves the cohomology class of $\psi$ and satisfies all four normalization identities `(2.2)`–`(2.5)` (`secondCohomologyMk_normalizedCocycle`, `isNormalizedTwoCocycle_normalizedCocycle` in `SecondCohomology.lean`). Theorem 1 (`secondCohomologyEquivProd`) holds unchanged.

---

### 2. Witt Left-Symmetric Multiplication Formula and Families in Lemma 12 (Section 3, lines 444–450)

- **Source location**: `renqingyan1105.tex` (`arXiv:2511.10970v1`), Section 3, Lemma 12, lines 444–450 (citing X. Kong, H. Chen, and C. Bai, *Internat. J. Math.* 22(2), 201–222, 2011).
- **Note**:
  1. Under the paper's Witt bracket convention $[L_{m,0}, L_{n,0}] = (m - n)L_{m+n,0}$, the printed formula
     $$L_{m,0} L_{n,0} = \frac{\alpha + n + \alpha\varepsilon m}{1 + \varepsilon(m + n)} L_{m+n,0}$$
     omits the factor $(1 + \varepsilon n)$ in the numerator and writes $+n$ in place of $-n$ (note that equation `(3.4)` later uses the compatible $\alpha_0 = 0$ specialization $\frac{-\beta(1 + \varepsilon\beta)}{1 + \varepsilon(\alpha + \beta)}$). Evaluating commutator compatibility at $(m, n) = (1, 0)$ and $(2, 0)$ forces $(\alpha - 1)\varepsilon = 2$ and $(\alpha - 2)\varepsilon = 2$, hence $\varepsilon = 0$, contradicting `IsAdmissibleEps ε`.
  2. In addition to the repaired non-singular family with $\varepsilon \neq 0$, the graded condition `(3.1)` on $\mathcal{W}$ is also satisfied when $\varepsilon = 0$ ($f(m, n) = \alpha_0 - n$) and by the singular integer-line family $g_{k_0,\beta_0}(m, n) = (k_0 - n) + \beta_0(k_0 - m)(k_0 - n)\delta_{m+n,k_0}$ ($k_0 \in \mathbb{Z}$, $\beta_0 \in \mathbb{C}$) from Theorem 2.3 of Kong, Chen, and Bai (2011); moreover, for $\varepsilon \neq 0$ with $\varepsilon^{-1} \notin \mathbb{Z}$, the half-plane normalization `IsAdmissibleEps ε` holds after identifying $(\alpha_0, \varepsilon)$ with $(-\alpha_0, -\varepsilon)$ via the graded Witt Lie involution $L_{m,0} \mapsto -L_{-m,0}$ (Corollary 2.5 of Kong, Chen, and Bai, 2011).
- **Counterexamples**: `Papers.arxiv_2511_10970.printedWittCoeff_counterexample_zero_two_div_three` (concrete witness at $\alpha = 0, \varepsilon = 2/3$ on $\Gamma = \mathbb{Z}$) and `Papers.arxiv_2511_10970.printedWittCoeff_never_compatible` (universal refutation for all $\alpha \in \mathbb{C}$ and all admissible $\varepsilon$) in `WittLeftSymmetricBase.lean`; `isCompatibleLeftSymmetric_wittRegCoeff_zero` and `isCompatibleLeftSymmetric_wittSingCoeff` for the $\varepsilon = 0$ and singular families.
- **Formalized statement**: `Papers.arxiv_2511_10970.isCompatibleLeftSymmetric_wittGradedMul_iff_classification` (`WittLeftSymmetric.lean`) proves the complete `↔` classification into `wittRegCoeff α₀ ε` ($\forall k \in \mathbb{Z},\, 1 + \varepsilon k \neq 0$) and `wittSingCoeff k₀ β₀`, together with `lieConjMul_wittInvolution_wittRegCoeff` and `isAdmissibleEps_or_neg`.

---

### 3. Printed Fifth Equation of `(3.3)` and Step `(ix)` Eleventh Equation in the First Lemma of Section 3.1 (lines 483, 489–490, and 615–641)

- **Source location**: `renqingyan1105.tex` (`arXiv:2511.10970v1`), Section 3.1, first lemma (lines 476–643, 14th theorem-like environment), line 483 (fifth equation of `(3.3)`) and lines 489–490, 615–641 (eleventh equation of `(3.3)` and proof step `(ix)`).
- **Note**:
  1. Line 483 prints the fifth equation of `(3.3)` as
     $$b(\beta,j,\gamma,k)b(\alpha,i,\beta+\gamma,j+k) - a(\alpha,i,\gamma,k)a(\beta,j,\alpha+\gamma,i+k) = (\alpha - \beta)b(\alpha+\beta,i+j,\gamma,k),$$
     with $a \cdot a$ in the second product rather than $b(\alpha,i,\gamma,k)b(\beta,j,\alpha+\gamma,i+k)$ (which is derived in line 552 of the proof and used on line 669).
  2. In proof step `(ix)` (lines 615–641, copied into `(3.3)` on lines 489–490), expanding $(H_{\alpha,i}H_{\beta,j})H_{\gamma,k} - H_{\alpha,i}(H_{\beta,j}H_{\gamma,k}) = (H_{\beta,j}H_{\alpha,i})H_{\gamma,k} - H_{\beta,j}(H_{\alpha,i}H_{\gamma,k})$ for a commutator-compatible graded product `(3.2)` ($d$ and $e$ symmetric) yields $-d(\beta,j,\gamma,k)c(\alpha,i,\beta+\gamma,j+k) - e(\beta,j,\gamma,k)e(\alpha,i,\beta+\gamma,j+k)$ on the left and $-d(\alpha,i,\gamma,k)c(\beta,j,\alpha+\gamma,i+k) - e(\alpha,i,\gamma,k)e(\beta,j,\alpha+\gamma,i+k)$ on the right; lines 630–631 and 637–638 transpose the signs of the two $d \cdot c$ terms relative to the $e \cdot e$ terms, printing
     $$e(\beta,j,\gamma,k)e(\alpha,i,\beta+\gamma,j+k) + d(\alpha,i,\gamma,k)c(\beta,j,\alpha+\gamma,i+k) = d(\beta,j,\gamma,k)c(\alpha,i,\beta+\gamma,i+k) + e(\alpha,i,\gamma,k)e(\beta,j,\alpha+\gamma,i+k).$$
     (When $1 \in \Gamma$, equations `eq1`–`eq10` of the full system independently force $d(\alpha,i,\gamma,k)c(\beta,j,\alpha+\gamma,i+k) = d(\beta,j,\gamma,k)c(\alpha,i,\beta+\gamma,j+k)$, so under $1 \in \Gamma$ the discrepancy lies specifically in proof step `(ix)`'s equivalence for Heisenberg associator symmetry.)
- **Counterexamples**:
  - `Papers.arxiv_2511_10970.printedSystem33_eq5_counterexample` (`GradedCounterexamples.lean`): on $\Gamma = \mathbb{Z}$ (`intAddSubgroup`, $1 \in \Gamma$), $\varepsilon = 2/3$, the $m_0 = 0$ solution `paperGradedLSA intAddSubgroup (2/3) 0` satisfies `IsCompatibleLeftSymmetric` while violating `PrintedSystem33.eq5_printed` at $(\alpha, i, \beta, j, \gamma, k) = (1, 0, 2, 0, 1, 0)$.
  - `Papers.arxiv_2511_10970.step_ix_printed_eq11_counterexample` (`GradedCounterexamples.lean`): on $\Gamma = \mathbb{Z}$ (`intAddSubgroup`, $1 \in \Gamma$, $\mathcal{W} \le \mathcal{L}(\mathbb{Z})$), a graded product `M = gradedMul a b c d e` satisfies full commutator compatibility `∀ x y, M x y - M y x = ⁅x, y⁆` on $\mathcal{L}(\mathbb{Z})$ and Heisenberg associator symmetry $(H_{\alpha,i}, H_{\beta,j}, H_{\gamma,k}) = (H_{\beta,j}, H_{\alpha,i}, H_{\gamma,k})$ for all weights and loop modes, while violating the printed eleventh equation at $(0, 1, 0, 2, 0, 1)$ (where the left-hand side is $2$ and the right-hand side is $0$). (An auxiliary remark `printedSystem33_eq11_counterexample` in `GradedCounterexamples.lean` also notes that for general $\Gamma \le \mathbb{C}$ outside $1 \in \Gamma$, `IsCompatibleLeftSymmetric` and `PrintedSystem33.eq11` diverge on $\Gamma = \{0\}$.)
- **Formalized statement**: `Papers.arxiv_2511_10970.isCompatibleLeftSymmetric_gradedMul_iff` (`GradedAnsatz.lean`) proves the exact equivalence `IsCompatibleLeftSymmetric (gradedMul a b c d e) ↔ GradedCompatibleSystem a b c d e` for every additive subgroup $\Gamma \le \mathbb{C}$.

---

### 4. Sign and Solution Scope in Theorem 13 ("Theorem 2") and the Second Lemma of Section 3.1 (lines 461–471 and 650–762)

- **Source location**: `renqingyan1105.tex` (`arXiv:2511.10970v1`), Section 3, Theorem 13 (lines 461–471, referred to in line 475's subsection heading as Theorem 2) and Section 3.1, second lemma (lines 650–762, 15th theorem-like environment).
- **Note**:
  1. *Sign in the formula for $c$ (line 654)*: Line 654 prints $c(\alpha,i,\beta,j) = -\beta(1 + \varepsilon\beta)m\delta_{\alpha+\beta,0}$ (line 745 also writes this minus sign when inverting $C(\alpha,i,\beta,j) = -\beta m$ at $\alpha + \beta = 0$, where $-\beta m = \alpha m$ cancels the minus sign), whereas Theorem 13 (line 466) writes the compatible sign $+\beta(1 + \varepsilon\beta)m\delta_{\alpha+\beta,0}$ satisfying $b(\alpha,i,\beta,j) - c(\beta,j,\alpha,i) = -\beta$.
  2. *Loop-mode dependence of $m$ and non-vanishing $(d, e)$ at $m = 0$ (lines 741–759)*:
     - Line 740 derives $\gamma C(\beta,j,-\beta,-j) = -\beta C(-\gamma,-k,\gamma,k)$ under the constraint $i + j + k = 0$, which shows only that $C(-\gamma,i,\gamma,j)/\gamma$ is constant along fixed loop-index sums $i + j = s$; any sequence $m : \mathbb{Z} \to \mathbb{C}$ indexed by $i + j$ yields a valid solution (`heisLeftCoeff ε m`, `heisRightCoeff ε m`).
     - Lines 755 and 758 evaluate the seventh and eighth equations of `(3.3)` at $\alpha = i = 0$ as $-(\beta + \gamma)d(\beta,j,\gamma,k) = -\beta d(\beta,j,\gamma,k)$ and $-(\beta + \gamma)e(\beta,j,\gamma,k) = -\beta e(\beta,j,\gamma,k)$, omitting the second left-hand term $-b(0,0,\gamma,k) = +\gamma$, which cancels $-\gamma$ identically. Consequently, whenever $m \equiv 0$, $d(\alpha,i,\beta,j) = \frac{\kappa}{1 + \varepsilon(\alpha + \beta)}$ and $e(\alpha,i,\beta,j) = \lambda$ satisfy all equations of `(3.3)` for arbitrary constants $\kappa, \lambda \in \mathbb{C}$.
  3. *Additional Virasoro-sector parameters and general-$\Gamma$ denominator guard in Theorem 13 (lines 461–471)*:
     - Theorem 13 restricts the Virasoro-sector coefficient $a$ to the $\alpha_0 = 0, \varepsilon \neq 0$ ansatz `(3.4)`, whereas compatible graded structures on $\mathcal{L}(\Gamma)$ also arise from $\alpha_0 \neq 0$ (`wittRegCoeff α₀ ε` with $b = -\beta, c = d = e = 0$, where $L_{0,0}L_{0,0} = \alpha_0 L_{0,0} \neq 0$), $\varepsilon = 0$, and singular Witt coefficients.
     - When $\Gamma \le \mathbb{C}$ strictly contains $\mathbb{Z}$, the condition $\varepsilon^{-1} \notin \mathbb{Z}$ in `IsAdmissibleEps ε` does not exclude $1 + \varepsilon(\alpha + \beta) = 0$ for $\alpha + \beta \in \Gamma \setminus \mathbb{Z}$ (for instance $\Gamma = \mathbb{Z}[i]$, $\varepsilon = i$, $\mu = i \in \Gamma$); the exact non-vanishing condition for arbitrary $\Gamma \le \mathbb{C}$ is $\forall \mu \in \Gamma,\, 1 + \varepsilon\mu \neq 0$ (which follows automatically from `IsAdmissibleEps ε` when $\Gamma = \mathbb{Z}$).
- **Counterexamples** (`GradedCounterexamples.lean`):
  - `Papers.arxiv_2511_10970.virAnsatz34_printed_c_sign_counterexample`
  - `Papers.arxiv_2511_10970.virAnsatz34_mode_dependent_m_counterexample`
  - `Papers.arxiv_2511_10970.virAnsatz34_nonzero_de_counterexample`
  - `Papers.arxiv_2511_10970.virAnsatz34_alpha0_counterexample`
  - `Papers.arxiv_2511_10970.gaussianInt_admissibleEps_pole_example`
- **Amended statements**:
  - Constructive existence (Theorem 13 / "Theorem 2"): `Papers.arxiv_2511_10970.isCompatibleLeftSymmetric_paperGradedLSA` and `isCompatibleLeftSymmetric_paperGradedLSA_int` (`GradedAnsatz.lean`) prove that `paperGradedLSA` defines a compatible left-symmetric algebra structure on $\mathcal{L}(\Gamma)$ whenever $\forall \mu \in \Gamma,\, 1 + \varepsilon\mu \neq 0$ (and unconditionally under `IsAdmissibleEps ε` on $\Gamma = \mathbb{Z}$).
  - Repaired `↔` classification (second lemma of Section 3.1): `Papers.arxiv_2511_10970.gradedCompatibleSystem_virAnsatz34_iff` and `isCompatibleLeftSymmetric_virAnsatz34_iff` (`LeftSymmetric.lean`) prove that for any nontrivial additive subgroup $\Gamma \le \mathbb{C}$ and any $\varepsilon \in \mathbb{C} \setminus \{0\}$ with $\forall \mu \in \Gamma,\, 1 + \varepsilon\mu \neq 0$, a tuple $(b, c, d, e)$ extends `virAnsatz34 ε` to a graded compatible left-symmetric structure on $\mathcal{L}(\Gamma)$ if and only if there exist $m : \mathbb{Z} \to \mathbb{C}$ and $\kappa, \lambda \in \mathbb{C}$ with $(\forall s,\, m(s) = 0) \lor (\kappa = 0 \land \lambda = 0)$ such that $b = \mathrm{heisLeftCoeff}\,\varepsilon\,m$, $c = \mathrm{heisRightCoeff}\,\varepsilon\,m$, $d = \mathrm{heisVirCoeff}\,\varepsilon\,\kappa$, and $e = \mathrm{heisHeisCoeff}\,\lambda$.

---

### Formalization Notes (Tacit Standing Conventions & Minor Notation)

- **Embedding $\mathbb{Z} \subseteq \Gamma \le \mathbb{C}$**: In Section 1 (lines 129–140), $\Gamma$ acts directly by complex scalars in $[L_{\alpha,i}, L_{\beta,j}] = (\alpha - \beta)L_{\alpha+\beta,i+j}$ and $[L_{\alpha,i}, H_{\beta,j}] = -\beta H_{\alpha+\beta,i+j}$, while Sections 2–3 evaluate generators at integer weights $1, -1, 2$ and consider the Witt subalgebra $\mathcal{W} = \mathrm{span}\{L_{n,0} \mid n \in \mathbb{Z}\} \le \mathcal{L}(\Gamma)$. The formalization models $\Gamma$ as an `AddSubgroup ℂ` and includes the explicit hypothesis `(h1 : (1 : ℂ) ∈ Γ)` (or `∃ γ₀ : Γ, γ₀ ≠ 0` in `gradedCompatibleSystem_virAnsatz34_iff`) where integer weights or nontriviality are used.
- **Shared theorem counter in `renqingyan1105.tex`**: Lines 7–13 declare `\newtheorem{theorem}{Theorem}`, `\newtheorem{lemma}[theorem]{Lemma}`, and `\newtheorem{definition}[theorem]{Definition}` sharing a single `theorem` counter (`1` = Theorem 1, `2–10` = Lemmas 2–10, `11` = Definition 11, `12` = Lemma 12), while line 25 (`\renewcommand{\thelemma}{\arabic{section}.\arabic{lemma}}`) references an undefined `lemma` counter. Consequently, `\begin{theorem}` on line 461 increments `theorem` to `13` (even though line 475's subsection heading writes `Proof of Theorem 2`), and the two `\begin{lemma}` environments in Section 3.1 (lines 476 and 650) are the 14th and 15th theorem-like environments.
- **Typographical notation**: In Lemma 10 (`renqingyan1105.tex` lines 391 and 409), the two-index shorthand $C_{1,i+j}$ is printed with an unbound $+k$ subscript ($C_{1,i+j+k}$ carried over from line 407); `coeffC_eq` (`SecondCohomology.lean`) states the intended formula in terms of `diagC φ (intMem h1 1) 0 (i + j)`. In Theorem 13 (`renqingyan1105.tex` line 462), "satisfying the relation `(3.3)`" refers to the graded multiplication ansatz `(3.2)` introduced immediately before on lines 453–458.

## Source & Attribution

- **Title**: *Second cohomology groups and left-symmetric algebraic structures of the generalized loop Heisenberg-Virasoro algebra*
- **Author(s)**: Qingyan Ren, Liming Tang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2511.10970 (`arXiv:2511.10970v1`); arXiv math.RA (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, lemma, and theorem of `arXiv:2511.10970v1` (`renqingyan1105.tex`) is formalized under standard Lean axioms inside `namespace Papers.arxiv_2511_10970`:

1. **Generalized loop Heisenberg-Virasoro algebra $\mathcal{L}(\Gamma)$ (Section 1)**:
   For any additive subgroup $\Gamma \le \mathbb{C}$, `GenLoopHeisenbergVirasoro Γ` realizes $\mathcal{L}(\Gamma)$ on finitely supported $\mathbb{C}$-linear combinations of the canonical basis $\{L_{\alpha,i}, H_{\beta,j} \mid \alpha, \beta \in \Gamma,\, i, j \in \mathbb{Z}\}$ (`virGen`, `heisGen`, `canonicalBasis`), equipped with `LieRing` and `LieAlgebra ℂ` instances, the loop-Virasoro and Witt subalgebras (`loopVirasoroSubalgebra`, `genWittSubalgebra`, `wittSubalgebra`), the semisimple $\mathrm{ad}(L_{0,0})$ weight spaces $\mathcal{L}(\Gamma)_\mu$ and internal direct-sum grading $\mathcal{L}(\Gamma) = \bigoplus_{\mu \in \Gamma} \mathcal{L}(\Gamma)_\mu$ (`weightSpace`, `weightSpace_eq_span`, `weightSpace_isInternal`), homogeneous derivations (`derivationOfDegree`), and the admissible deformation parameter predicate `IsAdmissibleEps`.

2. **Second Chevalley-Eilenberg cohomology $H^2(\mathcal{L}(\Gamma), \mathbb{C})$ (Section 2, Theorem 1 & Lemmas 2–10)**:
   Built directly on Mathlib's Chevalley-Eilenberg cochain complex with trivial coefficients `TrivialLieModule ℂ (GenLoopHeisenbergVirasoro Γ) ℂ`, `SecondCohomology.lean` establishes the repaired coboundary normalization (`normCochain`, `isNormalizedTwoCocycle_normalizedCocycle`), all nine sector reduction lemmas (Lemmas 2–10: `diagA_add_swap` through `coeffC_eq`), the basic $2$-cocycles $\phi_{k,1}, \phi_{k,2}, \phi_{k,3}$ (`virTwoCocycle`, `mixedTwoCocycle`, `heisTwoCocycle`), the locally-finite direct-product synthesis (`prodToTwoCocycle`, `prodToTwoCocycle_apply_eq_finsum`), and the $\mathbb{C}$-linear isomorphism of Theorem 1 (`secondCohomologyEquivProd`):
   $$H^2(\mathcal{L}(\Gamma), \mathbb{C}) \simeq_{\mathbb{C}} \prod_{(k, x) \in \mathbb{Z} \times \{1, 2, 3\}} \mathbb{C}$$
   for every additive subgroup $\Gamma \le \mathbb{C}$ with $1 \in \Gamma$.

3. **Compatible graded left-symmetric structures on the Witt subalgebra $\mathcal{W}$ (Section 3, Definition 11 & Lemma 12)**:
   `WittLeftSymmetricBase.lean` and `WittLeftSymmetric.lean` connect `IsCompatibleLeftSymmetric` to Mathlib's `LeftPreLieAlgebra` and `LieAdmissibleAlgebra` via `LinearMap.BilinAlg`, formalize the natural grading condition `(3.1)` on `wittSubalgebra Γ h1` (`wittGradedMul`), show that the printed formula in Lemma 12 is never commutator-compatible for admissible $\varepsilon$ (`printedWittCoeff_never_compatible`), and prove the complete Kong–Chen–Bai `↔` classification (`isCompatibleLeftSymmetric_wittGradedMul_iff_classification`) into the regular two-parameter family `wittRegCoeff α₀ ε` ($\forall k \in \mathbb{Z},\, 1 + \varepsilon k \neq 0$) and the singular integer-line family `wittSingCoeff k₀ β₀`, together with normalization under the graded Witt Lie involution `wittInvolution` (`isAdmissibleEps_or_neg`).

4. **Compatible graded left-symmetric structures on $\mathcal{L}(\Gamma)$ (Section 3, Theorem 13 — referred to in line 475's heading as Theorem 2 — and the two lemmas of Section 3.1)**:
   `GradedAnsatz.lean`, `LeftSymmetric.lean`, and `GradedCounterexamples.lean` formalize the graded ansatz `(3.2)` (`gradedMul`), prove the exact 12-equation characterization of compatibility and left-symmetry (`isCompatibleLeftSymmetric_gradedMul_iff`, repairing the first lemma of Section 3.1, lines 476–643, 14th theorem-like environment), constructively verify that the paper's graded multiplication `paperGradedLSA` defines a genuine compatible left-symmetric algebra whenever $\forall \mu \in \Gamma,\, 1 + \varepsilon\mu \neq 0$ (`isCompatibleLeftSymmetric_paperGradedLSA`, and unconditionally under `IsAdmissibleEps ε` on $\Gamma = \mathbb{Z}$ via `isCompatibleLeftSymmetric_paperGradedLSA_int`), and prove the sharp repaired classification of all graded extensions of the Virasoro ansatz `(3.4)` (`virAnsatz34 ε`) into the unified `(m, κ, λ)` family (`gradedCompatibleSystem_virAnsatz34_iff`, `isCompatibleLeftSymmetric_virAnsatz34_iff`, repairing the second lemma of Section 3.1, lines 650–762, 15th theorem-like environment).

Several typographical and scope discrepancies in `arXiv:2511.10970v1` were identified during formalization; see `## Formalization Notes` for details, compiling counterexamples, and amended statements.

## Section-to-Module Mapping

| Paper Section (`renqingyan1105.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1: Preliminaries (lines 121–141) | `Papers/arxiv_2511_10970/Defs.lean` | `IsAdmissibleEps`, `GenLoopHeisenbergVirasoro`, `canonicalBasis`, `loopVirasoroSubalgebra`, `genWittSubalgebra`, `wittSubalgebra`, `weightSpace`, `weightSpace_isInternal`, `derivationOfDegree`, `IsCompatibleLeftSymmetric` |
| Section 2: Second cohomology groups on $\mathcal{L}(\Gamma)$ (lines 142–422; Theorem 1, Lemmas 2–10) | `Papers/arxiv_2511_10970/SecondCohomology.lean` | `paperCoboundary`, `normCochain`, `isNormalizedTwoCocycle_normalizedCocycle`, `diagA_add_swap`–`coeffC_eq`, `virTwoCocycle`, `mixedTwoCocycle`, `heisTwoCocycle`, `prodToTwoCocycle`, `secondCohomologyEquivProd` |
| Section 3: Witt left-symmetric structures (lines 424–451; Definition 11, Lemma 12) | `Papers/arxiv_2511_10970/WittLeftSymmetricBase.lean`, `Papers/arxiv_2511_10970/WittLeftSymmetric.lean` | `IsCompatibleLeftSymmetric.subAdjacentLieEquiv`, `wittGradedMul`, `printedWittCoeff_never_compatible`, `wittRegCoeff`, `wittSingCoeff`, `isCompatibleLeftSymmetric_wittGradedMul_iff_classification`, `wittInvolution` |
| Section 3: Graded left-symmetric structures on $\mathcal{L}(\Gamma)$ (lines 452–762; Theorem 13 / "Theorem 2", and the two lemmas of Section 3.1 on lines 476–643 and 650–762) | `Papers/arxiv_2511_10970/GradedAnsatz.lean`, `Papers/arxiv_2511_10970/LeftSymmetric.lean`, `Papers/arxiv_2511_10970/GradedCounterexamples.lean` | `gradedMul`, `GradedCompatibleSystem`, `isCompatibleLeftSymmetric_gradedMul_iff`, `virAnsatz34`, `paperGradedLSA`, `isCompatibleLeftSymmetric_paperGradedLSA`, `gradedCompatibleSystem_virAnsatz34_iff`, `isCompatibleLeftSymmetric_virAnsatz34_iff` |
| Paper umbrella | `Papers/arxiv_2511_10970.lean` | Public re-export of all modules |
