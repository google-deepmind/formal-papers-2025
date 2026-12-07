# Formalization of `arXiv:2504.02583v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all definitions, lemmas, propositions, theorems, corollaries, and proofs
from Bing Li and Bo Wang, *"Ramírez's problems and fibers on well approximable set of systems of
affine forms"* (`arXiv:2504.02583v1`).

## Formalization Notes

All main theorems and corollaries of Bing Li and Bo Wang, *"Ramírez's problems and fibers on well
approximable set of systems of affine forms"* (`arXiv:2504.02583v1`), hold verbatim as stated
(up to one minor typographical dimension slip in Corollary 1.17). One intermediate set identity
inside the proof of Theorem 1.9 omits negative integer multipliers and requires a two-sided orbit
correction. Both points are documented below.

### 1. One-sided vs. two-sided orbit subtraction in the proof of Theorem 1.9

- **Source location**: `main.tex`, Section 4.2, proof of Theorem 1.9, lines 1042–1045
  (`arXiv:2504.02583v1`).
- **Source statement**: After recalling the auxiliary set
  $\Gamma_\alpha(1, 1) = \{\gamma \in [0, 1) : S_1(\alpha, \gamma) < +\infty\}$, the proof writes
  $S_1(\alpha, \gamma) = \sum_{Q=1}^{+\infty} \min_{1 \le q \le Q} \langle q\alpha - \gamma \rangle$
  and invokes Corollary 2.3 to conclude
  $$\Omega_\alpha(1, 1) = \Gamma_\alpha(1, 1) \setminus \bigcup_{q \in \mathbb{N}} \bigcup_{p \in \mathbb{Z}} \{q\alpha + p\}.$$
- **Note**: In Section 1.1 (`main.tex` line 82) and Section 2 (`main.tex` line 367),
  $W_{m,n}(\psi)$, $\Omega(m, n)$, and $S_l(A, \bm{\gamma})$ are defined over all nonzero integer
  vectors $\bm{q} \in \mathbb{Z}^n$, which for $m = n = 1$ means two-sided $q \in \mathbb{Z}$ with
  $l \le |q| \le Q$. Subtracting only the positive-integer orbit $q \in \mathbb{N}$ leaves negative
  resonant shifts inside the right-hand side.
- **Counterexample**: For every irrational $\alpha \in [0, 1)$, take $\gamma = 1 - \alpha \in [0, 1)$.
  At $q = -1$, $|q| = 1 \le Q$ and $\langle (-1)\alpha - (1 - \alpha) \rangle = \langle -1 \rangle = 0$,
  so $S_1(\alpha, \gamma) = 0 < +\infty$ and $\gamma \in \Gamma_\alpha(1, 1)$. Because $\alpha$ is
  irrational, $1 - \alpha \neq q\alpha + p$ for all $q \in \mathbb{N}$ and $p \in \mathbb{Z}$.
  However, $S_2(\alpha, \gamma) = +\infty$, so $\gamma \notin \Omega_\alpha(1, 1)$.
  - Formalized counterexamples (proved under standard Lean axioms):
    `Papers.arxiv_2504_02583.not_vec1Equiv_image_omegaVec_eq_gammaVecOne_diff_nat` (for every
    irrational $\alpha \in [0, 1)$) and
    `Papers.arxiv_2504_02583.exists_counterexample_one_sided_orbit_diff` (explicitly at
    $\alpha = \sqrt{2} - 1$) in `Papers/arxiv_2504_02583/HausdorffFibers.lean`.
- **Adjusted formulation and impact**: Replacing $q \in \mathbb{N}$ by $q \in \mathbb{Z} \setminus \{0\}$
  gives the exact identity
  $$\Omega_\alpha(1, 1) = \Gamma_\alpha(1, 1) \setminus \{\gamma : \exists q \in \mathbb{Z} \setminus \{0\},\; \langle q\alpha - \gamma \rangle = 0\},$$
  proved in `Papers.arxiv_2504_02583.vec1Equiv_image_omegaVec_eq_gammaVecOne_diff`. Because the
  full two-sided orbit remains countable (Hausdorff dimension $0$),
  $\dim_{\mathrm{H}}(\Omega_\alpha(1, 1)) = \dim_{\mathrm{H}}(\Gamma_\alpha(1, 1))$ still holds
  (`Papers.arxiv_2504_02583.dimH_omegaVec_one_eq_dimH_gammaVecOne`). Correspondingly, in Equation
  (4.9) (`main.tex` line 1048), Lemma 2.5 directly gives
  $\Gamma_\alpha(1, 1) \subseteq \mathcal{U}_1^{\pm}[\alpha]$ (two-sided $1 \le |q| \le Q$;
  `Papers.arxiv_2504_02583.gammaVecOne_subset_twoSidedUniformInhomApproxSet_one`), and the
  two-sided covering upper bounds
  `DiophantineApproximation.dimH_twoSidedUniformInhomApproxSet_one_le` and
  `Papers.arxiv_2504_02583.dimH_twoSidedUniformInhomApproxSet_one_le_inv_add_one` recover
  Theorem 1.9(i)–(ii) verbatim (`Papers.arxiv_2504_02583.dimH_omegaVec_one_le`,
  `Papers.arxiv_2504_02583.dimH_omegaVec_one_eq`).

### 2. Domain-dimension typo in Corollary 1.17

- **Source location**: `main.tex`, Section 1.4, Corollary 1.17, line 326 (`arXiv:2504.02583v1`).
- **Source statement**: Corollary 1.17 writes "For any $(A, \bm{\gamma}) \in [0, 1)^{m \times n} \times [0, 1)^n$, we have $\mathcal{C}(A, \bm{\gamma}) \neq \emptyset \Leftrightarrow (A, \bm{\gamma}) \notin \mathbf{Bad}(m, n)$."
- **Adjustment**: Writing $[0, 1)^n$ for the shift vector $\bm{\gamma}$ is a typographical slip
  for $[0, 1)^m$: the residual $A\bm{q} - \bm{\gamma}$ requires $\bm{\gamma} \in [0, 1)^m$, as in
  Equation (1.1), Theorem 1.14, and Theorem 1.19. Accordingly,
  `Papers.arxiv_2504_02583.nonempty_approxFunSet_iff_notMem_badlyApproxAffine`
  (`Papers/arxiv_2504_02583/DualTopology.lean`) takes `hγ : γ ∈ unitCubeVec m`.

## Axioms

All results in this formalization are verified with zero `sorry`s and zero custom paper-local
axioms. Almost every theorem, lemma, corollary, and remark is proved strictly under the standard
Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`), including Theorems 1.3, 1.5(ii),
1.9(i), 1.14, and 1.19; Corollaries 1.6, 1.15, 1.17, and 1.21; Lemmas 2.1, 2.2, 2.4, 2.5, and
3.1; Corollary 2.3; Remarks 1.8, 1.12, and 1.22; the upper bound of Theorem 1.9(ii); and the
two-sided orbit counterexample and repair.

Two external peer-reviewed Hausdorff dimension theorems from the Diophantine approximation
literature are imported as `@[megatheorem]` pillars from
`PaperLib.NumberTheory.DiophantineApproximation.Inhomogeneous.Pillars`:

1. **`PaperLib.DiophantineApproximation.dfsu_dimH_singular_and_verySingular`**
   (T. Das, L. Fishman, D. Simmons, and M. Urbański, *A variational principle in the parametric
   geometry of numbers*, Adv. Math. **437** (2024), Paper No. 109435, Theorems 3.1 and 3.4; used
   via its `@[megatheorem_corollary]` projections `dfsu_dimH_inhomSingularMat_one` and
   `dfsu_dimH_verySingularMat`).
   - **Used by**: Theorem 1.5(i) (`Papers.arxiv_2504_02583.dimH_omegaMat_zero`) only.
2. **`PaperLib.DiophantineApproximation.kim_liao_dimH_uniformInhomApproxSet`**
   (D. H. Kim and L. Liao, *Dirichlet uniformly well-approximated numbers*, Int. Math. Res. Not.
   IMRN **2019** (2019), no. 24, 7691–7732, Theorem 1).
   - **Used by**: Lemma 4.3 (`Papers.arxiv_2504_02583.dimH_uniformInhomApproxSet_of_superexponential`),
     the lower bound of Theorem 1.9(ii) (`Papers.arxiv_2504_02583.dimH_omegaVec_one_eq`), and
     Remark 1.10 (`Papers.arxiv_2504_02583.dimH_nonempty_omegaMat_one_ge_half`).

The exact kernel axiom footprint is recorded in `formalization.yaml` under `status.axioms`.

## Source & Attribution

- **Title**: *Ramírez's problems and fibers on well approximable set of systems of affine forms*
- **Author(s)**: Bing Li, Bo Wang
- **Copyright**: Copyright © 2025 Bing Li, Bo Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.02583 (`arXiv:2504.02583v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, corollaries, and main theorems of `arXiv:2504.02583v1` (using the
compiled shared-counter numbering of `main.tex`: Theorems 1.3, 1.5, 1.9, 1.14, and 1.19;
Corollaries 1.6, 1.15, 1.17, and 1.21; Lemmas 2.1, 2.2, 2.4, 2.5, 3.1, and 4.3; Corollary 2.3;
and Remarks 1.8, 1.10, 1.12, and 1.22) are formalized inside `namespace Papers.arxiv_2504_02583`
on shared carriers in `Mathlib`, `TauCeti`, and
`PaperLib.NumberTheory.DiophantineApproximation.Inhomogeneous.*`:

- Section 2 (Lemmas 2.1, 2.2, 2.4, 2.5; Corollary 2.3) and Section 3 (Lemma 3.1; Theorem
  1.3(i)–(iii)), including self-contained proofs in `PaperLib` of Kurzweil's reverse lemma
  (Kurzweil 1955, Lemma 12) and the Lebesgue nullity of inhomogeneously $1$-singular matrices.
- Section 4: Theorem 1.5(i) (`dimH_omegaMat_zero`, applying Das–Fishman–Simmons–Urbański 2024,
  Theorems 3.1 and 3.4); Theorem 1.5(ii), Corollary 1.6, and Remark 1.8 ($2/9$ column-fiber lower
  bound, proved from a self-contained proof in `PaperLib` of Schleischitz's Hausdorff dimension
  lower bound for inhomogeneously singular vectors and matrices); and Theorem 1.9(i)–(ii) (with a
  two-sided nested-ball covering upper bound and the Kim–Liao 2019 Theorem 1 lower bound in Lemma
  4.3 `dimH_uniformInhomApproxSet_of_superexponential` and `dimH_omegaVec_one_eq`), Remark 1.12
  (Liouville zero-dimension remark), Remark 1.10 ($1/2$ lower bound
  `dimH_nonempty_omegaMat_one_ge_half`), and superexponential irrationals of prescribed exponent
  $r > 1$.
- Section 5 (Theorem 1.14; Corollary 1.15) and Section 6 (complete Baire space
  $(\mathcal{C}_{m,n}, d)$, Corollary 1.17, Theorem 1.19(i)–(ii), Corollary 1.21, and Remark 1.22).

Motivating background literature statements in Section 1 not used in the paper's proofs
(Theorem 1.1 Inhomogeneous Khintchine–Groshev, Theorem 1.2 Kurzweil 1955 Theorem 5, Ramírez's
rational-parameter Proposition A.2, the Hausdorff dimension of badly approximable sets from
Bugeaud–Harrap–Kristensen–Velani and Einsiedler–Tseng, and the Marstrand slicing remark on
$\dim_{\mathrm{H}}(\Omega(m, n))$) lie outside the paper's theorem/proof chain (with the
convergent half of Theorem 1.1 and Kurzweil's Lemma 12 proved in `PaperLib`). Similarly, external
Lemma 2.13 (Kim–Kim 2022, Theorem 1.4, cited only to deduce Lebesgue nullity of
$\mathbf{Sing}_{m,n}^{\bm{\gamma}}(1)$ for $\bm{\gamma} \neq \bm{0}$) is bypassed via a
self-contained Lebesgue-nullity proof (`DiophantineApproximation.volume_inhomSingularMat_one_eq_zero`)
in `PaperLib/NumberTheory/DiophantineApproximation/Inhomogeneous/ConvergentMeasure.lean`.

## Result Map

| Source result (`arXiv:2504.02583v1`) | Lean declaration (`Papers.arxiv_2504_02583.*`) | Module | Axioms |
|:--- |:--- |:--- |:--- |
| Sec. 1.1: $\Omega(m,n)$, $\Lambda(m,n)$, fibers | `omegaPairs`, `omegaMat`, `omegaVec`, `lambdaPairs`, `lambdaMat`, `lambdaVec` | `Defs.lean` | Standard Lean axioms |
| Sec. 1.4, Eq. (1.1): $(\mathcal{C}_{m,n}, d)$, $\mathcal{C}(A, \bm{\gamma})$ | `ConvergentApproxFun`, `instCompleteSpace`, `baireSpace_convergentApproxFun`, `approxFunSet` | `Defs.lean` | Standard Lean axioms |
| Sec. 2: $S_l(A, \bm{\gamma})$ | `intVecShellIcc`, `shellMinDist`, `shellMinSeries` | `Defs.lean` | Standard Lean axioms |
| Lemma 2.1 | `mem_omegaPairs_iff_forall_shellMinSeries_lt_top` | `Preliminaries.lean` | Standard Lean axioms |
| Lemma 2.2 | `shellMinSeries_lt_top_iff_of_pos`, `shellMinSeries_lt_top_or_eq_top` | `Preliminaries.lean` | Standard Lean axioms |
| Corollary 2.3 | `mem_omegaPairs_iff_shellMinSeries_one_lt_top` | `Preliminaries.lean` | Standard Lean axioms |
| Lemma 2.4 | `exists_pos_forall_lt_rpow_le_intVecSupNorm`, `exists_pos_forall_rpow_le_sInf_intVecSupNorm` | `Preliminaries.lean` | Standard Lean axioms |
| Lemma 2.5 | `tendsto_pow_mul_eq_zero_of_summable`, `tendsto_pow_mul_eq_zero_of_summable_pnat` | `Preliminaries.lean` | Standard Lean axioms |
| Lemma 3.1 | `omegaMat_subset_inhomSingularMat_one` | `KurzweilFibers.lean` | Standard Lean axioms |
| Theorem 1.3 | `mem_badlyApproxMat_zero_iff_omegaVec_eq_empty`, `iUnion_omegaMat_eq_diff_badlyApproxMat`, `volume_omegaMat_eq_zero`, `volume_omegaVec_eq_zero`, `theorem_kurzweil_fibers` | `KurzweilFibers.lean` | Standard Lean axioms |
| Theorem 1.5(i) | `dimH_omegaMat_zero` | `HausdorffSingular.lean` | Standard Lean axioms + DFSU (2024) |
| Theorem 1.5(ii) | `dimH_omegaMat_ge` | `HausdorffSingular.lean` | Standard Lean axioms |
| Corollary 1.6 | `nonempty_omegaMat` | `HausdorffSingular.lean` | Standard Lean axioms |
| Remark 1.8 (`main.tex` L215–218) | `dimH_omegaMat_col_ge_two_ninths` | `HausdorffSingular.lean` | Standard Lean axioms |
| Lemma 4.3 | `dimH_uniformInhomApproxSet_of_superexponential` | `SuperexponentialUniform.lean` | Standard Lean axioms + Kim–Liao (2019) |
| Theorem 1.9(i) | `dimH_omegaVec_one_le` | `HausdorffFibers.lean` | Standard Lean axioms |
| Theorem 1.9(ii) | `dimH_omegaVec_one_eq` (upper bound via `dimH_twoSidedUniformInhomApproxSet_one_le_inv_add_one`) | `HausdorffFibers.lean`, `SuperexponentialCover.lean` | Standard Lean axioms + Kim–Liao (2019) |
| Remark 1.10 (`main.tex` L227–235) | `setOf_nonempty_omegaMat_one_eq_iUnion`, `dimH_nonempty_omegaMat_one_ge_half` | `HausdorffFibers.lean` | Standard Lean axioms + Kim–Liao (2019) |
| Remark 1.12 (`main.tex` L247–249) | `dimH_omegaVec_one_eq_zero_of_liouville` | `HausdorffFibers.lean` | Standard Lean axioms |
| Theorem 1.14 | `lambdaPairs_eq_diff_badlyApproxAffine` | `DualTopology.lean` | Standard Lean axioms |
| Corollary 1.15 | `lambdaVec_eq_diff_badlyApproxVec`, `lambdaMat_eq_diff_badlyApproxMat` | `DualTopology.lean` | Standard Lean axioms |
| Corollary 1.17 | `nonempty_approxFunSet_iff_notMem_badlyApproxAffine` | `DualTopology.lean` | Standard Lean axioms |
| Theorem 1.19 | `isGδ_approxFunSet`, `dense_approxFunSet`, `theorem_approxFunSet_isGδ_and_dense`, `interior_approxFunSet_eq_empty`, `approxFunSet_mem_residual`, `not_isFσ_approxFunSet` | `DualTopology.lean` | Standard Lean axioms |
| Corollary 1.21 & Remark 1.22 | `iInter_approxFunSet_mem_residual`, `not_isMeagre_iInter_approxFunSet`, `not_exists_iUnion_isNowhereDense_iInter_approxFunSet`, `dense_iInter_approxFunSet`, `exists_convergentApproxFun_forall_mem` | `DualTopology.lean` | Standard Lean axioms |

## Shared Library Modules

Paper-independent inhomogeneous Diophantine approximation theory developed alongside this
formalization resides under `PaperLib/NumberTheory/DiophantineApproximation/Inhomogeneous/`:

- `Defs.lean`: unit cubes, integer supremum norm, torus residual distance, affine residuals,
  inhomogeneously $\psi$-approximable sets, rate classes, Kurzweil sets, and badly approximable
  systems.
- `Dirichlet.lean`: $\psi$-Dirichlet sets, inhomogeneously $\kappa$-singular and very singular
  matrices, and one-sided / two-sided uniform inhomogeneous irrational rotation sets.
- `ConvergentMeasure.lean`: convergent inhomogeneous Khintchine–Groshev theorem, Lebesgue nullity
  of $\mathbf{Sing}_{m,n}^{\bm{\gamma}}(1)$, $(1, 1)$ rational characterization, and Kronecker
  $\kappa = 0$ full-measure base cases (all under standard Lean axioms).
- `KurzweilReverse.lean`: Kurzweil's sparse divergent rate construction (Kurzweil 1955, Lemma 12)
  and reverse inclusion (under standard Lean axioms).
- `UniformRotation.lean`: universal covering Hausdorff dimension upper bound for two-sided uniform
  irrational rotations and Kim–Liao subsequence infinitude (under standard Lean axioms).
- `SingularDimension.lean`: multi-column singular block padding, cylinder dimension bound, and a
  self-contained proof of Schleischitz's Hausdorff dimension lower bound for inhomogeneously
  singular vectors and matrices (under standard Lean axioms).
- `Pillars.lean`: the Das–Fishman–Simmons–Urbański (2024) and Kim–Liao (2019) Hausdorff dimension
  pillars, their corollaries (including Kim–Liao Theorem 3 telescoping bounds), and base-case /
  hypothesis-sharpness witnesses under standard Lean axioms.

## Building

```bash
lake build
```
