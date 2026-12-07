# Formalization of *Exactly solvable multicomponent spinless fermions* (`arXiv:2502.05455v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ryu Sasaki, *"Exactly solvable multicomponent spinless fermions"* (`arXiv:2502.05455v2`, `main.tex`), proved in full under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

All compiled definitions, constructions, orthogonal polynomial relations, spectral decompositions, and spinless fermion diagonalizations across Sections 2, 3, and 4 are formalized unconditionally inside `namespace Papers.arxiv_2502_05455`, including a minor Type (2) Markov kernel connectivity discrepancy and its exact two-step repair documented under `## Formalization Notes` below.

## Source & Attribution

- **Title**: *Exactly solvable multicomponent spinless fermions*
- **Author(s)**: Ryu Sasaki
- **Copyright**: Copyright © 2025 Ryu Sasaki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.05455 (`arXiv:2502.05455v2`); arXiv hep-th (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

### Type (2) Rahman Markov Kernel Single-Step Positivity (`main.tex:598-612`, eqs. `(4.5)`–`(4.6)`)

In Section 4 (`main.tex:598-602`, eq. `(4.5)`), the Type (2) Markov transition kernel is defined by
$$\mathcal{K}^{(2)}(\bm{x},\bm{y}) \eqdef \sum_{\bm{z}\in\mathcal{X}} W_n(\bm{x}-\bm{z}, N-|y|, \bm{\beta}) \prod_{i=1}^n W_1(z_i, y_i, \alpha_i) > 0,$$
and equations `(4.6)` and the ensuing remark (`main.tex:606-612`) state $\mathcal{K}^{(i)}(\bm{x},\bm{y}) > 0$ for all $\bm{x}, \bm{y} \in \mathcal{X}$ and $i = 1, 2$, concluding that every pair of sites $\bm{x}, \bm{y}$ is connected in a single transition step.

- **Sharp support & counterexample**: A summand in $\mathcal{K}^{(2)}(\bm{x},\bm{y})$ is nonzero only when $0 \le z_i \le \min(x_i, y_i)$ for every $i$ and $|\bm{x} - \bm{z}| \le N - |\bm{y}|$, i.e., $\sum_{i=1}^n (x_i + y_i - z_i) \le N$. Under the standing parameter assumptions ($0 < \alpha_i < 1$, $\beta_i > 0$, $\sum_{i=1}^n \beta_i < 1$), the exact positivity locus is characterized in `Papers.arxiv_2502_05455.rahmanKernel2_pos_iff` (`RahmanCommon.lean`):
  $$\mathcal{K}^{(2)}(\bm{x},\bm{y}) > 0 \iff \sum_{i=1}^n \max(x_i, y_i) \le N.$$
  Whenever $n \ge 2$ and $N > 0$, taking $\bm{x} = N \bm{e}_0$ and $\bm{y} = N \bm{e}_1$ gives $\sum_{i=1}^n \max(x_i, y_i) = 2N > N$, so no admissible intermediate vector $\bm{z}$ exists and $\mathcal{K}^{(2)}(\bm{x},\bm{y}) = 0$:
  - General counterexample (`n ≥ 2`, `N > 0`): `Papers.arxiv_2502_05455.rahmanKernel2_not_strictly_pos_counterexample` and `Papers.arxiv_2502_05455.rahmanKernel2_not_forall_pos`.
  - Concrete parameter witness (`n = 2`, `N = 3`, distinct $\alpha_0, \alpha_1, \beta_0, \beta_1 \in (0, 1)$ with $\beta_0 + \beta_1 < 1$): `Papers.arxiv_2502_05455.rahmanKernel2_counterexample_witness_n2_N3`.
- **Repair and downstream invariance**: Although $\mathcal{K}^{(2)}$ is not entrywise strictly positive in one step, every pair $\bm{x}, \bm{y} \in \mathcal{X}$ communicates in two steps via $\bm{0} \in \mathcal{X}$ (`rahmanKernel2 x 0 > 0` and `rahmanKernel2 0 y > 0`), so the two-step transition kernel $(\mathcal{K}^{(2)})^2$ is strictly positive everywhere (`Papers.arxiv_2502_05455.rahmanKernel2_sq_pos`). Thus $\mathcal{K}^{(2)}$ remains irreducible and primitive.
- **Type (2) Perron–Frobenius spectral remark (`main.tex:687`, `786-805`)**: Although the smallest secular eigenvalue $\lambda_0$ of $F^{(2)}(\bm{\alpha},\bm{\beta})$ can vanish or be strictly negative under the standing assumptions (explicitly realized in `Papers.arxiv_2502_05455.rahman2_exists_neg_lam_witness` and `Papers.arxiv_2502_05455.rahman2_exists_zero_lam_witness` in `RahmanType2.lean`), the spectral bound $-1 < \mathcal{E}^{(2)}(\bm{m}) \le 1$ (`rahman2Energy_gt_neg_one`, `rahman2Energy_le_one`) and all Type (2) polynomial orthogonality, symmetric Hamiltonian, eigenbasis completeness, and fermion diagonalization results hold unconditionally.

### Infinite-Lattice Meixner Fermion Hamiltonian & Real Fock Space (`main.tex:498-548`, eqs. `(3.15)`–`(3.20)`)

- **Unbounded operator domain & strong creation commutator**: On the semi-infinite lattice $\mathbb{N}_0^n$, the Meixner fermion Hamiltonian $\mathcal{H}_f$ is unbounded on `FockSpace (Fin n → ℕ)` (`lp (fun _ : Finset (Fin n → ℕ) ↦ ℝ) 2`). We formalize $\mathcal{H}_f$ both on the dense finite-particle algebraic core `fockCore (Fin n → ℕ)` (`meixnerFermionHam`) and as an unbounded `LinearPMap` (`meixnerFermionHamPMap`) on its dense summability domain `meixnerFermionHamDomain`. Although momentum-space creation operators $\hat{c}_{\bm{m}}^\dagger$ (`meixnerModeCreate`) do not preserve `fockCore`, they map `fockCore` into `meixnerFermionHamDomain` (`meixnerModeCreate_mem_meixnerFermionHamDomain`), yielding the exact strong commutator $[\mathcal{H}_f, \hat{c}_{\bm{m}}^\dagger] \psi = \mathcal{E}(\bm{m})\,\hat{c}_{\bm{m}}^\dagger \psi$ on `fockCore` (`meixnerFermionHamApply_comm_create`, `meixnerFermionHamPMap_comm_create`), alongside the weak (`inner_meixnerFermionHam_comm_create`) and core-approximant (`hasSum_meixnerFermionHam_comm_create`) forms.
- **Scalar field convention**: Every lattice Hamiltonian and orthogonal eigenfunction in `main.tex` is real-valued. Accordingly, abstract CAR diagonalization (`IsCarFamily`, `fermionHamiltonian_diag`, and the Krawtchouk/Rahman systems in Sections 2 and 4) holds over any `ℝ`-algebra `[Ring A] [Algebra ℝ A]` (including complex operator algebras), while the concrete Fock Hilbert spaces `FiniteFockSpace` and `FockSpace` are instantiated over `ℝ`.

## Mathematical Scope & Key Results

1. **Shared Lattice, Secular & CAR Foundations** ([`SiteLattice.lean`](Papers/arxiv_2502_05455/SiteLattice.lean), [`RankOneSecular.lean`](Papers/arxiv_2502_05455/RankOneSecular.lean), [`AomotoGelfand.lean`](Papers/arxiv_2502_05455/AomotoGelfand.lean), [`FermionAlgebra.lean`](Papers/arxiv_2502_05455/FermionAlgebra.lean)):
   - Finite simplex lattice `Site n N`, step operators, multinomial weights bridged to `TauCeti.Probability.multinomialWeightReal`, and terminating $(n+1, 2n+2)$ Aomoto–Gelfand hypergeometric polynomials (`aomotoPolyFinite`, `aomotoPolyGeneral`).
   - Interlacing eigenvalues, characteristic determinants, eigenvector completeness, and Sherman–Morrison traces for general injective rank-one perturbations `diagonal d ± vecMulVec a b`, bridging `PaperLib.Analysis.Matrix.{RankOnePerturbation,SecularPerturbation}` and `TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec`.
   - Master finite generating-function method (`finiteGenPoly_orthogonality`, `finiteOrthonormalPhi_orthonormal`, `finiteOrthonormalPhi_complete`, `aomotoPolyFinite_krawtchouk_eig`, `aomotoPolyFinite_mul_genAction`).
   - Abstract CAR algebra (`IsCarFamily`), bilinear fermion diagonalization, finite Fock-space operators `finiteFockAnnihilate` / `finiteFockCreate` bridged to `TauCeti.LinearAlgebra.ExteriorAlgebra`, and infinite-lattice `FockSpace` (`lp (fun _ : Finset I ↦ ℝ) 2`) bounded smeared operators (`smearedAnnihilate`, `smearedCreate`).

2. **Section 2 — Multi-Krawtchouk Fermions** ([`Krawtchouk.lean`](Papers/arxiv_2502_05455/Krawtchouk.lean)):
   - Multinomial weights (`krawtchoukWeight`), rank-one secular eigenvalues (`krawtchoukLam`), linear energy spectrum (`krawtchoukEnergy`), Aomoto–Gelfand polynomials (`krawtchoukPoly`), nearest-neighbor symmetric lattice Hamiltonian (`krawtchoukHam`), dual weights (`krawtchoukDualWeight`), orthogonality (`krawtchoukPoly_orthogonality`), and complete orthonormal eigenbasis (`krawtchoukPhi`).
   - Abstract CAR and concrete `FiniteFockSpace` fermion Hamiltonian diagonalization (`krawtchoukFermionHam_diag`, `krawtchoukFiniteFockHam_diag`), creation/annihilation commutators, and explicit parameter instantiation `krawtchouk_standing_witness`.

3. **Section 3 — Multi-Meixner Fermions** ([`MeixnerPoly.lean`](Papers/arxiv_2502_05455/MeixnerPoly.lean), [`MeixnerEigen.lean`](Papers/arxiv_2502_05455/MeixnerEigen.lean), [`MeixnerFermion.lean`](Papers/arxiv_2502_05455/MeixnerFermion.lean)):
   - Negative multinomial weights (`meixnerWeight` bridged to `TauCeti.Probability.negativeMultinomialWeightReal`), secular matrix `F(c)`, terminating Aomoto–Gelfand Meixner polynomials (`meixnerPoly`), dual parameters `meixnerCBar`, and $\ell^2$-orthogonality (`meixnerPoly_orthogonality`) proved via polynomial analytic continuation across negative integers `-(N : ℝ)`.
   - Semi-infinite nearest-neighbor symmetric Hamiltonian (`meixnerHam`), eigenfunction completeness (`meixnerPhi_orthonormal`, `meixnerPhi_complete`), and weighted polynomial decay bounds (`summable_abs_one_add_sum_pow_mul_meixnerPhi_row`, `summable_abs_meixnerEnergy_mul_meixnerPhi_col`).
   - Norm-convergent momentum-space CAR operators on `FockSpace (Fin n → ℕ)`, mode inversion, position-space Hamiltonian `meixnerFermionHam` on `fockCore (Fin n → ℕ)` and unbounded `LinearPMap` extension `meixnerFermionHamPMap` on `meixnerFermionHamDomain`, diagonalization (`hasSum_meixnerFermionHam_diag`), exact annihilation commutator (`meixnerFermionHam_comm_annihilate`), exact strong/weak/core-approximant creation commutators (`meixnerFermionHamApply_comm_create`, `meixnerFermionHamPMap_comm_create`, `inner_meixnerFermionHam_comm_create`, `hasSum_meixnerFermionHam_comm_create`), and explicit parameter instantiation `meixnerFermion_standing_witness`.

4. **Section 4 — Type (1) and Type (2) Rahman Fermions** ([`RahmanCommon.lean`](Papers/arxiv_2502_05455/RahmanCommon.lean), [`RahmanGenAction.lean`](Papers/arxiv_2502_05455/RahmanGenAction.lean), [`RahmanType1.lean`](Papers/arxiv_2502_05455/RahmanType1.lean), [`RahmanType2.lean`](Papers/arxiv_2502_05455/RahmanType2.lean)):
   - Binomial/multinomial convolution kernels `rahmanKernel1` and `rahmanKernel2`, stochasticity, stationary multinomial parameters `rahmanStationary1` / `rahmanStationary2`, and detailed-balance reversibility (`rahmanKernel1_reversible`, `rahmanKernel2_reversible`).
   - Exact support characterization `rahmanKernel2_pos_iff` (`0 < rahmanKernel2 α β x y ↔ ∑ i, max (x.val i) (y.val i) ≤ N`), general and `n = 2, N = 3` counterexamples to literal single-step positivity (`rahmanKernel2_not_forall_pos`), and two-step positivity repair `rahmanKernel2_sq_pos` (see `## Formalization Notes`).
   - Generating-function kernel actions (`rahmanKernel1_left_eig_of_gen`, `rahmanKernel2_left_eig_of_gen`) and complete Type (1) / Type (2) eigenvalue bounds (`rahman1Energy_pos`, `rahman2Energy_gt_neg_one`, `rahman2_exists_neg_lam_witness`, `rahman2_exists_zero_lam_witness`), orthogonality, symmetric Hamiltonians, orthonormal eigenbases, and `FiniteFockSpace` fermion diagonalizations (`rahman1_standing_witness`, `rahman2_standing_witness`).

## Module Map

| File | Description |
| :--- | :--- |
| [`SiteLattice.lean`](Papers/arxiv_2502_05455/SiteLattice.lean) | Finite simplex lattice `Site n N`, step operators, multinomial weights, Aomoto–Gelfand sums |
| [`RankOneSecular.lean`](Papers/arxiv_2502_05455/RankOneSecular.lean) | Unsorted rank-one secular bridges for `diagonal d ± vecMulVec a b` |
| [`AomotoGelfand.lean`](Papers/arxiv_2502_05455/AomotoGelfand.lean) | Generating polynomials, orthogonality, completeness, and action identities |
| [`FermionAlgebra.lean`](Papers/arxiv_2502_05455/FermionAlgebra.lean) | Abstract CAR algebra, `FiniteFockSpace`, and infinite-lattice `FockSpace` |
| [`Krawtchouk.lean`](Papers/arxiv_2502_05455/Krawtchouk.lean) | Section 2 multivariate Krawtchouk polynomials and finite-lattice fermions |
| [`MeixnerPoly.lean`](Papers/arxiv_2502_05455/MeixnerPoly.lean) | Section 3.1 negative multinomial weights, Meixner polynomials, and orthogonality |
| [`MeixnerEigen.lean`](Papers/arxiv_2502_05455/MeixnerEigen.lean) | Section 3.1 Meixner Hamiltonian, orthonormal eigenfunctions, and summability |
| [`MeixnerFermion.lean`](Papers/arxiv_2502_05455/MeixnerFermion.lean) | Section 3.2 infinite-lattice Meixner fermions on `FockSpace` |
| [`RahmanCommon.lean`](Papers/arxiv_2502_05455/RahmanCommon.lean) | Section 4 Markov kernels, reversibility, and Type (2) sharp connectivity |
| [`RahmanGenAction.lean`](Papers/arxiv_2502_05455/RahmanGenAction.lean) | Section 4 symmetric Hamiltonians and generating-function kernel actions |
| [`RahmanType1.lean`](Papers/arxiv_2502_05455/RahmanType1.lean) | Section 4.1 Type (1) Rahman polynomials and fermion diagonalization |
| [`RahmanType2.lean`](Papers/arxiv_2502_05455/RahmanType2.lean) | Section 4.2 Type (2) Rahman polynomials and fermion diagonalization |

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2502_05455'
```
