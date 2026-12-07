# The Dirac Equation, Mass and Arithmetic by Permutations of Automaton States

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2504.06883v1` (*Entropy* 2025, 27, 395), verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems and zero
open-conjecture assumptions.

## Formalization Notes

All statements below refer to the compiled source `entropy-3548001.tex`
of Hans-Thomas Elze, *"The Dirac Equation, Mass and Arithmetic by Permutations of Automaton
States"*, `arXiv:2504.06883v1` (*Entropy* 2025, 27, 395), proved under standard Lean axioms.

1. **Off-diagonal cotangent sign in the standard-basis Cogwheel Hamiltonian (`\label{A4}`, Appendix A.1, `entropy-3548001.tex` lines 738--742)**
   - **Compiled statement**: For the $N \times N$ cyclic subdiagonal permutation matrix $\hat U_N$
     of `\label{A1}` at $\phi_k = 0$ and $\hat U_N =: \exp(-i \hat H_N T)$, Equation
     writes the off-diagonal standard-basis entries as
     $(\hat H_N)_{n \neq m} = \frac{\pi}{NT}\big(-1 + i \cot(\frac{\pi}{N}(n - m))\big)$.
   - **Formalization note & counterexample**: Evaluating the discrete Fourier transform of the
     diagonal eigenvalues for the subdiagonal shift $\hat U_N$ produces
     $-i \cot(\frac{\pi}{N}(n - m))$. The printed sign (`cogwheelHamiltonianPaper N T`) equals the
     transpose $(\hat H_N)^{\mathsf{T}}$ (`cogwheelHamiltonianPaper_eq_transpose`), which satisfies
     $\exp(-i T \, \mathrm{cogwheelHamiltonianPaper}\,N\,T) = \hat U_N^\dagger$
     (`exp_neg_I_smul_cogwheelHamiltonianPaper`). While $\hat U_N^\dagger = \hat U_N$ for
     $N \in \{1, 2\}$ (`cogwheelHamiltonianPaper_one_eq`, `cogwheelHamiltonianPaper_two_eq`), for
     $N = 3$ and $T = 1$ its exponential differs from $\hat U_3(0)$
     (`exp_neg_I_smul_cogwheelHamiltonianPaper_three_ne` in
     `Papers/arxiv_2504_06883/Cogwheel.lean`).
   - **Formalization**: `cogwheelHamiltonian N T` uses $-i \cot(\frac{\pi}{N}(n - m))$ and satisfies
     `cogwheelHamiltonianGen_zero_eq_cogwheelHamiltonian` and
     `exp_neg_I_smul_cogwheelHamiltonian` for all $N \neq 0$ and $T \neq 0$.

2. **Odd-$S$ parity condition for invertibility of the block-variable map (`\label{A9}`, Appendix A.2, `entropy-3548001.tex` lines 825--828)**
   - **Compiled statement**: On a periodic $2S$-site spin chain, the text preceding Equation introduces $\tilde n_k := n_k + n_{k+2}$ ($k = 1, \dots, 2S$ with periodic
     boundary conditions) as an invertible linear transformation without restricting the parity of
     $S$.
   - **Formalization note & counterexample**: Because `blockTransform S` decouples into two
     independent $S$-site cyclic nearest-neighbor sums on the odd and even sublattices, it is
     bijective on $\mathbb{R}^{2S}$ if and only if $S$ is odd (`blockTransform_bijective_iff` in
     `Papers/arxiv_2504_06883/SpinChain.lean`). When $S$ is even, alternating sublattice vectors
     lie in the kernel; at $S = 2$ ($2S = 4$ spins), two distinct binary spin configurations have
     identical image under `blockTransform 2` (`exists_ne_blockTransform_chainOccupation_two`).
     The chiral transport laws (`iteratedBlock_chainUpdateConfig_oddChainSite`,
     `iteratedBlock_chainUpdateConfig_evenChainSite`) hold for all $S \neq 0$.
   - **Formalization**: `blockTransformEquiv` constructs the explicit $\mathbb{R}$-linear equivalence when
     `Odd S`, and `blockTransform_bijective_iff` characterizes invertibility sharply by `Odd S`.

3. **Upper product index in the transposition factorization of $\hat U_\perp(k')$ (`\label{Utransverse1}`, Section 2.2.1, `entropy-3548001.tex` lines 456--459)**
   - **Compiled statement**: On a transverse necklace of $2S + 1$ spins indexed by
     $l \in \{-S, \dots, S\}$ with periodic wrap-around $S + 1 \equiv -S$, Equation writes the unit shift $\hat U_\perp(k')$ of `\label{Utransverse}` as
     $\prod_{l=-S}^S \hat P_{l, l+1}(k')$, taking the product over all $2S + 1$ nearest-neighbor
     pairs including $l = S$.
   - **Formalization note & counterexample**: The cyclic unit shift on $2S + 1$ sites is a
     $(2S + 1)$-cycle and thus an even permutation (`sign_transverseShiftPerm`), whereas the
     product of $2S + 1$ transpositions (`transverseShiftSwapPermPaper`) is an odd permutation
     (`sign_transverseShiftSwapPermPaper`) and cannot equal the unit shift for any $S \ge 1$
     (`transverseShiftSwapPermPaper_ne_transverseShiftPerm` in
     `Papers/arxiv_2504_06883/NecklaceOperators.lean`). On the single-spin-up basis, the
     $(2S + 1)$-factor operator (`transverseShiftSwapProdPaper S i`) fixes the single-up state at
     $l' = -1$ and differs from `transverseShiftOp S i` for every $S \ge 1$, concretely at $S = 1$
     (`transverseShiftSwapProdPaper_one_zero_necklaceKet`,
     `transverseShiftSwapProdPaper_ne_transverseShiftOp`).
   - **Formalization**: Taking the ordered product over the $2S$ adjacent transpositions
     $l = -S, \dots, S - 1$ (`transverseShiftSwapProd S i`) reproduces `transverseShiftOp S i`
     identically on the full qubit space (`transverseShiftOp_eq_swapProd`), with the reversed
     product giving $\hat U_\perp(k')^{-1}$ (`transverseShiftZPow_neg_one_eq_reverse_swapProd`).

## Source & Attribution

- **Title**: *The Dirac Equation, Mass and Arithmetic by Permutations of Automaton States*
- **Author(s)**: Hans-Thomas Elze
- **Copyright**: Copyright © 2025 Hans-Thomas Elze (`\copyrightyear{2025}`)
- **Source**: https://arxiv.org/abs/2504.06883 (`arXiv:2504.06883v1`); DOI: https://doi.org/10.3390/e27040395; Entropy 2025, 27, 395
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, equations, derivations, and concrete examples in `arXiv:2504.06883v1`
(Sections 2.1, 2.2, 2.2.1, Discussion spin-conservation and non-wrapping observations, and
Appendices A.1, A.2, and A.3 including Figures 1--3) are formalized under standard Lean axioms
inside `namespace Papers.arxiv_2504_06883` on shared carriers from `Mathlib`, `TauCeti`, and
`PaperLib` (`QuantumInformation.QubitSpace`, `TauCeti.pauli`, `Matrix.unitaryGroup`,
`NormedSpace.exp`, `LinearMap.cyclicMidpointMap`, and `MeasureTheory.IsRealBandLimited`). Three
minor statement discrepancies in the compiled source (off-diagonal cotangent sign in `\label{A4}`,
odd-$S$ parity condition for `\label{A9}` invertibility, and the upper product bound $S - 1$ vs.
$S$ in `\label{Utransverse1}`) are documented with counterexamples and adjusted formulations in
`## Formalization Notes`.

## Module Structure

- `Papers/arxiv_2504_06883/Cogwheel.lean`: Cyclic phase-permutation unitary $\hat U_N(\phi)$, periodicity and minimal period $N$, discrete Fourier
  diagonalization and equidistant harmonic-oscillator spectrum, standard-basis
  Hamiltonian matrix elements and cotangent sign analysis, and
  discrete Fourier polynomial Hamiltonians for arbitrary $d$-periodic unitary matrices.
- `Papers/arxiv_2504_06883/SpinChain.lean`: Site-permutation unitaries and nearest-neighbor spin
  exchanges $\hat P_{ij}$, Dirac's Pauli spin-exchange identity,
  staggered $2S$-site evolution $\hat U$, $S$-step periodicity, finite signal velocity, and chiral
  spin-up conservation, site occupation numbers, and
  iterated block variables $\tilde n^{(r)}$ with `Odd S` invertibility.
- `Papers/arxiv_2504_06883/WeylAutomaton.lean`: Chiral spin grouping, exact $l$-step finite-difference equations for spins and block variables, continuum left-handed and right-handed $1+1$D Weyl
  equations, spatial reflection, chiral swap, and reversed
  chain-numbering equivalences, Whittaker--Shannon--Kotelnikov bandlimited lattice-to-continuum
  correspondence at ultraviolet cutoff $\pi / T$, and $T \to 0$ Taylor asymptotics.
- `Papers/arxiv_2504_06883/DiscreteDirac.lean`: Kauffman--Noyes real $1+1$D Dirac equation and
  coupled component PDEs, staggered
  discrete massive Dirac step and orbit, continuum and
  discrete second-order Klein--Gordon wave equations, deterministic backward evolution when
  $1 + \mu^2$ is a unit (specialized to $\mathbb{R}$ and $\mathrm{ZMod}(2S+1)$), integer backward
  recovery at $\mu = 1$, and non-invariance of $\{-1, 1\}$ Ising spin values.
- `Papers/arxiv_2504_06883/NecklaceOperators.lean`: Qubit-space matrix algebra isomorphism and
  chain polynomial Hamiltonian, torus ("Necklace of Necklaces") indexing and
  periodic boundary conditions,
  single-spin-up states, transverse position measurement operator $\hat L(k')$, transverse shift $\hat U_\perp(k')$ and Hamiltonian
  $\hat H_\perp(k')$, and $2S$-swap factorization vs. the $(2S+1)$-swap
  parity obstruction.
- `Papers/arxiv_2504_06883/NecklaceAutomaton.lean`: Controlled transverse shifts, non-equivalence of consecutive updates,
  inverted-bracket simultaneous pairing and local scattering operator $\hat{\mathcal{M}}(k)$, exponential Hamiltonian representation,
  longitudinal kinetic unitary $\hat U_{\mathrm{kin}}$ and polynomial Hamiltonian
  $\hat H_{\mathrm{kin}}$, main deterministic Dirac
  automaton theorem, up/down spin conservation, exact non-wrapping integer
  simulation, and concrete $S = 3$ Figure 3 heavy-dot and wrap-around cross examples.
