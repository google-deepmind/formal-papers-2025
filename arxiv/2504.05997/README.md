# Note on the Universality of Parameterized IQP Circuits with Hidden Units for Generating Probability Distributions (`arXiv:2504.05997`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the definitions, lemmas, main theorem, and optimality remark
from Kurkin, Shen, Pielawa, Wang, and Dunjko (`arXiv:2504.05997`), proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2504_05997`.

## Source & Attribution

- **Title**: *Note on the Universality of Parameterized IQP Circuits with Hidden Units for Generating Probability Distributions*
- **Author(s)**: Andrii Kurkin, Kevin Shen, Susanne Pielawa, Hao Wang, Vedran Dunjko
- **Copyright**: Copyright © 2025 Andrii Kurkin, Kevin Shen, Susanne Pielawa, Hao Wang, Vedran Dunjko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.05997 (`arXiv:2504.05997v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Parameterized Instantaneous Quantum Polynomial (IQP) circuits on $n$ qubits cannot generate
arbitrary probability distributions over $\{0,1\}^n$ without ancillary qubits (as witnessed for
$n = 2$ by the distribution $(1/3, 1/3, 1/3, 0)$). When $m$ hidden (traced-out) qubits are added,
however, the marginal distribution on the remaining $n$ visible qubits is universal:

1. **Asymptotic approximate universality (Lemma 1):** Using only real $\{0, \pi\}$ phases on
   $m + n$ qubits, any target distribution $p$ over $\{0,1\}^n$ is approximated within total
   variation distance at most $2^n / (2 \cdot 2^m) = O(2^{-(m-n)})$.
2. **Exact universality with $m = n + 1$ hidden qubits (Theorem 1):** Tracing out $m$ hidden qubits
   yields a uniform mixture of $2^m$ phase-parameterized uniform-magnitude (UMA) states (Lemma 2);
   each UMA state can encode any 2-sparse distribution in the Pauli-$X$ basis (Lemma 3); and every
   $N$-dimensional probability vector is a uniform mixture of $N$ 3-sparse vectors (Lemma 4) and
   hence of $2N$ 2-sparse vectors (Lemma 5). Setting $N = 2^n$ and $m = n + 1$ yields exact
   universality.

## Formalized Results

All public declarations live in `namespace Papers.arxiv_2504_05997` and are exported by
`Papers.arxiv_2504_05997`.

| Source item (`main.tex`) | Module | Lean declaration(s) |
| :--- | :--- | :--- |
| Definition 1 (`main.tex:97-108`), Pauli-$X$ vs. three-layer IQP circuit | `Defs.lean` | `iqpPauliXGate`, `iqpPauliXCircuit`, `hadamardLayer`, `diagonalPhaseGate`, `iqpThreeLayerCircuit`, `iqpPauliXCircuit_matrix_eq_threeLayer`, `exists_iqpPauliXCircuit_eq_threeLayer`, `exists_iqpPauliXCircuit_nonempty_measure_eq` |
| Definition 2 (`main.tex:110-112`), IQP circuit with hidden units | `Defs.lean` | `iqpSubsetMarginal`, `iqpHiddenMarginal`, `iqpHiddenReducedDensity`, `iqpPreHadamardReducedDensity`, `iqpHiddenMarginal_eq_measureDensity_reduced` |
| Definition 3 (`main.tex:115-120`), $k$-sparse distribution / vector | `Defs.lean` | `IsKSparse`, `isKSparse_iff_card_filter_pos`, `IsProbVec`, `IsKSparseVec`, `pmfOfProbVec`, `probVecOfPMF`, `IsUMA`, `isUMA_iff` |
| Lemma 1 (`main.tex:125-179`), asymptotic approximate universality | `ApproximateUniversality.lean` | `binaryPhaseOfFun`, `iqpHiddenMarginal_binaryPhaseOfFun`, `lemma1_approx_universality_bound`, `lemma1_approx_universality`, `lemma1_approx_universality_pauliX` |
| Lemma 2 (`main.tex:184-206`), reduced density matrix decomposition | `ExactUniversality.lean` | `lemma2_reduced_density_decomposition`, `iqpHiddenReducedDensity_eq_uniform_mixture`, `iqpHiddenMarginal_eq_uniform_mixture` |
| Lemma 3 (`main.tex:210-270`), encoding 2-sparse distributions in UMA states | `ExactUniversality.lean` | `isUMA_pauliXBasisKet`, `twoSparsePhase`, `umaState_twoSparsePhase`, `isUMA_two_pauliXBasisKet`, `lemma3_encode_two_sparse_superposition`, `lemma3_encode_two_sparse_pmf` |
| Lemma 4 (`main.tex:275-316`), uniform mixture of $N$ 3-sparse vectors | `SparseDecomposition.lean` | `lemma4_uniform_mixture_three_sparse_vec`, `lemma4_uniform_mixture_three_sparse_pmf` |
| Lemma 5 (`main.tex:320-329`), uniform mixture of $2N$ 2-sparse vectors | `SparseDecomposition.lean` | `exists_two_sparse_midpoint_of_three_sparse`, `lemma5_uniform_mixture_two_sparse_vec`, `lemma5_uniform_mixture_two_sparse_pmf`, `lemma5_bitstring_uniform_mixture_two_sparse` |
| Theorem 1 (`main.tex:333-343`), exact universality with $m = n + 1$ hidden qubits | `ExactUniversality.lean` | `theorem1_exact_universality`, `theorem1_exact_universality_pauliX` |
| Section 3.3 remark (`main.tex:87, 349-350`), 2-qubit non-universality without hidden units | `ExactUniversality.lean` | `twoQubitThreeUniform`, `iqpOutputDist_two_qubit_not_universal` |

## Upstream Carriers Reused

- **Quantum circuits, states, density matrices, and Pauli operators (`CslibFrontier`):**
  `Cslib.Quantum.Qubits`, `Cslib.Quantum.Gate`, `Cslib.Quantum.PlacedGate`,
  `Cslib.Quantum.Circuit`, `Cslib.Quantum.Gate.hadamard`, `Cslib.Quantum.ket`,
  `Cslib.Quantum.pureState`, `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.partialTraceLeft`,
  `Cslib.Quantum.partialTraceLeft_conj_unitary`, `Cslib.Quantum.POVM.basis`,
  `Cslib.Quantum.POVM.measureDensity`, `Cslib.Quantum.pauliXPow`, `Cslib.Quantum.pauliZPow`.
- **Bitstrings and Boolean Fourier orthogonality (`CslibFrontier`):**
  `Cslib.BitString.equivFin`, `Cslib.BitString.fstBits`, `Cslib.BitString.sndBits`,
  `Cslib.BitString.signVal`, `Cslib.BitString.sum_signVal_dotProduct_mul_signVal_dotProduct`,
  `Cslib.BitString.sum_sq_sum_mul_signVal_dotProduct`.
- **Probability distributions and total variation distance (`Mathlib`, `Cslib`):**
  `PMF`, `Cslib.Probability.PMF.uniformOfFintype`, `Cslib.Probability.PMF.instMetricSpace`,
  `Cslib.Probability.PMF.dist_eq`, `Asymptotics.IsBigO`, `NormedSpace.exp` / `Matrix.exp_conj`.

## Formalization Notes

- **Lemma 3 statement precision (`main.tex:211-212`, `arXiv:2504.05997`):**
  The printed statement of Lemma 3 writes that for any quantum state
  $|\psi_k\rangle = \alpha|\tilde{s}_1\rangle + \beta|\tilde{s}_2\rangle$ with
  $\tilde{s}_1, \tilde{s}_2 \in \{+,-\}^n$, there exists a phase setting $\theta$ in Eq. (6)
  satisfying $\langle \tilde{s}_1 | \psi_k \rangle = |\alpha|^2$. Two minor clarifications are
  needed for a literal statement, both already reflected in the paper's own proof (`main.tex:217-270`)
  and its application in Theorem 1 (`main.tex:339-341`):
  1. The intended target equation is for the squared-modulus measurement probabilities
     $|\langle \tilde{s}_1 | \psi_\theta \rangle|^2 = |\alpha|^2$ and
     $|\langle \tilde{s}_2 | \psi_\theta \rangle|^2 = |\beta|^2$ (with zero probability on all
     other Pauli-$X$ basis outcomes), realized by a UMA state $|\psi_\theta\rangle$ whose relative
     phase between $|\tilde{s}_1\rangle$ and $|\tilde{s}_2\rangle$ is chosen to make the
     computational-basis amplitudes uniform. For arbitrary relative phases,
     $\alpha|\tilde{s}_1\rangle + \beta|\tilde{s}_2\rangle$ is not itself UMA; this is witnessed
     by `Papers.arxiv_2504_05997.not_isUMA_equal_plus_minus`, which shows that
     $\frac{1}{\sqrt{2}}|+\rangle + \frac{1}{\sqrt{2}}|-\rangle = |0\rangle$ is normalized yet
     not equal to any `umaState θ`.
  2. Distinctness $s_1 \neq s_2$ is required when equating $|\langle \tilde{s}_1 | \psi_\theta \rangle|^2$
     with $|\alpha|^2$: when $s_1 = s_2$ and $\alpha = \beta = 1/2$, the normalized state
     $\alpha|\tilde{s}_1\rangle + \beta|\tilde{s}_1\rangle = |\tilde{s}_1\rangle$ has measurement
     probability $1 \neq 1/4 = |\alpha|^2$ (witnessed by
     `Papers.arxiv_2504_05997.lemma3_equal_strings_discrepancy`).

  Both the distinct-basis superposition statement (`lemma3_encode_two_sparse_superposition`) and
  the unrestricted 2-sparse distribution statement (`lemma3_encode_two_sparse_pmf`, covering both
  1-sparse and 2-sparse supports) are proved unconditionally, and Theorem 1 follows cleanly.
