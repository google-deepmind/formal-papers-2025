# Classical and Quantum Algorithms for Characters of the Symmetric Group (`arXiv:2501.12579`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sergey Bravyi, David Gosset, Vojtech Havlicek, and Louis Schatzki,
*"Classical and quantum algorithms for characters of the symmetric group"* (`arXiv:2501.12579`).
All 11 numbered/named claims (7 Lemmas, 1 Definition, 1 Fact, 1 Corollary, and 1 Conjecture
statement) together with the supporting Frobenius, spin-chain, QFT, subset-state, Kostka, and
sampling-complexity identities are formalized unconditionally under standard Lean axioms with zero
`sorry`s.

## Source & Attribution

- **Title**: *Classical and quantum algorithms for characters of the symmetric group*
- **Author(s)**: Sergey Bravyi, David Gosset, Vojtech Havlicek, Louis Schatzki
- **Copyright**: Copyright © 2025 Sergey Bravyi, David Gosset, Vojtech Havlicek, Louis Schatzki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.12579 (`arXiv:2501.12579`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Claims

Every compiled definition, lemma, fact, corollary, conjecture, and key identity in
`main.tex` is formalized in `namespace Papers.arxiv_2501_12579`:

| Paper reference | Summary | Lean declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| Eq. `Frob1` (`main.tex:279`) | Frobenius character formula | `frobeniusQPoly_eq_sum_slaterDet`, `coeff_frobeniusQPoly`, `torusInner_slaterState_frobenius` | `FrobeniusFormula.lean` |
| Eq. `Frob2` (`main.tex:371`) | Second-quantized spin-chain formula | `fockInner_currentOpProd_eq_spechtChar` | `FrobeniusFormula.lean` |
| **Lemma 1** (`lemma:truncate`, `main.tex:419`) | Infinite spin-chain truncation | `truncate_currentOpProd_matrix_elem`, `truncate_currentOpProd_perm` | `SpinChain.lean` |
| Eq. `Frob3` (`main.tex:472`) | Finite `2n`-qubit character identity | `psiState_betaBitString_eq_spechtChar`, `inner_ket_psiState_eq_spechtChar` | `SpinChain.lean` |
| Eqs. `586–594` | Support, `‖ψ_g‖² = |E_g|`, centralizer product | `norm_sq_psiState_eq_centralizerSize`, `centralizerSize_eq_prod_Icc` | `SpinChain.lean` |
| **Lemma 2** (`lemma:mpo`, `main.tex:492`) | Bond-dimension `ℓ + 2` MPO for `J_ℓ` | `currentMPO`, `currentMPO_toMatrix_eq_finCurrentOp` | `MPO.lean` |
| Eqs. `bond_dimension`, `desired_approximation` | Character MPS, `D ≤ (n + 2)^{c(g)}`, rounding | `psiMPS`, `psiMPS_amp_betaBitString`, `psiMPS_bondDim_le`, `spechtChar_eq_round_of_dist_lt_half` | `MPO.lean` |
| Eq. `eq4` (`main.tex:666`) | Unitary symmetric-group QFT | `symQFT`, `symQFT_ket`, `symQFT_symm_ket` | `QuantumAlgorithm.lean` |
| Eqs. `psi_8`, `eq:rowsamp`, `eq:colsamp` | Row and column quantum sampling states | `omegaRowState`, `rowSampling_prob_eq_norm_sq`, `omegaColState`, `colSampling_prob_eq_norm_sq` | `QuantumAlgorithm.lean` |
| **Lemma 3** (`lemma:subset_state`, `main.tex:652`) | Poly-size quantum circuit preparing `|C_g⟩` | `lemma_subset_state`, `encodedConjClassState`, `subsetStateReducedDensity` | `SubsetState.lean` |
| **Definition** (Granularity, `main.tex:915`) | Granular probability distributions | `IsGranularWith`, `IsGranular`, `colSamplingPMF_isGranularWith_one` | `Defs.lean`, `Granularity.lean` |
| **Lemma 4** (`lemma:david`, `main.tex:930`) | `BPP^{NP}` exact probability recovery via Stockmeyer | `granular_markov_good_set`, `granular_rounding_recovery`, `lemma_david_bpp_np` | `Granularity.lean` |
| **Conjecture 1** (`main.tex:983`) | Quantum advantage & conditional hardness | `QuantumAdvantageConjecture`, `no_classical_bpp_sampler_of_granular_and_hard`, `granular_zero_set_card_ge` | `Granularity.lean` |
| **Fact 1** (`fact:cycles`, `main.tex:1040`) | Random permutation cycle-count tail bound | `sum_pow_numCycles`, `fact_cycles` | `SamplingComplexity.lean` |
| **Corollary 1** (`corol:eigen`, `main.tex:1051`) | `Pr[c(g) > B log n] ≤ 1 / n^100` (`B = 302`) | `corol_eigen_explicit`, `corol_eigen` | `SamplingComplexity.lean` |
| **Lemma 5** (`lemma:MNrule`, `main.tex:1025`) | Quasipolynomial `n^{O(log n)}` MPS character algorithm | `mpsCharAlgo`, `mpsCharAlgo_eq_spechtChar`, `mpsCharAlgo_computableInO_quasipoly`, `lemma_MNrule` | `MPSAlgorithm.lean`, `SamplingComplexity.lean` |
| **Lemma 6** (`lemma:row_granularity`, `main.tex:1070`) | Row sampling granularity for `c(g) ≤ A √n / log n` | `card_partition_ge_exp_sqrt`, `centralizerSize_le_pow_numCycles`, `lemma_row_granularity` | `SamplingComplexity.lean` |
| **Section 7 Lemma** (`main.tex:1220`) | Bond-dimension `2k + 1` MPO for `ĥ_k` & Kostka MPS | `kostkaMPO`, `kostkaMPO_toMatrix_eq_ncCompleteSymm`, `kostkaMPS`, `kostkaMPS_amp_betaBitString`, `kostkaMPS_bondDim_eq`, `kostkaNumber_eq_round_of_dist_lt_half` | `KostkaMPO.lean` |

## Module Structure

* `Papers/arxiv_2501_12579.lean` — Public umbrella exporting all submodules.
* `Defs.lean` — Core cycle invariants, beta-numbers, infinite Fock space, finite Jordan–Wigner
  operators, `MPO`/`MPS`, `rowSamplingPMF`, `colSamplingPMF`, and `IsGranularWith`/`IsGranular`.
* `FrobeniusFormula.lean` — Section 2 Frobenius formula (`Eq. Frob1`) and infinite-chain
  second-quantized character identity (`Eq. Frob2`).
* `SpinChain.lean` — Section 3 truncation (**Lemma 1**), finite-chain Jordan–Wigner bridge
  (`Eq. Frob3`), support characterization, `‖ψ_g‖² = |E_g|`, and centralizer product formula.
* `MPO.lean` — Section 4 current-operator MPO (**Lemma 2**), `psiMPS`, bond-dimension bound,
  rounding recovery, and single-transition integer representation.
* `KostkaMPO.lean` — Section 7 Kostka MPO (**Section 7 Lemma**), Crichigno–Prakash Kostka
  identity, `kostkaMPS`, bond dimension, and rounding recovery.
* `QuantumAlgorithm.lean` — Section 5 unitary Specht irreps via Weyl's unitarian trick,
  `symQFT`, Householder disentangling unitary, and row/column quantum sampling states.
* `BitEncoding.lean`, `UniformSuperposition.lean`, `ReversibleCompile.lean`, `PermAlgorithms.lean`,
  `SubsetState.lean` — Fixed-width permutation encodings, Shukla–Vedula uniform superposition
  circuits, Bennett reversible compilation, polynomial-time Lehmer and canonical-conjugator
  algorithms, and the conjugacy-class subset-state circuit (**Lemma 3**).
* `Granularity.lean` — Section 6.1 granularity, zero-set density bound, Stockmeyer-based
  `BPP^{NP}` reduction (**Lemma 4**), and **Conjecture 1**.
* `MPSContract.lean`, `MPSAlgorithm.lean`, `SamplingComplexity.lean` — Section 6.2 lossless
  integer MPS contraction, quasipolynomial multi-tape Turing-machine complexity (`n^{O(log n)}`),
  cycle generating function, **Fact 1**, **Corollary 1**, **Lemma 5**, and **Lemma 6**.
* `Witnesses.lean` — Non-degenerate intended-domain joint non-vacuity witnesses on `S₃`, binary
  `BPP^{NP}` sampling, and full cycles `finRotate n`.

## Upstream Reuse

* **`TauCeti`**: `TauCeti.spechtChar`, `TauCeti.kostkaNumber`, `TauCeti.spechtModuleℂ`,
  `TauCeti.zPart`, `TauCeti.sum_spechtChar_mul_spechtChar`, Hook-Length Formula, Frobenius
  character formula on symmetric polynomials, beta-numbers, and `Equiv.Perm.fullCycleType`.
* **`Cslib` & `CslibFrontier`**: `Cslib.Quantum.Circuit`, `Cslib.Quantum.Qubits`,
  `Cslib.Quantum.UniformCircuitFamily`, `Cslib.Circuits.Boolean`, multi-tape Turing-machine
  `ComputableInPolyTime`, `ComputableInO`, `ComputableInPolyTime.exists_computableInO_pad`,
  `Cslib.Complexity.SharpP.exists_approxCount_SAT`, and `Cslib.Complexity.PH` / `SigmaP`.
* **`Mathlib`**: `Nat.Partition`, `YoungDiagram`, `Equiv.Perm`, `PMF`, `EuclideanSpace`,
  `Matrix`, `Polynomial`, and `harmonic` bounds.
