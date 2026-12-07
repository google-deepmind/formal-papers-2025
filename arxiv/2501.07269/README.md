# The wreath matrix (`arXiv:2501.07269`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jan Petr and Pavel Turek, *The wreath matrix* (`arXiv:2501.07269`), located in `namespace Papers.arxiv_2501_07269` and exported from [`Papers/arxiv_2501_07269.lean`](Papers/arxiv_2501_07269/).

## Source & Attribution

- **Title**: *The wreath matrix*
- **Author(s)**: Jan Petr, Pavel Turek
- **Copyright**: Copyright © 2025 Jan Petr, Pavel Turek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.07269 (`arXiv:2501.07269v2`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

* **Open conjecture & open question**: Baranyai's wreath conjecture (`conj:wreathconj`) is represented via the canonical `Finset.WreathConjectureAt` / `Finset.WreathConjecture` `Prop` definitions in `PaperLib.Combinatorics.SetFamily.WreathConjecture`, and Question `qu:distinct` is formalized as `WreathEigenvaluesPairwiseDistinctAt` / `WreathEigenvaluesPairwiseDistinct` (with explicit witnesses at `(5, 2)` and `(7, 3)`).
* **Boundary repairs & errata**: Literal boundary discrepancies in `\label{prop:tfae}` (`(4, 2)` and `(5, 4)`), `\label{le:lambda1}` and non-divisible `k > n / 2` formulas (`(4, 3)`), and `\label{pr:multiplicities}` / `\label{thm:matrixresults}` (`k = 1`, `(3, 1)`) are documented in [Formalization Notes](#formalization-notes), accompanied by explicit Lean counterexample theorems and repaired theorems under sharp hypotheses.

## Canonical Shared Carriers

This formalization builds directly on canonical types and theorems from `Mathlib`, `TauCeti`, and `PaperLib`:

* **Johnson slices, cyclic blocks, and the wreath conjecture**: `Johnson.Slice`, `Finset.cyclicShiftBlock`, `Finset.wreath`, `Finset.IsWreath`, `Finset.WreathConjectureAt`, and `Finset.WreathConjecture` (`PaperLib.Combinatorics.SetFamily.JohnsonSpace`, `PaperLib.Combinatorics.SetFamily.WreathConjecture`).
* **Baranyai's theorem and spectral graph SDP**: `Hypergraph.exists_oneFactorization_completeUniform` (`PaperLib.Combinatorics.Hypergraph.Baranyai`) and `SimpleGraph.dotProduct_mulVec_le_eigenvalues₀_zero` (`PaperLib.Combinatorics.SpectralGraph.SpectralSDP`).
* **Symmetric group representation theory & wreath products**: `TauCeti.permutationModule`, `TauCeti.spechtModule`, `TauCeti.spechtIsotypicComponent`, `TauCeti.spechtMult` (`TauCeti.RepresentationTheory.Symmetric.*`, `PaperLib.Combinatorics.Young.DominanceKostka`, `PaperLib.RepresentationTheory.Symmetric.CentralIdempotent`), Frobenius reciprocity (`TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity`), and permutation wreath products / dihedral groups (`TauCeti.GroupTheory.Perm.WreathProduct.Basic`, `TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic`).

## Module Map

| Module | Source section(s) | Main contents |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2501_07269/Defs.lean) | §§1–2 (`pr:positive`) | `Wreath`, `wreathObj`, `wreathGraph`, `wreathMatrix`, `pseudoWreathMatrix`, `wVec`, `wreathMatrix_posSemidef`, independent-set formulation, complementation `wreathComplEquiv` |
| [`CountingBase.lean`](Papers/arxiv_2501_07269/CountingBase.lean) | §§1–2 | `wreathId`, `gBlock`, `blockEquiv`, `k ∣ n` stabilizer `S_k ≀ S_{n/k}` & `#W_{n,k}`, `card_wreath_compl_eq`, dihedral representation |
| [`Counting.lean`](Papers/arxiv_2501_07269/Counting.lean) | §2 | Non-divisible (`k ∤ n`, `2k ≤ n`) stabilizer `S_g ≀ D_{2n/g}` & `#W_{n,k}` |
| [`CountingContain.lean`](Papers/arxiv_2501_07269/CountingContain.lean) | §§2, 4 | Permutation/wreath containment counts (`k ∣ n`, `k ∤ n`, and `q_{S,T}`) |
| [`CountingLambda.lean`](Papers/arxiv_2501_07269/CountingLambda.lean) | §2 (`re:max evalue`, `le:lambda1`) | Row-sum Perron–Frobenius bound, `λ_1` formulas, complementation duality, `(4, 3)` counterexample |
| [`RepTheorySlice.lean`](Papers/arxiv_2501_07269/RepTheorySlice.lean) | §3 | Johnson slice `S_n`-modules `V_l`, upward/downward maps `inclMap` and `downSumMap` |
| [`RepTheoryYoung.lean`](Papers/arxiv_2501_07269/RepTheoryYoung.lean) | §3 | Isomorphism `V_l ≅ M^{(n-l,l)}`, Specht decomposition `V_l = ⨁ U_i^{(l)}`, dimensions |
| [`RepTheoryGen.lean`](Papers/arxiv_2501_07269/RepTheoryGen.lean) | §3 (`eq:generator`) | Interval `[l]_n`, group `C_2^l`, Specht generator `t_l` (`genT`) generating `U_l^{(l)}` |
| [`RepTheoryPhi.lean`](Papers/arxiv_2501_07269/RepTheoryPhi.lean) | §3 (`le:nonzero`, `fig:contribution`, `le:modhom`) | `Φ : V_k → V`, `Φ(t_l) ≠ 0` (`l ≠ 1`), `ker Φ = U_1^{(k)}`, double-coset interpretation |
| [`RepTheorySpectrum.lean`](Papers/arxiv_2501_07269/RepTheorySpectrum.lean) | §§3, 5 (`fig:modules`) | Submodules `W_l`, `E_i`, `wreathOpℂ`, Schur eigenvalues `λ_l`, `dim W = C(n, k) - n + 1` |
| [`RepTheoryMultiplicities.lean`](Papers/arxiv_2501_07269/RepTheoryMultiplicities.lean) | §§3, 5 (`pr:multiplicities`) | Spectral bridge to `eigenvalues₀`, multiplicities, `rank M`, `k = 1` / `(3, 1)` counterexample |
| [`SpectralMatrix.lean`](Papers/arxiv_2501_07269/SpectralMatrix.lean) | §§1–2 (`thm:hypergraphdecomposition`, `re:k divides n`, `thm:DelsarteHoffman`) | Baranyai implication, `IsPseudoadjacency`, Delsarte–Hoffman bound & equality characterization |
| [`SpectralTfae.lean`](Papers/arxiv_2501_07269/SpectralTfae.lean) | §§1–2 (`prop:tfae`) | Repaired four-way TFAE (`1 < k < n - 1`, `2k ≠ n`) and `(4, 2)` / `(5, 4)` counterexamples |
| [`Eigenvalues.lean`](Papers/arxiv_2501_07269/Eigenvalues.lean) | §4 (`le:inclusionexclusion`, `le:lambdaformula`) | Inclusion–exclusion mod `W_{l-1}`, `bCoeff`, `λ_l = ∑ (-1)^{l-j} C(l, j) b_{l,j}`, integrality |
| [`EigenvaluesDvd.lean`](Papers/arxiv_2501_07269/EigenvaluesDvd.lean) | §4 (`pr:eig_k_div_n`, `le:binomial`) | Divisible `b_{l,j}` and `λ_l`, Chu–Vandermonde lemma, permutation fiber lift |
| [`EigenvaluesAppendixBlocks.lean`](Papers/arxiv_2501_07269/EigenvaluesAppendixBlocks.lean) | §4, App. A (`ap:coefficients`) | Block-interval union `blkUnion` and two-endpoint inclusion–exclusion counts |
| [`EigenvaluesAppendixZero.lean`](Papers/arxiv_2501_07269/EigenvaluesAppendixZero.lean) | App. A (`ap:coefficients`) | General non-divisible `b_{l,0}` and `b_{l,l}` formulas |
| [`EigenvaluesAppendix.lean`](Papers/arxiv_2501_07269/EigenvaluesAppendix.lean) | App. A (`ap:coefficients`) | General non-divisible `b_{l,j}` formula for `0 < j < l` |
| [`EigenvaluesCoprime.lean`](Papers/arxiv_2501_07269/EigenvaluesCoprime.lean) | §§1, 4 (`pr:bcoeficients`, `co:explicitlambda`, `thm:matrixresults`) | Coprime `b_{l,j}`, explicit `λ_l`, and unified spectral theorem `wreathMatrix_spectrum` |
| [`EigenvaluePoly.lean`](Papers/arxiv_2501_07269/EigenvaluePoly.lean) | §4, Concl. (`ex:evalues`, `co:poly`, `pr:root`, `qu:distinct`) | `λ_2`, `λ_3`, eigenvalue polynomial `eigPoly`, degree/leading coeff, roots `l` and `2k`, distinctness witnesses |
| [`Kernel.lean`](Papers/arxiv_2501_07269/Kernel.lean) | §5 (`le:transpose two`, `le:vectors in kernel`, `re:Frobenius`, `cor:permute set`) | Kernel vectors `x_a` and `y_{a,ℱ}`, linear-character criterion, Frobenius reciprocity |
| [`../arxiv-2501.07269.lean`](Papers/arxiv_2501_07269/) | Full paper | Root module re-exporting all 21 paper modules |

## Source Correspondence

| Source label | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| `\label{thm:hypergraphdecomposition}` | `baranyai_oneFactorization_completeUniform` (`SpectralMatrix.lean`) | Proved via `PaperLib` |
| `\label{fig:wreaths}` | `Finset.cyclicShiftBlock`, `Finset.wreath`, `Wreath` (`Defs.lean`) | Formalized |
| `\label{conj:wreathconj}` | `Finset.WreathConjectureAt`, `Finset.WreathConjecture` (`PaperLib`) | Open conjecture `Prop` |
| `\label{re:k divides n}` | `baranyai_of_wreathConjectureAt_of_dvd`, `wreathConjectureAt_of_dvd` (`SpectralMatrix.lean`) | Proved |
| `\label{prop:tfae}` | `wreathConjectureAt_tfae`, `prop_tfae_counterexample_{four_two,five_four}` (`SpectralTfae.lean`) | Repaired + counterexamples ([Formalization Notes](#formalization-notes)) |
| `\label{thm:matrixresults}` | `wreathMatrix_spectrum`, `pr_multiplicities_counterexample_three_one` (`EigenvaluesCoprime.lean`, `RepTheoryMultiplicities.lean`) | Repaired (`2 ≤ k`) + counterexample ([Formalization Notes](#formalization-notes)) |
| `\label{thm:DelsarteHoffman}` | `IsPseudoadjacency`, `delsarteHoffman_bound`, `delsarteHoffman_eq_iff` (`SpectralMatrix.lean`) | Proved |
| `\label{re:max evalue}` | `eigenvalues₀_zero_eq_of_nonneg_rowSum` (`CountingLambda.lean`) | Proved |
| `\label{le:lambda1}` | `wreathMatrix_eigenvalues₀_zero_of_{dvd,not_dvd}`, `lambda1_literal_counterexample_four_three` (`CountingLambda.lean`) | Repaired (`2k ≤ n` / compl.) + counterexample ([Formalization Notes](#formalization-notes)) |
| `\label{pr:positive}` | `wreathMatrix_posSemidef` (`Defs.lean`) | Proved |
| `\label{eq:generator}` | `genT`, `genT_eq_sum_finset`, `genT_mem_sliceIsotypic` (`RepTheoryGen.lean`) | Proved |
| `\label{le:nonzero}`, `\label{fig:contribution}` | `phiMap_inclMap_genT_ne_zero` (`RepTheoryPhi.lean`) | Proved |
| `\label{le:modhom}` | `range_phiMap`, `ker_phiMap`, `mem_wreathId_doubleCoset_one_iff` (`RepTheoryPhi.lean`) | Proved |
| `\label{fig:modules}`, `\label{pr:multiplicities}` | `wreathSubmoduleWl`, `wreathEigenspace`, `wreathMatrix_multiplicities`, `wreathMatrix_k_one_eq` (`RepTheorySpectrum.lean`, `RepTheoryMultiplicities.lean`) | Repaired (`2 ≤ k`) + counterexample ([Formalization Notes](#formalization-notes)) |
| `\label{le:inclusionexclusion}` | `sum_wVecComplex_inter_sub_mem_wreathSubmoduleWl`, `sum_wVecComplex_inter_card_sub_mem_wreathSubmoduleWl` (`Eigenvalues.lean`) | Proved |
| `\label{le:lambdaformula}` | `bCoeff`, `wreathEigenvalue_eq_sum_bCoeff`, `wreathEigenvalue_int` (`Eigenvalues.lean`) | Proved |
| `\label{pr:eig_k_div_n}` | `bCoeff_of_dvd_{of_lt,self,zero}`, `wreathEigenvalue_of_dvd` (`EigenvaluesDvd.lean`) | Proved |
| `\label{le:binomial}` | `sum_choose_mul_choose`, `sum_antidiagonal_choose_mul_choose` (`EigenvaluesDvd.lean`) | Proved |
| `\label{pr:bcoeficients}` | `bCoeff_coprime_{zero,of_lt,self}` (`EigenvaluesCoprime.lean`) | Proved |
| `\label{co:explicitlambda}` | `wreathEigenvalue_of_coprime` (`EigenvaluesCoprime.lean`) | Proved |
| `\label{ex:evalues}` | `wreathEigenvalue_coprime_{two,three}` (`EigenvaluePoly.lean`) | Proved |
| `\label{co:poly}` | `eigPoly`, `wreathEigenvalue_eq_factorial_mul_eigPoly`, `natDegree_eigPoly`, `leadingCoeff_eigPoly` (`EigenvaluePoly.lean`) | Proved |
| `\label{pr:root}` | `eigPoly_isRoot_self`, `eigPoly_isRoot_two_mul` (`EigenvaluePoly.lean`) | Proved |
| `\label{le:transpose two}` | `kernelXVec`, `wreathMatrix_mulVec_kernelXVec` (`Kernel.lean`) | Proved |
| `\label{le:vectors in kernel}`, `\label{re:Frobenius}` | `charOrbitVec`, `wreathMatrix_mulVec_charOrbitVec`, `restriction_ne_one_iff_finrank_hom_indFDRep_eq_zero` (`Kernel.lean`) | Proved |
| `\label{cor:permute set}` | `kernelYVec`, `wreathMatrix_mulVec_kernelYVec` (`Kernel.lean`) | Proved |
| `\label{qu:distinct}` | `WreathEigenvaluesPairwiseDistinctAt`, `WreathEigenvaluesPairwiseDistinct`, `wreathEigenvaluesPairwiseDistinctAt_{five_two,seven_three}` (`EigenvaluePoly.lean`) | Open question `Prop` + witnesses |
| `\label{ap:coefficients}` | `bCoeff_of_not_dvd_{zero,self,of_lt}` (`EigenvaluesAppendixZero.lean`, `EigenvaluesAppendix.lean`) | Proved |

## Formalization Notes

This document records statement discrepancies identified while formalizing Jan Petr and Pavel Turek, *The wreath matrix* (`arXiv:2501.07269`, `main.tex`), together with formal counterexample witnesses and the exact repaired hypotheses under which each result holds. All counterexample witnesses and repaired theorems below are formalized under standard Lean axioms in `namespace Papers.arxiv_2501_07269`.

### 1. Boundary Discrepancies in Proposition `prop:tfae` (`main.tex:143–153`, `217`, `250–262`)

* **Literal source statement**: Proposition `\label{prop:tfae}` is stated for all positive integers `k ≤ n`, asserting the equivalence of (a) Baranyai's wreath conjecture (`Finset.WreathConjectureAt n k`), (b) a two-valued kernel vector attaining one value `g C(n, k) / n` times, (c) a bounded-support / bounded-zeros kernel vector, and (d) a kernel vector whose negative entries cover all `k`-subsets. Line `217` likewise states that the pseudoadjacency matrix `\widetilde{M} = M - (n / g) I` has positive row-sums because the wreath graph `G_{\mathcal{W}_{n,k}}` is connected.
* **Boundary cases**: Whenever the wreath graph `wreathGraph n k` has no edges (`k = 1`, `k = n`, `2 * k = n`, or `k = n - 1`), `wreathMatrix n k` is either a positive scalar multiple of the identity or `1 × 1` `[[n]]`, so `ker M = {0}` and `(b)` and `(d)` cannot hold even when `(a)` holds:
  * **At `(n, k) = (4, 2)` (`2 * k = n`)**: `M(4, 2) = 2 I_3` (`wreathMatrix_half_eq_two_smul_one`) and `ker M(4, 2) = {0}`, while `Finset.WreathConjectureAt 4 2` holds; conditions `(b)`, `(c)`, and `(d)` all fail (`Papers.arxiv_2501_07269.prop_tfae_counterexample_four_two` in [`SpectralTfae.lean`](Papers/arxiv_2501_07269/SpectralTfae.lean)).
  * **At `(n, k) = (5, 4)` (`k = n - 1`)**: `M(5, 4) = [[5]]` (`ker M(5, 4) = {0}`); both condition `(a)` (`Finset.WreathConjectureAt 5 4`) and condition `(c)` (via `v = 0`, which has `0 ≤ 1` positive entries and `1 < 12` zeros) hold, while conditions `(b)` and `(d)` fail (`Papers.arxiv_2501_07269.prop_tfae_counterexample_five_four` in [`SpectralTfae.lean`](Papers/arxiv_2501_07269/SpectralTfae.lean)).
* **Formalized repair**: `Papers.arxiv_2501_07269.wreathConjectureAt_tfae` (in [`SpectralTfae.lean`](Papers/arxiv_2501_07269/SpectralTfae.lean)) establishes the full four-way equivalence for all `1 < k`, `k < n - 1`, and `2 * k ≠ n` (and `wreathConjectureAt_tfae_of_two_le_two_mul_lt` covers `2 ≤ k`, `2 * k < n`).

### 2. Upper Range `k > n / 2` in Lemma `le:lambda1` and Non-Divisible Counting (`main.tex:221–240`)

* **Literal source statement**: In Section 2 (`main.tex:221–226`), the non-divisible (`k ∤ n`) formulas for the stabilizer size `2 n (g!)^{n/g} / g`, wreath count `g (n - 1)! / (2 (g!)^{n/g})`, containment count `(n - k)! k! / (2 (g!)^{n/g})`, and largest eigenvalue `λ_1 = n (n - k)! k! / (2 g (g!)^{n/g})` are stated without an explicit `k ≤ n / 2` bound (whereas Section 1, `main.tex:170`, notes that complementation reduces `k > n / 2` to `n - k < n / 2`).
* **Boundary case `(n, k) = (4, 3)`**: Here `1 ≤ 3 ≤ 4`, `¬ 3 ∣ 4`, `gcd(4, 3) = 1`, and `k > n / 2`. Complementation duality gives `#(Wreath 4 3) = #(Wreath 4 1) = 1`, stabilizer size `24`, `M(4, 3) = [[4]]`, and largest eigenvalue `4`, whereas the literal `k ∤ n` formulas evaluate to stabilizer size `8` and `λ_1 = 12` (`Papers.arxiv_2501_07269.lambda1_literal_counterexample_four_three` in [`CountingLambda.lean`](Papers/arxiv_2501_07269/CountingLambda.lean)).
* **Formalized repair**: All non-divisible counting formulas and `λ_1` (`card_stabilizer_wreathId_of_not_dvd`, `card_wreath_of_not_dvd` in [`Counting.lean`](Papers/arxiv_2501_07269/Counting.lean); `card_wreath_containing_of_not_dvd` in [`CountingContain.lean`](Papers/arxiv_2501_07269/CountingContain.lean); `wreathMatrix_eigenvalues₀_zero_of_not_dvd` in [`CountingLambda.lean`](Papers/arxiv_2501_07269/CountingLambda.lean)) carry `1 ≤ k`, `2 * k ≤ n`, `¬ k ∣ n`, and `k > n / 2` is formalized via complementation duality (`wreathMatrix_eigenvalues₀_zero_compl_eq`, `wreathMatrix_eigenvalues₀_zero_of_half_lt_of_dvd_sub`, and `wreathMatrix_eigenvalues₀_zero_of_half_lt_of_not_dvd_sub` in [`CountingLambda.lean`](Papers/arxiv_2501_07269/CountingLambda.lean)).

### 3. Boundary Case `k = 1` in Proposition `pr:multiplicities` and Theorem `thm:matrixresults` (`main.tex:159–166`, `408–414`)

* **Literal source statement**: Theorem `\label{thm:matrixresults}` assumes positive integers `k < n / 2` (`1 ≤ k`, `2 * k < n`), and Proposition `\label{pr:multiplicities}` relies on the Section 3 standing assumption `k < n / 2` (`main.tex:265`), asserting that `M(n, k)` has `k + 1` eigenvalues `λ_1 ≥ λ_2, …, λ_k > λ_0 = 0` with `0` in its spectrum.
* **Boundary case `k = 1` (e.g. `(n, k) = (3, 1)`)**: When `k = 1` and `n ≥ 3`, `1 ≤ k` and `2 * k < n` hold, yet there is only one `(n, 1)`-wreath, `M(n, 1)` is the `1 × 1` matrix `[[n]]`, and `0` is not an eigenvalue of `M(n, 1)` (`Papers.arxiv_2501_07269.wreathMatrix_k_one_eq` and `Papers.arxiv_2501_07269.pr_multiplicities_counterexample_three_one` in [`RepTheoryMultiplicities.lean`](Papers/arxiv_2501_07269/RepTheoryMultiplicities.lean)).
* **Formalized repair**: Both `Papers.arxiv_2501_07269.wreathMatrix_multiplicities` ([`RepTheoryMultiplicities.lean`](Papers/arxiv_2501_07269/RepTheoryMultiplicities.lean)) and `Papers.arxiv_2501_07269.wreathMatrix_spectrum` ([`EigenvaluesCoprime.lean`](Papers/arxiv_2501_07269/EigenvaluesCoprime.lean)) explicitly include `2 ≤ k` alongside `2 * k < n`.
