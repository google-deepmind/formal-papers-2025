# A Lifting Theorem for Hybrid Classical-Quantum Communication Complexity

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *"A Lifting Theorem for Hybrid Classical-Quantum Communication
Complexity"* by Xudong Wu, Guangxu Yang, and Penghui Yao (`arXiv:2511.17227`), proved
unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *A Lifting Theorem for Hybrid Classical-Quantum Communication Complexity*
- **Author(s)**: Xudong Wu, Guangxu Yang, Penghui Yao
- **Copyright**: Copyright © 2026 Xudong Wu, Guangxu Yang, Penghui Yao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.17227 (`arXiv:2511.17227`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2511_17227` and are re-exported by
[`Papers/arxiv_2511_17227.lean`](Papers/arxiv_2511_17227/):

- [`Basic.lean`](Papers/arxiv_2511_17227/Basic.lean): Boolean Fourier analysis on `Cslib.BitString`, `realDegree`,
  `realApproxDegree`, `realBlockSensitivity`, entropic complexity measures, inner-product gadget
  `ipGadget`, finite distributions `FinDist`, min-entropy, and `δ`-density.
- [`DualPolynomial.lean`](Papers/arxiv_2511_17227/DualPolynomial.lean): dual polynomial characterization of approximate
  degree via LP duality (`exists_dual_polynomial_of_pos`, `dual_polynomial_of_signValued`).
- [`PointwiseUniform.lean`](Papers/arxiv_2511_17227/PointwiseUniform.lean): inner-product gadget pointwise uniformity
  (`pointwise_uniform`) and density restoration (`restore_density`).
- [`BadValues.lean`](Papers/arxiv_2511_17227/BadValues.lean): `δ`-bad values, `η`-biased values, and the bad-value
  probability bound (`few_non_biased_value`, `bias_is_not_bad`, `few_bad_value`).
- [`DegreeApproxDegree.lean`](Papers/arxiv_2511_17227/DegreeApproxDegree.lean): self-contained proofs of
  `deg(f) ≤ 4 · deg_{1/3}(f)²` (via spectral sensitivity and Riesz's trigonometric interpolation)
  and `bs(f) ≤ 3 · deg_{1/3}(f)²`.
- [`QuantumComm.lean`](Papers/arxiv_2511_17227/QuantumComm.lean): deterministic classical protocols (`DetProtocol`),
  entangled quantum communication protocols (`QuantumProtocol`, `entangledQCC`), hybrid protocols
  (`HybridProtocol`), and rectangle restriction (`qcc_on_rectangle`).
- [`DiscrepancyBound.lean`](Papers/arxiv_2511_17227/DiscrepancyBound.lean): Yao–Kremer operator decomposition and the
  generalized discrepancy bound for entangled quantum protocols (`discrepancy_bound_mul`,
  `discrepancy_bound`).
- [`DenseRectangleLower.lean`](Papers/arxiv_2511_17227/DenseRectangleLower.lean): lifted dual witness matrix, fourth-moment
  trace bound (`count_valid`, `bound_each_trace`, `bound_spectral_norm`), and dense-rectangle
  quantum communication lifting (`lifting_on_rectangle`).
- [`DecisionTreeRect.lean`](Papers/arxiv_2511_17227/DecisionTreeRect.lean): dense-rectangle decision tree simulation of
  classical communication (`construct_rectangle`).
- [`ReadOnceSpan.lean`](Papers/arxiv_2511_17227/ReadOnceSpan.lean): read-once Boolean formulas (`ReadOnceFormula`),
  `readOnce_degree_eq` (`deg(F) = n`), and recursive weighted span programs with witness size
  `≤ √n` (`exists_readOnce_span_program`).
- [`ReadOnceWalk.lean`](Papers/arxiv_2511_17227/ReadOnceWalk.lean): Householder reflection and Belovs' 2-reflection
  quantum walk evaluation (`exists_belovs_walk`).
- [`ReadOnceProtocol.lean`](Papers/arxiv_2511_17227/ReadOnceProtocol.lean): explicit 1-qubit-channel `[BCW98]` quantum walk
  simulation protocol construction, gate unitarity, and round-schedule lemmas (`walkProtocol`).
- [`ReadOnceUpper.lean`](Papers/arxiv_2511_17227/ReadOnceUpper.lean): state-evolution proof and `0`-classical-bit,
  `O(√n · b)`-qubit upper bound for read-once formulas (`exists_readOnce_quantum_protocol`,
  `exists_readOnce_hybrid_upper`).
- [`HybridLifting.lean`](Papers/arxiv_2511_17227/HybridLifting.lean): main theorems (`hybrid_lifting`,
  `classical_quantum_tradeoff`, `classical_quantum_tradeoff_sum`, `for_readonce_lower`,
  `for_readonce_upper`) and the unconditional joint non-vacuity witness
  `joint_nonvacuity_hybrid_lifting` on `n = 2^21`, `b = 420`.

## Source-to-Lean Mapping

Every compiled definition, lemma, proposition, theorem, algorithm, and corollary in
`arXiv:2511.17227` is formalized in `namespace Papers.arxiv_2511_17227`:

| Source item (`file:line`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Lemma 2.1 `lem:dual_polynomial` (`contents/prelim.tex:34-41`) | `exists_dual_polynomial_of_pos`, `dual_polynomial_of_signValued` | `DualPolynomial.lean` |
| Definition 2.2 `def:entropic_measure` (`contents/prelim.tex:46-50`) | `IsEntropic` | `Basic.lean` |
| Proposition 2.3 `prop:entropic_transitivity` (`contents/prelim.tex:52-56`) | `entropic_transitivity` | `Basic.lean` |
| Proposition 2.4 `prop:deg_is_entropic` (`contents/prelim.tex:72-75`) | `deg_is_entropic` | `Basic.lean` |
| Proposition 2.5 `prop:bs_is_entropic` (`contents/prelim.tex:91-94`) | `bs_is_entropic` | `Basic.lean` |
| Theorem 2.6 `thm:discrepancy_bound` (`contents/prelim.tex:168-174`) | `QuantumProtocol.discrepancy_bound_mul`, `QuantumProtocol.discrepancy_bound` | `DiscrepancyBound.lean` |
| Proposition 2.7 `prop:qcc_on_rectangle` (`contents/prelim.tex:197-200`) | `HybridProtocol.qcc_on_rectangle` | `QuantumComm.lean` |
| Definition 2.8 `def:blockwise_density` (`contents/prelim.tex:213-219`) | `FinDist.IsDense`, `FinDist.isDense_iff_minEntropy` | `Basic.lean` |
| Lemma 2.9 `lem:pointwise_uniform` (`contents/prelim.tex:221-226`) | `pointwise_uniform` | `PointwiseUniform.lean` |
| Theorem 3.1 `thm:lifting_on_rectangle` (`contents/lower.tex:16-24`) | `lifting_on_rectangle` | `DenseRectangleLower.lean` |
| Lemma 3.2 `lem:bound_one_norm_and_ip` (`contents/lower.tex:38-41`) | `bound_one_norm_and_ip` | `DenseRectangleLower.lean` |
| Lemma 3.3 `lem:bound_spectral_norm` (`contents/lower.tex:43-46`) | `bound_spectral_norm_exp`, `bound_spectral_norm` | `DenseRectangleLower.lean` |
| Proposition 3.4 `prop:bound_each_trace` (`contents/lower.tex:99-103`) | `bound_each_trace` | `DenseRectangleLower.lean` |
| Proposition 3.5 `prop:count_valid` (`contents/lower.tex:163-167`) | `IsValidPair`, `count_valid` | `DenseRectangleLower.lean` |
| Definition 4.1 `def:rectangle_density` (`contents/construct.tex:13-22`) | `IsDenseRectangle` | `DecisionTreeRect.lean` |
| Lemma 4.2 `lem:construct_rectangle` (`contents/construct.tex:33-37`) | `construct_rectangle` | `DecisionTreeRect.lean` |
| Proposition 4.3 `prop:restore_density` (`contents/construct.tex:42-48`) | `restore_density` | `PointwiseUniform.lean` |
| Definition 4.4 `def:bad_value` (`contents/construct.tex:50-54`) | `IsBadValue` | `BadValues.lean` |
| Lemma 4.5 `lem:few_bad_value` (`contents/construct.tex:56-60`) | `few_bad_value` | `BadValues.lean` |
| Algorithm 1 `alg:construct_rectangle` & Loop Proposition (`contents/algorithm.tex:1-34`, `contents/construct.tex:72-75`) | `construct_rectangle` (and internal loop induction) | `DecisionTreeRect.lean` |
| Theorem 5.1 `thm:hybrid_lifting` (`contents/hybrid.tex:7-11`) | `hybrid_lifting` | `HybridLifting.lean` |
| Theorem 5.2 `thm:classical_quantum_tradeoff` (`contents/hybrid.tex:31-39`) | `classical_quantum_tradeoff`, `classical_quantum_tradeoff_sum` | `HybridLifting.lean` |
| Corollary 5.3 `coro:for_readonce` (`contents/hybrid.tex:66-71`) | `for_readonce_lower`, `for_readonce_upper` | `HybridLifting.lean`, `ReadOnceUpper.lean` |
| Definition A.1 `def:biased_value` (`contents/appendix.tex:41-44`) | `IsBiasedValue` | `BadValues.lean` |
| Lemma A.2 `lem:few_non_biased_value` (`contents/appendix.tex:46-49`) | `few_non_biased_value` | `BadValues.lean` |
| Lemma A.3 `lem:bias_is_not_bad` (`contents/appendix.tex:64-67`) | `bias_is_not_bad` | `BadValues.lean` |

## Formalization Notes

During formalization of `arXiv:2511.17227`, two `d = 0` boundary cases were observed and
resolved cleanly without affecting any downstream theorem:

1. **Lemma 2.1 (`lem:dual_polynomial`, `contents/prelim.tex:34-41`, `arXiv:2511.17227`)**:
   As stated for arbitrary real-valued functions `f : {0, 1}^n → ℝ` and `0 ≤ ε < 1` without
   requiring `d ≥ 1` or `{±1}`-valuedness, the boundary case `d = 0` fails for `f ≡ 0` and
   `ε = 1/3`, since `deg_{1/3}(0) = 0 ≥ 0` while `⟨0, ψ⟩ = 0 < 1/3` for every `ψ`. This boundary
   witness is proved in `Papers.arxiv_2511_17227.dual_polynomial_counterexample_deg_zero`.
   For all `d ≥ 1`, the general real-valued statement holds unconditionally
   (`exists_dual_polynomial_of_pos`), and for `{±1}`-valued Boolean functions `f : {0, 1}^n → {±1}`
   (the sole setting used in the paper), the statement holds for all `d : ℕ` including `d = 0`
   (`dual_polynomial_of_signValued`).

2. **Lemma 3.3 (`lem:bound_spectral_norm`, `contents/lower.tex:43-46`, `arXiv:2511.17227`)**:
   The spectral norm bound `‖Ψ‖ · √|R| ≤ n^(-1.1 d)` requires `1 ≤ d` (equivalently `d > 0`).
   When `d = 0` (so `n^(-1.1 d) = 1`), taking `J = {0}`, `U = V = Λ^J × Unit`, and the point-mass
   dual witness `ψ(0) = 1` gives `‖Ψ‖ · √|R| ≥ ∑_{u,v} Ψ_{u,v} = 1 + 2^(-b) > 1`, as proved in
   `Papers.arxiv_2511_17227.bound_spectral_norm_counterexample_deg_zero`. For every `1 ≤ d`,
   both the sharper exponential bound `‖Ψ‖ · √|R| ≤ 2^(-0.055 b d)` (`bound_spectral_norm_exp`)
   and `‖Ψ‖ · √|R| ≤ n^(-1.1 d)` (`bound_spectral_norm`) hold; in `lifting_on_rectangle`
   (`thm:lifting_on_rectangle`), the `d = 0` case holds immediately because the lower bound is `0`.
