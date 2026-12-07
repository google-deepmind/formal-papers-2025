# Dyadic-Chaotic Lifting S-Boxes for Enhanced Physical-Layer Security within 6G Networks (`arXiv:2511.12325`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, theorems, S-box generation algorithm, and
cryptographic metric identities in Ilias Cherkaoui and Indrakshi Dey, *"Dyadic-Chaotic Lifting
S-Boxes for Enhanced Physical-Layer Security within 6G Networks"* (`arXiv:2511.12325`), verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Dyadic-Chaotic Lifting S-Boxes for Enhanced Physical-Layer Security within 6G Networks*
- **Author(s)**: Ilias Cherkaoui, Indrakshi Dey
- **Copyright**: Copyright © 2025 IEEE (as noted in the source footnote of `main.tex:74`), distributed on arXiv under CC BY 4.0
- **Source**: https://arxiv.org/abs/2511.12325 (`arXiv:2511.12325`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

- **Proved results (under standard Lean axioms):**
  - Definition 2.1 (`main.tex:103-105`): `β`-transformation `T_β`, `β`-expansion digits, parameter space `ℬ`, and seed space `𝒳 = [0, 1)`.
  - Theorem 2.2 (`main.tex:109-111`): Devaney chaos (topological exactness and transitivity, density of periodic points, and sensitive dependence with constant `1 / (2 β)`) of `([0, 1), T_β)` for all `β ∈ ℬ` (and more generally all `β > 1`).
  - Theorem 2.3 (`main.tex:119-121`): probability normalization of the Parry measure `μ_β`, Perron–Frobenius fixed-point equation `P_β h_β = h_β`, measure preservation, and ergodicity of `T_β` with respect to `μ_β` (on both `ℝ` and `SeedSpace = [0, 1)`), together with almost-everywhere infinite recurrence to every positive-measure set `C`.
  - Definition 2.5 (`main.tex:150-155`): dyadic intervals `I_{k,j}`, dyadic convex sets, conditional sampling times `τ_C(k)`, and sampled word sequences `s_k`.
  - Algorithm 1 (`main.tex:172-194`): deduplicating loop, bijectivity soundness upon completion, post-permutation multiset invariance, and concrete reachability witnesses for both the success branch (`β = 2 + √2`, `n = 2`) and the failure branch (`β = √2`, `n ≥ 2`).
  - Section 4 cryptographic metric identities (`main.tex:216-268`): Walsh–Hadamard transform, Linear Approximation Table (`LAT = W_S`), linear bias (`ε = |LAT| / 2^{n+1}`), Differential Distribution Table row sums (`2^n`), parity of nonzero-difference DDT entries, zero-output-difference vanishing for bijections, Algebraic Normal Form reconstruction, and the optimal algebraic degree bound `deg(S) ≤ n - 1` for `n`-bit bijections (`n ≥ 2`).
- **Refuted results (disproved under standard Lean axioms):**
  - Theorem 2.4 (`main.tex:133-135`) and Corollary 2.6 (`main.tex:157-159`) are false as stated under all standing and local hypotheses and are formally disproved in `Refutations.lean` (see `## Formalization Notes` below).
- **Non-theorem empirical content not formalized:** Sections 4–5 heuristic expectations with unspecified constants (`NL(S) ≥ 2^{n-1} - c√(2^n log 2^n)`, `δ(S) ≤ c 2^{n/2}`), empirical 8-bit plots (whose concrete 256-entry table is not included in the source), coupon-collector latency estimates, Monte Carlo simulations, and FPGA/ASIC hardware verification plans.

## Formalization Notes

All standing hypotheses of Section 2 (`β ∈ ℬ`, a proper dyadic convex set `C` with `0 < μ_β(C) < 1`, probability measure `μ_β`, Devaney chaos, and Parry ergodicity) are jointly inhabited by the unconditional witness `Papers.arxiv_2511_12325.standing_hypotheses_nonvacuous`.

1. **Statement discrepancy in Theorem 2.4 (`main.tex:133-135`, `arXiv:2511.12325`):**
   The proof sketch in `main.tex:138` asserts that equivalence of the Parry measure `μ_β` to Lebesgue measure and mixing imply that the `n`-bit word map `ψ` is equidistributed over the `2^n` words in `𝔽_{2^n}`. However, equivalence of measures only preserves null sets, and for irrational `β > 1` the Parry density `h_β` is non-constant (antitone on `[0, 1)`) while consecutive `β`-digits exhibit forbidden transitions rather than uniform independence. Concretely:
   - At `β = √2 ∈ ℬ`, `⌊√2⌋ = 1`, so `a_m ∈ {0, 1}` and the thresholding rule (`main.tex:141-148`) yields `b_m = a_m`. Every `1` digit is forced to be followed by two `0` digits (`sqrt_two_digit_one_forces_two_zeros`). Consequently, for *every* seed `x₀ ∈ [0, 1)`, the asymptotic frequency of `1` for `n = 1` is at most `1 / 3 < 1 / 2`, and for `n ≥ 2` the all-ones word `2^n - 1` never occurs (frequency `0 ≠ 2^{-n}`). This refutation holds for every `n ≥ 1` (`Papers.arxiv_2511_12325.refute_theorem_2_4`, `Papers.arxiv_2511_12325.refute_theorem_2_4_for_all_n`) and remains true for *every* digitwise binary encoding `g : ℕ → Bool` (`Papers.arxiv_2511_12325.refute_theorem_2_4_any_digitMap`).
   - More generally, for *every* `β ∈ ℬ` with odd `⌊β⌋` (including every irrational `β ∈ (1, 2)`), antitonicity and positivity of `h_β` imply `μ_β({x | b_0(x) = 0}) > 1 / 2 > μ_β({x | b_0(x) = 1})` (`Papers.arxiv_2511_12325.parryMeasure_binaryDigit_zero_gt_half`).
2. **Statement discrepancy in Corollary 2.6 (`main.tex:157-159`, `arXiv:2511.12325`):**
   Corollary 2.6 inherits the failure of Theorem 2.4 (its source proof also depends on Theorem 2.4): for `β = √2` and `C = I_{0,0} = [0, 1)`, `τ_C(k) = k` and `s_k = φ_{√2, x₀}(k)` (`Papers.arxiv_2511_12325.refute_corollary_2_6`). Even for the proper dyadic interval `C = I_{1,0} = [0, 1/2)` (which has `0 < μ_{√2}(C) < 1`), every positive sampling time `τ_C(k)` (`k ≥ 1`) lands in `[0, 1/2) ⊂ [0, 1 / √2)`, forcing `b_{τ_C(k)} = 0` for `n = 1`, while for `n ≥ 2` the all-ones word `2^n - 1` still never occurs (`Papers.arxiv_2511_12325.refute_corollary_2_6_proper_dyadic`).
   - **Downstream results:** No downstream results beyond Corollary 2.6 itself depend on Theorem 2.4 or Corollary 2.6. Algorithm 1 (`main.tex:172-194`) and the Section 4 metric identities (`main.tex:216-268`) do not rely on Theorem 2.4 or Corollary 2.6 and are formalized unconditionally.
3. **Digit indexing convention (`main.tex:104`, `134`, `177`):**
   Definition 2.1 writes `a_n = ⌊β T_β^{n-1}(x)⌋` (`n ≥ 1`), whereas Theorem 2.4 (`∑_{j=0}^{n-1} b_{kn+j} 2^j`) and Algorithm 1 (`(b_m)_{m=0}^{M-1}`) use 0-based indices. We index `betaDigit β x m = ⌊β T_β^[m](x)⌋₊` from `m = 0` so `betaDigit β x m` equals `a_{m+1}` and aligns directly with `main.tex:134` and Algorithm 1 without truncation at `0`. (Because asymptotic uniform distribution is invariant under dropping or shifting finitely many initial terms, the refutations of Theorem 2.4 and Corollary 2.6 hold under either 0-based or 1-based indexing.)

## Module Structure & Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2511_12325`) | Status |
| :--- | :--- | :--- |
| Definition 2.1 (`main.tex:103-105`) | `betaParamSpace`, `seedSpace`, `betaTransform`, `betaTransformOnX`, `betaDigit` (`Defs.lean`) | Formalized |
| Theorem 2.2 (`main.tex:109-111`) | `IsDevaneyChaotic`, `topologically_exact_betaTransformOnX`, `theorem_2_2_devaney_chaotic` (`DevaneyChaos.lean`) | Proved |
| Theorem 2.3 (`main.tex:119-121`) | `parryMeasure_isProbabilityMeasure`, `perronFrobenius_parryDensity`, `measurePreserving_betaTransform_parryMeasure`, `theorem_2_3_ergodic`, `theorem_2_3_ergodic_onX` (`ParryErgodic.lean`) | Proved |
| Theorem 2.4 (`main.tex:133-135`, `141-148`) | `refute_theorem_2_4`, `refute_theorem_2_4_for_all_n`, `refute_theorem_2_4_any_digitMap`, `parryMeasure_binaryDigit_zero_gt_half` (`Refutations.lean`) | Refuted |
| Definition 2.5 (`main.tex:150-155`) | `dyadicInterval`, `IsDyadicConvexSet`, `samplingTime`, `sampledWord` (`Defs.lean`), `ae_frequently_mem_of_parryMeasure_pos` (`ParryErgodic.lean`) | Formalized |
| Corollary 2.6 (`main.tex:157-159`) | `refute_corollary_2_6`, `refute_corollary_2_6_proper_dyadic` (`Refutations.lean`) | Refuted |
| Algorithm 1 (`main.tex:172-194`) | `windowWord`, `collectDistinctWords`, `generateSBox`, `generateSBox_bijective`, `generateSBox_multiset_invariant`, `generateSBox_nonempty_witness`, `generateSBox_sqrt_two_none` (`SBoxAlgorithm.lean`) | Proved |
| Section 4 metrics (`main.tex:216-268`) | `walshTransform`, `latEntry_eq_walshTransform`, `linearBias_eq_abs_latEntry`, `sboxNonlinearity`, `sum_ddtEntry_eq`, `even_ddtEntry_of_ne_zero`, `ddtEntry_zero_of_bijective`, `anf_reconstruction`, `sboxAlgebraicDegree_le_sub_one_of_bijective` (`SBoxAlgorithm.lean`) | Proved |

## Upstream Carriers Reused

- **Mathlib:** `Int.fract`, `Irrational`, `irrational_sqrt_two`, `Function.periodicPts`, `MeasureTheory.volume`, `MeasureTheory.Measure.withDensity`, `MeasureTheory.MeasurePreserving`, `MeasureTheory.Ergodic`, `MeasureTheory.Conservative`, `ZMod 2`.
- **Cslib:** `Cslib.BitString`, `Cslib.parityOn`.
- **CslibFrontier:** `Cslib.BitString.chi`, `Cslib.BitString.chi_eq_neg_one_pow_parityOn`, `Cslib.BitString.subsetMobius`, `Cslib.BitString.monomial`, `Cslib.BitString.eq_sum_subsetMobius_smul_monomial`.
