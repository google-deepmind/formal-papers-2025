# New Bounds for the Ideal Proof System in Positive Characteristic

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.ICALP.2025.22`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *New Bounds for the Ideal Proof System in Positive Characteristic*
- **Author(s)**: Amik Raj Behera, Nutan Limaye, Varun Ramanathan, and Srikanth Srinivasan
- **Copyright**: Copyright © Amik Raj Behera, Nutan Limaye, Varun Ramanathan, and Srikanth Srinivasan (retained under CC BY 4.0).
- **Source**: `lipics-icalp-2025-22`; DOI: https://doi.org/10.4230/LIPIcs.ICALP.2025.22; LIPIcs ICALP 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, lemmas, claims, facts, and main theorems of *"New Bounds for the Ideal Proof System in Positive Characteristic"* by Amik Raj Behera, Nutan Limaye, Varun Ramanathan, and Srikanth Srinivasan (LIPIcs ICALP 2025, `doi:10.4230/LIPIcs.ICALP.2025.22`) in Lean 4 inside `namespace Papers.lipics_icalp_2025_22`.

The formalization builds directly on Mathlib, `Cslib`, and `CslibFrontier` (in particular `Cslib.Computability.Circuit`, `Cslib.Logics.Propositional.Algebraic`, `CslibFrontier.Computability.Circuit.Arithmetic`, `CslibFrontier.Computability.Circuit.AC0`, and `CslibFrontier.Foundations.Combinatorics.CentralBinomial`), with all proofs verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Modules

- `Papers/lipics_icalp_2025_22/Defs.lean` — IPS, `IPS_{LIN}`, `IPS_{LIN'}`, multilinear `IPS_{LIN'}`, soundness, single-axiom reciprocal reduction, multilinearization `ml`, sparsity, fixed-order/any-order roABPs, multilinear formulas (`IsMultilinearFormula`), finite field extensions, Theorem 12 (Ben-Or), Theorem 13 (Schwartz–Zippel), and Theorem 15 (Hilbert's Nullstellensatz).
- `Papers/lipics_icalp_2025_22/DegreeLowerBound.lean` — Fact 16 (with sign-factor analysis and counterexample), Claim 18, Lemma 17, and Lemma 19 (full degree over all subset restrictions).
- `Papers/lipics_icalp_2025_22/SparseAndROABP.lean` — Theorem 3 (sparse-`IPS_{LIN'}` `2^n` lower bound), evaluation-matrix rank infrastructure, Theorem 4 (fixed-order roABP-`IPS_{LIN'}` `2^n` lower bound), and Theorem 5 Parts 1–2 (any-order roABP-`IPS_{LIN'}` `2^(n/2)` lower bound).
- `Papers/lipics_icalp_2025_22/UpperBounds.lean` — Theorem 8 (constant-depth non-multilinear `IPS_{LIN}` upper bound via Frobenius powers, plus sharpness witness for degree/extension-degree dependence).
- `Papers/lipics_icalp_2025_22/SymmetricMultilinearization.lean` — Lemma 11 (constant-depth multilinearization of products of elementary symmetric polynomials over fields with `|F| > n`).
- `Papers/lipics_icalp_2025_22/SymmetricUpperBounds.lean` — Theorem 10 (constant-depth `IPS_{LIN}` upper bound for symmetric polynomial systems over fields with `|F| > n`).
- `Papers/lipics_icalp_2025_22/GF2Counterexamples.lean` — `AC⁰[2]` / Smolensky–Razborov lower bounds establishing that Lemma 11 and Theorem 10 require a field-size condition (`|F| > n`) and fail over `GF(2)` as stated unconditionally.
- `Papers/lipics_icalp_2025_22/KnapsackWord.lean` — Theorem 21 (Forbes's set-multilinear projection recall), balanced words (`IsBalancedWord` with `∑ wᵢ ≤ 0` witness), knapsack instances, and Lemma 23 (random-restriction mapping).
- `Papers/lipics_icalp_2025_22/KnapsackRank.lean` — Lemma 22 (exact relative-rank lower bound `2 ^ (-|∑ w| / 2)` for knapsack linear inverses in characteristic zero and positive characteristic).
- `Papers/lipics_icalp_2025_22/ConstantDepthLowerBound.lean` — Theorem 20 (characteristic-zero constant-depth lower bound), Theorem 24 (positive-characteristic constant-depth lower bound), and Theorem 6 (`n ^ ω(1)` constant-depth multilinear `IPS_{LIN'}` lower bound).
- `Papers/lipics_icalp_2025_22/MultilinearFormulaRank.lean` — Partition evaluation matrices, Kronecker submultiplicativity, affine-form rank bounds, full-rank matching reduction, and finite-sample anti-concentration over balanced colourings.
- `Papers/lipics_icalp_2025_22/MultilinearFormulaRaz.lean` — Raz's log-product decomposition (`BinML`, `exists_raz_decomposition`) and Theorem 5 Part 3a (`n ^ Ω(log n)` lower bound for general multilinear-formula-`IPS_{LIN'}`).
- `Papers/lipics_icalp_2025_22/MultilinearFormulaDepth.lean` — Raz–Yehudayoff product-depth-`Δ` multilinear formula lower bound (`CleanML`, `exists_badSet_cleanML`, `ry_const_depth_multilinear_formula_lower_bound`) and unified Theorem 5 (`theorem_5_full`).
- `Papers/lipics_icalp_2025_22/Witnesses.lean` — Concrete, non-degenerate joint non-vacuity witnesses for finite-field extensions, multilinear `IPS_{LIN'}` refutations, balanced words, multilinear formulas, and fixed-order roABPs.

## Formalized Results

| Source Item | Lean Declaration (`Papers.lipics_icalp_2025_22.*`) |
| :--- | :--- |
| Definition 1 (IPS, `IPS_{LIN}`, `IPS_{LIN'}`, multilinear `IPS_{LIN'}`) | `IsIPSRefutation`, `IsIPSLinRefutation`, `IsIPSLinPrimeRefutation`, `IsMultilinearIPSLinPrimeRefutation`, `IsIPSRefutation.hasNoBoolSolution` |
| Theorem 3 (Sparse-`IPS_{LIN'}` lower bound) | `theorem_3_sparse_ips_lower_bound` |
| Theorem 4 (Fixed-order roABP-`IPS_{LIN'}` lower bound) | `theorem_4_fixed_order_roabp_ips_lower_bound` |
| Theorem 5 (Any-order roABP & multilinear-formula-`IPS_{LIN'}`) | `theorem_5_any_order_roabp_ips_lower_bound`, `raz_general_multilinear_formula_lower_bound`, `ry_const_depth_multilinear_formula_lower_bound`, `theorem_5_full` |
| Theorem 6 (Constant-depth multilinear `IPS_{LIN'}` lower bound) | `theorem_6_constant_depth_ips_lower_bound` |
| Theorem 8 (Constant-depth non-multilinear `IPS_{LIN}` upper bound) | `theorem_8_constant_depth_ips_upper_bound` (and `theorem_8_counterexample_poly_s_p`) |
| Theorem 10 (Symmetric polynomial `IPS_{LIN}` upper bound) | `theorem_10_symmetric_ips_upper_bound` (and `theorem_10_counterexample_gf2`) |
| Lemma 11 (Multilinearization of products of `esymm`) | `lemma_11_prod_esymm_multilinearization` (and `lemma_11_counterexample_gf2`) |
| Theorem 12 (Ben-Or's formula for `esymm`) | `theorem_12_benOr_identity`, `theorem_12_benOr_formula` |
| Theorem 13 (Schwartz–Zippel / Polynomial Identity Lemma) | `theorem_13_polynomial_identity_lemma` |
| Theorem 15 (Hilbert's Nullstellensatz) | `theorem_15_hilbert_nullstellensatz` |
| Fact 16 (Top-degree coefficient of a multilinear polynomial) | `fact_16_top_coeff_multilinear` (and `fact_16_literal_counterexample`) |
| Lemma 17 (Full degree of random linear inverse) | `lemma_17_random_linear_inverse_degree` |
| Claim 18 (Monomial coefficient formula) | `claim_18_monomial_coeff` |
| Lemma 19 (All subset restrictions have full degree) | `lemma_19_all_restrictions_full_degree`, `lemma_19_exists_good_alpha`, `lemma_19_coeff_not_in_subfield` |
| Theorem 20 (Characteristic-zero constant-depth lower bound) | `theorem_20_charZero_constant_depth_lower_bound` |
| Theorem 21 (Forbes's set-multilinear projection) | `theorem_21_forbes_setMultilinear_projection_formula`, `theorem_21_forbes_setMultilinear_projection_circuit` |
| Lemma 22 (Relative-rank lower bound for knapsack inverses) | `lemma_22_rank_lower_bound_charZero`, `lemma_22_rank_lower_bound_posChar` |
| Lemma 23 (Random-restriction reduction to knapsack words) | `lemma_23_knapsack_random_restrictions` |
| Theorem 24 (Positive-characteristic constant-depth lower bound) | `theorem_24_posChar_constant_depth_lower_bound` |

## Formalization Notes

During formalization of `lipics-icalp-2025-22` (`doi:10.4230/LIPIcs.ICALP.2025.22`), the following statements required minor clarifications or additional hypotheses to hold verbatim; in each case a compiling witness under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) is included alongside the repaired theorem:

1. **Fact 16 sign factor (`paper.md:299–303`, `DegreeLowerBound.lean`)**: The printed formula for the top-degree coefficient of a multilinear polynomial `f` on `n` variables writes `∑_{a ∈ {0,1}^n} (-1)^{|a|} f(a)` without the outer `(-1)^n` factor. When `n` is odd and `char F ≠ 2`, the printed sign is negated (`fact_16_literal_counterexample` for `f = X 0` over `ℚ` with `n = 1`). Restoring the `(-1)^n` prefactor (`fact_16_top_coeff_multilinear`, `neg_one_pow_mul_top_coeff_multilinear`) recovers the exact identity without affecting non-vanishing or any downstream proof (Lemma 17, Claim 18, Lemma 19, Theorems 3–6).
2. **Theorem 8 size dependence on `D` and `k` (`paper.md:173–177`, `UpperBounds.lean`)**: The statement of Theorem 8 bounds the constant-depth `IPS_{LIN}` refutation size as `poly(s, p)` (where `s` is the sparsity of `f` and `p` is the characteristic), omitting explicit dependence on the degree `D` of `f` and the extension degree `k` (`|F| = p^k`). Because `f(x)` can depend on `D` variables (`s = 1`, `p = 2`, `k = 1`, `f = ∏ᵢ xᵢ`, where `sparsity f = 1`) and the Frobenius telescoping construction uses `k` iterated `p`-th power layers `L₀, …, L_{k-1}`, `theorem_8_counterexample_poly_s_p` witnesses that no `poly(s, p)` bound independent of `D` can hold even for `s = 1, p = 2, k = 1` (since `f` itself already mentions `D` distinct variables). Formalizing the intended `poly(s, p, D, k)` size bound (`theorem_8_constant_depth_ips_upper_bound`) completes the proof faithfully.
3. **Lemma 11 field-size requirement (`paper.md:231–237`, `SymmetricMultilinearization.lean`, `GF2Counterexamples.lean`)**: Lemma 11 states that the multilinearization of a product of `ℓ` elementary symmetric polynomials has a constant-depth circuit of size `poly(n, ℓ)` over any field `F`, using Ben-Or's interpolation (Theorem 12) in its proof. Over `GF(2)`, already the two-factor product `e_{2^r}(x)²` on `n = 2^{r+1} - 1` variables forces any witness `B₀(0, a)` to compute `exactWeight (2^r - 1) a`, which requires exponential `AC⁰[2]` circuit size by Razborov's middle-slice lower bound (`lemma_11_gf2_forces_exactWeight`, `lemma_11_counterexample_gf2`). Adding the interpolation hypothesis `|F| > n` (already required by Theorem 12) yields `lemma_11_prod_esymm_multilinearization` (explicit `SPFormula`s of depth `≤ 6`, `productDepth ≤ 2`, and size `O(n³ ℓ²)`).
4. **Theorem 10 field-size requirement (`paper.md:188`, `SymmetricUpperBounds.lean`, `GF2Counterexamples.lean`)**: Theorem 10 states a `poly(m, n)` constant-depth `IPS_{LIN}` upper bound for unsatisfiable symmetric systems over any field `F` using Ben-Or's formula and Lemma 11. Over `GF(2)`, the two-polynomial multilinear symmetric threshold system `(1[|x| ≥ k], 1[|x| ≤ k])` on `n = 2k` variables (`k = m - sliceLevel m`) has no common Boolean solution, yet any constant-depth `IPS_{LIN}` refutation yields an `AC⁰[2]` circuit passing Razborov's middle-slice rank test, forcing superpolynomial constant-depth circuit size (`theorem_10_counterexample_gf2`). Adding `|F| > n` yields `theorem_10_symmetric_ips_upper_bound` with depth `≤ 4` (`productDepth ≤ 1`) and size `O(m n² + n⁴)`.
5. **Lemma 19 leading-coefficient field (`paper.md:350–362`, `DegreeLowerBound.lean`)**: The printed "In particular" conclusion of Lemma 19 writes that the leading coefficient `c` of `f_{α, U}` belongs to `F \ {0}`, whereas `f_{α, U}` is a polynomial over the extension field `F'` and its leading coefficient lies in `F' \ {0}` (and need not lie in the base subfield `F`, witnessed explicitly by `lemma_19_coeff_not_in_subfield`). Formalizing `c ∈ F' \ {0}` (`lemma_19_all_restrictions_full_degree`, `lemma_19_exists_good_alpha`) matches the proof and every downstream application.
6. **Balanced-word sign convention (`paper.md:426–429, 456–458`, `KnapsackWord.lean`)**: For the relative-rank matrix `M_w(f)` in Lemma 22 to have its rows (indexed by positive positions) bounded by its columns (indexed by negative positions), `balancedWord_sum_le_zero_necessary` notes that a balanced word has total sum `∑ wᵢ ≤ 0`, aligning the `2 ^ (-|∑ w| / 2)` normalization with the `2 ^ (∑ wᵢ / 2)` convention used in Lemma 22 (`KnapsackRank.lean`).
