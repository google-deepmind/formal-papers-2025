# Dynamic Exponent Market Maker: Personalized Portfolio Manager and One Pool to Trade Them All

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains the Lean 4 formalization of the mathematical definitions, operations,
propositions, theorems, and examples from:

- **Wittawat Kositwattanarerk**, *"Dynamic Exponent Market Maker: Personalized Portfolio Manager and One Pool to Trade Them All"*, `arXiv:2507.22732v1` (*Blockchain: Research and Applications*, Volume 6, Issue 3, 2025, 100274).

## Formalization Notes

The notes below record minor typographical discrepancies identified in the compiled LaTeX source `PortfolioArXiV.tex` (`arXiv:2507.22732v1`), together with compiling counterexamples/witnesses (under standard Lean axioms) and repaired formalizations in `Papers/arxiv_2507_22732/`.

1. **Example 4.6 (`ex:one-sided2`, `PortfolioArXiV.tex:584`, `arXiv:2507.22732v1`) — Token-label misprints (`s` vs `t`)**
   - *Compiled source statement*: The literal text writes *"and Dave holds 1 LP token $s$. Dave's initial investment is 8 token $s$, which is worth \$80"*, and then concludes that Dave is entitled to *"32 token $t$"* in the post-arbitrage pool `((2.5, 64), (1, 2))`.
   - *Discrepancy and disproof*: Under the standing initial prices `($2, $10)`, `8` units of token `s` are worth `$16 ≠ $80`, and redeeming `1` LP token `s` (`![1, 0]`) from `((2.5, 64), (1, 2))` returns `(2.5, 0)` rather than `(0, 32)`. Formalized in `Papers.arxiv_2507_22732.example4_6_literal_text_disproof`.
   - *Repair*: Matching Example 4.3 (`ex:rate`, `PortfolioArXiV.tex:371`), Dave's one-sided deposit is `8` units of token `t` (`![0, 8]`, worth `$80`), minting `1` LP token `t` (`![0, 1]`), which redeems `32` units of token `t` worth `$160`. Formalized in `Papers.arxiv_2507_22732.example4_6_verification`.

2. **Example 4.7 (`ex:one-sided3`, `PortfolioArXiV.tex:592`, `arXiv:2507.22732v1`) — Cross-reference misprint (Example 4.5 vs Example 4.6)**
   - *Compiled source statement*: The literal text begins *"Continuing from Example 4.5, suppose that Carol redeems 0.2 LP token $s$ and 1 LP token $t$. The state of the pool would then be $\chi=((2,32),(0.8,1))$."*
   - *Discrepancy and disproof*: Example 4.5 (`ex:one-sided1`) has pool weights `(2, 4)` (both initially at `((40, 16), (2, 4))` and post-arbitrage at `((40 * 2^(2/3), 8 * 2^(2/3)), (2, 4))`), with Alice and Bob as liquidity providers; withdrawing `(0.2, 1)` LP tokens from either state leaves weights `(1.8, 3) ≠ (0.8, 1)`. Formalized in `Papers.arxiv_2507_22732.example4_7_literal_ref_disproof`.
   - *Repair*: The example continues from Example 4.6 (`ex:one-sided2`), whose post-arbitrage state is `((2.5, 64), (1, 2))` with Carol holding `(1, 1)` and Dave holding `(0, 1)`; withdrawing `(0.2, 1)` yields `((2, 32), (0.8, 1))`. Formalized in `Papers.arxiv_2507_22732.example4_7_verification`.

3. **Section 4.6 Geometric TWAP index-sign misprint (`PortfolioArXiV.tex:656`, `arXiv:2507.22732v1`)**
   - *Compiled source statement*: Immediately after declaring the historical pool states `(r^{(-k)}, w^{(-k)}), …, (r^{(-1)}, w^{(-1)}), (r^{(0)}, w^{(0)})` for the past `k` blocks and the current block, line 656 displays the geometric average with `w_t^{(-j)} / r_t^{(-j)}` over `j = -k, …, 0`.
   - *Discrepancy and witness*: Negating `j` over `j ∈ [-k, 0]` evaluates the block superscript `-j` to `{0, 1, …, k}` rather than the declared negative history indices `{-k, …, -1, 0}` whenever `k ≥ 1` (witnessed in `Papers.arxiv_2507_22732.twap_negative_index_erratum_witness`).
   - *Repair*: Using superscript `w_t^{(j)} / r_t^{(j)}` over `j = -k, …, 0` (equivalently `w_t^{(-j)} / r_t^{(-j)}` over `j = 0, …, k`), formalized in `Papers.arxiv_2507_22732.demmGeometricTWAP` and `Papers.arxiv_2507_22732.demmGeometricTWAP_lt_of_le_of_lt`.

## Source & Attribution

- **Title**: *Dynamic Exponent Market Maker: Personalized Portfolio Manager and One Pool to Trade Them All*
- **Author(s)**: Wittawat Kositwattanarerk
- **Copyright**: Copyright © 2025 Wittawat Kositwattanarerk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.22732 (`arXiv:2507.22732v1`); DOI: https://doi.org/10.1016/j.bcra.2025.100274; 2025, Volume 6, Issue 3
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable mathematical definitions, operations, propositions, theorems, and examples of
`arXiv:2507.22732v1` are formalized over universe-polymorphic finite token index types (`ι : Type*`
with `[Fintype ι]` where finite sums/products appear) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2507_22732`, exported via
`Papers/arxiv_2507_22732.lean`.

Minor typographical discrepancies in the compiled source `PortfolioArXiV.tex`
(Examples 4.6 and 4.7 and the Section 4.6 TWAP index sign `-j`) are documented in `## Formalization Notes`,
each paired with a compiling counterexample/witness and repaired formalization. Regarding the
Section 4.6 TWAP discussion (`PortfolioArXiV.tex:658–659`), note that literally setting
`w'_t = (r_t + Δr_t) G_t` does not always satisfy `w'_t ≥ w_t` when `r_t G_t < w_t` and `Δr_t` is
small (verified in `Papers.arxiv_2507_22732.demmTWAPProvideWeights_lt_current_weight_example`),
consistent with the paper's closing remark that the safeguard mechanisms remain subject to further
analysis.

## Section-to-Module Mapping

| Paper Section | Lean Module | Contents |
|:--- |:--- |:--- |
| Definitions (Sections 1–4) | `Papers/arxiv_2507_22732/Defs.lean` | Universe-polymorphic (`{ι : Type*}`) definitions and `@[simp]`/`_def` API for `IsPositiveVec`, `tokenMarketValue`, `poolMarketValue`, `HasTokenWeight`, `invariantFun`, CPMM/DEMM operations (`cpmmInitialize`, `cpmmTradeOut`, `cpmmTrade`, `cpmmProvide`, `cpmmWithdraw`, `demmInvariant`, `demmInitialize`, `demmTradeOut`, `demmTrade`, `demmProvide`, `demmWithdraw`), `spotPrice`, `IsExponentBalanced`, `IsNoArbitrage`, `DEMMValidState`, `demmTradeIn`, fee formulas (`demmFeeTradeOut`, `demmInputFee`, `demmWithheldOutputFee`), `netValueDivergence`, `relativeValueRatio`, Operation 4.8 (`demmAddToken`), Operation 4.9 (`demmSplitSubpool`, `demmSplitPool`), and TWAP (`demmGeometricTWAP`, `demmTWAPProvideWeights`). |
| Section 1 (Terminology and Notation) & Section 2 (Constant Product Market Maker) | `Papers/arxiv_2507_22732/CPMM.lean` | Non-vacuity and negative boundary checks (`hasTokenWeight_non_vacuous_example`, `not_hasTokenWeight_zero_weight`, `not_hasTokenWeight_neg_weight`, `not_isNoArbitrage_zero_price`); Operation 2.2 invariant preservation (`cpmmTrade_two_token_factor`, `invariantFun_cpmmTradeReserves`, `cpmmTradeReserves_fin_two_ones_mul`); Operations 2.3–2.4 spot-price and no-arbitrage invariance; Proposition 2.6 (`cpmm_isExponentBalanced_of_isNoArbitrage`, `isExponentBalanced_iff_isNoArbitrage`); strict and non-strict variational AM-GM optimality (`cpmm_poolMarketValue_le_of_invariantFun_eq`, `cpmm_poolMarketValue_lt_of_invariantFun_eq_of_ne`, `isExponentBalanced_iff_forall_invariantFun_eq_marketValue_le`); Example 2.7 (`example2_7_verification`). |
| Section 3 (Dynamic Exponent Market Maker) | `Papers/arxiv_2507_22732/DEMM.lean` | DEMM invariant and cancellation identities (`demmInvariant_demmInitialize`, `demmInvariant_demmTrade`, `demmWithdraw_demmProvide_cancel`); Proposition 3.5 (`DEMMValidState.pos_reserves_and_weights`, `demm_weights_eq_lp_in_circulation`, `demmValidState_non_vacuous_witness`); Proposition 3.6 (`demmInitialize_isExponentBalanced`, `demm_isExponentBalanced_of_isNoArbitrage`, `demmProvide_isExponentBalanced`, `demmProvide_isNoArbitrage`, `demmWithdraw_isExponentBalanced`, `demmWithdraw_isNoArbitrage`); Theorem 3.7 (`demm_deposit_value_ratio`, `demm_withdrawn_weight_normalized_eq`, `demm_preserves_deposit_value_ratio`, `demm_preserves_deposit_value_ratio_mul`, `demm_preserves_deposit_hasTokenWeight`, `demm_preserves_partial_deposit_hasTokenWeight`); Example 3.8 (`example3_8_verification`). |
| Subsections 4.1 (Price Impact from Liquidity Provision) & 4.2 (Transaction Fee) | `Papers/arxiv_2507_22732/PriceImpact.lean` | Proposition 4.1 (`spotPrice_demmProvide`, `spotPrice_demmWithdraw`); Calculus Claim (`one_add_lt_one_add_div_rpow`, `one_sub_lt_one_sub_div_rpow`); Theorem 4.2 (`demm_singleProvide_sell_invariant_lt`, `demm_singleProvide_buy_invariant_lt`, selling `demmTradeOut_le_demmProvide` / `_lt_*`, buying `demmTradeIn_demmProvide_le` / `_lt_*`); liquidity withdrawal converses (`demmTradeOut_demmWithdraw_*`, `demmTradeIn_*_demmWithdraw_*`); Example 4.3 and Figure 2 strict market dominance (`example4_3_verification`); Subsection 4.2 transaction fees and invariant growth (`demmFeeTradeOut_eq_cpmmTradeOut_mul`, `demmFeeTradeOut_eq_sub_withheldOutputFee`, `demmWithheldOutputFee_pos`, `demmFeeTradeOut_lt_cpmmTradeOut`, `demmFeeTrade_two_token_factor`, `demmFeeTrade_invariant_lt`). |
| Subsections 4.3 (Impermanent Loss) & 4.4 (Impermanent Gain) | `Papers/arxiv_2507_22732/ImpermanentLoss.lean` | Non-strict and strict pool impermanent loss (`pool_netValueDivergence_nonpos`, `pool_netValueDivergence_neg_of_ne`, `pool_netValueDivergence_eq_zero_iff`, `pool_netValueDivergence_neg_of_not_isExponentBalanced`, `pool_netValueDivergence_neg_of_relPrice_ne`, `pool_relativeValueRatio_le_one`, `pool_relativeValueRatio_lt_one_of_ne`); CPMM LP share invariance (`cpmm_share_relativeValueRatio_eq`, `cpmm_share_netValueDivergence_nonpos`, `cpmm_share_netValueDivergence_neg_of_ne`); multi-LP divergence conservation (`demm_multi_lp_divergence_sum`, `demm_two_lp_impermanent_gain_implies_worse_loss`); Examples 4.4–4.5 and Figures 2–4 bounds/orderings (`example4_4_verification`, `example4_5_verification`, `example4_5_figure4_ordering`); literal formalization notes disproofs and repaired verifications for Examples 4.6–4.7 (`example4_6_literal_text_disproof`, `example4_6_verification`, `example4_7_literal_ref_disproof`, `example4_7_verification`). |
| Subsections 4.5 (Token Addition and Removal) & 4.6 (Flash Loan Attack) | `Papers/arxiv_2507_22732/RisksAndExtensions.lean` | Operation 4.8 Add token (`demmAddToken_lp_minted_eq`, `demmAddToken_isExponentBalanced`, `demmAddToken_isNoArbitrage`); Operation 4.9 Split pool over `Finset` partitions (`demmSplitSubpool_isExponentBalanced`, `demmSplitSubpool_isNoArbitrage`, `demmSplitSubpool_withdrawnTokens`, `demmSplitSubpool_demmWithdraw`, `demmSplitPool_invariantFun_mul`, `demmSplitPool_poolMarketValue_add`) and full coordinate withdrawal domain departure (`demmWithdraw_full_coord_zero`, `demmWithdraw_full_coord_not_isPositiveVec`, `demmWithdraw_full_coord_not_isPositiveVec_reserves`, `demmWithdraw_full_coord_not_validState`); Example 4.10 Flash Loan Attack with dollar accounting (`example4_10_verification`); Geometric TWAP dampening, caveat example, and Section 4.6 index-formalization note witness (`demmGeometricTWAP_pos`, `demmTWAPProvideWeights_pos`, `demmTWAPProvideWeights_const`, `demmGeometricTWAP_lt_of_le_of_lt`, `demmTWAPProvideWeights_lt_current_weight_example`, `twap_negative_index_erratum_witness`). |
