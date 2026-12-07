# Logically Contractive Mappings: Fixed Points and Event-Indexed Rates (`arXiv:2508.07059`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Faruk Alpay and Taylan Alpay, *Logically Contractive Mappings: Fixed Points and Event-Indexed Rates* (`arXiv:2508.07059`).

## Formalization Notes

The following minor issues were identified in `arXiv:2508.07059` during formalization. Each entry includes a verified counterexample and the corresponding adjusted formulation, all proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers/arxiv_2508_07059/VariableFactor.lean`.

1. **Definition 4.1 (Section 4, `arXiv:2508.07059`) — Stepwise vs. cumulative formulation.**
   - **Source statement:** After defining variable-factor logical contractiveness via the cumulative bound $d(T^{n_k} x, T^{n_k} y) \le \Lambda_k d(x, y)$ ($\Lambda_k = \prod_{i=1}^k \lambda_i$), the paper states that this is *"Equivalently"* given by the stepwise inequalities $d(T^{n_k} x, T^{n_k} y) \le \lambda_k d(T^{n_{k-1}} x, T^{n_{k-1}} y)$ ($k \ge 2$) and $d(T^{n_1} x, T^{n_1} y) \le \lambda_1 d(x, y)$.
   - **Counterexample:** The stepwise condition implies the cumulative bound, but the converse does not hold even when $\Lambda_k \to 0$. On the complete metric space $\mathbb{R} \times \mathbb{R}$ (product/sup metric), $T(u, v) = (v, u/2)$ is nonexpansive and satisfies the cumulative bound along $n_k = k + 1$ with $\lambda_{2j} = 1$, $\lambda_{2j+1} = 1/2$ ($\Lambda_k \to 0$), yet fails the stepwise bound at $k = 0$ for $x = (1, 0), y = (0, 0)$ (`Papers.arxiv_2508_07059.not_stepwise_of_isVariableLogicallyContractiveWith`); in fact, every stepwise factor sequence $(\lambda'_k)$ in $(0, 1]$ along the same schedule $n_k = k + 1$ must satisfy $\lambda'_k = 1$ for all $k$ (`Papers.arxiv_2508_07059.exists_vlc_tendsto_zero_no_strict_stepwise_factors`).
   - **Repair:** Retain the cumulative bound as the definition (`Papers.arxiv_2508_07059.IsVariableLogicallyContractiveWith`) and state the stepwise condition as a sufficient one-way implication (`Papers.arxiv_2508_07059.IsVariableLogicallyContractiveWith.of_stepwise`).

2. **"Fixed point for VLC" and Theorem 4.2 (Section 4, `arXiv:2508.07059`) — Missing strict-event hypothesis $\exists k, \Lambda_k < 1$.**
   - **Source statement:** Immediately after Definition 4.1 (which allows $\lambda_k \in (0, 1]$ for all $k \ge 1$), the paragraph *"Fixed point for VLC"* defines $k_\ast := \min\{k \ge 1 : \Lambda_k < 1\}$ and asserts that $T^{n_{k_\ast}}$ is a Banach contraction with a unique fixed point $z$, without explicitly assuming $\{k \ge 1 : \Lambda_k < 1\}$ is nonempty.
   - **Counterexample:** Under Definition 4.1 as stated, the translation $T(x) = x + 1$ on $\mathbb{R}$ with $\lambda_k \equiv 1$ and $n_k = k + 1$ is VLC with $\Lambda_k = 1$ for every $k$, has no strict event $k_\ast$, and has no fixed point (`Papers.arxiv_2508_07059.exists_vlc_no_strict_event_no_fixedPt`).
   - **Repair:** Add the sharp hypothesis $\exists k, \Lambda_k < 1$ (equivalently $\exists k, \lambda_k < 1$, proved in `Papers.arxiv_2508_07059.exists_cumFactor_lt_one_iff_exists_lam_lt_one`) to `firstStrictEvent`, `fixedPoint`, `fixedPoint_isFixedPt`, `fixedPoint_unique`, `dist_iterate_event_le`, and `dist_iterate_le_of_bdd_gap`. For Theorem 4.2(2), the assumption $\Lambda_k \to 0$ automatically implies $\exists k, \Lambda_k < 1$ (`Papers.arxiv_2508_07059.IsVariableLogicallyContractiveWith.exists_cumFactor_lt_one_of_tendsto_zero`), so `tendsto_iterate_of_tendsto_cumFactor` requires no extra hypothesis.

3. **Remark 4.4 (Section 4, `arXiv:2508.07059`) — Starting index for $\lambda_k = 1 - 1/k^2$.**
   - **Source statement:** Remark 4.4 states that taking $\lambda_k = 1 - \frac{1}{k^2}$ yields $\sum -\ln \lambda_k < \infty$ and $\Lambda_k \downarrow \Lambda_\ast > 0$.
   - **Counterexample:** Under Section 4's $1$-based indexing $k \ge 1$, the $k = 1$ factor is $\lambda_1 = 1 - 1/1^2 = 0 \notin (0, 1]$, forcing $\Lambda_k = \prod_{i=1}^k (1 - 1/i^2) = 0$ for all $k \ge 1$ (`Papers.arxiv_2508_07059.cumFactor_one_sub_inv_sq_from_one_eq_zero`).
   - **Repair:** Index the sequence from $k \ge 2$, i.e., $\lambda_i = 1 - \frac{1}{(i + 2)^2}$ in $0$-based indexing, for which $\sum_{i=0}^\infty -\ln \lambda_i < \infty$ (`Papers.arxiv_2508_07059.summable_neg_log_one_sub_inv_sq`) and $\Lambda_k = \frac{k + 3}{2(k + 2)} \downarrow \frac{1}{2} > 0$ (`Papers.arxiv_2508_07059.half_le_cumFactor_one_sub_inv_sq`, `Papers.arxiv_2508_07059.tendsto_cumFactor_one_sub_inv_sq`).

## Source & Attribution

- **Title**: *Logically Contractive Mappings: Fixed Points and Event-Indexed Rates*
- **Author(s)**: Faruk Alpay, Taylan Alpay
- **Copyright**: Copyright © 2025 Faruk Alpay, Taylan Alpay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.07059 (`arXiv:2508.07059v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Notes

Every definition, theorem, corollary, lemma, proposition, example, remark, and figure construction in `arXiv:2508.07059` is formalized inside `namespace Papers.arxiv_2508_07059` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Three minor issues in Section 4 (the reverse implication of the stepwise formulation in Definition 4.1, the missing strict-event hypothesis $\exists k, \Lambda_k < 1$ for $k_\ast$ and fixed-point existence, and the $k = 1$ start index in Remark 4.4) are accompanied by verified counterexamples and adjusted formulations documented in `## Formalization Notes`.

Formalization conventions:
- Ambient complete metric spaces are explicitly equipped with `[Nonempty Y]` when asserting existence of a fixed point (matching the standard convention in metric fixed-point theory, as the empty metric space has no points).
- Event schedules $(n_k)_{k \in \mathbb{N}}$ are indexed from $0$ (`n 0` corresponds to $n_1 \ge 1$) with `StrictMono n` and `1 ≤ n 0`.

## Module Map

- [`Papers/arxiv_2508_07059.lean`](Papers/arxiv_2508_07059/) — Umbrella module re-exporting all submodules.
- [`Papers/arxiv_2508_07059/Basic.lean`](Papers/arxiv_2508_07059/Basic.lean) — Global Lipschitz constants (`eLipConst`, `lipConst`, `eLipConst_le_iff_lipschitzWith`), logically contractive mappings (`IsLogicallyContractiveWith`, `IsLogicallyContractive`, Definition 2.1), Banach-type fixed-point existence, uniqueness, global iterate convergence, and eventwise geometric bounds (Theorem 2.2), role of completeness (Remark 2.3), iteration-count rates under bounded event gaps (Corollary 2.4), canonical periodic schedules (Lemma 2.5), explicit per-iterate rates (Corollary 2.6), and characterization via a strictly contractive iterate (Remark 2.8).
- [`Papers/arxiv_2508_07059/ExamplesAndComparisons.lean`](Papers/arxiv_2508_07059/ExamplesAndComparisons.lean) — Piecewise linear contraction $t : \mathbb{R} \to \mathbb{R}$ (`piecewiseContractMap`, Figure 1), coordinatewise lift to $\ell^\infty(\mathbb{N})$ (`linftyPiecewiseMap`, Example 2.9), non-contraction witnesses (`not_contractingWith_piecewiseContractMap`, `not_contractingWith_linftyPiecewiseMap`), Goebel–Kirk asymptotically nonexpansive self-maps (`IsAsymptoticallyNonexpansive`, bridged to `IsAsymptoticallyNonexpansiveOn`), mutual incomparability among logically contractive, Meir–Keeler, and asymptotically nonexpansive maps (Proposition 3.1), and the explicit iterate bound for $T^2 \equiv 0$ (Example 3.2).
- [`Papers/arxiv_2508_07059/VariableFactor.lean`](Papers/arxiv_2508_07059/VariableFactor.lean) — Cumulative contraction products (`cumFactor`), variable-factor logically contractive mappings (`IsVariableLogicallyContractiveWith`, `IsVariableLogicallyContractive`, Definition 4.1), first strict contraction event $k_\ast$ (`firstStrictEvent`, `firstStrictEvent_min`), fixed-point and rate theorem (Theorem 4.2), logarithmic product–sum divergence criterion $\Lambda_k \to 0 \iff \sum_k -\ln \lambda_k = \infty$ (Lemma 4.3), borderline and non-necessity witnesses (Remark 4.4, `tendsto_cumFactor_one_sub_inv_sq`), and Section 4 formalization notes counterexamples.
