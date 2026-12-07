# Non-Linear Function Computation Broadcast (`arXiv:2502.13688v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Mohammad Reza Deylam Salehi, Vijith Kumar Kizhakke Purakkal, and Derya Malak**, *"Non-Linear Function Computation Broadcast"*, `arXiv:2502.13688v1`.

> **Important notice (refuted source claims):** Three key claims in `arXiv:2502.13688v1` are mathematically false as stated under the paper's own standing hypotheses and are formally **disproved** under standard Lean axioms in this formalization (see [Formalization Notes](#formalization-notes)):
> 1. The claimed vector-based broadcast rate $R_M \le 1 + \frac{2}{3}\log_3 2 \approx 1.42 < 1.5$ in Example 2 (Eq. 8, `main_V_online.tex:363-368, 64, 372-373`); every lossless $n$-block scheme on Example 2 satisfies $\frac{1}{n} H_3(M) \ge \frac{3}{2}$.
> 2. The claimed $n$-block converse $R_{\mathrm{con}} \le R$ in Theorem 1 (Eq. 10, `main_V_online.tex:397, 455-465`); on Example 2, $R_{\mathrm{con}} \ge 2 - \frac{2}{3}\log_3 2 > \frac{3}{2}$ while the paper's 2-slot split scheme achieves normalized rate $\frac{3}{2}$.
> 3. The claimed converse bound $H_q(f'_1, \dots, f'_K) \le R$ (Eq. 12) via $H_q(f'_1, \dots, f'_K \mid M) = 0$ (Eq. 13) in Proposition 1 and its $1.45$-bit evaluation on Example 1 (`main_V_online.tex:485-514, 554`); Eq. (13) forces every such $f'$ to be constant (entropy $0$), and randomized MIS coding operationally achieves rates strictly below $1.45$ bits (down to $2 - \frac{3}{8}\log_2 3 \approx 1.4056$ bits) on Example 1.
>
> All sound definitions, constructions, operational achievability results, valid converse bounds, examples, and disproofs are formalized without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Non-Linear Function Computation Broadcast*
- **Author(s)**: Mohammad Reza Deylam Salehi, Vijith Kumar Kizhakke Purakkal, Derya Malak
- **Copyright**: Copyright © 2025 Mohammad Reza Deylam Salehi, Vijith Kumar Kizhakke Purakkal, Derya Malak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.13688 (`arXiv:2502.13688v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all sound definitions, constructions, operational coding theorems, valid converse bounds, and examples in Sections II, III, and IV of `arXiv:2502.13688v1`, together with formal disproofs of the three refuted claims above, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2502_13688`:

1. **Base-$q$ Information Calculus (`InfoCalculus.lean`)**:
   - Base-$q$ discrete Shannon entropy $H_q(U)$, conditional entropy $H_q(U \mid V)$, mutual information $I_q(U; V)$, and conditional mutual information $I_q(U; V \mid W)$ on `PMF`, built on `PaperLib.InformationTheory.Entropy`.
   - Chain rules, nonnegativity, subadditivity, submodularity, support-level characterization of $H_q(U \mid V) = 0$ ($q \ge 2$), exact factorization characterization of $I_q(U; V \mid W) = 0$ ($q \ge 2$), deterministic encoding identity Eq. (5), i.i.d. product-distribution entropy additivity and coordinate independence, and uniform fiber-counting formulas.

2. **System Model, Characteristic Graphs, and Union Broadcast Graphs (Section II, `CharacteristicGraph.lean`)**:
   - Definition 1: point-to-point source characteristic graph $G_f$ (`charGraph`), maximal independent sets $\Gamma(G)$ (`maxIndepSetFinset`), extension of independent sets to maximal independent sets, unambiguous fiber decoding on independent sets, and the Orlitsky–Roche point-to-point rate functional `pointToPointRate` (Eq. 2) with exact Markov chain factorization $W - X - Y$ equivalent to $I_q(Y; W \mid X) = 0$.
   - Definition 2: union graph $G_{f_1 \cup f_2} = G_{f_1} \sqcup G_{f_2}$ (Eq. 3), $n$-th OR power using canonical `SimpleGraph.orPow` from `PaperLib.InformationTheory.Entropy.GraphEntropy.OrProduct`, the $K$-user computation broadcast model `BroadcastModel` (carrying `2 ≤ base`, plus `BroadcastModel.ofDatasets`), lossless recovery Eq. (1) in single-letter, joint-channel, and $n$-block i.i.d. forms, user characteristic graphs `userCharGraph`, broadcast union graph `broadcastGraph`, and proofs that independent-set and deterministic/randomized MIS channels satisfy Eq. (1) (Eq. 4).

3. **Operational Compress-and-Bin Achievability (Section IV, `Achievability.lean`)**:
   - Operational $n$-block broadcast codes (`BroadcastCode`), joint decoding error probability (`BroadcastCode.errorProb`), and asymptotically vanishing error achievability (`BroadcastModel.IsAchievableRate`).
   - Full operational proof of Theorem 1's achievability half (`BroadcastModel.isAchievableRate_of_isValidMISChannel`, `main_V_online.tex:396-449`): strong typicality, empirical-count LLN via `InformationTheory.sum_pi_centered_sq`, covering bound, packing bound, independent uniform random binning, coordinatewise MIS decoding, and probabilistic extraction of a deterministic codebook achieving arbitrarily small error probability at any rate $R > \max_{i \in [K]} I_q(X; W \mid \mathcal{S}_i)$.

4. **Main Rate Bounds and Valid Converses (Section IV, `RateBounds.lean`)**:
   - **Theorem 1 (`\label{theo-inner-and-outer}`, Eqs. 9–11)**: `BroadcastModel.achievableRate` ($R_{\mathrm{ach}}$, Eq. 9), `BroadcastModel.converseRate` ($R_{\mathrm{con}}$, Eq. 10), single-letter equality $R_{\mathrm{ach}} = R_{\mathrm{con}}$, operational achievability for every $R > R_{\mathrm{ach}}$ (`BroadcastModel.isAchievableRate_of_achievableRate_lt`), compress-and-bin rate reduction Eq. (11), $n$-block auxiliary-variable chain ($U_{i, t} = (M, X_{[N]}^{t-1}, \mathcal{S}_{i, t+1}^n)$), and the valid per-user Orlitsky–Roche $n$-block converse $\sup_i R_i^{\mathrm{p2p}} \le \frac{1}{n} H_q(M)$ (`BroadcastModel.sup_userPointToPointRate_le_block_entropyBase_div`).
   - **Proposition 1 (`\label{prop-lower-bound-mutual-info}`, Eqs. 12–15)**: algebraic mutual-information derivation under an explicit $H_q(f'_i \mid M) = 0$ premise, and valid side-information-conditioned converses $H_q(f_i \mid \mathcal{S}_i) \le H_q(M)$ and $H_q(f_{[K]} \mid \mathcal{S}_{[K]}) \le H_q(M)$ under Eq. (1).
   - **Proposition 2 (`\label{prop-genie}`, Eq. 16)**: single-letter and normalized $n$-block genie-aided converse bounds (`BroadcastModel.genieRate`, `BroadcastModel.genieRatePerm`, `BroadcastModel.block_genieRatePerm_eq_mul`, `BroadcastModel.genieRatePerm_le_block_entropyBase_div`).

5. **Example 1: 3-User Boolean Non-Linear Model (Sections III-A & IV, `Example1.lean`)**:
   - Exact Figure 2 edge sets ($3, 3, 7, 13$ edges), 6-element $\Gamma(G_{\cup_{i=1}^3 f_i})$ (Eq. 7), Table I MIS encoding achieving $3/2$ bits (Eq. 6), proof of optimality of $3/2$ over all deterministic MIS encodings, 2-bit Slepian–Wolf comparison, randomized MIS channel `example1RandChannel` operationally achieving $< 1.45 < 3/2$ bits (down to $2 - \frac{3}{8}\log_2 3$), direct link of `BroadcastModel.genieRatePerm` to Eq. (17) ($\frac{7}{4} - \frac{3}{8}\log_2 3$), and Proposition 1 Eq. (13) refutations.

6. **Example 2: 3-User Linear $\mathbb{F}_3$ Model (Section III-B, `Example2.lean`)**:
   - Pairwise compatible linear combinations $Z_{12}, Z_{13}, Z_{23}$, 2-slot split broadcast scheme (unnumbered `\label{ex-lineaer-rate-split}`) achieving `SatisfiesBlockRecovery 2` at normalized rate $3/2$, 9 affine MISs in $\Gamma(G_{\cup_{i=1}^3 f_i})$, exact entropy $H_3(W) = 2$ and regime-indicator decomposition, universal $n$-block converse $H_3(M)/n \ge 3/2$ refuting Eq. (8), single-letter $R_{\mathrm{con}} \ge 2 - \frac{2}{3}\log_3 2 > 3/2$ refuting Theorem 1's $n$-block converse claim (Eq. 10), and Proposition 1 Eq. (13) refutation.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section II, base-$q$ entropy & Eq. (5) | `Papers/arxiv_2502_13688/InfoCalculus.lean` | `entropyBase`, `condEntropyBase`, `mutualInfoBase`, `condMutualInfoBase`, `condEntropyBase_eq_zero_iff_support`, `condMutualInfoBase_eq_zero_iff_factor`, `entropyBase_submodular`, `condMutualInfoBase_self_comp_eq_condEntropyBase` |
| Section II, Eq. (1), Def. 1–2, Eqs. (2)–(4) | `Papers/arxiv_2502_13688/CharacteristicGraph.lean` | `charGraph`, `maxIndepSetFinset`, `unionGraph`, `BroadcastModel`, `BroadcastModel.SatisfiesRecovery`, `BroadcastModel.SatisfiesBlockRecovery`, `BroadcastModel.broadcastGraph`, `BroadcastModel.IsValidMISChannel`, `IsValidPointToPointMISChannel`, `pointToPointRate`, `BroadcastModel.userPointToPointRate` |
| Section IV-A, Theorem 1 operational achievability | `Papers/arxiv_2502_13688/Achievability.lean` | `BroadcastCode`, `BroadcastCode.errorProb`, `BroadcastModel.IsAchievableRate`, `BroadcastModel.isAchievableRate_of_isValidMISChannel` |
| Section IV-A–C, Theorem 1 functionals (Eqs. 9–11), valid p2p converse, Prop. 1 algebraic/valid bounds (Eqs. 12–15), Prop. 2 (Eq. 16) | `Papers/arxiv_2502_13688/RateBounds.lean` | `BroadcastModel.achievableRate`, `BroadcastModel.converseRate`, `BroadcastModel.achievableRate_eq_converseRate`, `BroadcastModel.isAchievableRate_of_achievableRate_lt`, `BroadcastModel.block_condMutualInfoBase_eq_auxU`, `BroadcastModel.sup_userPointToPointRate_le_block_entropyBase_div`, `BroadcastModel.genieRatePerm`, `BroadcastModel.genieRatePerm_le_block_entropyBase_div` |
| Section III-A & IV, Example 1, Fig. 2, Table I, Eqs. (6)–(7), Eq. (17), Prop. 1 disproof | `Papers/arxiv_2502_13688/Example1.lean` | `example1Model`, `example1Model_nonvacuous`, `edgeFinset_example1_broadcastGraph`, `maxIndepSetFinset_example1`, `example1Table1W`, `max_condEntropyBase_example1Table1W`, `max_condEntropyBase_example1Table1W_le_of_isValidMISEncoding`, `example1RandChannel`, `example1Model_achievableRate_lt_145`, `example1Model_exists_isAchievableRate_lt_145`, `example1Model_genieRatePerm_eq`, `example1_prop1_eq13_forces_const` |
| Section III-B, Example 2, Eq. (8), universal converse & Theorem 1 / Prop. 1 disproofs | `Papers/arxiv_2502_13688/Example2.lean` | `example2Model`, `example2Model_nonvacuous`, `example2SplitBlockMsg`, `example2SplitBlockMsg_satisfiesBlockRecovery`, `entropyBase_example2MISW`, `entropyBase_example2MISW_eq_regime_add_weighted`, `example2_block_converse_three_halves`, `example2_refutes_vectorBased_rate_claim`, `example2_converseRate_ge`, `theorem1_converseRate_not_block_lower_bound`, `example2_prop1_eq13_forces_const` |

## Formalization Notes

This document records mathematical discrepancies found in the compiled LaTeX source (`main_V_online.tex`, `arXiv:2502.13688v1`) during formalization. Each disproof below is proved under **standard Lean axioms only** (`propext`, `Classical.choice`, `Quot.sound`) without `sorry`, under all standing and local hypotheses of `arXiv:2502.13688v1`, accompanied by a standing-hypothesis non-vacuity witness.

**Downstream results omitted (depend on refuted claims):** the claimed vector-based broadcast rate $R_M \le 1.42$ bits in Example 2 (Eq. 8) and Section I/III comparisons asserting improvement over the $1.5$-bit scheme (`\label{ex-linear-comp-jafar}`, `main_V_online.tex:64, 363-368, 372-373`, refuted by `Papers.arxiv_2502_13688.example2_refutes_vectorBased_rate_claim`); the claimed $n$-block converse inequality $R_{\mathrm{con}} \le R$ in Theorem 1 (Eq. 10, `main_V_online.tex:397, 455-465`, refuted by `Papers.arxiv_2502_13688.theorem1_converseRate_not_block_lower_bound`); and the claimed unconditional converse $H_q(f'_1, \dots, f'_K) \le R$ from Eq. (1) in Proposition 1 (Eqs. 12–15) together with the claimed $1.45$-bit lower bound on Example 1 (`\label{prop-lower-bound-mutual-info}`, `main_V_online.tex:485-514, 554-556`, refuted by `Papers.arxiv_2502_13688.example1_refutes_prop1_eq13` and `Papers.arxiv_2502_13688.example1_refutes_prop1_145_lower_bound`).

---

### 1. Example 2: Vector-Based Broadcast Rate Claim (`\label{ex-linear-comp-jafar}`, Eq. 8, `main_V_online.tex:363-368`, echoed at `main_V_online.tex:64` and `main_V_online.tex:372-373`)

### Source Claim
In Example 2 (`main_V_online.tex:363-368`, Eq. 8), for the 3-user linear computation broadcast model over $\mathbb{F}_3^3$ with uniform $(X_1, X_2, X_3)$, side information $\mathcal{S}_i = X_i$, and demands $f_1 = X_2 + X_3$, $f_2 = X_1 + X_3$, $f_3 = X_1 + 2 X_2$, the paper defines a regime-dependent MIS encoding using $M_1 = X_1 + X_3$ when $X_2 = 0$ (probability $1/3$, $H_3(M_1) = 1$) and $\mathbf{M}_2 = (X_1 + X_2 + X_3, X_2)$ when $X_2 \in \{1, 2\}$ (probability $2/3$, $H_3(\mathbf{M}_2) = \log_3 6 \approx 1.6309$), and concludes:
$$R_M \le \frac{1}{3} H_3(M_1) + \frac{2}{3} H_3(\mathbf{M}_2) = 1 + \frac{2}{3}\log_3 2 \approx 1.42 < 1.5\text{ bits}.$$

### Mathematical Discrepancy
1. **Omitted regime-indicator entropy**: Users $1$ and $3$ do not observe $X_2$, so they do not know which regime ($X_2 = 0$ vs. $X_2 \ne 0$) occurred unless the broadcast message conveys that indicator. Adding the indicator entropy $H_3(\mathbf{1}_{X_2 = 0}) = 1 - \frac{2}{3}\log_3 2 \approx 0.5794$ raises the actual entropy of the MIS variable `example2MISW` to $H_3(W) = 2$ (proved in `Papers.arxiv_2502_13688.entropyBase_example2MISW` and `Papers.arxiv_2502_13688.entropyBase_example2MISW_eq_regime_add_weighted`).
2. **Universal $n$-block converse $\frac{1}{n} H_3(M) \ge \frac{3}{2}$**: In fact, *no* lossless $n$-block broadcast scheme (linear or non-linear, for any $n \ge 1$) can achieve a rate below $\frac{3}{2}$ base-3 symbols per source realization on Example 2. Using pairwise compatible functions $Z_{12} = X_1 + X_2 + X_3$, $Z_{13} = X_1 + 2 X_2 + 2 X_3$, $Z_{23} = X_1 + 2 X_2 + X_3$ and submodularity of entropy:
   - Each pair $(i, j)$ gives $2 H_3(M) \ge H_3(M, Z_{ij}^n) + n$.
   - Since $(Z_{12}, Z_{13}, Z_{23})$ is invertible over $\mathbb{F}_3^3$, submodularity gives $H_3(M, Z_{12}^n) + H_3(M, Z_{13}^n) + H_3(M, Z_{23}^n) \ge 2 H_3(M) + 3n$.
   - Summing yields $6 H_3(M) \ge 2 H_3(M) + 6n$, hence $\frac{1}{n} H_3(M) \ge \frac{3}{2}$.

### Formalized Disproofs & Witness
- `Papers.arxiv_2502_13688.example2_block_converse_three_halves`: proves $\frac{3}{2} \le \frac{1}{n} H_3(M)$ for every $n \ge 1$ and every finite-valued $M$ satisfying `example2Model.SatisfiesBlockRecovery n M`.
- `Papers.arxiv_2502_13688.example2_refutes_vectorBased_rate_claim`: proves no $n$-block lossless message ($n \ge 1$) achieves normalized rate $\le 1 + \frac{2}{3}\log_3 2$.
- `Papers.arxiv_2502_13688.example2Model_nonvacuous`: standing-hypothesis non-vacuity witness.

---

### 2. Theorem 1: Single-Letter Converse $R_{\mathrm{con}}$ Is Not an $n$-Block Lower Bound (`\label{theo-inner-and-outer}`, Eq. 10, `main_V_online.tex:397, 455-465`)

### Source Claim
Theorem 1 (`main_V_online.tex:397`, Eq. 10) asserts that the broadcast communication rate is lower-bounded by the single-letter optimization
$$R_{\mathrm{con}} = \min_{p(u \mid x_{[N]})} \max_{i \in [K]} I_q(X_{[N]}; U \mid \mathcal{S}_i),$$
where $U$ is a single user-independent auxiliary random variable enabling lossless recovery $H_q(f_i \mid U, \mathcal{S}_i) = 0$ for all $i \in [K]$.

### Mathematical Discrepancy
1. **Proof gap (`main_V_online.tex:457-464`)**: In steps (d)–(e) of the converse proof, the source text literally writes $U_t = (M, X_{[N]}^{t-1}, \mathcal{S}_i^{t-1})$ (having dropped $\mathcal{S}_{i, t+1}^n$ in step (d)), while the exact chain-rule variable from step (c) is $U_{i, t} = (M, X_{[N]}^{t-1}, \mathcal{S}_{i, t+1}^n)$; in either form, the auxiliary variable depends on the user index $i$. Consequently, the chain proves the valid per-user Orlitsky–Roche lower bound $\max_{i \in [K]} R_i^{\mathrm{p2p}} \le \frac{1}{n} H_q(M)$ (`Papers.arxiv_2502_13688.BroadcastModel.sup_userPointToPointRate_le_block_entropyBase_div`), where each user $i$ may choose its own auxiliary channel $W_i$, rather than a single shared auxiliary variable $U$ across all users.
2. **Counterexample on Example 2**: On Example 2 (`example2Model`), every independent set $A$ of $G_{\cup_{i=1}^3 f_i}$ and every $x \in A$ satisfy $\prod_{i=0}^2 |A \cap \{y : y_i = x_i\}| \le 4$ (`Papers.arxiv_2502_13688.example2_indepSet_slice_prod_le_four`). Averaging $I_3(X; U \mid X_i) = 2 - H_3(X \mid U, X_i)$ over $i \in [3]$ implies that every finite-alphabet single-letter lossless channel $P_{X, U}$ satisfies
   $$\max_{i \in [3]} I_3(X; U \mid X_i) \ge 2 - \frac{2}{3}\log_3 2 \approx 1.5794 > \frac{3}{2},$$
   so $R_{\mathrm{con}} > \frac{3}{2}$. Meanwhile, the paper's own 2-slot split broadcast scheme (`Papers.arxiv_2502_13688.example2SplitBlockMsg`) satisfies `example2Model.SatisfiesBlockRecovery 2` with normalized rate $\frac{1}{2} H_3(M) = \frac{3}{2} < R_{\mathrm{con}}$.

### Formalized Disproofs & Valid Companion Results
- `Papers.arxiv_2502_13688.theorem1_converseRate_not_block_lower_bound`, `Papers.arxiv_2502_13688.example2_indepSet_slice_prod_le_four`, `Papers.arxiv_2502_13688.example2_le_max_condMutualInfoBase_of_satisfiesJointRecovery`, `Papers.arxiv_2502_13688.example2_converseRate_ge`, `Papers.arxiv_2502_13688.example2_three_halves_lt_converseRate`: formal disproof that $R_{\mathrm{con}}$ lower-bounds $n$-block rates.
- `Papers.arxiv_2502_13688.BroadcastModel.achievableRate_eq_converseRate`: proves that single-letter $R_{\mathrm{ach}} = R_{\mathrm{con}}$.
- `Papers.arxiv_2502_13688.BroadcastModel.sup_userPointToPointRate_le_block_entropyBase_div`: valid $n$-block per-user point-to-point converse recovered from the proof's $U_{i, t}$ chain.
- `Papers.arxiv_2502_13688.example2Model_nonvacuous`: standing-hypothesis non-vacuity witness.

---

### 3. Proposition 1: Unconditional Recovery Step Eq. (13) and $1.45$-Bit Bound on Example 1 (`\label{prop-lower-bound-mutual-info}`, Eqs. 12–15, `main_V_online.tex:485-514, 554-556`)

### Source Claim
Proposition 1 (`main_V_online.tex:485-514`) introduces conditional variables $f'_i = f_i \mid \mathcal{S}_i$ and asserts that any broadcast message $M$ satisfying Eq. (1) ($H_q(f_i \mid M, \mathcal{S}_i) = 0$) satisfies $H_q(f'_1, \dots, f'_K \mid M) = 0$ (Eq. 13), yielding a rate lower bound $H_q(f'_1, \dots, f'_K) \le H_q(M) \le R$ (Eq. 12). At `main_V_online.tex:554`, this bound is reported to evaluate to $1.45$ bits on Example 1.

### Mathematical Discrepancy
1. **Eq. (13) forces triviality under Eq. (1)**: In standard probability theory, $f_i \mid \mathcal{S}_i$ is a family of conditional distributions rather than a single random variable on the source space. Moreover, if *any* random variable $f'$ on the source space satisfies $H_q(f' \mid M) = 0$ for every lossless single-letter message $M$, then $f'$ must be constant on every independent set of $G_{\cup_{i=1}^K f_i}$. On both Example 1 and Example 2, the complement of $G_{\cup_{i=1}^3 f_i}$ is connected, forcing $f'$ to be constant with $H_q(f') = 0$.
2. **Alternative literal readings also fail on Example 1**: The unconditioned joint demand entropy is $H_2(f_1, f_2, f_3) = \frac{7}{4} = 1.75 > 1.5 = H_2(W_{\text{Table I}})$ (violating the converse direction), while conditioning on pooled side information gives $H_2(f_1, f_2, f_3 \mid X_1, X_2, X_3) = 0$.
3. **Operational refutation of the $1.45$-bit bound on Example 1**: Splitting vertex `010` uniformly (50/50) between the two MISs `{001, 010, 011, 100}` and `{000, 010, 111}` defines a valid randomized MIS channel `Papers.arxiv_2502_13688.example1RandChannel` with $\max_{i \in [3]} I_2(X; W \mid X_i) = 2 - \frac{3}{8}\log_2 3 \approx 1.4056 < 1.45 < 1.5$. By Theorem 1's operational achievability (`BroadcastModel.isAchievableRate_of_isValidMISChannel`), rates strictly below $1.45$ bits are operationally achievable on Example 1, so no valid converse lower bound can equal $1.45$ bits. (Note also that Table I's $1.5$-bit rate in Eq. 6 is optimal over *deterministic* MIS encodings `max_condEntropyBase_example1Table1W_le_of_isValidMISEncoding`, while *randomized* MIS channels in Theorem 1 Eq. 9 strictly improve upon $1.5$ bits.)

### Formalized Disproofs & Valid Companion Results
- `Papers.arxiv_2502_13688.example1_refutes_prop1_eq13`, `Papers.arxiv_2502_13688.example1_prop1_eq13_forces_const`, `Papers.arxiv_2502_13688.example1_prop1_eq13_entropyBase_eq_zero`, `Papers.arxiv_2502_13688.example2_prop1_eq13_forces_const`, `Papers.arxiv_2502_13688.example2_prop1_eq13_entropyBase_eq_zero`: Eq. (13) forces constancy and zero entropy.
- `Papers.arxiv_2502_13688.entropyBase_example1Table1W_lt_jointDemand` and `Papers.arxiv_2502_13688.condEntropyBase_example1_jointDemand_allSideInfo`: refutations of unconditioned and pooled-conditioned interpretations.
- `Papers.arxiv_2502_13688.example1_refutes_prop1_145_lower_bound`, `Papers.arxiv_2502_13688.example1Model_achievableRate_lt_three_halves`, `Papers.arxiv_2502_13688.example1Model_achievableRate_lt_145`, and `Papers.arxiv_2502_13688.example1Model_exists_isAchievableRate_lt_145`: operational refutation of any $1.45$-bit converse on Example 1.
- `Papers.arxiv_2502_13688.entropyBase_pi_le_of_condEntropyBase_eq_zero` and `Papers.arxiv_2502_13688.BroadcastModel.condEntropyBase_jointDemand_le_entropyBase`: algebraic identity under explicit $H_q(f'_i \mid M) = 0$ and valid conditioned converses under Eq. (1).
- `Papers.arxiv_2502_13688.example1Model_nonvacuous`: standing-hypothesis non-vacuity witness.
