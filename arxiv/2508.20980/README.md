# arXiv:2508.20980 — On Secrecy Capacity of Binary Beampointing Channels with Block Memory and Feedback

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

> **Notice on Refuted Claims**: While the system definitions (Definitions 1–2), Lemma 1 (Eq. (10), Eq. (15)), Lemma 2 (Eq. (16), Eq. (17)), and Theorem 1 (Eq. (19), Eq. (20)) of `arXiv:2508.20980v1` are true and proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), **this paper contains three irreparably false compiled key claims** that are formally **disproved** (zero `sorry`, standard Lean axioms only) in this formalization:
> 1. Eq. (18) (`eq:L=1-Re0`, `main.tex:353-360`): claims `C_s = 0` when `L = 1` (refuted by `Papers.arxiv_2508_20980.not_eq_L1_Re0` at `(K=2, L=1, B=2)` with `1/3 ≤ secrecyCapacity 2 1 2`).
> 2. Theorem 2 (`thm:lower`, Eq. (21), `main.tex:389-403`): claims `innerBound K L B ≤ secrecyCapacity K L B` (refuted by `Papers.arxiv_2508_20980.not_thm_lower` at `(K=2, L=10, B=1)` where `secrecyCapacity 2 10 1 ≤ 3/5 < 7/10 < innerBound 2 10 1`).
> 3. Algorithm 1 (`alg:JSAC-peak`) capacity and leakage identities (`main.tex:465-467, 503-505, 545-553`): claims Algorithm 1 achieves `outerBound` on the main channel, restricts Eq. (23) eavesdropper histories to $0^k 1^{j-1-k}$, and obeys `claimedEveTerm` (refuted at `(16, 4, 4)` and `(8, 3, 4)`).
>
> See [Formalization Notes](#formalization-notes) for full details.

## Source & Attribution

- **Title**: *On Secrecy Capacity of Binary Beampointing Channels with Block Memory and Feedback*
- **Author(s)**: Siyao Li, Mingzhe Chen, Shuangyang Li, Giuseppe Caire
- **Copyright**: Copyright © 2025 Siyao Li, Mingzhe Chen, Shuangyang Li, Giuseppe Caire (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.20980 (`arXiv:2508.20980v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All Lean 4 proofs in `Papers.arxiv_2508_20980` compile with zero `sorry`s and depend **solely on standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Neither external pillars from `PaperLib` nor conjecture axioms are introduced.

- **Sound & Formalized Claims (`main.tex`, `arXiv:2508.20980v1`)**:
  - **Section II (System Model, `main.tex:129-184`, Fig. 1)**: BBP wiretap channel with iBM $L$, $K$ beam directions, uniform i.i.d. legitimate/eavesdropper states $(\underline{S}^{(l)}_i, \underline{S}^{(e)}_i)$, Hamming-weight input cost $b(\underline{x}) \le B$ (`[BBP:TIT2023]`, Eq. (3)), and causal stochastic encoders with unit-delayed noiseless feedback from both receivers (`BBPInput`, `bbpOutput`, `bbpCost`, `AllowedInput`, `BBPFeedbackCode`, `codeJointPMF`).
  - **Definitions 1–2 (`main.tex:200-231`, Eqs. (6)–(9))**: Error probability `codeErrorProb`, equivocation rate `equivocationRate`, achievable secrecy rate `IsAchievableSecrecyRate`, and feedback secrecy capacity `secrecyCapacity` (plus standing-hypothesis non-vacuity `exists_bbpSystem_nonvacuous`).
  - **Lemma 1 & Eq. (15) (`main.tex:238-276`, Eq. (10))**: `equivocationRate_le_equivocationUpperBound_add`, `isAchievableSecrecyRate_le_equivocationUpperBound`, and `secrecyCapacity_le_equivocationUpperBound`.
  - **Lemma 2 & Eq. (17) (`main.tex:280-300`, Eq. (16))**: Proved directly from first principles via Kuhn's behavioral-to-mixed strategy reduction (`MainCapacity.lean`) and `ChannelCapacity.CodingTheorem`: `mainChannelCapacity_eq_mainInfoCapacity` and `secrecyCapacity_le_mainChannelCapacity`.
  - **Theorem 1 (Eqs. (19)–(20), `main.tex:363-377`)**: Proved directly via zero-feedback trajectory weights, perspective Jensen concavity on `Real.qaryEntropyBase`, and dynamic programming monotonicity: `secrecyCapacity_le_outerBound` (alongside `mainChannelCapacity_le_outerBound` and `mainInfoCapacity_le_outerBound`).
  - **Universal Feedback Secrecy Converse (`Converse.lean`)**: `secrecyCapacity_le_one_sub_inv_add_logb`, proving `secrecyCapacity K L B ≤ 1 - 1 / K + Real.logb 2 K / L` for all `0 < K`, `0 < L`, `0 ≤ B`.
- **Excluded Uncompiled / Empirical / Narrative Portions**:
  - The three `\iffalse ... \fi` commented blocks (`main.tex:303-340, 581-663, 668-689`) are not part of the compiled PDF and are excluded.
  - Section IV (Numerical Examples, `main.tex:559-574`, Fig. 2) presents numerical plots of `outerBound` and `innerBound` rather than formal theorems, and Section V (Conclusion, `main.tex:576-579`) summarizes the narrative claims.

## Module Structure

| Module | Content |
| --- | --- |
| [`Papers/arxiv_2508_20980.lean`](Papers/arxiv_2508_20980/) | Public re-export umbrella for the paper formalization |
| [`Defs.lean`](Papers/arxiv_2508_20980/Defs.lean) | BBP channel, causal/feedback codes, `secrecyCapacity`, `mainChannelCapacity`, `outerBound`, `innerBound`, non-vacuity |
| [`Converse.lean`](Papers/arxiv_2508_20980/Converse.lean) | Lemma 1, Eq. (15), main-channel converse, universal feedback secrecy converse |
| [`MainCapacity.lean`](Papers/arxiv_2508_20980/MainCapacity.lean) | Lemma 2 direct coding theorem via Kuhn reduction & `ChannelCapacity.CodingTheorem` |
| [`OuterBound.lean`](Papers/arxiv_2508_20980/OuterBound.lean) | Lemma 2 capacity equality (Eq. (16)), Eq. (17), and Theorem 1 |
| [`L1Refutation.lean`](Papers/arxiv_2508_20980/L1Refutation.lean) | Feedback key-distillation + one-time-pad counterexample refuting Eq. (18) |
| [`LowerBoundRefutation.lean`](Papers/arxiv_2508_20980/LowerBoundRefutation.lean) | Witness `(2, 10, 1)` refuting Theorem 2 |
| [`JCASRefutation.lean`](Papers/arxiv_2508_20980/JCASRefutation.lean) | Algorithm 1 Markov collapse and exact refutations at `(16, 4, 4)` and `(8, 3, 4)` |
| [Formalization Notes](#formalization-notes) | Mathematical record of verified counterexamples, modeling conventions, and discrepancies in `arXiv:2508.20980v1` |

## Formalization Notes

This section records verified mathematical counterexamples, modeling conventions, and discrepancies found in `main.tex` (`arXiv:2508.20980v1`, *On Secrecy Capacity of Binary Beampointing Channels with Block Memory and Feedback* by Siyao Li, Mingzhe Chen, Shuangyang Li, and Giuseppe Caire). Every counterexample below holds under all standing and local hypotheses of the source paper and is formalized with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Downstream results not formalized (depend on Eq. (18), Theorem 2, and Algorithm 1)**: None — no further numbered theorems, lemmas, propositions, or corollaries in `main.tex` strictly depend on these claims (`Papers.arxiv_2508_20980.not_eq_L1_Re0`, `Papers.arxiv_2508_20980.not_thm_lower`, `Papers.arxiv_2508_20980.not_algJSAC_main_eq_outerBound`, `Papers.arxiv_2508_20980.not_algJSAC_eve_eq_claimedEve`, `Papers.arxiv_2508_20980.not_algJSAC_eve10_cond_zero`).

### 1. Eq. (18) (`eq:L=1-Re0`, $C_s = 0$ when $L = 1$, `main.tex:353-360`)

- **Claim in source (`main.tex:353-360`, `arXiv:2508.20980v1`)**: When the in-block memory length is $L = 1$, the channel is equivalent to a memoryless channel and hence $C_s = 0$.
- **Why the claim fails**: Although the forward channel $(S_i^{(l)}, S_i^{(e)})$ is i.i.d. across blocks when $L = 1$, the transmitter receives unit-delayed noiseless feedback $Y_i^{(l)}$ from the legitimate receiver. Because $(S_i^{(l)}, S_i^{(e)})$ are independent, on any slot $2r$ where the transmitter probes beam $0$ ($b(\underline{x}) = 1$), $Y_{2r}^{(l)} = \mathbf{1}\{S_{2r}^{(l)} = 0\}$ is independent of $(Y_{2r}^{(e)}, S_{2r}^{(e)})$ and supplies a shared secret Bernoulli($1/K$) key bit between transmitter and legitimate receiver (in fact, a deterministic uniform key when $K = 2$). Using even slots to harvest key bits and odd slots to send one-time-pad encrypted bits $\mathbf{1} \cdot (m_r \oplus Y_{2r}^{(l)})$ yields zero decoding error and zero mutual information at the eavesdropper.
- **Formal disproof (`Papers.arxiv_2508_20980.L1Refutation`, `L1Refutation.lean`)**:
  - `Papers.arxiv_2508_20980.otpL1Code`: explicit code at $(K = 2, L = 1, B = 2)$ with `Papers.arxiv_2508_20980.otpL1Code_errorProb_eq_zero`, exact secrecy `Papers.arxiv_2508_20980.otpL1Code_w_indep_eve`, and rate `otpL1Code_equivocationRate`.
  - `Papers.arxiv_2508_20980.one_third_le_secrecyCapacity_2_1_2` and `Papers.arxiv_2508_20980.secrecyCapacity_2_1_2_pos`: $1/3 \le C_s(2, 1, 2)$, so $C_s(2, 1, 2) > 0$.
  - `Papers.arxiv_2508_20980.not_eq_L1_Re0`: formal negation of $\forall K, L, B,\, 0 < K \to L = 1 \to 0 \le B \to C_s(K, L, B) = 0$, paired with standing-hypothesis non-vacuity `Papers.arxiv_2508_20980.l1_counterexample_nonvacuous`.

### 2. Theorem 2 (Eq. (21), `main.tex:389-403`)

- **Claim in source (`main.tex:389-403`, `arXiv:2508.20980v1`)**: For $L \ge 2$ and peak cost constraint $B$, `innerBound K L B ≤ secrecyCapacity K L B`.
- **Why the claim fails**: Under arbitrary causal feedback from both receivers, the universal feedback secrecy converse (`Papers.arxiv_2508_20980.secrecyCapacity_le_one_sub_inv_add_logb` in `Converse.lean`) bounds
  $$C_s(K, L, B) \le 1 - \frac{1}{K} + \frac{\log_2 K}{L}.$$
  At $K = 2$, $L = 10$, $B = 1$, this forces $C_s(2, 10, 1) \le 1 - 1/2 + 1/10 = 3/5$. On the other hand, in `innerBound 2 10 1`, `outerBoundTerm 2 1 j = 1` for every $j$ (`outerBound 2 10 1 = 1`) while the ten-step `claimedEveTerm 2 1` sum is strictly less than $3$ (specifically `claimedEveTerm 2 1 0 = 1` and the geometrically decaying remaining nine terms $j = 1, \dots, 9$ sum to strictly less than $2$), so `innerBound 2 10 1 > 7/10 > 3/5`.
- **Formal disproof (`Papers.arxiv_2508_20980.LowerBoundRefutation`, `LowerBoundRefutation.lean`)**:
  - `Papers.arxiv_2508_20980.secrecyCapacity_2_10_1_lt_innerBound`: `secrecyCapacity 2 10 1 < innerBound 2 10 1` (`≤ 3/5 < 7/10 < innerBound 2 10 1`).
  - `Papers.arxiv_2508_20980.not_thm_lower`: formal negation of $\forall K, L, B,\, 0 < K \to 2 \le L \to 0 \le B \to \text{innerBound } K\,L\,B \le C_s(K, L, B)$, paired with standing-hypothesis non-vacuity `Papers.arxiv_2508_20980.bbpSystem_2_10_1_nonvacuous`.
- **Indexing note**: In `main.tex:397`, the second summand of Theorem 2 writes $c_{j-1}$ (`j ≥ 1`, 1-indexed) matching `main.tex:550`, `main.tex:480`, and Fig. 2 (where the $j=1$ value of that correction is $0$).

### 3. Algorithm 1 Claims (`main.tex:419-467, 503-505, 545-553`)

Algorithm 1 (formalized in `alg1Policy` as both its prose binary-search specification `alg1Prose` at `main.tex:416-418` and its literal pseudocode specification `alg1Literal` at `main.tex:437-445`) fails both identities asserted in its analysis:

1. **Main-channel capacity claim (`main.tex:465-467`, `arXiv:2508.20980v1`)**:
   - Claim: $\frac{1}{L} I(\underline{X}^L; Y^{(l),L} \mid \underline{S}^{(l)})$ under Algorithm 1 equals the Theorem 1 `outerBound`.
   - Counterexample at $(K = 16, L = 4, B = 4)$: `outerBound 16 4 4 = 15/16` (`Papers.arxiv_2508_20980.outerBound_16_4_4`), whereas `alg1Prose` achieves strictly lower main-channel entropy `7/8` (`Papers.arxiv_2508_20980.alg1Prose_16_4_4_main_eq`, `Papers.arxiv_2508_20980.alg1Prose_16_4_4_lt_outerBound`, `Papers.arxiv_2508_20980.not_algJSAC_main_eq_outerBound`) because hitting $Y_0^{(l)} = 1$ triggers two binary-search halvings from $c_0 = 4$ down to a single beam at step $3$ ($Y_3^{(l)}$ deterministic), and `alg1Literal` is likewise strictly below `15/16` (`Papers.arxiv_2508_20980.alg1Literal_16_4_4_lt_outerBound`).
2. **Eavesdropper prefix-support reduction (`main.tex:503-505`) and leakage sum (`main.tex:545-553`, `arXiv:2508.20980v1`)**:
   - Claims: From Eq. (24) (`main.tex:489-490`, conditioning on joint $\underline{Y}_i = (0,1)$) and Eq. (25) (`main.tex:495`, conditioning on joint $\underline{Y}_i = (1,0)$), `main.tex:503-505` concludes that only prefixes $(0^k 1^{j-1-k}, 0^k 1^{j-1-k})$ need be summed in Eq. (23), and `main.tex:545-553` evaluates $\frac{1}{L} I(\underline{X}^L; Y^{(e),L} \mid \underline{S}^{(e)})$ as $\frac{1}{L} \sum_{j=1}^L \text{claimedEveTerm}(K, B, j)$.
   - Counterexample at $(K = 8, L = 3, B = 4)$: Eq. (23) conditions only on $(Y^{(e), j-1}, \underline{S}^{(e)})$, not on the joint history $\underline{Y}^{j-1}$. The non-monotonic eavesdropper prefix $(Y_0^{(e)}, Y_1^{(e)}) = (1, 0)$ occurs when $\underline{Y}_0 = (1,1), \underline{Y}_1 = (0,0)$ (with neither $(0,1)$ nor $(1,0)$ in $\underline{Y}_i$) and leaves $S^{(e)}$ in the candidate complement probed at step $2$, yielding $P(Y_2^{(e)} = 1 \mid Y_0^{(e)} = 1, Y_1^{(e)} = 0) > 0$ (`Papers.arxiv_2508_20980.alg1Prose_8_3_4_eve10_pos`, `Papers.arxiv_2508_20980.not_algJSAC_eve10_cond_zero`). Moreover, the exact eavesdropper mutual information rate strictly exceeds the claimed `claimedEveTerm` average for both `alg1Prose` and `alg1Literal` (`Papers.arxiv_2508_20980.alg1Prose_8_3_4_claimedEve_lt_actual`, `Papers.arxiv_2508_20980.alg1Literal_8_3_4_claimedEve_lt_actual`, `Papers.arxiv_2508_20980.not_algJSAC_eve_eq_claimedEve`), so the achieved rate difference falls strictly below `innerBound 8 3 4` (`Papers.arxiv_2508_20980.alg1Prose_8_3_4_rate_lt_innerBound`).

### 4. Input Cost Convention and Global Causal Feedback (`main.tex:164, 175, 179`)

- **Input cost function (`bbpCost`, Eq. (3), `main.tex:179`)**: In `main.tex:179`, the per-symbol input cost constraint is written generically as $b(\underline{X}_{i,j}) \le B$ for $b : \mathcal{X} \to \mathbb{R}_+$. Consistent with `[BBP:TIT2023]` and the paper's own analysis in Theorem 1, Algorithm 1, and Section IV, `bbpCost` in `Defs.lean` is formalized as the Hamming weight (number of active beams) of the binary input vector $\underline{x} \in \{0, 1\}^K$.
- **Global causal feedback conditioning (`BBPFeedbackCode`, `main.tex:164, 175`)**: While the displayed joint distribution at `main.tex:164` writes per-block feedback conditioning $P(\underline{x}_{i,j} \mid w, {y_i^{(l)}}^{j-1}, {y_i^{(a)}}^{j-1})$ (using the minor typographical superscript `(a)` for `(e)`), the formal encoder definition at `main.tex:175` specifies global causal feedback $\underline{X}_{i,j} = f_{i,j}(W, \underline{Y}^{iL + j - 1})$ depending on all prior legitimate and eavesdropper feedback across blocks. `BBPFeedbackCode` in `Defs.lean` follows the global causal feedback definition at `main.tex:175`.
