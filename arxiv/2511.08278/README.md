# Robust Dynamic Coded Distributed Storage with Partially Storage Constrained Servers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chen Zhao, Haobo Jia, and Zhuqing Jia, *Robust Dynamic Coded Distributed
Storage with Partially Storage Constrained Servers* (`arXiv:2511.08278v1`).

## Formalization Notes

All notes below refer to the compiled LaTeX source `rdcds.tex` of
`arXiv:2511.08278v1`. The main characterization (`Theorem 1`, `Remark 1`, and `Lemmas 1–3`) holds
as stated; the five items below record formula discrepancies in the intermediate derivations and
algorithm specifications of Section V-B, each accompanied by a compiling Lean counterexample and
the sharp amended formulation proved in this formalization.

---

### 1. Case 2 Upload LP Lower-Bound Numerator (Section V-B, `\label{lp-d2}`–`\label{lp-u-bound2}`, lines 974 & 979)

- **Source location**: `rdcds.tex`, Section V-B (`Execution of the Update Operation`, paragraph
  *When $|\mathcal{D}^{(t)}| + X^{(t)} > R_r - K_c$*), lines 972–980 (`arXiv:2511.08278v1`).
- **Note**: From `\label{lp-u}` (line 970),
  $$\sum_{n \in [S+1:N]\setminus\mathcal{D}^{(t)}} U_n +
    \frac{N - S - |\mathcal{D}_1^{(t)}|}{R_r - S - |\mathcal{D}_1^{(t)}| - X^{(t)}}
    \sum_{n \in [S]\setminus\mathcal{D}^{(t)}} U_n
    \ge \frac{N - S - |\mathcal{D}_1^{(t)}|}{R_r - S - |\mathcal{D}_1^{(t)}| - X^{(t)}}.$$
  Isolating $\sum_{n \in [N]\setminus\mathcal{D}^{(t)}} U_n$ requires subtracting
  $$\left(\frac{N - S - |\mathcal{D}_1^{(t)}|}{R_r - S - |\mathcal{D}_1^{(t)}| - X^{(t)}} - 1\right)
    \sum_{n \in [S]\setminus\mathcal{D}^{(t)}} U_n
    = \frac{N - R_r + X^{(t)}}{R_r - S - |\mathcal{D}_1^{(t)}| - X^{(t)}}
      \sum_{n \in [S]\setminus\mathcal{D}^{(t)}} U_n.$$
  Lines 974 and 979 omit $N - R_r$ in the numerator and print $X^{(t)}$ instead of
  $N - R_r + X^{(t)}$ (whereas the achievability calculation on line 962 uses the exact factor
  $N - R_r + X^{(t)}$). Whenever $S - |\mathcal{D}_2^{(t)}| > 0$ and $N > R_r$, the printed
  expression on line 979 strictly exceeds the actual LP minimum $\min_{\mathcal{U}} \sum U_n$.
- **Lean counterexample**: `Papers.arxiv_2511_08278.erratum_uploadLP_case2_counterexample` in
  `LPBounds.lean` (`(N, K_c, R_r, S, L) = (4, 3, 3, 1, 1)`, $\mathcal{D}^{(t)} = \emptyset$,
  $X^{(t)} = 1$, where $\mathrm{minUploadLP} \le 7/3 < 8/3$).
- **Formalized statement**: `minUploadLP_eq_case2_of_lt` in `LPBounds.lean` establishes the exact LP
  value with numerator $(S - |\mathcal{D}_2^{(t)}|)(N - R_r + X^{(t)})$, matching the
  achievability cost in `pscUpdateStep_exists` (`PSCUpdate.lean`).

---

### 2. Case 2 Download LP Sign Slip (Section V-B, line 864)

- **Source location**: `rdcds.tex`, Section V-B (`Execution of the Read Operation`, paragraph
  *When $|\mathcal{D}^{(t)}| > N - \Omega - K_c$*), lines 863–864 (`arXiv:2511.08278v1`).
- **Note**: Substituting $|\mathcal{X}| = \Omega = R_r - S - 1$ into line 863 yields
  $$\frac{N - S - |\mathcal{D}_1^{(t)}|}{N - |\mathcal{D}_1^{(t)}| - R_r + 1} -
    \frac{(S - |\mathcal{D}_2^{(t)}|)(R_r - S - 1)}{K_c(N - |\mathcal{D}_1^{(t)}| - R_r + 1)},$$
  matching line 847. Line 864 prints $(R_r - S + 1)$ instead of $(R_r - S - 1)$ in the second
  numerator. While the weaker inequality remains valid, the equality claimed on line 864 does not
  hold whenever $S - |\mathcal{D}_2^{(t)}| > 0$.
- **Lean counterexample**: `Papers.arxiv_2511_08278.erratum_downloadLP_case2_sign_counterexample`
  in `LPBounds.lean` (on the motivating-example parameters $(N, K_c, R_r, S, L) = (7, 6, 5, 2, 36)$
  with $\mathcal{D}^{(t)} = \{3\}$, the line 864 expression evaluates to $4/3 < 5/3 = \mathrm{minDownloadLP}$).
- **Formalized statement**: `minDownloadLP_eq_case2_of_lt` in `LPBounds.lean` proves the exact
  closed-form LP value with $(R_r - S - 1)$, matching `pscReadStep_exists` (`PSCRead.lean`).

---

### 3. Block-Height Definitions and Secondary Cauchy Columns When $2 R_r > N + S + 1$ (Section V-B, lines 672, 677–678, 751, 872, 934, 954)

- **Source location**: `rdcds.tex`, Section V-B (`General Scheme`), lines 672, 677–678, 751, 872,
  934, and 954 (`arXiv:2511.08278v1`).
- **Note**: When $S < K_c$, $S < R_r$, $R_r \le N$, and $2 R_r > N + S + 1$, the printed
  definitions $\alpha_1 = \max(K_c, N - \Omega)$ and $\alpha'_1 = N - S - \Omega$ can fall strictly
  below $R_r$ and $R_r - S$, respectively. Consequently, the active-block counts
  $G_1^{(t)} = \alpha_1 + 1 - R_r + |\mathcal{D}^{(t)}| + X^{(t)}$ (line 872) and
  $G_2^{(t)} = N - R_r - \Omega + 1 + |\mathcal{D}_1^{(t)}| + X^{(t)}$ (line 934) become
  nonpositive for valid update inputs (e.g., $(N, K_c, R_r, S) = (8, 4, 7, 3)$ with
  $\mathcal{D}^{(t)} = \emptyset, X^{(t)} = 0$ gives $G_1^{(t)} = -1$; and
  $(N, K_c, R_r, S) = (8, 5, 7, 3)$ with $\mathcal{D}^{(t)} = \{1, 2, 3\}, X^{(t)} = 0$ gives
  $G_2^{(t)} = -1$). Furthermore, repairing $\alpha'_1$ to $\max(N - S - \Omega, R_r - S)$ gives
  $\beta'_1 = \alpha'_1 + \Omega > N - S$ in this regime (for $(8, 5, 7, 3)$, $\beta'_1 = 7 > 5$),
  so $\mathbf{M}_2^{(t)}$ requires the column slice $[\beta'_1]$ (with $\beta'_1 \le \beta_1$)
  rather than $[N - S]$ (line 751) or scalar index $N - S$ (line 954).
- **Lean counterexamples**: `Papers.arxiv_2511_08278.unrepaired_params_fail_witness`
  (`StaircaseSchemes.lean`) and `Papers.arxiv_2511_08278.erratum_update_G1_G2_nonpositive_witness`
  (`Achievability.lean`).
- **Amended construction**: Setting $\alpha_1 = \max(K_c, N - \Omega, R_r)$,
  $\alpha'_1 = \max(N - S - \Omega, R_r - S)$, $G_2 = \alpha'_1$,
  $J = \alpha_1 - (N - \Omega) + |\mathcal{D}^{(t)}| + 1$,
  $J_2 = \alpha'_1 - (N - S - \Omega) + |\mathcal{D}_1^{(t)}| + 1$, and encoding $\mathbf{M}_2$
  with the first $\beta'_1 \le \beta_1$ columns of $\mathbf{C}$ restores full achievability across
  all valid parameter tuples (`PSCParams`, `pscGen`, `psc_trajectory_achievability`), while
  agreeing identically with Section V-B whenever $2 R_r \le N + S + 1$
  (`PSCParams.α₁_eq_of_two_mul_Rr_le`, `PSCParams.α'₁_eq_of_two_mul_Rr_le`,
  `PSCParams.β'_zero_eq_of_two_mul_Rr_le`).

---

### 4. Re-Encoding Row Index in Algorithm 2 (`PSCGen`, Section V-B, line 738)

- **Source location**: `rdcds.tex`, Section V-B (`Algorithm 2`), line 738
  (`arXiv:2511.08278v1`).
- **Note**: Line 738 writes
  $\mathbf{W}'_i \gets [\mathbf{M}_{1,1}(R_r + G_1 - 1 + i,:), \dots,
  \mathbf{M}_{1,j}(R_r + G_1 - 1 + i - j,:), \dots, \mathbf{M}_{1,G_1}(R_r - 1 + i,:)]$.
  For the motivating example $(N, K_c, R_r, S) = (7, 6, 5, 2)$ ($G_1 = 1$, $P = 3$, $\beta_1 = 8$),
  $R_r + G_1 - 1 + i - j$ at $j = 1$ evaluates to $R_r - 1 + i = 4 + i$, selecting rows
  $\{5, 6, 7\}$ (overlapping row $5 = R_r$ and omitting row $8 = \beta_1$) rather than rows
  $\{6, 7, 8\}$ as constructed in Section V-A (lines 456–460, 472–504) and subtracted in Read Case
  2 (line 840).
- **Lean counterexample**: `Papers.arxiv_2511_08278.erratum_alg2_row_index_witness` in
  `Achievability.lean`.
- **Amended construction**: Using the 1-indexed row $R_r + G_1 - j + i$ (0-indexed
  `p.R_r + hp.G₁ - 1 - j.1 + i.1` in `reencodedMsg`, `StaircaseSchemes.lean`) selects rows
  $\{6, 7, 8\}$ on the motivating example and satisfies exact two-stage read decoding in
  `pscGen_decode_case2` (`StaircaseSchemes.lean`).

---

### 5. Update Case 2 Zero-Padding Quantifier and Width (Section V-B, line 949)

- **Source location**: `rdcds.tex`, Section V-B (`Execution of the Update Operation`, paragraph
  *When $|\mathcal{D}^{(t)}| + X^{(t)} > R_r - K_c$*), line 949 (`arXiv:2511.08278v1`).
- **Note**: Line 949 specifies $\dot{\mathbf{Z}}_{i,j}^{(t)} = \mathbf{0}_{\Omega \times \gamma_j}$
  for $i \in [P^{(t)}+1 : P], j \in [G_2^{(t)}+1 : G_2]$. Reading the comma as conjunction leaves
  all secondary blocks with $(i \le P^{(t)} \land j > G_2^{(t)})$ or
  $(i > P^{(t)} \land j \le G_2^{(t)})$ undefined, and uses primary block width $\gamma_j$ instead
  of secondary block width $\gamma'_j$ (which is out of range whenever $j > G_1$). In particular,
  on the motivating example $(7, 6, 5, 2)$ with $\mathcal{D}^{(t)} = \{1\}$ and $X^{(t)} = 1$, we
  have $P^{(t)} = 3 = P$, $G_2^{(t)} = 1 < 3 = G_2$, and $G_1 = 1 < 3 = G_2$, so the conjunction
  index set is empty while blocks $j \in \{2, 3\}$ are set to zero with width $\gamma'_j$ in
  Section V-A (lines 609–640).
- **Lean counterexample**: `Papers.arxiv_2511_08278.erratum_update_case2_zero_padding_witness` in
  `Achievability.lean`.
- **Amended construction**: Zero-padding $\dot{\mathbf{Z}}_{i,j}^{(t)}$ to
  $\mathbf{0}_{\Omega \times \gamma'_j}$ whenever $i > P^{(t)}$ **or** $j > G_2^{(t)}$
  (`pscUpdateCase2Noise` and `pscGen₂_pscUpdateCase2Noise_zero_of_ge` in `AlgebraicUpdate.lean`)
  preserves active-block truncation, dropout invariance, and optimal Case 2 upload cost.

## Source & Attribution

- **Title**: *Robust Dynamic Coded Distributed Storage with Partially Storage Constrained Servers*
- **Author(s)**: Chen Zhao, Haobo Jia, Zhuqing Jia
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2511.08278 (`arXiv:2511.08278v1`); arXiv cs.IT (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization establishes the complete converse and achievability characterization of Robust
Dynamic Coded Distributed Storage (RDCDS) with partially storage-constrained servers (`Theorem 1`
and `Remark 1`, together with `Lemmas 1–3`, the `Motivating Example`, and `Algorithms 1–2` of
`arXiv:2511.08278v1`) unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero custom axioms.

All information-theoretic quantities, Cauchy matrices, and infinite-horizon probability spaces are
stated directly on canonical shared carriers:

- Finite-alphabet Shannon entropy, conditional entropy, mutual information, and conditional mutual
  information from `PaperLib.InformationTheory.Entropy.Conditional`.
- Square Cauchy submatrix invertibility from `PaperLib.LinearAlgebra.Determinant.Cauchy`.
- Infinite-horizon product probability measures from `Mathlib.Probability.ProductMeasure`.

Five formula discrepancies in Section V-B of `arXiv:2511.08278v1` (relating to the Case 2 LP
expressions, the high-threshold parameter regime $2 R_r > N + S + 1$, the Algorithm 2 re-encoding
row index, and the Case 2 update zero-padding specification) are documented with compiling Lean
counterexamples and sharp repaired constructions in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section (`rdcds.tex`, `arXiv:2511.08278v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section II (`Problem Statement`, eqs. (1)–(13)) | [`Model.lean`](Papers/arxiv_2511_08278/Model.lean) | `RDCDSParams`, `RDCDSParams.omega`, `StorageState`, `ReadStep`, `UpdateStep`, `OperationStep`, `RDCDSTrajectory`, `SteadyStateAt`, `HasUpdateThreshold`, `feasibleDSet`, `feasibleUSet`, `minDownloadLP`, `minUploadLP` |
| Supporting $q$-ary entropy & OTP calculus | [`EntropyTools.lean`](Papers/arxiv_2511_08278/EntropyTools.lean) | `qaryEntropyRV`, `qaryCondEntropyRV`, `qaryMutualInfoRV`, `qaryCondMutualInfoRV`, `indepFun_of_bij_uniform`, `map_add_and_indepFun_of_uniform_indepFun` |
| Section II (`S < R_r` remark) & Section IV (`Converse Proof of Theorem 1`, Lemmas 1–3) | [`Converse.lean`](Papers/arxiv_2511_08278/Converse.lean) | `lt_Rr_of_lt_Kc`, `Kc_le_Rr_of_ge`, `sum_stor_entropy_ge_L_of_update`, `mutualInfo_storage_union_eq_zero_of_update`, `sum_ul_entropy_ge_L_of_update`, `updateThreshold_ge`, `steadyState_security`, `downloadCost_ge_minDownloadLP`, `uploadCost_ge_minUploadLP` |
| Section III (`Remark 1`) & Section V-B (Download/Upload LP optimality) | [`LPBounds.lean`](Papers/arxiv_2511_08278/LPBounds.lean) | `minDownloadLP_eq_case1_of_lt`, `minDownloadLP_eq_case2_of_lt`, `minUploadLP_eq_case1_of_lt`, `minUploadLP_eq_case2_of_lt`, `minDownloadLP_eq_of_ge`, `minUploadLP_eq_of_ge`, `erratum_uploadLP_case2_counterexample`, `erratum_downloadLP_case2_sign_counterexample` |
| Section V-B (`General Scheme`, Algorithm 1 `SCGen`, SIC decoding) | [`CauchyStaircase.lean`](Papers/arxiv_2511_08278/CauchyStaircase.lean) | `CauchyNodes`, `cauchyC`, `StaircaseSpec`, `assembleBlock`, `scGen`, `scDecode`, `scGen_decode` |
| Section V-B (Algorithm 2 `PSCGen`, heterogeneous & homogeneous read decoding) | [`StaircaseSchemes.lean`](Papers/arxiv_2511_08278/StaircaseSchemes.lean) | `PSCParams`, `pscGen`, `pscGen_decode_case1`, `pscGen_decode_case2`, `HomParams`, `hom_decode`, `motivating_example_params`, `unrepaired_params_fail_witness` |
| Section V-B (`Execution of the Update Operation`, generic zero-forcing) | [`ZeroForceUpdate.lean`](Papers/arxiv_2511_08278/ZeroForceUpdate.lean) | `packNoiseRows`, `zeroForceH`, `scUpdateNoise`, `scGen_scUpdateNoise_zero_of_ge`, `scGen_scUpdateNoise_drop_zero`, `scGen_scUpdateNoise_sec_bijective` |
| Section V-B (`Execution of the Update Operation`, Cases 1–2 & homogeneous) | [`AlgebraicUpdate.lean`](Papers/arxiv_2511_08278/AlgebraicUpdate.lean) | `pscUpdateCase1Noise`, `pscUpdateCase2Noise`, `homUpdateNoise`, `pscGen_recover_of_card_ge`, `hom_recover_of_card_ge`, `pscGen₁_pscUpdateCase1Noise_sec_bijective`, `pscGen_pscUpdateCase2Noise_sec_bijective`, `hom_scGen_sec_bijective` |
| Section V-B (Operational heterogeneous storage & read) | [`PSCRead.lean`](Papers/arxiv_2511_08278/PSCRead.lean) | `PSCStorage`, `pscStorageState`, `pscStorageState_unconstrained_storageBound`, `pscStorageState_omega_secure`, `pscReadStep_exists`, `OpSpec`, `OpSpec.matchesOptimal` |
| Section V-B (Operational heterogeneous update & trajectory) | [`PSCUpdate.lean`](Papers/arxiv_2511_08278/PSCUpdate.lean) | `pscUpdateStep_exists`, `psc_hasUpdateThreshold`, `psc_trajectory_achievability` |
| Section III (`Remark 1`, homogeneous operational scheme) | [`HomAchievability.lean`](Papers/arxiv_2511_08278/HomAchievability.lean) | `HomStorage`, `homStorageState`, `homStorageState_all_storageBound`, `homStorageState_omega_secure`, `homReadStep_exists`, `homUpdateStep_exists`, `hom_hasUpdateThreshold`, `hom_trajectory_achievability` |
| Section III (`Theorem 1`, `Remark 1`) & Section V-A (`Motivating Example`) | [`Achievability.lean`](Papers/arxiv_2511_08278/Achievability.lean) | `schemeL`, `schemeMinFieldSize`, `hasUpdateThreshold_achievability`, `trajectory_achievability`, `theorem_1_complete`, `remark_1_homogeneous`, `motivating_example_achievability`, `homogeneous_example_achievability`, `erratum_update_G1_G2_nonpositive_witness`, `erratum_alg2_row_index_witness`, `erratum_update_case2_zero_padding_witness` |
| Umbrella entry point | [`../arxiv-2511.08278.lean`](Papers/arxiv_2511_08278/) | Re-exports all modules in `Papers.arxiv_2511_08278` |
