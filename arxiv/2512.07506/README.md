# Control of Discrete-Time Linear Systems with Charge-Balanced Inputs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yuzhen Qin, Zonglin Liu, and Marcel van Gerven, *Control of Discrete-Time Linear Systems with Charge-Balanced Inputs* (`arXiv:2512.07506v1`).

## Source & Attribution

- **Title**: *Control of Discrete-Time Linear Systems with Charge-Balanced Inputs*
- **Author(s)**: Yuzhen Qin, Zonglin Liu, Marcel van Gerven
- **Copyright**: Copyright © 2025 Yuzhen Qin, Zonglin Liu, Marcel van Gerven (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.07506 (`arXiv:2512.07506v1`); arXiv eess.SY (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, main controllability theorems, minimum-energy control laws, and worked numerical examples from `main.tex` (`arXiv:2512.07506v1`) are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In Corollary 3, the closed-form $G_{h,b}^{-1}$ minimum-energy control law requires the block horizon $b \ge n$ (where $n$ is the state dimension); see `## Formalization Notes` below for the counterexample at $b = 1 < 2$ and the repaired statement.

## Formalization Notes

- **Block horizon bound in Corollary 3 (`Corollary 3.9`, `main.tex:363-368`, `arXiv:2512.07506v1`)**:
  Corollary 3 invokes the hypotheses of Theorem 1—controllability of $(A, B)$, $1 \notin \sigma(A)$, and existence of $h \ge 2$ such that $A^h$ has simple spectrum—and concludes without constraining the block horizon $b \ge 1$ that the unique minimum-energy solution to (3) (`main.tex:130-138`) is $U_p = Q Q^\top S^\top (\bar{A}^\top)^{b-1-p} G_{h,b}^{-1} (x_f - \bar{A}^b x_0)$. When $b < n$, the $b$-block controllability Gramian $G_{h,b} = \sum_{p=0}^{b-1} \bar{A}^p \bar{B} \bar{B}^\top (\bar{A}^\top)^p$ can have rank strictly below $n$, making $G_{h,b}$ singular and leaving target states outside $\operatorname{range}(G_{h,b})$ unreachable in $b$ blocks:
  - **Counterexample & refutation** (`Papers.arxiv_2512_07506.counterexample_corollary3_horizon_one`, `Papers.arxiv_2512_07506.not_corollary3_without_horizon_bound`, and `Papers.arxiv_2512_07506.not_corollary3_reachable_without_horizon_bound` in `Papers/arxiv_2512_07506/NonRepetitiveControllability.lean`, proved under standard Lean axioms): on the $2$-state, $1$-input rotation system of Example 1 ($n = 2, m = 1$) with $h = 2$, all hypotheses of Theorem 1 hold (`isControllable_exmp1`, `one_not_mem_complexSpectrum_exmp1`, `hasSimpleComplexSpectrum_exmp1_sq`), yet at $b = 1 < 2$ the Gramian $G_{2,1}$ is non-invertible (`¬ IsUnit`) and there exists a state $x_f \in \mathbb{R}^2$ unreachable from $0$ in $b = 1$ charge-balanced block.
  - **Repaired statement** (`Papers.arxiv_2512_07506.corollary3_nonRepetitiveMinEnergyControl_eq_inv`): adding the block-horizon hypothesis $b \ge n$ (`Fintype.card n ≤ b`) ensures $G_{h,b} \succeq G_{h,n} \succ 0$, so $G_{h,b}$ is invertible and the closed-form $G_{h,b}^{-1}$ minimum-energy law holds uniquely for all $x_0, x_f \in \mathbb{R}^n$ (applied in `ex2_corollary3_h2_b10` and `ex2_corollary3_h4_b5`).
- **Fixed-`(h, Q)` parameterization of lifted reachability and controllability (Definitions 2 and 3, `main.tex:164-166,406-408`)**:
  Although the prose of Definition 2 (`Definition 3.1`, `main.tex:164-166`) and Definition 3 (`Definition 4.1`, `main.tex:406-408`) writes "if there exist finite integers $h \ge 2, b \ge 1$", the lifted systems (6) (`main.tex:160-162`) and (13) (`main.tex:401-404`) and Lemma 1 (`Lemma 3.2`, `main.tex:168-170`, "(i.e., controllable $(A^h, SQ)$)"), as well as the rank criteria at `main.tex:211` and `main.tex:436`, refer to a fixed block length $h$ and kernel basis $Q$. Accordingly, `IsLiftedNonRepetitiveReachable` / `IsLiftedNonRepetitiveControllable` (`Defs.lean`) and `IsLiftedRepetitiveReachable` / `IsLiftedRepetitiveControllable` (`RepetitiveControl.lean`) parameterize over `(h, Q)` directly, while the bridge theorems back to Definition 1 (`isChargeBalancedReachable_of_lifted`, `isChargeBalancedControllable_of_lifted`, `isChargeBalancedReachable_of_lifted_repetitive`, `isChargeBalancedControllable_of_lifted_repetitive`) enforce `2 ≤ h` and `IsChargeBalancedKernelBasis Q`.
- **Positive-integer block-horizon convention in Section 4 (`main.tex:426-483`)**:
  In Lemma 4 (`Lemma 4.2`, `main.tex:426-431`), Lemma 5 (`Lemma 4.3`, `main.tex:442-447`), Lemma 6 (`Lemma 4.4`, `main.tex:451-456`), and Theorem 2 (`Theorem 4.5`, `main.tex:481-483`), the block horizon $b \in \mathbb{N}$ follows the positive-integer convention ($b \ge 1$, matching Definitions 1 and 3 and $m_{ij} \in \mathbb{N}$ in Lemma 3). At $b = 0$, $H_0 = 0$ is singular, so `1 ≤ b` is made explicit in Lean (`repetitive_reachability_and_min_energy`, `isUnit_repetitiveTransferSum_iff`, `rank_repetitiveTransferSum_mul_eq`, and `repetitive_full_rank_and_controllable_two_of_basis` / `repetitive_full_rank_and_controllable_two`).
- **Typographical conventions in `main.tex` (`arXiv:2512.07506v1`)**:
  - Summation upper limits in (3) (`main.tex:132`) and (10) (`main.tex:196`) are written $\sum_{p=0}^{n-1}$ where $\sum_{p=0}^{b-1}$ is intended for a $b$-block horizon, and `main.tex:134` writes $x_N = x_f$ for $N = bh$.
  - The leading block of $\mathcal{R}_b$ (`main.tex:183`) is typeset as $\bar{A}_h^{b-1}\bar{B}$ for $\bar{A}^{b-1}\bar{B}$.
  - In the repetitive controllability bridge (`main.tex:410`), the second sentence writes "reachable" where "controllable" is intended (parallel to Lemma 1; formalized as `isChargeBalancedControllable_of_lifted_repetitive`).
  - In Theorem 2 (`main.tex:482`), the conclusion is typeset as $\operatorname{rank}(H_p \bar{B}) = n$ for the horizon $b$ in hypothesis (i).

## Module Map

- **`Papers/arxiv_2512_07506/Defs.lean`** (Section 2 & Section 3 setup):
  - Block packing/unpacking (`blockVec`, `ofBlockSeq`), charge-balance constraint matrix $R = \mathbf{1}_h^\top \otimes \mathbf{I}_m$ (`chargeBalanceMatrix`), Assumption 1 (`IsChargeBalancedBlockSeq`), and Definition 1 (`IsChargeBalancedReachable`, `IsChargeBalancedControllable`).
  - Orthonormal kernel basis predicate (`IsChargeBalancedKernelBasis`, `IsChargeBalancedKernelBasis.card_eq`), orthogonal projector identity $Q Q^\top = I_{mh} - h^{-1} R^\top R$, and explicit Helmert-matrix construction (`helmertMatrix`, `canonicalChargeBalanceBasis`).
  - Single-block controllability matrix $S = [A^{h-1}B, \dots, AB, B]$ (`blockControllabilityMatrix`), lifted non-repetitive dynamics (`controlTrajectory_block_step`, `controlTrajectory_block_lifted`, `IsLiftedNonRepetitiveReachable`, `IsLiftedNonRepetitiveControllable`), and Lemma 1 (`isChargeBalancedReachable_of_lifted`, `isChargeBalancedControllable_of_lifted`, `isChargeBalancedControllable_of_lifted_isControllable`).
- **`Papers/arxiv_2512_07506/NonRepetitiveMinEnergy.lean`** (Section 3.1):
  - $b$-block reachability matrix $\mathcal{R}_b$ (`blockReachabilityMatrix`), $b$-block controllability Gramian $G_{h,b} = \mathcal{R}_b \mathcal{R}_b^\top$ (`blockControllabilityGramian`), and block energy identity (`controlEnergy_block_eq`).
  - Lemma 2 (`lemma2_nonRepetitiveMinEnergy`, `nonRepetitiveMinEnergyControl`): reachability when $x_f - \bar{A}^b x_0 \in \operatorname{range}(G_{h,b})$ and unique minimum-energy charge-balanced control $U_p^* = Q Q^\top S^\top (\bar{A}^\top)^{b-1-p} G_{h,b}^\dagger (x_f - \bar{A}^b x_0)$.
  - Positive definiteness and invertibility of $G_{h,b}$ for $b \ge n$ (`posDef_blockControllabilityGramian_of_le`, `isUnit_blockControllabilityGramian_of_le`), and controllability from $\operatorname{rank}(G_{h,n}) = n$ (`isControllable_lifted_of_rank_gramian_eq_card`, `isChargeBalancedControllable_of_rank_gramian_eq_card`).
- **`Papers/arxiv_2512_07506/NonRepetitiveControllability.lean`** (Section 3.2):
  - Complex spectrum (`complexSpectrum`), simple spectrum (`HasSimpleComplexSpectrum`, bridged to `Module.End.HasSimpleSpectrum`), and left-eigenvector inheritance (`exists_left_eigenvector_of_pow_hasSimpleComplexSpectrum`).
  - Theorem 1 (`theorem1_isChargeBalancedControllable`), Corollary 1 (`corollary1_necessary_conditions`), Lemma 3 (`lemma3_exists_block_length_forall_basis`, `lemma3_exists_block_length`, `lemma3_isChargeBalancedControllable`), Corollary 2 (`corollary2_real_spectrum_three_of_basis`, `corollary2_real_spectrum_three`, `corollary2_isChargeBalancedControllable`), repaired Corollary 3 (`corollary3_nonRepetitiveMinEnergyControl_eq_inv` for $b \ge n$), and counterexample/refutation at $b = 1 < 2$ (`counterexample_corollary3_horizon_one`, `not_corollary3_without_horizon_bound`, `not_corollary3_reachable_without_horizon_bound`).
- **`Papers/arxiv_2512_07506/RepetitiveControl.lean`** (Section 4):
  - Repetitive transfer sum $H_b = \sum_{i=0}^{b-1} (A^h)^i$ (`repetitiveTransferSum`), repetitive trajectory and energy formulas (`controlTrajectory_repetitive_block`, `controlEnergy_repetitive_block`), and Definition 3 (`IsLiftedRepetitiveReachable`, `IsLiftedRepetitiveControllable`).
  - Lemma 4 (`repetitive_reachability_and_min_energy`), Lemma 6 (`isUnit_repetitiveTransferSum_iff`), Lemma 5 (`rank_repetitiveTransferSum_mul_eq`), necessary dimension conditions (`card_le_mul_sub_one_of_rank_eq_card`, `card_le_mul_sub_one_of_repetitive_rank_eq_card`), and Theorem 2 (`repetitive_full_rank_and_controllable_two`).
- **`Papers/arxiv_2512_07506/Examples.lean`** (Worked Examples, Remarks & Non-Vacuity Witnesses):
  - Example 1 (`ex1_isControllable`, `ex1_eigenvalues_exp`, `ex1_h2_isControllable`, `ex1_isChargeBalancedControllable`), Remark 1 (`ex1_rem1_h3_isControllable`, `ex1_rem1_not_hasSimpleComplexSpectrum`), Example 2 (`ex2_steering_h2_b10`, `ex2_steering_h4_b5`, `ex2_corollary3_h2_b10`, `ex2_corollary3_h4_b5`), Example 3 (`ex3_repetitive_controllable_and_steering`, `ex3_repetitive_min_energy`), Example 4 (`ex4B_rank`, `ex4_helmert3_eq`, `ex4_repetitive_full_rank_and_controllable`, `ex4_repetitive_min_energy_steering`), and joint non-vacuity witness (`nonvacuity_joint_hypotheses_witness`).
