# Quantum Protocols for Rabin Oblivious Transfer (`arXiv:2507.04015`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Erika Andersson, Akshay Bansal, James T. Peat, Jamie Sikora, and
Jiawei Wu, *"Quantum protocols for Rabin oblivious transfer"* (`arXiv:2507.04015`).

Every definition, protocol, reduction, lemma, proposition, theorem, and corollary in
`main.tex` of `arXiv:2507.04015v1` — together with the two foundational quantum
cryptographic theorems cited in its proofs (Kitaev's coin-flipping lower bound
$P_{A,d} P_{B,d} \ge 1/2$ via SDP duality, and Mochon / Chailloux–Kerenidis optimal unbalanced
weak coin flipping via Time-Independent Point Games, Markov–Lukács decompositions, Explicit
Point Games, and interlacing unitaries) — is formalized unconditionally under standard Lean
axioms in `namespace Papers.arxiv_2507_04015`.

## Source & Attribution

- **Title**: *Quantum protocols for Rabin oblivious transfer*
- **Author(s)**: Erika Andersson, Akshay Bansal, James T. Peat, Jamie Sikora, Jiawei Wu
- **Copyright**: Copyright © 2025 Erika Andersson, Akshay Bansal, James T. Peat, Jamie Sikora, Jiawei Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.04015 (`arXiv:2507.04015`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2507_04015` under `Papers/arxiv_2507_04015/`,
building on `Mathlib` and `Cslib.Quantum`
(`CslibFrontier.Foundations.Quantum.{Bipartite,DensityMatrix,POVM}` and
`CslibFrontier.Foundations.LinearAlgebra.Matrix.{PosSemidefTrace,UnitaryGroup}`).

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Finite-round `TwoPartyProtocol`, `ROTProtocol`, `OT12Protocol`, `CFProtocol`, completeness, cheating probabilities, and cheating advantage $\gamma$ (Def 1.1, Eq (1), Defs A.1–A.2). |
| `BadProtocols.lean` | Protocols 1 and 2 (`protocolFirstBad`, `protocolSecondBad`) with completeness and exact cheating probabilities / advantages. |
| `ReductionOT.lean` | Reduction 1 (`rotFromOT12`) from 1-out-of-2 OT to ROT and completeness preservation. |
| `ProtocolCKS.lean`, `ProtocolCKSAlice.lean`, `ProtocolCKSBob.lean` | Protocol 3 (`protocolReductionFromCKS`), completeness, dishonest-Alice optimal probability $\cos^2(\pi/8)$, dishonest-Bob optimal probability $3/4$, and Lemma 1.5 / Appendix B. |
| `ProtocolASR.lean`, `ProtocolASRComplete.lean`, `ProtocolASRAliceUpper.lean`, `ProtocolASRAlice.lean`, `ProtocolASRBobDuals.lean`, `ProtocolASRBobUpper.lean`, `ProtocolASRBob.lean` | Single-instance `ROTProtocol` wrapper (`protocolASR N hN`) for Protocol 4 (`N ≥ 2`), completeness, $P_A^* = \cos^2(\pi/8)$, dishonest-Bob dual SDP upper bound tending to $3/4$, and Lemma 1.7 / Appendix C. |
| `ProtocolASRParallel.lean`, `ProtocolASRParallelComplete.lean`, `ProtocolASRParallelAliceUpper.lean`, `ProtocolASRParallelAlice.lean`, `ProtocolASRParallelBobUpper.lean`, `ProtocolASRParallelBob.lean` | Literal parallel $N - \lfloor\sqrt{N}\rfloor$-instance Protocol 4 (`protocolASRParallel N` for all $N$), full $(N - \lfloor\sqrt{N}\rfloor)$-fold i.i.d. completeness, $P_A^* = \cos^2(\pi/8)$ for all $N$ and all instances $r$, $3/4 \le P_B^*(N)$ for $N \ge 2$, $P_B^*(N) \to 3/4$, and Lemma 1.7 / Appendix C. |
| `KitaevSDP.lean`, `KitaevSDPStrong.lean` | Purifications, POVM Stinespring dilations, Kitaev dual certificates, SDP strong duality, and Proposition A.3 (`kitaev_lower_bound`: $P_{A,d} P_{B,d} \ge 1/2$). |
| `ProtocolRedCF.lean`, `ProtocolRedCFAlice.lean`, `KitaevLowerBound.lean` | Protocol 5 (`redRabinToCF`), completeness, exact cheating probabilities (Lemma 1.8, Appendix D), and Theorem 1.9 (`rotGamma_ge_lower_bound`: $\gamma \ge \tfrac{2}{3}(\sqrt{7}-1) > 1.097$). |
| `TIPGRhoKernel.lean`, `TIPGConcavity.lean`, `TIPGDual.lean`, `TIPG.lean` | Mochon / Chailloux–Kerenidis Time-Independent Point Games (`exists_tipg`) for every bias $z \in (0, 1)$. |
| `MarkovLukacs.lean`, `EPGMoves.lean`, `EPG.lean` | Markov–Lukács polynomial decomposition (`markov_lukacs`) and Explicit Point Game construction (`exists_epg`). |
| `InterlacingOrth.lean`, `InterlacingCore.lean`, `InterlacingUnitary.lean`, `PartyWire.lean`, `WeakCoinFlipping.lean` | Interlacing step unitaries (`exists_moveUnitary`), party-wire compilation, and unconditional proof of optimal unbalanced and balanced weak coin flipping (`exists_unbalanced_wcf`, `exists_balanced_wcf`). |
| `BalancingCompose.lean`, `BalancingComplete.lean`, `BalancingAlice.lean`, `BalancingBobBranch.lean`, `BalancingBob.lean`, `Balancing.lean` | Balanced composition `composeBalanceROT`, completeness, dishonest-Alice and dishonest-Bob bounds, Lemma 1.2 (`balancing_lemma`), Theorem 1.4 (`exists_rot_gamma_near_five_fourths`), Theorem 1.6 (`exists_rot_gamma_near_cks_balanced`), Corollary 1.10 (`optimal_rot_gamma_bounds`), and decimal interval witnesses. |

## Formalization Notes

1. **Asymptotic family formulation of Theorems 1.4 and 1.6 (`main.tex:315-317, 447-449`)**:
   In `arXiv:2507.04015`, Lemma 1.2 (`main.tex:238`) carefully states that balancing two ROT
   protocols using optimal unbalanced weak coin flipping yields "a family of quantum ROT
   protocols approaching $\gamma$" (because optimal $z$-unbalanced WCF approaches cheating
   probabilities $z$ and $1-z$ to within any $\varepsilon > 0$ via finite-round protocols).
   Theorems 1.4 (`main.tex:315-317`) and 1.6 (`main.tex:447-449`) summarize the resulting
   limiting values as $\gamma = 5/4$ and $\gamma = 1.239$. The Lean statements
   `exists_rot_gamma_near_five_fourths` and `exists_rot_gamma_near_cks_balanced` follow Lemma 1.2
   faithfully by proving that for every $\varepsilon > 0$ there exists a complete finite-round
   quantum ROT protocol achieving $\gamma \le 5/4 + \varepsilon$ and
   $\gamma \le (48 + 2\sqrt{2})/41 + \varepsilon$, respectively; `optimal_rot_gamma_bounds`
   then establishes the exact infimal upper bound $\gamma^* \le (48 + 2\sqrt{2})/41$.
2. **Three-decimal truncations in `main.tex` (`main.tex:442, 448, 503, 600, 606, 811`)**:
   The paper reports 3-decimal truncations for several algebraic quantities:
   - $(48 + 2\sqrt{2})/41 \approx 1.23972\ldots$ is written as $1.239$ in Theorem 1.6
     (`main.tex:448`) and Corollary 1.10 (`main.tex:606`). Because the exact value exceeds
     $1.239$ (`cks_balanced_gamma_bounds` proves `1.239 < (48 + 2 * Real.sqrt 2) / 41 ∧
     (48 + 2 * Real.sqrt 2) / 41 < 1.240`), `exists_rot_gamma_near_cks_balanced` and
     `optimal_rot_gamma_bounds` state the exact algebraic expression $(48 + 2\sqrt{2})/41$,
     and `optimal_rot_gamma_numerical_bounds` establishes `1.097 < sInf achievableROTGammaSet <
     1.240`.
   - $(2 + \sqrt{2})/3 \approx 1.13807\ldots$ (`main.tex:442, 503`),
     $\frac{2}{3}(\sqrt{7}-1) \approx 1.09717\ldots$ (`main.tex:600, 606`), and
     $\cos^2(\pi/8) = (2 + \sqrt{2})/4 \approx 0.85355\ldots$ (`main.tex:811`) are likewise
     proved in exact closed form together with verified strict decimal brackets
     (`protocolReductionFromCKS_security`, `protocolASRParallel_security`, `protocolASR_security`,
     `lower_bound_gt_1097`, `lower_bound_lt_1098`, and `cos_sq_pi_div_eight_bounds`).
3. **Parallel and single-instance formalizations of Protocol 4 (`protocolASRParallel`, `protocolASR`, `main.tex:458-504`, Appendix C)**:
   In Protocol 4, Bob prepares $N$ two-qubit states, Alice tests a random subset $S$ of size
   $\lfloor\sqrt{N}\rfloor$ (sending only $S$ to Bob and aborting if any test fails), and the
   remaining $N - \lfloor\sqrt{N}\rfloor$ untested indices produce parallel ROT instances:
   - **`protocolASRParallel N`** (`ProtocolASRParallel*.lean`) models the literal
     $N - \lfloor\sqrt{N}\rfloor$-instance parallel protocol for **every** $N : \mathbb{N}$:
     Alice reveals only $S$, aborts (`none`) on test failure, and outputs `some (g : UntestedIdx N →
     Option Bool)` on pass while Bob outputs `y : UntestedIdx N → Bool`. Completeness
     (`protocolASRParallel_complete`, `protocolASRParallel_marginal_complete`) establishes the
     exact $(N - \lfloor\sqrt{N}\rfloor)$-fold i.i.d. ROT product distribution for all
     $N : \mathbb{N}$; `protocolASRParallel_aliceCheatingProb_cos` establishes $P_A^* =
     \cos^2(\pi/8)$ for all $N : \mathbb{N}$ and every produced ROT instance `r : UntestedIdx N`
     (where `UntestedIdx N := Fin (N - Nat.sqrt N)` is nonempty iff $2 \le N$ by
     `sub_sqrt_pos_iff`); and `protocolASRParallel_bobCheatingProb_tendsto` proves that dishonest
     Bob's average per-instance success probability satisfies $3/4 \le P_B^*(N)$ for all $N \ge 2$
     and converges to $3/4$ as $N \to \infty$.
   - **`protocolASR N hN`** (`ProtocolASR*.lean`) is also retained as a single-instance
     `ROTProtocol` wrapper for $N \ge 2$ (sampling one untested index $r \notin S$), proving
     `rotAliceCheatingProb (protocolASR N hN) = cos²(π/8)` for all $N \ge 2$ and `Tendsto
     protocolASRBobProbSeq atTop (𝓝 (3 / 4))`.

## Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Definition (Rabin OT) & Eq (1) (`main.tex:141-180`) | `ROTProtocol`, `IsROTComplete`, `rotAliceCheatingProb`, `rotBobCheatingProb`, `rotGammaA`, `rotGammaB`, `rotGamma`, `rotAliceCheatingProb_ge_three_fourths`, `rotBobCheatingProb_ge_half`, `rotGamma_ge_one`, `rotGamma_le_two` | Source defines finite-round interactive quantum ROT (`Option Bool` Alice output, `Bool` Bob output) with no extra restrictions; Lean takes `P : ROTProtocol` (`hP : IsROTComplete P` where completeness is required for `3/4` and `1` bounds). | Exact match: completeness `P.honestProb (some y) y = 1/4` and `P.honestProb none y = 1/4`, cheating probabilities as `sSup` over arbitrary finite-ancilla cheating strategies, $\gamma_A = P_A^*/(3/4)$, $\gamma_B = P_B^*/(1/2)$, $\gamma = \max\{\gamma_A, \gamma_B\} \in [1, 2]$. | Canonical `Cslib.Quantum.POVM`, `DensityMatrix`, `unitaryGroup`, `EuclideanSpace ℂ`. | Non-degenerate witnesses (`protocolFirstBad`, `protocolSecondBad`, `protocolReductionFromCKS`); `sSup` bounded above (`rotAliceCheatingProb_bddAbove`, `rotBobCheatingProb_bddAbove`); all binders match the source definition. | `FAITHFUL` |
| Lemma 1.2 (Balancing Lemma, `lemma:balancing`, `main.tex:235-244`) | `balancingBias`, `balancingGamma`, `composeBalanceROT`, `composeBalanceROT_complete`, `composeBalanceROT_aliceCheatingProb_le`, `composeBalanceROT_bobCheatingProb_le`, `balancing_lemma` | Source assumes complete ROT protocols $\mathcal{P}_1, \mathcal{P}_2$ with $\gamma_A^{(2)} \le \gamma_A^{(1)}$, $\gamma_B^{(1)} \le \gamma_B^{(2)}$, and $0 < z < 1$; Lean binders `hP₁ hP₂ hA hB hz0 hz1` match 1:1. | Exact match: $\gamma_{\mathrm{bal}} \le \min\{\gamma_1, \gamma_2\}$, strict inequality iff $\gamma_A^{(2)} < \gamma_A^{(1)} \wedge \gamma_B^{(1)} < \gamma_B^{(2)}$, and for all $\varepsilon > 0$ there exists a complete ROT protocol with $\gamma_A, \gamma_B, \gamma \le \gamma_{\mathrm{bal}} + \varepsilon$. | `ROTProtocol`, `CFProtocol`, `exists_unbalanced_wcf`, `composeBalanceROT`. | Jointly inhabited on `(protocolSecondBad, protocolFirstBad)` and `(protocolSecondBad, protocolReductionFromCKS)`; proved unconditionally via self-contained WCF construction; denominator nonzero deduced from `hz0`. | `FAITHFUL` |
| Remark 1.3 (`main.tex:245-249`) | `exists_unbalanced_wcf`, `exists_balanced_wcf` | General prose remark on balancing two-party tasks via quantum WCF; `exists_unbalanced_wcf` takes `0 < z`, `z < 1`, `0 < ε`. | Provides the general $z$-unbalanced and balanced quantum WCF protocols used by the balancing technique. | `CFProtocol`, `IsCFComplete`, `cfAliceCheatingProb`, `cfBobCheatingProb`. | Concrete witnesses for every `z ∈ (0, 1)` and `ε > 0`; compiled via `exists_epg` and Kitaev duals under standard Lean axioms. | `FAITHFUL` |
| Protocol 1 (`protocol:firstBad`, `main.tex:272-282`) | `protocolFirstBad`, `protocolFirstBad_complete`, `protocolFirstBad_aliceCheatingProb`, `protocolFirstBad_bobCheatingProb`, `protocolFirstBad_gammas` | Parameterless protocol definition; theorems take zero extra hypotheses. | Exact match: complete ROT with $P_A^* = 3/4$, $P_B^* = 1$, $\gamma_A = 1$, $\gamma_B = 2$, $\gamma = 2$. | `ROTProtocol`, `permUnitary`, `basisKet`, `uniformPairKet`. | Concrete 1-round quantum protocol on explicit finite Hilbert spaces; both upper and lower cheating bounds proved against arbitrary finite-ancilla strategies. | `FAITHFUL` |
| Protocol 2 (`protocol:secondBad`, `main.tex:292-303`) | `protocolSecondBad`, `protocolSecondBad_complete`, `protocolSecondBad_aliceCheatingProb`, `protocolSecondBad_bobCheatingProb`, `protocolSecondBad_gammas` | Parameterless protocol definition; theorems take zero extra hypotheses. | Exact match: complete ROT with $P_A^* = 1$, $P_B^* = 1/2$, $\gamma_A = 4/3$, $\gamma_B = 1$, $\gamma = 4/3$. | `ROTProtocol`, `permUnitary`, `plusKet`, `cnotBM`, `swapRM`. | Concrete 1-round quantum protocol; both upper and lower cheating bounds proved unconditionally. | `FAITHFUL` |
| Theorem 1.4 (`main.tex:315-317`) | `exists_rot_gamma_near_five_fourths` | Takes `∀ ε : ℝ, 0 < ε → ...` reflecting the asymptotic family from Lemma 1.2 (see Formalization Notes §1). | Exists a complete `P : ROTProtocol` with `rotGamma P ≤ 5 / 4 + ε`. | `balancing_lemma`, `protocolFirstBad`, `protocolSecondBad`. | Directly instantiates `balancing_lemma` at bias $z = 3/4$ with Protocols 2 and 1; zero smuggled hypotheses. | `FAITHFUL` |
| Reduction 1 (`reduction:RabinOTFromOT`, `main.tex:345-356`) | `rotFromOT12`, `rotFromOT12_complete` | Takes any `Q : OT12Protocol` with `hQ : IsOT12Complete Q`; matches source 1:1. | `rotFromOT12 Q` is a complete `ROTProtocol`. | `OT12Protocol`, `ROTProtocol`, `swapA2M2`, `cnotB2M2`. | Genuine quantum circuit wrapper around arbitrary finite-round `OT12Protocol`; preserves completeness cleanly without extra assumptions. | `FAITHFUL` |
| Protocol 3 (`protocol:reductionFromCKS`, `main.tex:372-400`) | `protocolReductionFromCKS`, `protocolReductionFromCKS_complete` | Parameterless protocol definition; completeness takes zero extra hypotheses. | Exact match: two-qutrit CKS-based ROT protocol is complete (`IsROTComplete protocolReductionFromCKS`). | `ROTProtocol`, `cksPhiKet`, `cksBobUnitary`, `cksMeasA`. | Concrete 2-round two-qutrit quantum protocol on `Fin 3` registers matching `main.tex:372-400` and `main.tex:686-709`. | `FAITHFUL` |
| Lemma 1.5 (`lemma:ROTWithCKS`, `main.tex:441-443`) & Appendix B Lemmas (`main.tex:711-787`) | `protocolReductionFromCKS_aliceCheatingProb`, `protocolReductionFromCKS_bobCheatingProb`, `protocolReductionFromCKS_security` | Zero extra hypotheses (matches source). | Exact match: $P_A^* = \cos^2(\pi/8)$, $P_B^* = 3/4$, $\gamma_A = (2+\sqrt{2})/3 \in (1.138, 1.139)$, $\gamma_B = 3/2$, $\gamma = 3/2$. | `protocolReductionFromCKS`, `cos_sq_pi_div_eight`, `two_re_inner_povm_diff_le`. | Proves matching upper and lower bounds against arbitrary finite-ancilla quantum adversaries; verifies exact closed forms and decimal bracket `(1.138, 1.139)`. | `FAITHFUL` |
| Theorem 1.6 (`thm:ROTWithCKSAndBalance`, `main.tex:447-449`) | `balancingGamma_secondBad_cks`, `exists_rot_gamma_near_cks_balanced`, `cks_balanced_gamma_bounds` | Takes `∀ ε : ℝ, 0 < ε → ...` reflecting Lemma 1.2; exact algebraic target `(48 + 2√2)/41` documented in Formalization Notes §1–2. | Proves `balancingGamma protocolSecondBad protocolReductionFromCKS = (48 + 2√2)/41`, strict bracket `1.239 < (48 + 2√2)/41 < 1.240`, and existence of complete `P` with `rotGamma P ≤ (48 + 2√2)/41 + ε`. | `balancing_lemma`, `protocolSecondBad`, `protocolReductionFromCKS`. | Directly instantiates `balancing_lemma` with Protocols 2 and 3; avoids the paper's 3-decimal truncation `1.239` (which is strictly below `(48 + 2√2)/41`). | `FAITHFUL` |
| Protocol 4 (`protocol:ROTFrom12ASR`, `main.tex:458-495`) | `protocolASRParallel`, `protocolASRParallel_complete`, `protocolASRParallel_marginal_complete`, `protocolASR`, `protocolASR_complete` | `protocolASRParallel N` takes unconstrained `N : ℕ` (literal $N - \lfloor\sqrt{N}\rfloor$-instance parallel protocol sending only $S$ and aborting with `none` on test failure); retained `protocolASR N hN` takes `hN : 2 ≤ N`. | Exact match: `protocolASRParallel N` achieves the exact $(N - \lfloor\sqrt{N}\rfloor)$-fold i.i.d. ROT product completeness for all `N : ℕ` (and marginal ROT completeness at every instance `r : UntestedIdx N`); `protocolASR N hN` is complete for all $N \ge 2$. | `TwoPartyProtocol`, `ROTProtocol`, `asrPsi`, `asrParallelMeasA`, `asrParallelMeasB`, `TestSubset`, `UntestedIdx`. | Explicitly models all $N$ two-qubit pairs, uniform random test subset of size $\lfloor\sqrt{N}\rfloor$, test verification with explicit abort, and $Z \otimes X$ measurements across all untested indices. | `FAITHFUL` |
| Lemma 1.7 (`lemma:ROTFrom12ASR`, `main.tex:502-504`) & Appendix C Thm & Lemma (`main.tex:795-829`) | `protocolASRParallel_aliceCheatingProb`, `protocolASRParallel_aliceCheatingProb_cos`, `protocolASRParallel_bobCheatingProb_ge`, `protocolASRParallel_bobCheatingProb_tendsto`, `protocolASRParallel_security`, `protocolASR_aliceCheatingProb_cos`, `protocolASR_bobCheatingProb_tendsto`, `protocolASR_security` | `protocolASRParallel` Alice bound holds for **all** `N : ℕ` and all `r : UntestedIdx N`; Bob $3/4$ lower bound holds for `2 ≤ N` (`0 < N - Nat.sqrt N ↔ 2 ≤ N`) and asymptotic limit as `N → ∞` (`Filter.atTop`). | Exact match: $P_A^* = (2+\sqrt{2})/4 = \cos^2(\pi/8)$ and $\gamma_A = (2+\sqrt{2})/3 \in (1.138, 1.139)$ for all `N : ℕ` and every produced instance `r`; $3/4 \le P_B^*(N)$ for `N ≥ 2` and $P_B^*(N) \to 3/4$, $\gamma_B(N) \to 3/2$, $\gamma(N) \to 3/2$ as $N \to \infty$. | `protocolASRParallel`, `protocolASR`, `asrTestDual`, `asrGuessDual`, `protocolASRParallel_bobCheatingProb_le_diag`. | Full SDP dual upper bounds and matching explicit parallel cheating-strategy lower bounds proved directly under standard Lean axioms without citing Amiri et al. as an axiom. | `FAITHFUL` |
| Protocol 5 (`protocol:RedRabinToCF`, `main.tex:559-570`) | `redRabinToCF`, `redRabinToCF_complete` | Takes any `P : ROTProtocol` with `hP : IsROTComplete P`; matches source 1:1. | `redRabinToCF P` is a complete balanced `CFProtocol` (`IsBalancedCFComplete`). | `ROTProtocol`, `CFProtocol`, `povmDilationUnitary`, `redCFConsistent`. | Genuine finite-round quantum compilation dilating Alice's and Bob's ROT POVMs coherently into unitary steps and consistency check. | `FAITHFUL` |
| Lemma 1.8 (`lemma:LB`, `main.tex:575-583`) & Appendix D (`main.tex:831-864`) | `redRabinToCF_aliceCheatingProb`, `redRabinToCF_bobCheatingProb`, `redRabinToCF_security` | Takes any `P : ROTProtocol` (even without completeness!). | Exact match: $P_{A,0}(\mathrm{redRabinToCF}\;P) = \tfrac{1}{2} + \tfrac{1}{2} P_A^*(P)$ and $P_{B,0}(\mathrm{redRabinToCF}\;P) = P_B^*(P)$. | `redRabinToCF`, `cfAliceCheatingProb`, `cfBobCheatingProb`. | Proves both inequalities for Alice and Bob against arbitrary finite-ancilla cheating strategies; strictly generalizes source by not needing `IsROTComplete P`. | `GENERALIZES` |
| Theorem 1.9 (`thm:LB`, `main.tex:599-601`) | `rotGamma_ge_lower_bound`, `lower_bound_gt_1097`, `lower_bound_gt_one`, `lower_bound_lt_1098` | Takes any `P : ROTProtocol` with `hP : IsROTComplete P`; matches source 1:1. | Exact match: $\gamma(P) \ge \tfrac{2}{3}(\sqrt{7}-1)$ with strict numerical bounds $1.097 < \tfrac{2}{3}(\sqrt{7}-1) < 1.098$. | `redRabinToCF_security`, `kitaev_lower_bound`, `rotGamma`. | Unconditional proof combining `redRabinToCF_security` with our self-contained proof of Kitaev's lower bound; inhabited on every complete protocol. | `FAITHFUL` |
| Corollary 1.10 (`main.tex:605-607`) | `achievableROTGammaSet`, `optimal_rot_gamma_bounds`, `optimal_rot_gamma_numerical_bounds` | Zero extra hypotheses (infimum over all complete quantum ROT protocols). | Exact match: $\tfrac{2}{3}(\sqrt{7}-1) \le \inf_{P\text{ complete}} \gamma(P) \le (48 + 2\sqrt{2})/41$, and strictly inside $(1.097, 1.240)$ (see Formalization Notes §2 regarding the paper's 3-decimal truncation `1.239`). | `rotGamma_ge_lower_bound`, `exists_rot_gamma_near_cks_balanced`, `cks_balanced_gamma_bounds`. | `achievableROTGammaSet` proved nonempty and bounded below (`le_csInf`, `csInf_le`); zero junk `sInf ∅ = 0` issues. | `FAITHFUL` |
| Definition A.1 (1-out-of-2 OT, `def:1-out-of-2 OT`, `main.tex:623-646`) | `OT12Protocol`, `IsOT12Complete`, `ot12AliceCheatingProb`, `ot12BobCheatingProb`, `ot12AliceCheatingProb_ge_half`, `ot12BobCheatingProb_ge_half` | Interactive two-party quantum protocol with outputs `Bool × Bool` (Alice's `(a, z)`) and `Bool × Bool` (Bob's `(x₀, x₁)`). | Exact match: uniform inputs `(a, x₀, x₁)`, honest $z = x_a$, dishonest-Alice probability of guessing `(x₀, x₁)`, dishonest-Bob probability of guessing `a`, both $\ge 1/2$. | `TwoPartyProtocol`, `POVM`, `sSup`. | Bounded above (`ot12AliceCheatingProb_bddAbove`, `ot12BobCheatingProb_bddAbove`) and used directly by `rotFromOT12`. | `FAITHFUL` |
| Definition A.2 (Coin flipping, `def:SCF`, `main.tex:652-669`) | `CFProtocol`, `IsCFComplete`, `IsBalancedCFComplete`, `cfAliceCheatingProb`, `cfBobCheatingProb`, `cfAliceCheatingProb_ge_honest`, `cfBobCheatingProb_ge_honest` | Interactive two-party quantum protocol with `Option Bool` outputs (`some false` = HEADS/0, `some true` = TAILS/1, `none` = abort). | Exact match: $z$-completeness (balanced when $z = 1/2$), cheating probabilities $P_{A,d}, P_{B,d} \ge \text{honest probability}$. | `TwoPartyProtocol`, `POVM`, `sSup`. | Covers both balanced strong/weak coin flipping and $z$-unbalanced weak coin flipping used in Lemma 1.2. | `FAITHFUL` |
| Proposition A.3 (Kitaev's lower bound, `thm:KitaevLB`, `main.tex:673-679`) | `KitaevDualAlice`, `KitaevDualBob`, `exists_kitaevDualAlice_lt`, `exists_kitaevDualBob_lt`, `kitaev_lower_bound_general`, `kitaev_lower_bound` | Takes any `P : CFProtocol` with `hP : IsBalancedCFComplete P` and `d : Bool` (plus general `kitaev_lower_bound_general` for arbitrary honest probability). | Exact match: $1/2 \le P_{A,d} \cdot P_{B,d}$. | `CFProtocol`, `KitaevDualAlice`, `KitaevDualBob`, hyperplane separation / conic SDP strong duality. | Proved completely from scratch under standard Lean axioms; instantiated on `redRabinToCF P` in Theorem 1.9. | `FAITHFUL` |
