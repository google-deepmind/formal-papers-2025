# A Time-Bound Signature Scheme for Blockchains (`arXiv:2510.03697`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Benjamin Marsh and Paolo Serafino, *"A Time-Bound Signature Scheme for
Blockchains"* (`arXiv:2510.03697`), proved completely under standard Lean axioms with zero
`sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *A Time-Bound Signature Scheme for Blockchains*
- **Author(s)**: Benjamin Marsh, Paolo Serafino
- **Copyright**: Copyright © 2025 Benjamin Marsh, Paolo Serafino (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.03697v1 (`arXiv:2510.03697v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all mathematical definitions, claims, algorithms, lemmas, propositions,
and theorems in `main.tex` (`arXiv:2510.03697`), building directly
on canonical upstream cryptographic and mathematical carriers from `Mathlib` and `CslibFrontier`
(`Cslib.Crypto.Protocols.SigmaProtocol.schnorr`, `Cslib.Crypto.Protocols.SigmaProtocol.fiatShamir`,
`Cslib.Crypto.Protocols.ROMSignature`, `Cslib.Probability.Forking`,
`Cslib.Crypto.CollisionResistant`, `Cslib.Crypto.Negligible`, and
`Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog`).

### Module Structure

- `Papers/arxiv_2510_03697.lean`: public umbrella re-exporting all submodules in
  `namespace Papers.arxiv_2510_03697`.
- `Papers/arxiv_2510_03697/Defs.lean`: time-check function $f_t(t_c, t_e)$ (`eq:tfunc`),
  vanilla Schnorr background, TB-Sig signing and verification, completeness, expiry and
  expiry-tampering rejection, and Algebraic Group Model (AGM) representations.
- `Papers/arxiv_2510_03697/HashAndConsensus.lean`: Claims 1–4 covering challenge hash security
  with $f_t$, necessity and collision-resistance sufficiency of committing to $t_e$, the
  decentralized blockchain clock (Lamport clock and total-order monotonicity), and PoW/PoS
  honest-majority and BFT ($f < N / 3$) consensus security bounds.
- `Papers/arxiv_2510_03697/Forking.lean`: typed TB-Sig random-oracle EUF-CMA scheme
  (`sec:EUF-CMA-game`), Algorithm 1 signing-oracle simulator (`alg:signsim`), Case-1
  counterexamples and sharp Bellare–Neven repair of Lemma 1 (`lem:tbFork`), concrete EUF-CMA
  reduction bound, and two-transcript discrete-logarithm extraction.
- `Papers/arxiv_2510_03697/EUFCMA.lean`: Theorem 1 — uniform strict-PPT random-oracle EUF-CMA
  security of native word-level TB-Sig under `PrimeOrderGroupFamily.DiscreteLog` (by an exact
  injective polynomial-time reduction to
  `PrimeOrderGroupFamily.DiscreteLog.eufCma_schnorrNativeROMScheme`), AGM security, and
  contrapositive discrete-logarithm solver existence.
- `Papers/arxiv_2510_03697/StackelbergMEV.lean`: EIP-1559 Stackelberg game with MEV extraction,
  Lemma 2 (`thm:min_bid`), Proposition 1 (public mempool), Proposition 2 (private mempool), and
  Proposition 3 (time-bound steady-state Stackelberg equilibrium and tie-breaking-free
  $\varepsilon$-equilibrium).
- `Papers/arxiv_2510_03697/Witnesses.lean`: unconditional non-degenerate joint-hypothesis
  witnesses inhabiting all structures and main theorem premises.

### Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2510_03697` |
| :--- | :--- |
| Time-check function `eq:tfunc` (`main.tex:149-154`) | `timeCheck`, `timeCheckNat`, `timeCheck_eq_true_iff`, `timeCheckNat_eq_one_iff` |
| TB-Sig Sign & Verify (`main.tex:155-171`) | `TBSignature`, `TBChallengeInput`, `tbSign`, `tbSignPMF`, `tbVerify`, `tbSign_verify_of_le`, `tbVerify_false_of_gt`, `tbVerify_false_of_expiry_ne` |
| Claim 1 (`main.tex:182-209`) | `collisionResistant_with_timeCheck`, `second_preimage_with_timeCheck`, `rom_challenge_uniform_with_timeCheck` |
| Claim 2 (`main.tex:211-237`) | `uncommitted_expiry_malleable`, `expiry_malleability_implies_hash_collision`, `expiry_malleability_rom_prob_eq`, `expiry_binding_of_collisionResistant` |
| Claim 3 (`main.tex:239-246`) | `LamportClock`, `BlockchainChain`, `blockchainChain_toLamportClock`, `blockchainChain_total_order`, `blockchainClock_expiry_irreversible` |
| Claim 4 (`main.tex:248-270`) | `honest_block_prob_gt_half`, `nakamotoCatchupProb_harmonic`, `negligible_nakamotoCatchupProb`, `bft_malicious_not_quorum`, `bft_quorum_honest_count`, `bft_quorum_intersection_honest` |
| Algorithm 1 `alg:signsim` (`main.tex:317-333`) | `tbSignSim`, `tbSignSim_accepts`, `tbSignSim_eq_real_transcript` |
| Lemma 1 `lem:tbFork` (`main.tex:336-373`) | `forking_literal_bound_false`, `tbRom_literal_forking_bound_false` (discrepancy witnesses); `timeBound_forking_lemma_abstract`, `tbRom_eufCma_bound` (sharp repaired bounds) |
| Theorem 1 (`main.tex:375-399`) | `tbExtract_eq_secret`, `discreteLog_implies_tbRom_eufCma`, `agm_tbSig_eufCma_of_discreteLog`, `exists_dlog_solver_of_tbForger` |
| Lemma 2 `thm:min_bid` (`main.tex:460-470`) | `min_bid_public_utility_iff`, `min_bid_public_strict`, `min_bid_public_weak`, `min_bid_private_strict`, `min_bid_private_weak` |
| Proposition 1 (`main.tex:474-489`) | `public_mempool_delayed_of_gt`, `public_mempool_exists_mev_delayed` |
| Proposition 2 (`main.tex:500-512`) | `private_mempool_delayed_of_gt`, `private_mempool_exists_mev_delayed` |
| Proposition 3 (`main.tex:521-531`) | `bidder_weakly_prefers_immediate`, `tbProducer_immediate_bestResponse_of_expiry_eq`, `timeBound_stackelberg_equilibrium`, `timeBound_stackelberg_eps_strict` |

## Formalization Notes

### Lemma 1 (`lem:tbFork`, `main.tex:336-373`, `arXiv:2510.03697`): Challenge-collision term in the Time-Bound Forking Lemma

The statement of Lemma 1 (`main.tex:351-354`) asserts that the rewinding algorithm produces two
accepting transcripts with distinct challenges $c_1 \neq c_2$ with probability at least
$\varepsilon^2 / (q_H + q_S + 1)$, dropping the challenge-collision factor $(1 - 2^{-n})$ in the
final step of the proof (`main.tex:369-372`, described there as absorbing the negligible
$2^{-n}$ term for $n \ge 128$).

Strictly as an exact non-asymptotic inequality, the unadjusted bound $\ge \varepsilon^2 / (q_H +
q_S + 1)$ does not hold without subtracting the challenge-collision loss $\varepsilon / \lvert
H \rvert$ (and accounting for signing-oracle programming collisions when $q_S > 0$). Under all
standing hypotheses of `arXiv:2510.03697`, we formalize both abstract and concrete
counterexamples under standard Lean axioms:

- `Papers.arxiv_2510_03697.forking_literal_bound_false`: for every query count $q \ge 1$ and
  finite challenge space $H$ with $\lvert H \rvert \ge 2$, a single-challenge guessing
  algorithm achieves acceptance probability $\varepsilon = 1 / \lvert H \rvert > 0$ while its
  forking probability is $0 < \varepsilon^2 / q$.
- `Papers.arxiv_2510_03697.tbRom_literal_forking_bound_false` (instantiated concretely on
  $\mathbb{Z}/7\mathbb{Z}$ in `witness_tbRom_forking_counterexample`): for any prime-order
  group $\mathbb{G}$ with generator $g \neq 0$, the 1-query, 0-signing-query constant-output
  forger `tbGuessingForger` ($R^\star = 0$, $z^\star = 1$) wins the TB-Sig EUF-CMA game with
  strictly positive probability $\varepsilon > 0$ (so $\varepsilon^2 / (1 + 0 + 1) > 0$), yet
  no two distinct challenges $c_1 \neq c_2$ can both satisfy $1 \cdot g = 0 + \iota(c_i) \cdot
  (s \cdot g)$, so forking produces two distinct accepting transcripts with probability $0$.

The standard sharp Bellare–Neven / Pointcheval–Stern bound restores the exact non-asymptotic
inequality:

- `Papers.arxiv_2510_03697.timeBound_forking_lemma_abstract`:
  $\mathrm{frk} \ge \varepsilon^2 / (q_H + q_S + 1) - \varepsilon / \lvert H \rvert$.
- `Papers.arxiv_2510_03697.tbRom_eufCma_bound`:
  $\varepsilon \le \frac{Q_s(Q_s + Q_{\mathrm{ro}})}{q} + \frac{Q_{\mathrm{ro}} + 1}{\lvert C \rvert} + \sqrt{(Q_{\mathrm{ro}} + 1)\,\varepsilon_{\mathrm{DL}}}$.

Because the subtracted collision terms are negligible in the security parameter, downstream
Theorem 1 (`discreteLog_implies_tbRom_eufCma`, `agm_tbSig_eufCma_of_discreteLog`,
`exists_dlog_solver_of_tbForger`) holds in full without weakening. In the proof of Theorem 1
(`main.tex:390`), where $g^{z_1} = R^\star Y^{c_1}$ and $g^{z_2} = R^\star Y^{c_2}$ are
combined, the exact quotient yields $g^{z_1 - z_2} = Y^{c_1 - c_2}$ and hence
$s = (z_1 - z_2) / (c_1 - c_2)$ (formalized in `tbExtract_eq_secret`), rather than the sign-flipped
denominator $c_2 - c_1$ written in the proof sketch.
