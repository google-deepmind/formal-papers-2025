# Communication complexity of pointer chasing via the fixed-set lemma

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Emanuele Viola, *Communication complexity of pointer chasing via the
fixed-set lemma* (`arXiv:2507.08919`), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Communication complexity of pointer chasing via the fixed-set lemma*
- **Author(s)**: Emanuele Viola
- **Copyright**: Copyright © 2025 Emanuele Viola (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.08919 (`arXiv:2507.08919`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

In the $k$-pointer-chasing problem, two players hold arrays $a, b : \mathrm{Fin}\ n \to \mathrm{Fin}\ n$
(Alice holds $b$, Bob holds $a$) and aim to compute a balanced Boolean bit (such as the first bit)
of the pointer reached after following $k$ pointers starting at $a[0]$ (e.g., $b[a[b[a[0]]]]$ for
$k = 3$). Deterministic $k$-round protocols where Alice goes first are modeled by
`AlternatingProtocol`, whose round messages are arbitrary prefix-free binary decision trees
(`BitTree`), strictly generalizing fixed-length `BitString t` messages per round.

Using the fixed-set lemma (iteratively fixing non-alive coordinates to double unfixed density), we
prove Viola's round-elimination invariant (`no_alternatingProtocol_pointerChasingFrom`), derive
Theorem 1 verbatim (`no_roundProtocol_pointerChasing`), deduce the $n / 8$ communication lower bound
on $[n]^n \times [n]^n$ for arbitrary $k$ (`comm_gt_div_eight_of_computes`), and bridge
`AlternatingProtocol` to `Cslib.Communication.Protocol` to establish the unrestricted-round $n / 8$
lower bound for $k = \lfloor n / 8 \rfloor$ (`div_eight_lt_ecomplexityFun_pointerChasing`).

## Modules

- [`Papers/arxiv_2507_08919.lean`](Papers/arxiv_2507_08919/): top-level export module.
- [`Papers/arxiv_2507_08919/Defs.lean`](Papers/arxiv_2507_08919/Defs.lean): pointer chasing (`chaseFrom`, `chase`,
  `pointerChasing`), balanced output bits (`IsBalancedBit`, `firstBit`, `halfBit`, `msb`), fixed
  sets (`IsFixedOn`), unfixed density (`unfixedDensity`), liveness (`IsAlive`), and deterministic
  $k$-round protocols (`BitTree`, `AlternatingProtocol`) with two-sided budgets
  (`firstNeed`, `secondNeed`).
- [`Papers/arxiv_2507_08919/FixedSet.lean`](Papers/arxiv_2507_08919/FixedSet.lean): density upper bound
  (`unfixedDensity_le_one`), the fixed-set lemma (`exists_fixedSet_all_alive`), heavy alive fiber
  extraction (`exists_alive_fiber_card_ge`), base-case liveness
  (`exists_ne_of_isAlive_of_isBalancedBit`), and message-tree averaging
  (`BitTree.exists_leaf_subset_card_ge`).
- [`Papers/arxiv_2507_08919/RoundElimination.lean`](Papers/arxiv_2507_08919/RoundElimination.lean): master round-elimination
  theorem, Theorem 1, the $n / 8$ corollaries, the simulation of `Cslib.Communication.Protocol`,
  unrestricted-round lower bounds on `Cslib.Communication.Protocol.ecomplexityFun`, and joint
  non-vacuity witnesses.

## Statement Correspondence

| Source item (`pointer-chasing-fixed-set.tex`) | Lean declaration (`Papers.arxiv_2507_08919`) |
| :--- | :--- |
| 3-pointer chasing example (L50–51) | `chase_three` |
| Fixed-set lemma step (L100–112) | `exists_fixedSet_all_alive`, `exists_fixedSet_all_alive_with` |
| Theorem (L74–88) | `no_roundProtocol_pointerChasing`, `no_roundProtocol_pointerChasing_firstBit`, `no_alternatingProtocol_pointerChasingFrom` |
| $n / 8$ lower bound on $[n]^n \times [n]^n$ for any $k$ (L68–70) | `comm_gt_div_eight_of_computes`, `comm_add_rounds_gt_div_four_of_computes` |
| Unrestricted-round $n / 8$ lower bound for $k = n / 8$ (L70–71) | `depth_gt_div_eight_of_run_eq_pointerChasing`, `real_div_eight_lt_depth_of_run_eq_pointerChasing`, `div_eight_lt_ecomplexityFun_pointerChasing` |
| Joint non-vacuity witnesses | `nonvacuity_fullSpace_hypotheses`, `nonvacuity_fixedRound_witness` |
