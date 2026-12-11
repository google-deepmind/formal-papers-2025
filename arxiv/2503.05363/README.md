# Formalization of `arXiv:2503.05363v2` — *Lonely passengers: a short proof*

Standalone Lean 4 formalization of John Haslegrave's *Lonely passengers: a short proof*
(`arXiv:2503.05363v2`), proving that when $n \ge 2$ passengers independently board one of $k \ge 1$
buses uniformly at random, the probability of at least one lonely passenger is strictly increasing
in $k$ (Theorem 1), and more strongly, the number of lonely passengers $L_n^{(k+1)}$ strictly
stochastically dominates $L_n^{(k)}$ (Theorem 2).

## Source & Attribution

- **Title**: *Lonely passengers: a short proof*
- **Author(s)**: John Haslegrave
- **Copyright**: Copyright © 2025 John Haslegrave (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2503.05363> (`arXiv:2503.05363v2`); DOI:
  <https://doi.org/10.1214/25-ECP722>; *Electron. Commun. Probab.* 30, 1–4 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (<https://creativecommons.org/licenses/by/4.0/>, legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Section-to-Lean Correspondence

| Source Location (`arXiv:2503.05363v2`) | Mathematical Content | Lean Declaration(s) |
| :--- | :--- | :--- |
| Section 1 (Introduction) | Bus occupancy `X_i`, lonely passenger count `L_n^(k)`, tail probability `p_{n,k,r}`, strict stochastic dominance `L_n^(k+1) ≻ L_n^(k)` | `Papers.arxiv_2503_05363.busCount`, `lonelyCount`, `lonelyProb`, `StochasticallyDominates` (`Definitions.lean`) |
| Section 2 (Setup) | Configuration space `[k+1]^n × [k]^n`, bus-reassignment coupling, uniform marginal laws | `Papers.arxiv_2503_05363.Config`, `reassign`, `busCount_reassign`, `card_filter_reassign`, `card_filter_fst` (`Coupling.lean`) |
| Section 2, Theorem 1 | `p_{n,k+1,1} > p_{n,k,1}` for all `n ≥ 2`, `k ≥ 1` | `Papers.arxiv_2503_05363.theorem_one` (`Theorem1.lean`) |
| Section 2, Theorem 2 | `p_{n,k,r} ≤ p_{n,k+1,r}` for all `r` and `L_n^(k+1) ≻ L_n^(k)` for all `n ≥ 2`, `k ≥ 1` | `Papers.arxiv_2503_05363.lonelyProb_le_succ`, `theorem_two` (`Theorem2.lean`) |
| Non-vacuity witness | Concrete verification at `n = 2, k = 1` | `Main.lean` |

## Formalization Notes

- **Minor proof repair in Theorem 2 (`D_{m,ℓ}` when `r - ℓ = 1` and `m ≥ 3`)**:
  In Section 2, the proof of Theorem 2 defines the event `D` with condition (iii) requiring
  `J(σ) > 1` (in 1-indexed notation, so `X_{Y_1} = 1`). When `r - ℓ = 1` and `m ≥ 3`, the
  constructed configuration `τ` obtained from `σ ∈ E_{m,ℓ,[1]}` leaves one passenger on bus
  `k + 1` and moves the remaining `m - 1 ≥ 2` passengers to bus `Y_1`. In this case
  `X_{Y_1}(τ) = m - 1 ≥ 2 ≠ 1`, so `J(τ) = 1` rather than `J(τ) > 1`. Nevertheless, `τ` still
  belongs to `A_r \ A'_r`: before reassignment bus `k + 1` plus `r - 1` buses in `[k]` have
  count `1` (giving `r` lonely passengers), and after reassignment bus `Y_1` has count `m ≥ 3`
  while all other buses in `[k]` are unchanged (leaving `r - 1 < r` lonely passengers).
  Allowing `J(τ) = 1` in the `initLonelyCount = r - 1` branch of `D_{m,ℓ}` preserves both
  `D_{m,ℓ} ⊆ A_r \ A'_r` and pairwise disjointness of the `D_{m,ℓ}`, completing the proof of
  Theorem 2 verbatim without changing the theorem statement.
- **Verification**: All modules compile `sorry`-free under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`).
