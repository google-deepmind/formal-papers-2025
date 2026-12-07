# On the coefficients of interior and exterior polynomials of polymatroids (`arXiv:2509.22142`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Guan–Jin–Ma–Yang, *"On the coefficients of interior and exterior
polynomials of polymatroids"*, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`, zero extra axioms). All declarations reside in `namespace Papers.arxiv_2509_22142`
and build directly on canonical `Polymatroid α`, `BasePolymatroid α`, `Matroid α`,
`MultiHypergraph V E`, and `IsUnimodalFin` carriers.

## Formalization Notes

Notes on statement discrepancies identified while formalizing the compiled TeX source
`The_coefficients_of_interior_and_exterior_polynomials.tex`
(`arXiv:2509.22142`, submitted 2025-09-26). Every discrepancy below is accompanied by its repaired
Lean formulation and a compiled counterexample in [`Counterexamples.lean`](Papers/arxiv_2509_22142/Counterexamples.lean) (or
[`Specializations.lean`](Papers/arxiv_2509_22142/Specializations.lean)).

### 1. Proposition `\ref{P+P*}` (i), second equality (`L284`) requires colooplessness

- **Source statement (`L284`)**: States unconditionally that `r_k(P) = r'_k(P^*)` for every
  polymatroid `P` and every integer `k ≥ 0`.
- **Note**: Under `f^*(I) = f([n] \ I) - f([n]) + ∑_{i' ∈ I} f({i'})` (`L188`), a
  singleton rank in the dual equals `f^*({i}) = f([n] \ {i}) - f([n]) + f({i})`. Unless
  `f([n] \ {i}) = f([n])` for every `i ∈ [n]` (i.e., `P` is coloopless), `f^*({i})` can be
  strictly smaller than `f({i})`, causing `∑_{i ∈ F} f^*({i}) - f^*(F)` to differ from
  `f([n]) - f([n] \ F)`.
- **Counterexamples ([`Counterexamples.lean`](Papers/arxiv_2509_22142/Counterexamples.lean))**:
  - `counterexampleDualityUniform` (`U_{2,2}` on `Fin 2`):
    `counterexampleDualityUniform_fails_eRCut_eq_eRPrimeCut` proves `eRCut P 1 = 1` (`rCut P 1 = 1`),
    while `excess P.dual = 0` so `eRPrimeCut P.dual 1 = ⊤`.
  - `counterexampleDualityFinite` (`U_{1,1} ⊕ U_{1,2}` on `Fin 3`):
    `counterexampleDualityFinite_fails_rCut_eq_rPrimeCut` proves that both invariants exist as
    finite naturals (`1 ≤ P.r`, `1 ≤ excess P.dual`), yet `rCut P 1 = 1 ≠ 2 = rPrimeCut P.dual 1`.
- **Amended Lean statements**:
  - First equality (unconditional): `eRPrimeCut_eq_eRCut_dual` and `rPrimeCut_eq_rCut_dual_of_le`
    ([`PropDuality.lean`](Papers/arxiv_2509_22142/PropDuality.lean)).
  - Second equality (guarded): `eRCut_eq_eRPrimeCut_dual_of_forall_rk_sdiff` and
    `rCut_eq_rPrimeCut_dual_of_forall_rk_sdiff_of_le` under `∀ i ∈ P.E, P.rk (P.E \ {i}) = P.r`.

### 2. Remark `L411` (`C_j(P(M))` and `r'_k(P(M))`) requires looplessness

- **Source statement (`L411`)**: Claims for any matroid `M` that `r'_2(P(M)) = f'_2(M)` and
  `C_j(P(M)) = C_j(M)` (and hence derives Theorem `\ref{connected}`(ii) from Theorem
  `\ref{connected-exterior2}`(ii) on `P(M)`).
- **Note**: For a matroid loop `e`, `{e}` is a `1`-element matroid circuit (`{e} ∈ C_1(M)`),
  whereas `(P(M)).rk {e} = 0` prevents `{e}` from satisfying `∑_{i ∈ C} rk({i}) - rk(C) = 1`
  (in fact `C_1(P) = ∅` for every polymatroid `P`), and loops contribute `0` to `∑_{i ∈ F} rk({i})
  - rk(F)` while contributing `1` to `|F| - rk(F)`.
- **Counterexamples ([`Counterexamples.lean`](Papers/arxiv_2509_22142/Counterexamples.lean))**:
  - `loopyTwoMatroid_fails_circuits_and_rPrimeCut` (`U_{0,2}` on `Fin 2`): `{0}` is a matroid
    circuit while `(circuitsOfCard (Polymatroid.ofMatroid M) 1).card = 0`, and `f'_2(M) = 2` while
    `eRPrimeCut (Polymatroid.ofMatroid M) 2 = ⊤`.
  - `twoLoopsPlusParallelThreeMatroid_fails_circuits_and_rPrimeCut` (`U_{0,2} ⊕ U_{1,3}` on
    `Fin 5`): both cut invariants are finite yet `f'_2(M) = 2` while `rPrimeCut (ofMatroid M) 2 = 3`.
- **Amended Lean statements ([`Specializations.lean`](Papers/arxiv_2509_22142/Specializations.lean))**:
  - `excess_ofMatroid`, `eRPrimeCut_ofMatroid`, and `circuitsOfCard_ofMatroid` under `[M.Loopless]`.
  - `toLaurent_aeval_X_one_tuttePoly_eq_of_lt` and `coeff_aeval_X_one_tuttePoly_eq_of_lt` recover
    Theorem `\ref{connected}`(ii) unconditionally for *all* finite matroids (including matroids with
    loops) by applying part (i) to the matroid dual `M✶` via Whitney duality.
  - Note also on Theorem `\ref{connected}` (`L96–97`): when `|E| - d - i` or `d - i` would be
    negative (e.g., `M = U_{n,n}` or `M = U_{0,n}` with `i = 1`), the `y^{|E|-d-i}` and `x^{d-i}`
    coefficients are matching `0` values under Laurent-series indexing (`toLaurent_aeval_*`), which
    coincide with `Polynomial.coeff` when `i ≤ |E| - d` (resp. `i ≤ d`).

### 3. Remarks `L412` and `L442` non-unit step jumps and `k ≤ |E|` bounds

- **Source statements (`L114`, `L412`, `L442`, `L444`)**:
  1. Remark `L412` states for an arbitrary polymatroid `P` that `|H_j(P)| = 0` for all `j ≤ k` if
     and only if `f([n] \ J) = f([n])` for all `|J| = k`.
  2. Remark `L442` states for an arbitrary polymatroid `P` that `|C_j(P)| = 0` for all `j ≤ k` if
     and only if `∑_{i' ∈ J} f({i'}) = f(J)` for all `|J| = k`.
  3. Corollaries `\ref{connected-exterior}` (`L114`) and `\ref{connected-interior}` (`L444`) state
     quantification over `k ≤ n - 1` (requiring `n ≥ 1` on empty ground sets unless phrased as
     `k ≤ n`).
- **Note**: On a polymatroid whose rank function drops by `≥ 2` on singletons, hyperplanes
  `H_j(P)` (`f(H) = f([n]) - 1`) can all be empty while `f([n] \ J) < f([n])`, and circuits `C_j(P)`
  (`∑ f({i'}) - f(C) = 1`) can all be empty while `f(J) < ∑ f({i'})`.
- **Counterexamples ([`Counterexamples.lean`](Papers/arxiv_2509_22142/Counterexamples.lean))**:
  - `twoUniformTwoPolymatroid_fails_remark_L412` (`2 * U_{2,2}` on `Fin 2`, `k = 1`): all
    `hyperplanesOfCorank P j` are empty, yet `P.rk (P.E \ {0}) = 2 ≠ 4 = P.r` and
    `[y^1] X_P(y) = 0 ≠ 4`.
  - `twoUniformOneThreePolymatroid_fails_remark_L442` (`2 * U_{1,3}` on `Fin 3`, `k = 2`): all
    `circuitsOfCard P j` are empty, yet `P.rk {0} + P.rk {1} = 4 ≠ 2 = P.rk {0, 1}` and
    `[x^2] I_P(x) = 1 ≠ 10`.
- **Amended Lean statements ([`Specializations.lean`](Papers/arxiv_2509_22142/Specializations.lean))**:
  - `forall_hyperplanesOfCorank_eq_empty_iff_of_unit_drop` (`L412`, under unit rank drops on
    spanning sets) and `hyperplanesOfCorank_one_eq_empty_iff_of_rk_sdiff_le` (`k = 1`).
  - `forall_circuitsOfCard_eq_empty_iff_of_rk_singleton_le_one` (`L442`, under
    `∀ e ∈ P.E, P.rk {e} ≤ 1`).
  - `forall_coeff_exteriorPoly_eq_choose_iff_of_le` (`L114`) and
    `forall_coeff_interiorPoly_eq_choose_iff_of_le` (`L444`), unconditional for `k ≤ P.E.ncard`.

### 4. Cut-existence boundary, Claim 2(ii) set notation, and Definition 4.1 (`L258–260`, `L326`, `L458`)

- **Cut existence (`L258`, `L294–295`, `L463–464`)**: By Proposition `\ref{rP+r'P}`(i), `r_2(P)`
  (resp. `r'_2(P)`) exists as a natural number if and only if `2 ≤ P.r` (resp. `2 ≤ excess P`). When
  `P.r ≤ 1` or `excess P ≤ 1`, Theorems `\ref{connected-exterior2}` and `\ref{unimodality}` hold
  for all `i : ℕ` (`eRCut P 2 = ⊤` / `eRPrimeCut P 2 = ⊤` in `ℕ∞`). Both extended (`ℕ∞`) and
  `2`-guarded `ℕ` statements are formalized.
- **Claim 2(ii) (`L326`, `L379`)**: Writes `H_j(P) \ H^t_j(P)` instead of `{H \ {t} | H ∈ H_j(P)
  \ H^t_j(P)}` (the formula actually proved in `L365`) and writes `H_{j-1}(P \ t)` in the final
  inclusion line `L379`. Repaired via `Finset.erase t` in `card_hyperplanesOfCorank_delete_add_avoiding`
  ([`MainTheorem.lean`](Papers/arxiv_2509_22142/MainTheorem.lean)).
- **Definition 4.1 (`L458`)**: Defines unimodality via `a_i ≤ a_{i+1}` for `i < k` and
  `a_i ≥ a_{i+1}` for `i > k`, leaving `i = k` unconstrained. Over any linear order, totality
  resolves `a_k` vs. `a_{k+1}` (mode `k + 1` if `a_k ≤ a_{k+1}`, else mode `k`), making it
  logically equivalent to `IsUnimodalFin` (`isPaperUnimodal_iff_isUnimodalFin` in
  [`Unimodality.lean`](Papers/arxiv_2509_22142/Unimodality.lean)).

### 5. Example `\ref{EX}` exterior polynomial tail (`L419`)

- **Source statement (`L419`)**: For the `5`-element polymatroid `P` defined in `L417`, states
  `X_P(y) = 1 + 3y + 5y^2 + 6y^3 + 3y^4 + y^5`.
- **Note**: Summing the quoted coefficients gives `X_P(1) = 1 + 3 + 5 + 6 + 3 + 1 = 19`,
  whereas direct enumeration of the bases of `exampleEX` (`(u, v) ∈ {(1, 2), (2, 1)}` where
  `u = a₁ + a₂ + a₃ ≤ 2` with `a₁, a₃ ≤ 1` and `v = a₄ + a₅ ≤ 2`) yields `3 × 3 + 4 × 2 = 17`
  bases, and for a `5`-element polymatroid `natDegree X_P ≤ 5 - 1 = 4`. Hence the true polynomial
  is `X_P(y) = 1 + 3y + 5y^2 + 6y^3 + 2y^4` (`[y^4] = 2`, `[y^5] = 0`). All degree `≤ 3`
  identities in `L420` hold verbatim.
- **Verified in [`Specializations.lean`](Papers/arxiv_2509_22142/Specializations.lean)**: `exampleEX_exteriorPoly` and
  `exampleEX_exteriorPoly_tail_erratum`.

### 6. Hypergraphical Corollaries (`L150`, `L424–431`, `L449–451`)

- **Vertex-deleting subgraph `Bip H|_{E \ H'}` (`L150`, `L425`)**: The definition in `L150` forms
  `Bip H|_{E'}` on the vertex set `\bigcup E' ⊆ V` of vertices incident to `E'`, dropping any
  vertices isolated from `E'`. Consequently `Bip H|_{E \ H'}` undercounts connected components when
  removing `H'` isolates vertices (or leaves `E \ H' = ∅`). The hypergraphical polymatroid `P_H`
  instead counts components in the *spanning* subhypergraph on all vertices `V` (`edgeCompCount` in
  [`HypergraphBridge.lean`](Papers/arxiv_2509_22142/HypergraphBridge.lean)). In addition, `H_j(H)` in `L425` quantifies
  `e ∈ E \ H'` instead of `e ∈ H'` (a set `H'` already in `E \ H'` leaves `(E \ H') ∪ {e} =
  E \ H'`) and writes `|H| = j` for `|H'| = j`.
- **Nonempty hyperedges, excess `g`, and binomial index shifts (`L425`, `L428–430`, `L450`)**:
  1. `H.toPolymatroid.rk {e} = #(H.inc e) - 1` requires nonempty hyperedges `∀ e ∈ H.edges,
     (H.inc e).Nonempty` (otherwise `0 - 1 = 0 ≠ #(∅) - 1` in `ℤ`).
  2. For a connected hypergraph with nonempty hyperedges, `excess P_H = ∑_{e ∈ E} deg(e) - |E| -
     (|V| - 1) = ∑_{e ∈ E} deg(e) - |E| - |V| + 1`. Line `L425` omits `+ 1`, defining `g = ∑ deg -
     |E| - |V|`, and `L429` additionally writes `\binom{g + i - 2}{i}` in the first term (off by `2`
     from `excess P_H + i - 1`) while writing `\binom{g + i - 1 - j}{i - j}` in the sum (off by `1`).
  3. Line `L450` writes `\binom{∑ deg - |E| - |V| + i - 2}{i}` instead of `\binom{excess P_H + i -
     1}{i} = \binom{∑ deg + i - (|E| + |V|)}{i}` (an offset of `2` in `ℤ`, and avoiding `ℕ`
     truncation when `excess P_H = 0`).
  4. Line `L428` writes `\binom{|V| - 2 + i}{i}` vs. `\binom{|V| + i - 2}{i}` (which agree for
     `|V| ≥ 2`, while only `|V| + i - 2` avoids `ℕ` truncation at `|V| = 1, i = 1`).
- **Counterexamples ([`Counterexamples.lean`](Papers/arxiv_2509_22142/Counterexamples.lean))**:
  - `completeTwoThree_fails_hypergraphical_corollaries` on `K_{2,3}` (`|V| = 2`, `|E| = 3`,
    `∑ deg = 6`, `egirth ≥ 4`): `g_paper = 1 ≠ 2 = excess P_H` and `L429`/`L450` yield
    `\binom{0}{1} = 0 ≠ 2 = [x^1] I_{K_{2,3}}(x)`.
  - `fourVertexTwoEdgeHypergraph_fails_vertexDeletedBip` on `H₄` (`V = {0,1,2,3}`, `e₀ = {0,1}`,
    `e₁ = {1,2,3}`): `H₄.edgeCompCount {1} = 2` whereas `vertexDeletedBipGraph H₄ {1}` is connected
    (`1` component), and `H₄.edgeCompCount ∅ = 4` whereas `vertexDeletedBipGraph H₄ ∅` is empty.
- **Amended Lean statements ([`Specializations.lean`](Papers/arxiv_2509_22142/Specializations.lean))**:
  `coeff_exteriorPoly_hypergraph_eq_of_lt`, `coeff_interiorPoly_hypergraph_eq_of_lt`, and
  `forall_coeff_interiorPoly_hypergraph_eq_iff_egirth`.

## Source & Attribution

- **Title**: *On the coefficients of interior and exterior polynomials of polymatroids*
- **Author(s)**: Xiaxia Guan, Xian'an Jin, Tianlong Ma, Weihua Yang
- **Copyright**: Copyright © 2025 Xiaxia Guan, Xian'an Jin, Tianlong Ma, Weihua Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.22142 (`arXiv:2509.22142v1`, submitted 2025-09-26); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

- **Axioms**: Every theorem in `Papers.arxiv_2509_22142` is proved under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`) with zero additional hypotheses or external axioms.
- **Main results formalized**:
  - Coordinate ranges, projected coordinate slices `\widehat{P}^t_j`, Proposition
    `\ref{rank function of Pj}`, and Lemma `\ref{deletion-contraction-IX}` on `Polymatroid α`
    ([`Defs.lean`](Papers/arxiv_2509_22142/Defs.lean)).
  - Cut invariants `r_k(P)` and `r'_k(P)` (`eRCut`/`rCut` and `eRPrimeCut`/`rPrimeCut` in `ℕ∞`
    and `ℕ`), Proposition `\ref{rP+r'P}` (i)–(iii), Remark `\ref{dual-polymatroid,duality-relation}`
    (`P.dual.toBasePolymatroid = (-P.toBasePolymatroid).translate (fun i ↦ (P.rk {i} : ℤ))` and
    `interiorPoly` / `exteriorPoly` duality swap), and Proposition `\ref{P+P*}` (i)–(ii)
    ([`PropDuality.lean`](Papers/arxiv_2509_22142/PropDuality.lean)).
  - Lemma `\ref{coefficients-12}`, base cases `P.r ≤ 1`, Claims 1–2, and Theorem
    `\ref{connected-exterior2}` (i)–(ii) expressing `[y^i] X_P(y)` (for `(i : ℕ∞) < eRCut P 2`)
    and `[x^i] I_P(x)` (for `(i : ℕ∞) < eRPrimeCut P 2`) in terms of corank-`1` hyperplanes of
    corank `j` and `j`-element polymatroid circuits ([`MainTheorem.lean`](Papers/arxiv_2509_22142/MainTheorem.lean)).
  - Complete hypergraph–polymatroid bridges: bijection between spanning hypertrees of
    `MultiHypergraph V E` and bases of `H.toPolymatroid.toBasePolymatroid`, equality of
    `H.interiorPoly` / `H.exteriorPoly` with `H.toPolymatroid.toBasePolymatroid.{interiorPoly,
    exteriorPoly}`, spanning bipartite Levi subgraph nullity, unicyclic circuit characterization,
    and Levi girth criterion ([`HypergraphBridge.lean`](Papers/arxiv_2509_22142/HypergraphBridge.lean)).
  - Specializations to finite matroid Tutte polynomials (Theorem `\ref{connected}`, Remark
    `L409–413`), maximal-coefficient criteria (Corollaries `\ref{connected-exterior}` and
    `\ref{connected-interior}`, Remarks `L412` and `L442`), Example `\ref{EX}`, and the
    hypergraphical corollaries (`L424–431`, `L449–451`) ([`Specializations.lean`](Papers/arxiv_2509_22142/Specializations.lean)).
  - Partial unimodality of the coefficients of `X_P(y)` (up to `r_2(P)`) and `I_P(x)` (up to
    `r'_2(P)`), equivalence of Definition 4.1 (`IsPaperUnimodal`) with `IsUnimodalFin`, and
    matroid Tutte coefficient unimodality (`L506–508`) ([`Unimodality.lean`](Papers/arxiv_2509_22142/Unimodality.lean)).
  - Mechanized counterexamples for every statement discrepancy in the source preprint
    ([`Counterexamples.lean`](Papers/arxiv_2509_22142/Counterexamples.lean); see `## Formalization Notes`).

## Module Map

| File | Key declarations | Source correspondence |
|:--- |:--- |:--- |
| [`../arxiv-2509.22142.lean`](Papers/arxiv_2509_22142/) | Root export module | All compiled TeX sections |
| [`Defs.lean`](Papers/arxiv_2509_22142/Defs.lean) | `polyMinCoord`, `polyMaxCoord`, `eraseSlicePolymatroid`, `excess`, `eRCut`, `rCut`, `eRPrimeCut`, `rPrimeCut`, `IsFlat`, `IsCircuit`, `hyperplanesOfCorank`, `circuitsOfCard` | `L218–236`, `L239–241`, `L249–278`, `L321` |
| [`PropDuality.lean`](Papers/arxiv_2509_22142/PropDuality.lean) | `eRCut_mono`, `eRPrimeCut_mono`, `dual_toBasePolymatroid`, `dual_interiorPoly_eq_exteriorPoly`, `eRPrimeCut_eq_eRCut_dual`, `eRCut_eq_eRPrimeCut_dual_of_forall_rk_sdiff`, `card_circuitsOfCard_eq_card_hyperplanesOfCorank_dual` | `L186–195`, `L255–262`, `L281–287` |
| [`MainTheorem.lean`](Papers/arxiv_2509_22142/MainTheorem.lean) | `coeff_zero_exteriorPoly_toBasePolymatroid`, `coeff_one_exteriorPoly_toBasePolymatroid`, `card_hyperplanesOfCorank_one_le_one`, `coeff_exteriorPoly_eq_of_lt_eRCut`, `coeff_interiorPoly_eq_of_lt_eRPrimeCut` | `L210–216`, `L291–407` |
| [`HypergraphBridge.lean`](Papers/arxiv_2509_22142/HypergraphBridge.lean) | `leviSub`, `isBase_toPolymatroid_iff_isHypertree`, `interiorPoly_toPolymatroid_eq`, `exteriorPoly_toPolymatroid_eq`, `isCircuit_toPolymatroid_iff_unicyclic_length`, `two_mul_add_two_le_egirth_leviGraph_iff` | `L144–158`, `L424–440`, `L449–451` |
| [`Specializations.lean`](Papers/arxiv_2509_22142/Specializations.lean) | `toLaurent_aeval_one_X_tuttePoly_eq_of_lt`, `toLaurent_aeval_X_one_tuttePoly_eq_of_lt`, `forall_coeff_exteriorPoly_eq_choose_iff_of_le`, `forall_coeff_interiorPoly_eq_choose_iff_of_le`, `exampleEX`, `coeff_exteriorPoly_hypergraph_eq_of_lt`, `coeff_interiorPoly_hypergraph_eq_of_lt`, `forall_coeff_interiorPoly_hypergraph_eq_iff_egirth` | `L93–102`, `L113–115`, `L409–451` |
| [`Unimodality.lean`](Papers/arxiv_2509_22142/Unimodality.lean) | `isPaperUnimodal_iff_isUnimodalFin`, `coeff_exteriorPoly_succ_le_of_le_pred_of_lt_eRCut`, `isUnimodalFin_coeff_exteriorPoly_of_lt_eRCut`, `isUnimodalFin_coeff_interiorPoly_of_lt_eRPrimeCut`, `isUnimodalFin_toLaurent_aeval_one_X_tuttePoly_of_lt_f2` | `L453–508` |
| [`Counterexamples.lean`](Papers/arxiv_2509_22142/Counterexamples.lean) | `counterexampleDualityUniform_fails_eRCut_eq_eRPrimeCut`, `counterexampleDualityFinite_fails_rCut_eq_rPrimeCut`, `loopyTwoMatroid_fails_circuits_and_rPrimeCut`, `twoLoopsPlusParallelThreeMatroid_fails_circuits_and_rPrimeCut`, `twoUniformTwoPolymatroid_fails_remark_L412`, `twoUniformOneThreePolymatroid_fails_remark_L442`, `completeTwoThree_fails_hypergraphical_corollaries`, `fourVertexTwoEdgeHypergraph_fails_vertexDeletedBip` | Counterexamples to `L150`, `L284`, `L411–412`, `L424–431`, `L442`, `L449–451` |
