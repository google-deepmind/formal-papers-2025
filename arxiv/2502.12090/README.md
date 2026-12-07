# On Cyclotomic Nearly-Doubly-Regular Tournaments (`arXiv:2502.12090v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Shohei Satake**, *"On cyclotomic nearly-doubly-regular tournaments"*,
[`arXiv:2502.12090v2`](https://arxiv.org/abs/2502.12090).

## Scope

Every numbered definition, lemma, theorem, conjecture implication, and concrete example of
`arXiv:2502.12090v2` is formalized in `namespace Papers.arxiv_2502_12090` on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers (`Digraph V`, `Digraph.IsTournament`,
`Digraph.adjMatrix`, `Finset.addDiffCount`, `AddChar`, `MulChar`, `gaussSum`, `jacobiSum`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero
megatheorem axioms:

* **Unconditional main results, lemmas, examples, and remarks**: Theorem 1 (`theorem_main1`),
  Theorem 2 (`theorem_main2_charpoly`, `theorem_main2`, `canonicalEigenvalues_Nodup`,
  `theorem_main2_multiplicities`), Definitions 4–5 (`IsAlmostDifferenceSet`, `cayleyDigraph`),
  Lemma 6 (`lem_ND1`, `lem_ND1_iff`), Lemma 7 (`lem_ND2`), Theorem 8 (`thm_DHL`, proved
  unconditionally via quartic cyclotomic numbers, Jacobi sums, and Lucas' theorem), Remark 9
  (`cayleyDigraphCyclotomicCosetIso`), Example 10 ($q = 13$ and $q = 29$ almost difference sets
  and $NDR_q$), Lemma 11 (`lem_cha`), Lemma 12 (`lem_techmain`), Remark 13
  (`rem_almostDiffBaseSet_eq_iff_one_mem`), Example 14 ($S_D = C_1^{(2)}$ for $q = 13$ and
  $q = 29$), and Remark 16 (`rem_125_cyclotomicTournament`) are proved unconditionally under
  standard Lean axioms.
* **Additional formalized content from Remark 15 and Section 4 Concluding Remarks 1–3**:
  - Remark 15: oddness of the prime-power exponent (`rem_primepower_odd_exponent`) and the
    non-prime prime power $q = 5^3 = 125$ with the explicit solutions $(\pm 2, 2), (\pm 11, 5)$
    to $X^2 + 4 = Y^3$ (`rem_primepower_125`); Cohn's cited Diophantine classification of all
    integer solutions to $X^2 + 4 = Y^r$ ($r \ge 3$) is an external literature remark.
  - Section 4 Remark 1: the affine automorphism family $\sigma_{a, b}(x) = a x + b$ for
    $a \in C_0^{(4)}, b \in \mathbb{F}_q$ (`cyclotomicTournamentAffineIso`); full equality with
    $\mathrm{Aut}(CT_p)$ and the two arc-orbits remark cite Goldberg's method and Astié-Vidal–Dugat.
  - Section 4 Remark 2: exact eigenvalue moduli and comparison
    $\|\lambda_{2,\pm}\| = (\sqrt{q} + 1) / 2 \ge \sqrt{q + 1} / 2$ for $CT_q$
    (`rem_second_eigenvalue_bound`); the general regular-tournament lower bound and
    quasi-randomness characterizations are cited literature remarks.
  - Section 4 Remark 3: verification that $\{1, 2, 3, 5\}$ and $\{3, 5, 7, 8\}$ in
    $\mathbb{Z}/9\mathbb{Z}$ (`ZMod 9`) are $(9, 4, 1)$-almost difference sets yielding $NDR_9$
    Cayley tournaments isomorphic via $x \mapsto 4 x \pmod 9$ (`tabibSzekeresNineIso`); Tabib's
    uniqueness result and the $\mathbb{F}_{19}$ Szekeres derivation are cited background remarks.
* **Open-conjecture hypothesis**: Conjecture 3 (`\label{conj:HL}`, Hardy–Littlewood Conjecture F)
  is defined as a canonical `Prop` predicate `Int.HardyLittlewoodConjectureF` in
  `PaperLib.NumberTheory.Analytic.HardyLittlewoodQuadratic` and passed as an explicit binder
  `(hHL : Int.HardyLittlewoodConjectureF)` in
  `Papers.arxiv_2502_12090.savchenko_conjecture_of_hardyLittlewoodConjectureF`, confirming
  Savchenko's conjecture conditionally on Hardy–Littlewood Conjecture F under standard Lean axioms.

## Module Structure

* `Papers/arxiv_2502_12090.lean`: root umbrella module re-exporting all modules of the paper.
* `Papers/arxiv_2502_12090/Defs.lean`: definitions and basic properties of regular, near-regular,
  doubly-regular, and nearly-doubly-regular tournaments (`IsRegularTournament`,
  `IsNearRegularTournament`, `IsDoublyRegularTournament`, `IsNearlyDoublyRegularTournament`);
  common out-neighbor counts (`commonOutNeighborCount`) and induced neighborhood out-degree
  identities; additive almost difference sets (`IsAlmostDifferenceSet`, `almostDiffBaseSet`); skew
  partitions (`IsSkewPartition`); additive Cayley digraphs (`cayleyDigraph`); primitive elements
  (`IsPrimitiveElement`); cyclotomic subgroups and cosets (`cyclotomicSubgroup`, `cyclotomicCoset`,
  `cyclotomicConnSet`); and cyclotomic tournaments (`cyclotomicTournament`).
* `Papers/arxiv_2502_12090/TournamentLemmas.lean`: Lemma 6 (`lem_ND1`, `lem_ND1_iff`), Lemma 7
  (`lem_ND2`), Remark 9 (`cayleyDigraphCyclotomicCosetIso`), Section 4 Remark 1 affine
  automorphisms (`cyclotomicTournamentAffineIso`), concrete verifications of Example 10 (ADS and
  $NDR_q$ for $q = 13, 29$) and Example 14 ($S_D = C_1^{(2)}$ for $q = 13, 29$), and Section 4
  Remark 3 on $\mathbb{Z}/9\mathbb{Z}$ (`ZMod 9`).
* `Papers/arxiv_2502_12090/QuarticCyclotomy.lean`: quartic cyclotomic coset structure for
  $q \equiv 5 \pmod 8$, skew partition of $D = C_0^{(4)} \cup C_1^{(4)}$, Theorem 8 (`thm_DHL`,
  Ding–Helleseth–Lam characterization of quartic almost difference sets), Lemma 12
  (`lem_techmain`), and Remark 13 (`rem_almostDiffBaseSet_eq_iff_one_mem`).
* `Papers/arxiv_2502_12090/CharacterSpectrum.lean`: Lemma 11 (`lem_cha`), quadratic Gauss sum
  evaluation (`gaussSum_quadraticMulCharC_sq`), character spectrum of abelian Cayley digraphs
  (`cayleyEigenvalue`, `charpoly_adjMatrix_cayleyDigraph`), and the five canonical eigenvalues of
  $CT_q$ (`canonicalEigenvalue0`, `canonicalEigenvalue1Pos`, `canonicalEigenvalue1Neg`,
  `canonicalEigenvalue2Pos`, `canonicalEigenvalue2Neg`).
* `Papers/arxiv_2502_12090/MainResults.lean`: Theorem 1 (`theorem_main1`), Theorem 2
  (`theorem_main2_charpoly`, `theorem_main2`, `canonicalEigenvalues_Nodup`,
  `theorem_main2_multiplicities`), confirmation of Savchenko's conjecture under
  `Int.HardyLittlewoodConjectureF` (`savchenko_conjecture_of_hardyLittlewoodConjectureF`),
  verification of the eight concrete primes (`known_cyclotomic_ndr_primes`), Remark 15
  (`rem_primepower_odd_exponent`, `rem_primepower_125`), Remark 16
  (`rem_125_cyclotomicTournament`), adjacency matrix normality
  (`isStarNormal_adjMatrix_cyclotomicTournament`), and Section 4 Concluding Remark 2
  (`rem_second_eigenvalue_bound`).
* `PaperLib/NumberTheory/Analytic/HardyLittlewoodQuadratic.lean`: canonical definition of
  Hardy–Littlewood Conjecture F (`Int.IsHardyLittlewoodFAdmissible`,
  `Int.HardyLittlewoodConjectureFFor`, `Int.HardyLittlewoodConjectureF`) and specialization to
  primes of the form $s^2 + 4$ (`Int.HardyLittlewoodConjectureF.infinite_prime_sq_add_four`,
  `Int.HardyLittlewoodConjectureF.infinite_odd_prime_sq_add_four`).

## Source & Attribution

* **Title**: On cyclotomic nearly-doubly-regular tournaments
* **Author / Creator**: Shohei Satake
* **Source**: [https://arxiv.org/abs/2502.12090](https://arxiv.org/abs/2502.12090) (`arXiv:2502.12090v2`)
* **Copyright**: Copyright © 2025 Shohei Satake (retained by the original author(s)).
* **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  canonical summary: [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/),
  full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
* **Disclaimer of Warranties**: The original work is provided "as-is" without representations or
  warranties of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0
  International Public License ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
* **Adaptation / Modification Notice**: This directory and `Papers/arxiv_2502_12090.lean` constitute
  an adapted work (AI-generated Lean 4 formalization and accompanying documentation) derived from
  the `arXiv:2502.12090v2` preprint by translating and formalizing its mathematical definitions,
  statements, and proofs into Lean 4.
* **Non-Endorsement**: Nothing in this formalization constitutes or implies endorsement by the
  original author(s) of this adaptation or its use.
