# Cardinalities of $g$-difference sets

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`namespace Papers.arxiv_2501_11736`) of Eric Schmutz and Michael Tait,
*Cardinalities of $g$-difference sets* (`arXiv:2501.11736v1`, 2025-01-20).

## Formalization Notes

The notes below record three mathematical statement or indexing discrepancies found in the compiled
source (`main.tex`, `arXiv:2501.11736v1`, 2025-01-20), together
with compiling Lean 4 counterexamples on canonical carriers and amended theorems.

### 1. Omitted $A \subseteq S$ constraint in the definition of $\alpha_g(S)$

- **Source location**: `arXiv:2501.11736v1`, Section 1, lines 99–101:
  $$\alpha_g(S) = \max\{|A| : A \subseteq G,\; r_{A-A}(x) \le g \text{ for all } x \in S,\; x \ne 0\}.$$
- **Note**: The display writes $A \subseteq G$ rather than $A \subseteq S$,
  whereas the abstract (lines 71–72) and Section 4 (lines 600, 677, 696) define $\alpha_g(n)$
  using $A \subseteq [n]$. Without the containment $A \subseteq S$, the set of cardinalities is
  unbounded above for every $g \ge 1$ and $n \ge 1$ when $G = \mathbb{Z}$ and $S = \{1, \dots, n\}$:
  1. For any $M \in \mathbb{N}$, the set $A_M = \{(n + 1)k : 0 \le k \le M\} \subset \mathbb{Z}$
     has $|A_M| = M + 1$ and zero differences in $\{1, \dots, n\}$, so $r_{A_M - A_M}(x) = 0 \le g$
     for all $x \in \{1, \dots, n\}$.
  2. Even if $r_{A - A}(x) \le g$ is required for *all* nonzero $x \in \mathbb{Z}$, the Sidon set
     $\{2^k : 0 \le k \le M\} \subset \mathbb{Z}$ has cardinality $M + 1$ and $r_{A - A}(x) \le 1
     \le g$ for all $x \ne 0$.
- **Lean counterexamples** (`Papers/arxiv_2501_11736/Basic.lean`):
  - `not_bddAbove_unrestricted_alpha_Icc`: proves
    `¬ BddAbove (Finset.card '' {A : Finset ℤ | ∀ x ∈ Set.Icc (1 : ℤ) n, x ≠ 0 → diffRep A x ≤ g})`
    for all `1 ≤ g` and `1 ≤ n`.
  - `not_bddAbove_unrestricted_alpha_all`: proves
    `¬ BddAbove (Finset.card '' {A : Finset ℤ | ∀ x : ℤ, x ≠ 0 → diffRep A x ≤ g})` for all
    `1 ≤ g`.
- **Formalized statement**: `IsBoundedDiffSet g S A` and `alpha g S` (`Basic.lean`) require
  `(A : Set G) ⊆ S`, under which `alphaInt g n` is well-defined and satisfies Theorem 3
  (`tendsto_alphaInt_div_sqrt`, `exists_delta_alphaInt_asymptotic` in
  `BoundedRepresentations.lean`).

### 2. Omitted $i = 0$ index in the Singer product lemma (Lemma 4) and proof of Corollary 3

- **Source location**: `arXiv:2501.11736v1`, Section 2.3, Lemma 4 (`\label{product}`,
  line 387), and Corollary 3 (`\label{gbound}`, lines 433–444).
- **Note**: Lemma 3 (`\label{singer}`, lines 375–380) produces $q + 1$ integers
  $a_0, a_1, \dots, a_q \in \{1, \dots, m\}$ with $m = q^2 + q + 1$, whose pairwise differences
  cover all nonzero residues modulo $m$. Lemma 4 (`\label{product}`, line 387) defines the
  product set as
  $$\mathcal{F} = \{a_i + m b_j : 1 \le i \le q,\; 1 \le j \le v^{*,g}\},$$
  omitting $i = 0$ (and line 442 in the proof of Corollary 3 writes $|\mathcal{F}| = q_n v^{*,g}$
  accordingly). With only the $q$ elements $a_1, \dots, a_q$, there are at most $q(q - 1) + 1 < m$
  residues modulo $m$ of the form $a_{i_1} - a_{i_2}$ (including $0$), so at least one integer
  $r \in \{1, \dots, m - 1\} \subseteq \{1, \dots, mv\}$ has zero representations as a difference of
  elements of $\mathcal{F}$ for every prime $q$, every $v \ge 1$, every $g \ge 1$, every tuple
  $a_0, \dots, a_q$, and every finite set $B \subset \mathbb{Z}$.
- **Lean counterexamples** (`Papers/arxiv_2501_11736/IntegerBases.lean`):
  - `not_isDiffBasisFor_truncatedSingerProduct`: proves that for every prime $q$, every $v \ge 1$,
    every $g \ge 1$, every `a : Fin (q + 1) → ℤ`, and every `B : Finset ℤ`,
    `truncatedSingerProduct q a B` is not a $g$-difference basis for `[1, (q^2 + q + 1) * v]`.
  - `exists_singer_counterexample_truncatedSingerProduct`: exhibits a concrete `q = 2, v = 1, g = 1`
    counterexample using a Singer $(7, 3, 1)$-difference tuple `a : Fin 3 → ℤ` satisfying every
    condition of Singer's lemma and an optimal $1$-difference basis `B` for `{1}`.
- **Formalized statement**: Including all $0 \le i \le q$ (`singerProduct`) yields a valid
  $g$-difference basis of cardinality $(q + 1)|B|$ (`isDiffBasisFor_singerProduct`,
  `card_singerProduct`) and the unconditional upper bound `etaInt g n ≤ (q + 1) * etaInt g v`
  (`etaInt_le_add_one_mul_etaInt`). To recover the multiplicative prime bound $\eta_g(n) \le
  q_n \eta_g(v)$ of Corollary 3 needed for Theorem 1,
  `exists_N0_cond1_cond2_and_etaInt_le_mul` uses the Prime Number Theorem over $\mathbb{Q}$ to
  locate two distinct primes $p_n < q_n$ inside $[\sqrt{n/v}, (1 + \delta / (10g))\sqrt{n/v}]$
  for all sufficiently large $n$, giving $\eta_g(n) \le (p_n + 1)\eta_g(v) \le q_n \eta_g(v)$.

### 3. Omission of the odd-prime restriction in Corollary 4 (and Theorem 2 restatement)

- **Source location**: `arXiv:2501.11736v1`, Section 3, Corollary 4 (`\label{square corollary}`,
  lines 534–540), and the restatement of Theorem 2 at line 546.
- **Note**: Corollary 4 states that for every prime $p$,
  $$\eta_1(\mathbb{F}_{p^t} \times \mathbb{F}_{p^t}) = (1 + o(1))p^t \qquad (t \to \infty),$$
  citing Lemma 6 (`\label{lem recursive}`, line 490) which assumes $q$ is an *odd* prime power (the
  proof solves $2x = a + b a^{-1}$). At $p = 2$, every element $z$ of an elementary abelian
  $2$-group satisfies $z = -z$; hence if $a - b = z \ne 0$ then $(a, b)$ and $(b, a)$ are two
  distinct difference representations of $z$. Consequently, every $1$-difference basis $A$ of
  $\mathbb{F}_{2^t} \times \mathbb{F}_{2^t}$ satisfies $r_{A - A}(z) \ge 2$ for every nonzero $z$,
  which forces $|A|^2 \ge |A|(|A| - 1) \ge 2(2^{2t} - 1)$ and therefore
  $\eta_1(\mathbb{F}_{2^t} \times \mathbb{F}_{2^t}) / 2^t \ge 5/4$ for all $t \ge 2$, preventing
  convergence to $1$. Similarly, the restatement of Theorem 2 at line 546 writes "Let $p$ a prime"
  where Section 1 (line 123) assumes $p$ is an odd prime.
- **Lean counterexamples** (`Papers/arxiv_2501_11736/VectorSpaceBases.lean`):
  - `two_mul_pow_sub_one_le_etaGroup_galoisField_two_sq` and
    `two_mul_pow_sub_one_le_etaGroup_f2_vec_prod_sq`: prove
    `2 * (2 ^ (2 * t) - 1) ≤ etaGroup (...) 1 ^ 2`.
  - `not_tendsto_etaGroup_galoisField_two_prod_div` and `not_tendsto_etaGroup_f2_vec_prod_div`:
    refute `Tendsto (fun t ↦ (etaGroup (...) 1 : ℝ) / 2 ^ t) atTop (nhds 1)` in both the
    `GaloisField 2 t` and `Fin t → ZMod 2` formulations.
- **Formalized statement**: Restricting Corollary 4 and Theorem 2 to odd primes (`Odd p`) recovers
  $\eta_1(\mathbb{F}_{p^t} \times \mathbb{F}_{p^t}) / p^t \to 1$
  (`tendsto_etaGroup_galoisField_prod_div`, `tendsto_etaGroup_zmod_vec_prod_div`) and the existence
  and positivity of $L_e$ and $L_o$ (`tendsto_etaGroup_even_div_sqrt`,
  `tendsto_etaGroup_odd_div_sqrt`, `vector_space_limits_exist_and_pos`).

## Source & Attribution

- **Title**: *Cardinalities of $g$-difference sets*
- **Author(s)**: Eric Schmutz, Michael Tait
- **Copyright**: Copyright © 2025 Eric Schmutz, Michael Tait (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.11736 (`arXiv:2501.11736v1`, 2025-01-20); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable compiled results from Sections 1–5 of `main.tex`
(`arXiv:2501.11736v1`, lines 1–920) are formalized inside `namespace Papers.arxiv_2501_11736`
and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with
zero `sorry`s and zero external axioms:

- **Integer $g$-difference bases (Sections 1–2, Theorem 1)**: definitions of `diffRep`,
  `IsDiffBasisFor`, `eta`, `etaGroup`, `etaInt`, crude bounds (`sqrt_two_mul_le_etaInt_div_sqrt`,
  `redeiRenyiBasis`, `shiftBasis`, `etaInt_div_sqrt_le`, `etaInt_one_le_and_le_mul`),
  prime-interval existence via the Prime Number Theorem over $\mathbb{Q}$, Singer integer tuples,
  repaired $(q + 1)$-index Singer product (`singerProduct`, `isDiffBasisFor_singerProduct`), and
  existence and positivity of Kravitz's limit (`kravitzLimit`, `tendsto_etaInt_div_sqrt`).
- **Finite-field vector-space $g$-difference bases (Sections 1 & 3, Theorem 2, Conjecture 1)**:
  additive transport between `GaloisField p n` and `Fin n → ZMod p`, odd-characteristic parabolic
  bound (`etaGroup_prod_self_one_le`), universal constant bound $\eta_1(\mathbb{F}_q) \le
  100\sqrt{q}$ (`etaGroup_one_le_hundred_mul_sqrt`), odd-prime square-product asymptotic
  (`tendsto_etaGroup_galoisField_prod_div`, `tendsto_etaGroup_zmod_vec_prod_div`), and existence
  and positivity of the even and odd limits $L_e$ and $L_o$ (`evenVectorSpaceLimit`,
  `oddVectorSpaceLimit`, `vector_space_limits_exist_and_pos`). The parity conjecture $L_e \neq L_o$
  is formalized as `Prop` predicates `ParityConjecture` and `VectorSpaceParityConjecture` (not
  assumed by any theorem).
- **Bounded difference representations (Sections 1 & 4, Theorem 3)**: definitions of
  `IsBoundedDiffSet`, `alpha`, `alphaInt`, the finite-$n$ Lindström difference-sum bound
  (`card_le_lindstrom_of_lt`, `alphaInt_le_lindstrom`, `limsup_alphaInt_div_sqrt_le_one`),
  Bose–Chowla Sidon sets and quotient sets modulo $(q^2 - 1)/g$ (`boseChowlaSet`,
  `boseChowlaPrimePowSet`, `boseChowlaQuotientSet`, `boseChowlaIntSet`,
  `le_alphaInt_of_isPrimePow_modEq`), short-interval primes $q \equiv 1 \pmod{g}$ via Dirichlet's
  theorem (`exists_prime_modEq_one_mem_Icc_sqrt`), and the sharp asymptotic
  `tendsto_alphaInt_div_sqrt` / `exists_delta_alphaInt_asymptotic`.
- **Sums, coding theory, and cryptography (Section 5)**: additive representation counts `sumRep`,
  `nu`, `nuGroup`, `nuInt`, `IsBoundedSumSet`, `beta`, `betaInt`, equivalence between difference
  and sum Sidon sets over $\mathbb{Z}$ and $2$-torsion-free groups (`alphaInt_one_eq_betaInt_two`,
  `isAddSidon_coe_iff_forall_sumRep_le_two`), characteristic-$2$ identity `nuGroup G g = etaGroup G g`,
  binary linear codes of minimum distance $\ge 5$ vs. characteristic-$2$ Sidon sets
  (`forall_mem_checkedBy_five_le_hammingNorm_iff`, `nonzeroColsMatrix_five_le_hammingNorm`,
  `isCharTwoSidon_of_five_le_hammingMinDist`), covering radius $\le 2$ characterizations and binary
  equivalence `nuGroup_fin_zmod2_two_sub_one_eq_sInf`, prime-field covering-code implications
  (`coveringRadius_checkedBy_colsMatrix_le_two`,
  `isSumBasis_and_isDiffBasis_of_coveringRadius_le_two`), and almost perfect nonlinear (APN)
  functions (`IsAPN`, `IsCharTwoSidon`, `isAPN_iff_isCharTwoSidon_graph`). Background
  literature-survey results on $\beta_2$ and $\nu_2$ in Section 5.1 attributed to earlier papers are
  historical context rather than claims proved here.
- **Concrete finite and constructive witnesses**: exact evaluations `etaInt_one_one` (`= 2`),
  `etaInt_two_one` (`= 3`), `etaInt_one_three` (`= 3`), `alphaInt_two_three_eq` (`= 3`),
  `alphaInt_one_three_eq` (`= 2`), cube APN graph witnesses (`isCharTwoSidon_cube_graph`,
  `isAPN_cube_finTwo`), and nonzero linear code witnesses (`witness_binary_minDist_five_code`,
  `witness_repetitionCode_fin_five_zmod2_sidon`, `witness_binary_coveringRadius_two_code`,
  `witness_ternary_coveringRadius_le_two_code`).

## Section-to-Module Map

| Paper section | Contents | Module |
|:--- |:--- |:--- |
| Sections 1, 2.1, 3, 5.1 | Core definitions (`eta*`, `alpha*`, `nu*`, `beta*`), crude bounds, products, Sidon equivalences, unrestricted `alpha` counterexamples | [Basic.lean](Papers/arxiv_2501_11736/Basic.lean) |
| Sections 1, 2.2–2.4 | Theorem 1 (`kravitzLimit`), prime-interval PNT lemma, Singer tuples, $(q + 1)$-index Singer product and counterexample | [IntegerBases.lean](Papers/arxiv_2501_11736/IntegerBases.lean) |
| Sections 1, 3, 5.2 (APN) | Theorem 2 (`evenVectorSpaceLimit`, `oddVectorSpaceLimit`), Conjecture 1 (`ParityConjecture`), $p = 2$ counterexample, APN graph equivalence | [VectorSpaceBases.lean](Papers/arxiv_2501_11736/VectorSpaceBases.lean) |
| Section 4.2 (Bose–Chowla) | Bose–Chowla Sidon sets over quadratic extensions, $(B_q - B_q) \cap H = \{0\}$, quotient sets and `alphaInt` lower bound | [BoseChowla.lean](Papers/arxiv_2501_11736/BoseChowla.lean) |
| Sections 1, 4.1–4.2 | Proposition 1 (Lindström bound), Dirichlet primes $q \equiv 1 \pmod{g}$, Proposition 2, Theorem 3 (`exists_delta_alphaInt_asymptotic`) | [BoundedRepresentations.lean](Papers/arxiv_2501_11736/BoundedRepresentations.lean) |
| Section 5.2 (Coding theory) | Distance-$\ge 5$ binary codes vs. Sidon sets, covering radius $\le 2$ vs. additive/difference bases, `[5,1,5]_2`, `[4,1]_2`, `[5,3]_3` witnesses | [CodingApplications.lean](Papers/arxiv_2501_11736/CodingApplications.lean) |
| Umbrella | Re-exports all six modules under `Papers.arxiv_2501_11736` | [arxiv-2501.11736.lean](Papers/arxiv_2501_11736/) |

## Formalization & Typographical Notes

- Three mathematical statement/indexing discrepancies in `arXiv:2501.11736v1` are recorded with
  compiling Lean counterexamples and amended statements in `## Formalization Notes`.
- **Standing parameter hypotheses**: Section 1 (line 83) fixes $n, g \ge 1$; this applies
  implicitly to Conjecture 1 (`\label{parity conjecture}`, lines 137–142), since `evenVectorSpaceLimit p 0 = oddVectorSpaceLimit p 0 = 0`, and to Theorem 3 / Proposition 2. Corollary 2 (`etaInt_one_le_and_le_mul`, line 298) is stated for $n > 1$ in the source and holds for all $n \in \mathbb{N}$ in the formalization.
- **Proof typo in Theorem 2 (line 573)**: the display in the source proof concludes with
  `$(1 + \epsilon)p^{n/2}$` where `$(L + \epsilon)p^{n/2}$` is intended; the formal proof in
  `VectorSpaceBases.lean` establishes convergence via the no-upcrossings lemma directly.
- **Lemma 8 (lines 684–692)**: the source writes $(A - A) \cap H = \{0\}$ in place of
  $(B_q - B_q) \cap H = \{0\}$, and applies it to $B_q$ on line 699; `BoseChowla.lean` proves
  `(B_q - B_q) ∩ H = {0}` (`boseChowlaSet_sub_inter_subgroup_eq_zero`,
  `boseChowla_sub_inter_subgroup_eq_zero`).
- **Section 5.2 informal coding sketches (lines 755–764)**:
  - Line 761 writes "$A + A$ is an additive basis for $\mathbb{F}_2^n$" where "$A$ is an additive
    basis for $\mathbb{F}_2^n$" is intended; line 763 writes $\mathbb{F}_2^n$ at the end of the
    odd-$p$ converse where $\mathbb{F}_p^n$ is intended.
  - Dimension and spanning precision are made explicit: `nonzeroColsMatrix A` has nullity
    $|A| - 1 - \mathrm{rank}(H) \ge |A| - 1 - t$, equaling $|A| - 1 - t$ iff $\mathrm{span}(A) =
    \mathbb{F}_2^t$ (`finrank_checkedBy_nonzeroColsMatrix_eq_iff`), and minimum distance $\ge 5$
    requires nontriviality (`t + 1 < #A` in `five_le_hammingMinDist_nonzeroColsMatrix`).
  - For binary $1$-sum bases with $0 \in A$, `nonzeroColsMatrix A` yields covering radius $\le 2$
    (`coveringRadius_checkedBy_nonzeroColsMatrix_le_two`), with exact equality $= 2$ whenever
    $|A| < 2^n$ (whereas $A = \mathbb{F}_2^n$ gives the binary Hamming code of covering radius
    $1$). Accordingly, `nuGroup_fin_zmod2_two_sub_one_eq_sInf` characterizes $\nu_2(\mathbb{F}_2^n) - 1$
    as the minimum length $N \ge n$ of a binary `[N, N - n]_2` linear code of covering radius
    $\le 2$.
  - On the prime-field converse (`isSumBasis_and_isDiffBasis_of_coveringRadius_le_two`), `1 ≤ n`
    and `n ≤ N` ensure $H$ has at least one column so $0$ lies in the scalar-multiple set $A$.
