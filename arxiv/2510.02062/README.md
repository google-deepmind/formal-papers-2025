# Definable Sets in Skolem Arithmetic (`arXiv:2510.02062v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: `skolem.tex` (`arXiv:2510.02062v1`,
*"Definable sets in Skolem arithmetic"*, Łukasz Kamiński).

All formalized theorems and counterexamples below live in `namespace Papers.arxiv_2510_02062`
inside `Papers/arxiv_2510_02062/Errata.lean`, `Papers/arxiv_2510_02062/Closure.lean`,
`Papers/arxiv_2510_02062/Compiler.lean`, and `Papers/arxiv_2510_02062/NatTheory.lean`, built on
the canonical carriers `ℕ`, `ℕ+`, `mulLanguage`, `skolemDef`, `IsSkolemian`, and `IsSemiskolemian`.

### 1. Multiplicative Domain Convention ($\mathbb{N}$ vs. $\mathbb{N}_+$)

1. **Exact source location**: `skolem.tex`:
   - Introduction (line 29): defines Skolem arithmetic as $\langle \mathbb{N}; \cdot, = \rangle$.
   - Preliminaries — Vectors (lines 95–100): defines $V_p(N)$ as "the greatest $n \in \mathbb{N}$
     such that $p^n \mid N$" and asserts $\prod_{p \in \mathbb{P}} p^{V_p(\mathbf{v})} =
     \mathbf{v}$.
   - Closure properties — Equality (lines 236–241): states "two nonnegative integers are equal if
     and only if each prime appears with the same exponent in the factorization of both."

2. **Formalization note and counterexamples**: In standard mathematical convention $\mathbb{N}$
   includes $0$, for which $p^k \mid 0$ holds for every $k \in \mathbb{N}$, so no greatest
   exponent $V_p(0)$ exists; furthermore, under totalized $p$-adic valuation, $0$ and $1$ share
   identical valuations for every prime, while in $\langle \mathbb{N}; \cdot, = \rangle$ the
   singleton $\{0\}$ is parameter-free definable by $\forall y,\, x \cdot y = x$ whereas every
   finite product of prime powers $\prod_{j} q_j^{u_j}$ is strictly positive. The paper's
   multiplicative formulas and prime-power characterizations operate over the positive integers
   $\mathbb{N}_+$ (`ℕ+`).

3. **Compiling Lean counterexamples** (`Papers/arxiv_2510_02062/Errata.lean`):
   - `not_exists_isGreatest_pow_dvd_zero`: proves for every prime $p$ that
     `¬ ∃ n : ℕ, IsGreatest {k : ℕ | (p : ℕ) ^ k ∣ 0} n`.
   - `zero_ne_one_and_forall_padicValNat_eq`: proves `(0 : ℕ) ≠ 1` while
     `∀ p : Nat.Primes, padicValNat (p : ℕ) 0 = padicValNat (p : ℕ) 1`.
   - `definable_singleton_zero_in_nat_mul` and `not_exists_primePowProdUnion_eq_singleton_zero`:
     proves that `{w : Fin 1 → ℕ | w 0 = 0}` is `∅`-definable in `mulLanguage` on `ℕ`, whereas
     every finite product of prime powers `∏ j, (ps j : ℕ) ^ us j` is strictly positive and no
     union of prime-power product sets in $\mathbb{N}^1$ equals $\{0\}$.

4. **Canonical formalization and full `ℕ` extension**:
   - `Papers/arxiv_2510_02062/Basic.lean` sets the multiplicative carrier of `skolemTheory` and
     `skolemDef` to `ℕ+` (`pow_dvd_iff_le_valNat`, `isGreatest_valNat`, `prod_primePowVec_valVec`,
     `eq_iff_forall_valNat_eq`), with exponent vectors in `Fin d → ℕ`.
   - `Papers/arxiv_2510_02062/NatTheory.lean` extends the formalization to the full nonnegative
     integers `ℕ` via zero-coordinate elimination (`elimZeroFormula`): it proves Theorem 4 verbatim
     for `skolemTheoryNat := mulLanguage.completeTheory ℕ` (`skolemTheoryNat_isDecidable`), and
     proves the exact `ℕ`-definability characterization (`definable_nat_iff_semiskolemian_slices`,
     `nat_compile_correct`) showing that $S \subseteq \mathbb{N}^d$ is definable in
     $\langle \mathbb{N}; \cdot, = \rangle$ iff every zero-coordinate slice over `ℕ+` is
     semiskolemian.

### 2. Unconstrained $(0, 0) \in P$ in Correct Matchings for Intersection

1. **Exact source location**: `skolem.tex`, Closure properties —
   Intersection (lines 282–296):
   > We call a subset $P$ of $(\{0\} \cup [n]) \times (\{0\} \cup [m])$ *correct* if the following
   > condition is satisfied: for every $i \in [n]$ there exists exactly one $j \in \{0\} \cup [m]$
   > such that $(i, j) \in P$ and for every $j \in [m]$ there exists exactly one
   > $i \in \{0\} \cup [n]$ such that $(i, j) \in P$.
   > $$S \cap S' = \bigcup_{P \in \mathcal{P}} \mathrm{Def}\bigl((\alpha_i \cap \beta_j)_{(i, j) \in P};\, \alpha \cap \beta\bigr).$$

2. **Note**: The literal uniqueness conditions constrain only $i \in [n]$ and
   $j \in [m]$, leaving membership of $(0, 0) \in P$ unrestricted. Whenever $(0, 0) \in P$, the
   resulting clause $\alpha_0 \cap \beta_0 = \alpha \cap \beta$ contains $\mathbf{0}$ (since
   $\mathbf{0} \in \alpha$ and $\mathbf{0} \in \beta$ by line 160), violating the skolemian clause
   requirement $\mathbf{0} \notin \gamma_r$ of line 160 (`skolem.tex`). As sets, the union over the
   literal condition still equals $S \cap S'$ (`skolemDef_inter_skolemDef_literal`), while
   requiring $(0, 0) \notin P$ yields genuine skolemian disjuncts and preserves the exact union
   identity for $S \cap S'$.

3. **Compiling Lean counterexample** (`Papers/arxiv_2510_02062/Errata.lean`):
   - `IsLiteralCorrectSet`: encodes the literal paper condition without excluding $(0, 0)$.
   - `isLiteralCorrectSet_insert_none_none`: proves `IsLiteralCorrectSet (insert (none, none) P) ↔
     IsLiteralCorrectSet P` for every index matching `P`.
   - `literalCorrect_singleton_none_none_violates_zero_notMem`: instantiates $d = 1$, $n = m = 0$,
     $\alpha = \beta = \{\mathbf{0}\}$ (`IsSemilinearSet {0}`, `0 ∈ {0}`,
     `IsSkolemian (skolemDef Fin.elim0 {0})`), proves `IsLiteralCorrectSet {(none, none)}`, and
     shows the `(none, none)` clause equals `{0} ∩ {0}` containing `0`.

4. **Amended formalization**: `Papers/arxiv_2510_02062/Closure.lean` formalizes both the literal
   set union `skolemDef_inter_skolemDef_literal` (over `IsLiteralCorrectMatching`) and the
   repaired `IsCorrectMatching P` with `(none, none) ∉ P`, proving `skolemDef_inter_skolemDef` and
   `IsSkolemian.inter_isSemiskolemian`.

### 3. Coordinate Projection of Skolemian Sets and $\mathbf{0} \in \pi_x(\alpha_i)$

1. **Exact source location**: `skolem.tex`, Closure properties —
   Projecting away a coordinate (lines 418–429):
   > It suffices to prove that a set obtained by projecting away a coordinate from a skolemian set
   > is skolemian. Suppose that $S = \mathrm{Def}(\alpha_1, \ldots, \alpha_n; \alpha)$ and
   > $x \in [d]$ is a coordinate. Then
   > $$\pi_x(S) = \mathrm{Def}\bigl(\pi_x(\alpha_1), \ldots, \pi_x(\alpha_n);\, \pi_x(\alpha)\bigr).$$

2. **Note**: Although the set equality
   $\pi_x(\mathrm{Def}(\alpha_1, \ldots, \alpha_n; \alpha)) =
   \mathrm{Def}(\pi_x(\alpha_1), \ldots, \pi_x(\alpha_n); \pi_x(\alpha))$ holds unconditionally
   (`projSet_skolemDef_eq`), a prime $p$ witnessing a clause $\mathbf{v} \in \alpha_i$ can have
   nonzero valuation solely at the projected coordinate $x$, so $\pi_x(\mathbf{v}) = \mathbf{0}
   \in \pi_x(\alpha_i)$. When $\mathbf{0} \in \pi_x(\alpha_i)$, the projected clause
   $\pi_x(\alpha_i)$ violates the skolemian condition $\mathbf{0} \notin \pi_x(\alpha_i)$ (line 160),
   and moreover $\pi_x(S)$ itself need not be skolemian (it is in general only semiskolemian, a
   finite union of skolemian sets indexed by subsets $J \subseteq [n]$ of clauses assigned to
   primes remaining nontrivial after projection).

3. **Compiling Lean counterexample** (`Papers/arxiv_2510_02062/Errata.lean`):
   - `errataProjSourceSet`: $d = 2$, $n = 1$, $\alpha_1 = \{![1, 0], ![1, 1]\}$, $\alpha = \{![0, 0]\}$,
     $S = \mathrm{Def}(\alpha_1; \alpha) \subseteq (\mathbb{N}_+)^2$.
   - `isSkolemian_errataProjSourceSet`: verifies `IsSkolemian errataProjSourceSet`.
   - `zero_mem_projSet_errataAlpha1`: verifies `(0 : Fin 1 → ℕ) ∈ projSet 0 errataAlpha1`,
     violating line 160 for $\mathrm{Def}(\pi_0(\alpha_1); \pi_0(\alpha))$.
   - `projSet_errataProjSourceSet_eq`: proves `projSet 0 errataProjSourceSet = {w | w 0 = 1 ∨
     (w 0).Prime}` (i.e., $\{1\} \cup \mathbb{P}$).
   - `not_isSkolemian_projSet_errataProjSourceSet` & `isSemiskolemian_projSet_errataProjSourceSet`:
     proves that `{1} ∪ ℙ` is semiskolemian (e.g. $\mathrm{Def}(\{0\}) \cup \mathrm{Def}(\{1\};
     \{0\})$) yet **not** skolemian.

4. **Amended formalization**: `Papers/arxiv_2510_02062/Closure.lean` proves the unconditional set
   identity `projSet_skolemDef_eq`, the conditional skolemian formula
   `projSet_skolemDef_of_zero_notMem` whenever $\forall i,\, \mathbf{0} \notin \pi_x(\alpha_i)$, and
   the exact general decomposition `projSet_skolemDef_eq_biUnion` over `validProjSubsets x αs`,
   yielding `IsSkolemian.projSet_isSemiskolemian` and `IsSemiskolemian.projSet`, which preserves
   Theorems 2 and 4 unconditionally.

### 4. Non-Blocking Exposition Notes (No Impact on Statements)

- **Membership notation in Complement** (`skolem.tex`, line 389): writes "$p \in \alpha_i$" where
  $V_p(\mathbf{w}) \in \alpha_i$ is intended (lines 318–319).
- **Empty union indexing in Theorem 2 proof** (`skolem.tex`, line 185): writes
  $\bigcup_{i=1}^m S_m$ instead of $\bigcup_{i=1}^m S_i$, and allows $\emptyset$ explicitly via
  `IsSkolemian.empty` (`isSemiskolemian_iff_nonempty_iUnion` in `Basic.lean`).
- **Default-clause condition at $d = 0$** (`skolem.tex`, lines 456–458): writes that at $d = 0$,
  $S = \top$ iff $\alpha_1 = \cdots = \alpha_n = \top$. Assuming the skolemian condition
  $\mathbf{0} \notin \alpha_i$, each $\alpha_i \subseteq \mathbb{N}^0 = \{\varepsilon\}$ is in fact
  empty, so $S = \top \iff n = 0$ (`skolemPresentation0_eval_eq_topSet0_iff` in `Compiler.lean`,
  alongside `skolemPresentation0_eval_eq_topSet0_iff_forall_univ` for general clause lists).

## Source & Attribution

- **Title**: *Definable sets in Skolem arithmetic*
- **Author(s)**: Łukasz Kamiński
- **Copyright**: Copyright © 2025 Łukasz Kamiński (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.02062 (`arXiv:2510.02062v1`); arXiv math.LO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, claims, lemmas, and theorems in
`skolem.tex` (`arXiv:2510.02062v1`) faithfully under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external
axioms or megatheorems. All paper-specific declarations are isolated in
`namespace Papers.arxiv_2510_02062` and built on canonical shared carriers (`ℕ`, `ℕ+`,
`mulLanguage`, `FirstOrder.Language.presburger`, `IsSemilinearSet`, `Computable`,
`ComputableLanguage`, `FirstOrder.Language.Theory.IsDecidable`).

The easier converse of Theorem 2 omitted in the paper ("every semiskolemian set is definable in
Skolem arithmetic", lines 198–199) is proved completely in `Definability.lean`. Three statement
discrepancies in the preprint are documented with compiling Lean counterexamples in `## Formalization Notes`
and `Errata.lean`, and repaired cleanly in `Basic.lean`, `Closure.lean`, `Compiler.lean`, and
`NatTheory.lean` so that all main theorems hold unconditionally, including full `ℕ`-decidability
(`skolemTheoryNat_isDecidable`) and exact slice-semiskolemian definability over `ℕ`
(`definable_nat_iff_semiskolemian_slices`).

## Main Formalized Results

- **Bipartite Matching Union Lemma**:
  `exists_matching_union`, `exists_matching_coversTop_coversBot` (`Basic.lean`), backed by the
  general infinite-graph lemma `BipartiteGraph.exists_isMatching_coversSet_union`.
- **Closure & Matching Characterization**:
  `isSkolemian_realize_bdEqual`, `skolemDef_inter_skolemDef`, `skolemDef_inter_skolemDef_literal`,
  `IsSemiskolemian.inter`, `mem_skolemDef_iff_matchings`, `compl_skolemDef_eq_union`,
  `IsSemiskolemian.compl`, `projSet_skolemDef_eq`, `projSet_skolemDef_eq_biUnion`,
  `projSet_skolemDef_of_zero_notMem`, `IsSemiskolemian.projSet` (`Closure.lean`).
- **Main Characterization & Computability (`ℕ+` and `ℕ`)**:
  - `skolem_definable_iff_semiskolemian`: `(∅ : Set ℕ+).Definable mulLanguage S ↔ IsSemiskolemian S`
    (combining `Definability.lean` and `Closure.lean`).
  - `skolem_compile_correct`: `Computable₂ compileFormulaCode`, `Computable₂ compileOpenFormulaCode`,
    well-formedness and semantic soundness of `compileFormula`, and exact Gödel-code commutation
    `compileOpenFormulaCode d (encodeFormula φ) = encodeSemiskolem (compileFormula φ)`
    (`Compiler.lean`, `CodeCombinators.lean`, `Main.lean`).
  - `definable_nat_iff_semiskolemian_slices` & `nat_compile_correct`: exact characterization and
    effective slice compilation for `(∅ : Set ℕ).Definable mulLanguage S` over `⟨ℕ; ·, =⟩`
    (`NatTheory.lean`).
- **Decidability of Skolem Arithmetic (`ℕ+` and `ℕ`)**:
  - `decideRealizeFormula`, `decideSentence`, and `decideSentence_eq_true_iff_mem_skolemTheory`
    (`Compiler.lean`).
  - `skolemTheory_isDecidable` (`skolemTheory.IsDecidable`), `skolemTheory_isRE`, and
    `not_isUndecidable_skolemTheory` (`Main.lean`).
  - `decideSentenceNat`, `decideSentenceNatCode`, `computable_decideSentenceNatCode`,
    `skolemTheoryNat_isDecidable` (`(mulLanguage.completeTheory ℕ).IsDecidable`),
    `skolemTheoryNat_isRE`, and `not_isUndecidable_skolemTheoryNat` (`NatTheory.lean`).
- **Benchmark & Separation Witnesses**:
  `decideSentence_existsSquareSelfSentence_true`,
  `decideSentence_forallExistsSquareSentence_false`,
  `exists_decidable_and_undecidable_satisfiable_mulTheory` (`Main.lean`),
  `decideSentenceNat_existsZeroNatSentence_true`, and
  `decideSentenceNat_forallExistsSquareNatSentence_false` (`NatTheory.lean`).

## Module Map

- `Papers/arxiv_2510_02062/Basic.lean`: `skolemTheory`, `ℕ+` prime valuations, projections,
  matching union lemma, `skolemDef`, `IsSkolemian`, `IsSemiskolemian`.
- `Papers/arxiv_2510_02062/Definability.lean`: proof that every semiskolemian set is
  parameter-free definable in `mulLanguage`.
- `Papers/arxiv_2510_02062/Closure.lean`: atomic sets, intersection, complementation, projection,
  and structural induction proving definable implies semiskolemian.
- `Papers/arxiv_2510_02062/SyntaxEncoding.lean`: `ComputableLanguage mulLanguage`, term-code
  translation, and computable Presburger zero-evaluation oracle.
- `Papers/arxiv_2510_02062/Compiler.lean`: syntactic `SkolemPresentation` /
  `SemiskolemPresentation` compiler and decision procedure.
- `Papers/arxiv_2510_02062/CodeCombinators.lean`: Gödel encodings (`encodePresentation`,
  `encodeSemiskolem`) and computable closure combinators (`compileTermEqCode`,
  `interSemiskolemCode`, `complSemiskolemCode`, `projLastSemiskolemCode`).
- `Papers/arxiv_2510_02062/Main.lean`: Gödel-code computability of the compiler
  (`compileFormulaCode`, `compileOpenFormulaCode`), `skolemTheory.IsDecidable`, and separation
  witnesses.
- `Papers/arxiv_2510_02062/NatTheory.lean`: full `⟨ℕ; ·, =⟩` extension via zero-coordinate
  elimination, proving `skolemTheoryNat.IsDecidable`, `definable_nat_iff_semiskolemian_slices`,
  and `nat_compile_correct`.
- `Papers/arxiv_2510_02062/Errata.lean` & `## Formalization Notes`: counterexamples and
  notes on $\mathbb{N}$ vs. $\mathbb{N}_+$, $(0, 0) \in P$ in intersection matchings, and
  coordinate projections.
