# Conjecture on Maximal Sublattices of Finite Semidistributive Lattices and Beyond

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of K. Adaricheva, A. Mata, S. Silberger, and A. Zamojska-Dzienio, *Conjecture on Maximal Sublattices of Finite Semidistributive Lattices and Beyond* (`arXiv:2507.22682v3`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This note records seven statement discrepancies identified while formalizing K. Adaricheva, A. Mata, S. Silberger, and A. Zamojska-Dzienio, *Conjecture on Maximal Sublattices of Finite Semidistributive Lattices and Beyond* (`arXiv:2507.22682v3`, `corrected_version.tex`), together with the amended hypotheses used in the formalization and compiling counterexamples in `Papers/arxiv-2507.22682/Counterexamples.lean`. Notes 1, 3a, and 3b reflect issues present in `arXiv:2507.22682v1` that were already resolved in `arXiv:2507.22682v3`, while Notes 2, 3c, and 4–7 remain relevant to `v3`.

### 1. Definition 2.1(5): Maximal Sublattices Need Not Be `(0,1)`-Sublattices (resolved in `v3`)

- **Source location**: Section 1.1 and Section 2 (Definition 2.1(5)).
- **Note**: In `arXiv:2507.22682v1`, Definition 2.1(5) asserted without qualification that every maximal sublattice $\mathcal{M}$ of a finite lattice $\mathcal{L}$ is a $(0,1)$-sublattice. This was already resolved in `arXiv:2507.22682v3` (`corrected_version.tex`): Section 1.1 qualifies "in relevant cases", Definition 2.1(5) no longer asserts $(0,1)$-ness, and Section 3's Convention assumes at least two atoms and at least two coatoms. Without such hypotheses, when $\mathcal{L}$ has a unique atom or a unique coatom (such as `Bool`, or more generally any lattice admitting a maximal sublattice with singleton complement `{0}` or `{1}`), a maximal sublattice can omit `0` or `1`.
- **Amended form and Lean counterexample**:
  - `Papers.arxiv_2507_22682.erratum1_not_forall_isZeroOneSublattice` (`Counterexamples.lean`) refutes the unqualified claim using the maximal sublattices `{false}` (`1 ∉ M`) and `{true}` (`0 ∉ M`) of `Bool`.
  - Under `1 < |\mathcal{L} \setminus \mathcal{M}|` (`isZeroOneSublattice_of_one_lt_ncard`) or when $\mathcal{L}$ has at least two atoms and at least two coatoms (`obs1_bot`, `obs1_top` in `GeneralObservations.lean`, corresponding to Observation 3.5), every maximal sublattice is a $(0,1)$-sublattice.

### 2. Lemma 4.2 (`onlyCincanonicalrep2`) at `0` and `1`

- **Source location**: Section 4, Lemma 4.2 (`corrected_version.tex`).
- **Note**: For a sublattice $\mathcal{S}$ of a finite $\mathrm{SD}_\vee$ lattice $\mathcal{L}$, the statement asserts that every element $x \in \mathcal{L} \setminus \mathcal{S}$ has a join-irreducible canonical joinand $j$ with $[j, x] \subseteq \mathcal{L} \setminus \mathcal{S}$ (and dually for $\mathrm{SD}_\wedge$). Since $0$ is not join-irreducible (Definition 2.1(7)) and has the empty canonical join representation, $x = 0$ has no join-irreducible strict canonical joinand when $0 \notin \mathcal{S}$ (dually, $x = 1$ has no strict canonical meetand when $1 \notin \mathcal{S}$).
- **Amended form and Lean counterexample**:
  - `Papers.arxiv_2507_22682.erratum2_bool_no_scj` and `erratum2_not_forall_exists_scj` (`Counterexamples.lean`) prove that in `Bool` with $\mathcal{S} = \{\mathrm{true}\}$, $0 \in \mathcal{L} \setminus \mathcal{S}$ admits no strict canonical joinand.
  - `exists_strictCanonicalJoinand_of_mem_complSet` (`JoinSemidistributive.lean`) holds with the explicit guard $x \neq 0$ (and dually $x \neq 1$), which is automatic when $0 \in \mathcal{S}$ (`onlyCincanonicalrep2_of_bot_mem`) or for maximal sublattices with $1 < |\mathcal{L} \setminus \mathcal{S}|$ (`onlyCincanonicalrep2_of_isMaximalSublattice`).

### 3. Theorem 6.1 (`BigCGThm`): Form (3) Union, Existential Cover Condition, and Trivial Chain Intersection

- **Source location**: Section 6.1, Theorem 6.1 (`corrected_version.tex`).
- **Discrepancies**:
  - **(3a)** *(Already resolved in `v3`)* In `arXiv:2507.22682v1`, item `(3)` printed `Intervals [(j), C_i(j)]` instead of the two-interval union `[(j), C_1(j)] ∪ [(j), C_2(j)]` described in Example 6.2 and Table 1. In `arXiv:2507.22682v3`, item `(3)` is corrected to `[(j), C_1(j)] ∪ [(j), C_2(j)]`, though the proof of Theorem 6.1 in `v3` still swaps the labels `(2)` and `(3)`.
  - **(3b)** *(Already resolved in `v3`)* In `arXiv:2507.22682v1`, items `(1)` and `(2)` formulated the covering condition as universal implications ($C_i(j) \prec C_i(x) \implies \dots$) rather than existential conjunctions ($\exists x,\, C_i(j) \prec C_i(x) \wedge \dots$), which held vacuously when $C_i(j) = X$ (top element). In `arXiv:2507.22682v3`, items `(1)`–`(3)` are corrected to existential statements ("there is $x \in X$ such that ...").
  - **(3c)** *(Remains in `v3`)* The theorem statement omits the standing assumption that the generating chains have trivial intersection ($C_1 \cap C_2 = \{\emptyset, X\}$) and $|X| \ge 2$ (`cdim = 2`), which is introduced only after Example 6.2 and is needed to exclude the complements $\{\emptyset\}$ and $\{X\}$.
- **Amended form and Lean counterexamples**:
  - `Papers.arxiv_2507_22682.erratum3a_ex63_union_not_single_interval` (`Counterexamples.lean`) shows at $j = 8$ (0-based `7`) of Example 6.2 that `[(8), C_1(8)] ∪ [(8), C_2(8)]` is the complement of a maximal sublattice, whereas neither single interval `[(8), C_i(8)]` is the complement of any sublattice.
  - `Papers.arxiv_2507_22682.erratum3b_ex63_vacuous_top` shows at $j = 10$ (0-based `9`) of Example 6.2 that $C_1(10) = X$, $(10) \neq C_1(10)$, and $\forall x,\, C_1(10) \prec C_1(x) \implies C_2(x) < C_2(10)$ holds vacuously, yet `[(10), C_1(10)]` is not the complement of any maximal sublattice (its complement $[0, C_1(9)]$ is strictly contained in `({(10)})ᶜ ≠ ⊤`).
  - `Papers.arxiv_2507_22682.erratum3c_not_isBigCGComplement` exhibits a `cdim = 2` convex geometry on `Fin 3` (`0 < 1 < 2` and `0 < 2 < 1`, failing trivial chain intersection) where `M = ({⊥}ᶜ)` is a maximal sublattice whose complement `{⊥}` does not satisfy `IsBigCGComplement`.
  - `bigCGThm` and `bigCGThm_of_convexDim_eq_two` (`ConvexGeometryCdimTwo.lean`) prove the repaired equivalence using `IsBigCGComplement` under `HasTrivialChainIntersection` and `2 ≤ Nat.card X` (or `c.convexDim = 2`).

### 4. Lemma 6.3(3): Inclusion Direction When `x_1 = x_2`

- **Source location**: Section 6.1, Lemma 6.3, item `(3)` (`corrected_version.tex`).
- **Note**: Item `(3)` states that if $C_1(x) \prec C_1(x_1)$ and $C_2(x) \prec C_2(x_2)$ with $x_1 \in C_2(x)$ or $x_1 = x_2$, then $C_1(x) = M_1(x)$. When $x_1 = x_2$ and $C_1(x) \subsetneq C_2(x)$, the proof step $a \neq b \implies C_2(a) > b$ fails (actually $C_2(C_1(x)) = C_2(x) = b$), and $C_1(x)$ need not equal $M_1(x)$ (rather the larger chain element $C_2(x)$ equals $M_2(x)$).
- **Amended form and Lean counterexamples**:
  - `Papers.arxiv_2507_22682.erratum4_fin3_counterexample` (`Counterexamples.lean`) exhibits `p₁ = id`, `p₂ = ![2, 0, 1]` on `Fin 3` at `x = 0`, where $C_1(0) \prec C_1(1)$ and $C_2(0) \prec C_2(1)$ ($x_1 = x_2 = 1$), yet $C_1(0) \neq M_1(0)$.
  - `Papers.arxiv_2507_22682.erratum4_ex63_counterexample` witnesses the symmetric failure in Example 6.2 at $x = 6$ (0-based `5`), where $C_1(6) \prec C_1(7)$ and $C_2(6) \prec C_2(7)$, yet $C_2(6) \neq M_2(6)$.
  - `ConvexGeometryBasic.lean` formalizes three amended statements: `C_eq_M_of_mem` ($x_i \in C_{i'}(x) \implies C_i(x) = M_i(x)$), `C_eq_M_of_not_le` ($\neg C_i(x) \le C_{i'}(x) \implies C_i(x) = M_i(x)$ when $x_0 = x_1$), and the symmetric disjunction `C_eq_M_or` ($C_0(x) = M_0(x) \vee C_1(x) = M_1(x)$).

### 5. Lemma 6.4(3): Non-Maximal Sublattice Complements When `C_{i'}(x_{i'}) ≤ C_i(j)`

- **Source location**: Section 6.1, Lemma 6.4, item `(3)` (`corrected_version.tex`).
- **Note**: Item `(3)` states that outside cases `(1)` and `(2)` (i.e. when $x_1 \neq x_2$ and $x_i \notin C_{i'}(j)$), $[(j), C_i(j)]$ is not the complement of a sublattice. The proof asserts $C_{i'}(x_{i'}) \not\le C_i(j)$, which fails when $x_{i'} \in C_i(j)$ and $C_{i'}(x_{i'}) \le C_i(j)$: in that regime $[(j), C_i(j)]^\complement$ can still be a sublattice, though never a maximal one.
- **Amended form and Lean counterexample**:
  - `Papers.arxiv_2507_22682.erratum5_fin5_counterexample` (`Counterexamples.lean`) exhibits `p₁ = id`, `p₂ = ![2, 0, 3, 4, 1]` on `Fin 5` at $j = 2$, where $C_0(2) \prec C_0(3)$, $C_1(2) \prec C_1(0)$, $3 \notin C_1(2)$, and $[(2), C_0(2)]^\complement$ is a sublattice (`IsSublattice`), yet not a maximal sublattice (`¬ IsMaximalSublattice`).
  - `ConvexGeometryBasic.lean` proves both repaired strengthenings: `theyarecomps_3_not_isSublattice` (adding $\neg C_{i'}(x_{i'}) \le C_i(j)$) and `theyarecomps_3_not_isMaximalSublattice` (proving `¬ IsMaximalSublattice` unconditionally whenever $x_0 \neq x_1$ and $x_i \notin C_{i'}(j)$, which suffices for `BigCGThm`).

### 6. Corollary 6.6 and Hypothesis 4: `(0,1)`-Sublattice Guard and Trivial Chain Intersection

- **Source location**: Section 6.1, Corollary 6.6, Hypothesis 4, and Lemma 6.7 (`corrected_version.tex`).
- **Note**: Read literally without the standing `(0,1)`-sublattice convention (Section 3, Convention) and trivial chain intersection (Section 6.1), both `Hypothesis 4` and `Corollary 6.6` fail when `0 ∉ \mathcal{M}` (so `0 ∈ \mathcal{C}` has no lower cover $m \prec 0$ in $\mathcal{M}$), even in a `cdim = 2` convex geometry.
- **Amended form and Lean counterexamples**:
  - `Papers.arxiv_2507_22682.Hypothesis4` (`Defs.lean`) adds the `(0,1)`-sublattice guard `IsZeroOneSublattice M` (matching Section 3's Convention), keeping `Hypothesis4` non-vacuous while `hyp4implieshyp3` (`ConvexGeometryCdimTwo.lean`) still proves unqualified `Hypothesis 3` (`OrdConnected`) for all maximal sublattices of finite convex geometries (since any non-`(0,1)` maximal sublattice has a singleton complement `{0}` or `{1}`).
  - `hyp4forCGcdim2` and `hyp4forCGcdim2_of_convexDim_eq_two` (`ConvexGeometryCdimTwo.lean`) explicitly assume `HasTrivialChainIntersection L` and `2 ≤ Nat.card X` (or `c.convexDim = 2`), which enforce `IsZeroOneSublattice M`.
  - `Papers.arxiv_2507_22682.erratum6_not_literal_hypothesis4` and `erratum6_cor67_literal_counterexample` (`Counterexamples.lean`) refute the unguarded statements on `permClosure err3cPerm` (`convexDim = 2` on `Fin 3`, failing trivial chain intersection) with maximal sublattice `err3cMaxSublattice = {⊥}ᶜ`.

### 7. Note after Lemma 6.4: Subscript Index in Case `(1b)`

- **Source location**: Section 6.1, unnumbered note following Lemma 6.4 (`corrected_version.tex`).
- **Note**: For item `(1b)` (where $(x_1) \in C_i$ and the complement is $[(j), C_{i'}(j)]$), the note writes "$C_i(j) = M_i(j)$" instead of "$C_{i'}(j) = M_{i'}(j)$". Because $(j) = C_i(j)$ and the unique maximal element of $[(j), C_{i'}(j)]$ is $C_{i'}(j)$, meet-irreducibility yields $C_{i'}(j) = M_{i'}(j)$, whereas $C_i(j)$ need not equal $M_i(j)$.
- **Amended form and Lean counterexamples**:
  - `theyarecomps_1a_cgMeetIrred`, `theyarecomps_1b_cgMeetIrred` (`cgChainPt c L hL (otherIdx i) j = cgMeetIrred c L (otherIdx i) j`), and `theyarecomps_2_cgMeetIrred` (`ConvexGeometryBasic.lean`).
  - `Papers.arxiv_2507_22682.erratum7_ex63_note1b_counterexample` (`Counterexamples.lean`) verifies at `j = 5` (1-based `6`) of Example 6.2 that $(6) \in C_1$ (`i = 1`), the amended identity `C 0 5 = M 0 5` holds, and the literal `C 1 5 = M 1 5` fails (`C 1 5 ≠ cgMeetIrred ... 1 5`).

## Source & Attribution

- **Title**: *Conjecture on Maximal Sublattices of Finite Semidistributive Lattices and Beyond*
- **Author(s)**: K. Adaricheva, A. Mata, S. Silberger, A. Zamojska-Dzienio
- **Copyright**: Copyright © 2026 K. Adaricheva, A. Mata, S. Silberger, A. Zamojska-Dzienio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.22682 (`arXiv:2507.22682v3`); DOI: https://doi.org/10.46298/dmtcs.16374; Discrete Mathematics & Theoretical Computer Science, vol. 28:2, Combinatorics (July 23, 2026) dmtcs:16374
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, examples, and algorithmic complexity results of `arXiv:2507.22682v3` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing shared lattice-theoretic and convex-geometry foundations (`PaperLib.Order.Lattice.Semidistributive`, `PaperLib.Order.Lattice.OrdinalSum`, `PaperLib.Order.FreeLattice.Doubling`, `PaperLib.Combinatorics.ConvexGeometry.JoinDimension`, `PaperLib.Combinatorics.ConvexGeometry.LatticeStructure`):

- **Section 1–2 (Conjectures, Definitions, and FJN Theory)**: Proof that every meet-semidistributive finite convex geometry has a distributive closed-set lattice (`isDistribLattice_closeds_of_isMeetSemidistributive`, Section 1.1), open conjectures/questions (`Hypothesis1`, `Hypothesis2SDJoin`, `Hypothesis2CG`, `Hypothesis3`, `(0,1)`-guarded `Hypothesis4`, `Question2`, `SchmidSuborderQuestion`), inductive sublattice generation sequences (`sublatticeSeq`, `altSublatticeSeq`), bounding approximations `mOver`/`mUnder`, strict canonical joinands/meetands, indecomposability, and the Freese–Ježek–Nation canonical-representation and $\kappa/\kappa^\sigma$ characterizations formalized in `PaperLib.Order.Lattice.Semidistributive` and `PaperLib.Combinatorics.ConvexGeometry.LatticeStructure`.
- **Section 3 (General Observations)**: Interval/ordinal-sum reduction (`obs0`, `obs0_ordinalSum`, `obs0_exists_indecomposable_interval`), doubly irreducible singleton complements, complement connectedness (`Cconnected`), `(0,1)`-sublattice conditions (`obs1_bot`, `obs1_top`), extremal irreducibility, `oneMaxOrMin`, `everywhere`, and `maxm`.
- **Section 4 ($\mathrm{SD}_\vee$ and $\mathrm{SD}_\wedge$ Lattices)**: Strict canonical joinand/meetand existence (`onlyCincanonicalrep2`, guarded at `⊥`/`⊤`), finite join-meet property `L++` (`eq_of_forall_choice_sup_eq`), coatom/atom sublattice generation `gist`, `greatestelementinC`, and an unconditional proof of `coat` avoiding reliance on maximal elements below the coatom (complemented by a concrete witness on $B_3$ showing why the detour in the source proof via $m^* < a$ can fail).
- **Section 5 (Semidistributive Lattices)**: `atomandcoatom`, `chain4`, `sclinear`, the bridge lemmas `OverTbridge`/`underTbridge`, `onecomparable`, `onelgstorsmlst`, and the implication `Hypothesis2SDJoin → Hypothesis1`.
- **Section 6 (Convex Geometries and $\mathrm{cdim} = 2$)**: Chain closure projections (`cgChain`, `cgChainPt`, `cgMeetIrred`), `card_maximals_complSet_le_convexDim`, trivial chain intersection (`HasTrivialChainIntersection`), Lemma `JI` (6.3), Lemma `theyarecomps` (6.4) with its meet-irreducibility notes (`theyarecomps_*_cgMeetIrred`), Lemma `allfoursect6lemmas` (6.5), the repaired classification Theorem `BigCGThm` (both directions), its meet-irreducibility note (`bigCGThm_cgMeetIrred`), the doubly-irreducible singleton characterization (`doublyIrred_singleton_bigCGComplement`), corollaries confirming `Hypothesis2`, `Hypothesis3`, `Hypothesis4`, and `Question2` for $\mathrm{cdim} = 2$ (under trivial chain intersection and `2 ≤ |X|`), `Hypothesis4 → Hypothesis3` for convex geometries (`hyp4implieshyp3`), Algorithm 6.8 (`cdimTwoComplementsAlg`) with soundness, completeness, and duplicate-freedom (`mem_cdimTwoComplementsAlg_iff`, `nodup_cdimTwoComplementsAlg`), and a two-phase $O(n)$ step-counted implementation (`cdimTwoComplementsExec`, `prop_complexity`). Empirical benchmark wall-clock timings reported in Table 2 of Section 6.2 are outside formalization scope.
- **Figures & Counterexamples**: Parametric family of Figure 2 (`fig2Closure k` on `Fin (k + 2)` with convex dimension $k$ and $k$ maximal elements in the complement; noting that the caption of Figure 2 writes `n` for the base-set size and `cdim = n` where the family has `k = n - 2` generating chains and maximal elements), the 14-element lattice `Fig3` of Figure 3 (neither $\mathrm{SD}_\vee$ nor $\mathrm{SD}_\wedge$), the doubled distributive lattice `fig4Lattice` of Figure 4 refuting Hypothesis 4 for bounded lattices, the 14-element Jónsson–Nation semidistributive non-bounded lattice `Fig5` of Figure 5 (`JonssonNationExample.lean`, verifying `IsSemidistributive Fig5`, all 7 $\kappa$ values, the join-dependency cycle `6 D 4 D 7 D 6` refuting `IsLowerBoundedLattice`, and both maximal sublattice complements `[6, κ(2)]` and `[2, κ(4)]`), verification of all 9 complements in Example 6.2 / Figure 11 / Table 1 (`ex63Perm`), and formal counterexamples to the seven statement discrepancies documented in `## Formalization Notes`.

## Module Map

| Source section | Lean module | Key declarations |
|:--- |:--- |:--- |
| Sections 1–2 | `Papers/arxiv-2507.22682/Defs.lean` | `complSet`, `dualSublattice`, `IsMaximalSublattice`, `IsZeroOneSublattice`, `IsInterval`, `sublatticeSeq`, `mOver`, `mUnder`, `IsStrictCanonicalJoinand`, `IsIndecomposable`, `Hypothesis1`–`Hypothesis4`, `Question2`, `SchmidSuborderQuestion` |
| Section 3 | `Papers/arxiv-2507.22682/GeneralObservations.lean` | `obs0`, `obs0_ordinalSum`, `obs0_exists_indecomposable_interval`, `Cconnected`, `obs1_bot`, `obs1_top`, `infIrred_of_maximal_complSet`, `oneMaxOrMin_b`, `oneMaxOrMin_a`, `oneMaxOrMin_c`, `everywhere`, `maxm` |
| Section 4 | `Papers/arxiv-2507.22682/JoinSemidistributive.lean` | `exists_strictCanonicalJoinand_of_mem_complSet`, `eq_of_forall_choice_sup_eq`, `mem_latticeClosure_insert_iff_of_isCoatom`, `isInterval_complSet_of_isGreatest`, `isInterval_complSet_of_isCoatom` |
| Section 5 | `Papers/arxiv-2507.22682/Semidistributive.lean` | `atomandcoatom`, `isSublattice_compl_Icc_of_canonical`, `eq_and_complSet_eq_Icc_of_scj`, `exists_mem_Icc_inter_of_canonicalMeet`, `onecomparable`, `onelgstorsmlst`, `hypothesis2SDJoin_implies_hypothesis1` |
| Section 1.1 & Section 6 (lemmas) | `Papers/arxiv-2507.22682/ConvexGeometryBasic.lean` | `isDistribLattice_closeds_of_isMeetSemidistributive`, `ptClosed`, `cgChain`, `cgChainPt`, `cgMeetIrred`, `card_maximals_complSet_le_convexDim`, `HasTrivialChainIntersection`, `ji1`, `jiintersection`, `C_eq_M_*`, `theyarecomps_1a`, `theyarecomps_1b`, `theyarecomps_2`, `theyarecomps_3_not_isMaximalSublattice`, `theyarecomps_*_cgMeetIrred`, `maxji1`, `maxji_comparable`, `maxji2`, `maxji3` |
| Section 6 (main & alg.) | `Papers/arxiv-2507.22682/ConvexGeometryCdimTwo.lean` | `IsBigCGComplement`, `bigCGThm_forward`, `bigCGThm_converse`, `bigCGThm`, `bigCGThm_cgMeetIrred`, `doublyIrred_singleton_bigCGComplement`, `hyp4forCGcdim2`, `hyp2_for_cg_cdim2`, `hyp3_for_cg_cdim2`, `hyp4implieshyp3`, `ques2_for_cg_cdim2`, `cdimTwoComplementsAlg`, `mem_cdimTwoComplementsAlg_iff`, `cdimTwoComplementsExec`, `prop_complexity` |
| Figures 2 and 3 | `Papers/arxiv-2507.22682/Examples.lean` | `fig2Chain`, `fig2Closure`, `fig2MaxSublattice`, `card_maximals_complSet_fig2MaxSublattice`, `convexDim_fig2Closure`, `Fig3`, `not_isJoinSemidistributive_fig3`, `not_isMeetSemidistributive_fig3`, `isMaximalSublattice_fig3MaxSublattice`, `card_minimals_complSet_fig3MaxSublattice`, `card_maximals_complSet_fig3MaxSublattice` |
| Figure 5 | `Papers/arxiv-2507.22682/JonssonNationExample.lean` | `Fig5`, `instIsSemidistributiveFig5`, `supIrred_fig5_iff`, `infIrred_fig5_iff`, `kappa_fig5_values`, `card_supIrred_and_infIrred_fig5`, `not_isLowerBoundedLattice_fig5`, `not_isBoundedLattice_fig5`, `fig5RedSublattice`, `fig5GreenSublattice` |
| Fig. 4, Ex. 6.2 & formalization notes | `Papers/arxiv-2507.22682/Counterexamples.lean` | `fig4Lattice`, `isMaximalSublattice_fig4MaxSublattice`, `supIrred_fig4A'`, `not_exists_covBy_fig4A'`, `ex63Perm`, `ex63Perm_complements_iff`, `b3Coat_no_maximal_lt`, `erratum1`–`erratum7` |
| Root export | `Papers/arxiv-2507.22682.lean` | Re-exports all nine modules in `namespace Papers.arxiv_2507_22682` |
