# Algebraic Zero-Sum Invariants of Commutative Semigroup Rings (`arXiv:2509.18724v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Guoqing Wang, *"Semigroup rings and algebraically independent sequences with respect to idempotents in commutative semigroups"* (`arXiv:2509.18724v1`, `arXiv:2509.18724v1`).

All proved theorems, propositions, corollaries, lemmas, examples, and counterexamples are formalized strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The two open conjectures proposed in the paper are defined as `Prop` predicates: `Papers.arxiv_2509_18724.ConjectureOne` (`FinitenessExamples.lean`) is assumed only as an explicit `(hConj : ConjectureOne.{u, v})` hypothesis on `enatAlgZeroSumConst_lt_top_iff_of_conjectureOne`, and `Papers.arxiv_2509_18724.ConjectureTwo` (`Concluding.lean`) is characterized unconditionally in $\mathbb{N}$ by `conjectureTwo_iff_algZeroSumConst` (`ConjectureTwo.{u, v} ↔ ...`), not assumed as a hypothesis on any theorem.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - `Papers.arxiv_2509_18724.ConjectureOne` (`Papers/arxiv_2509_18724/FinitenessExamples.lean`, ) — explicit `(hConj : ConjectureOne.{u, v})` hypothesis on `Papers.arxiv_2509_18724.enatAlgZeroSumConst_lt_top_iff_of_conjectureOne`.
  - `Papers.arxiv_2509_18724.ConjectureTwo` (`Papers/arxiv_2509_18724/Concluding.lean`, ) — defined as an open-conjecture `Prop` predicate and characterized unconditionally in $\mathbb{N}$ by `Papers.arxiv_2509_18724.conjectureTwo_iff_algZeroSumConst` (`ConjectureTwo.{u, v} ↔ ...`), not assumed as a hypothesis on any theorem.

## Formalization Notes

All items below refer strictly to the compiled text of Guoqing Wang, *"Semigroup rings and algebraically independent sequences with respect to idempotents in commutative semigroups"*, `arXiv:2509.18724v1` (`arXiv:2509.18724v1`, `Semigroupring.tex`).

### 1. Pointwise finiteness vs. uniform boundedness in infinite periodic semigroups

* **Source location**: `Semigroupring.tex` (`arXiv:2509.18724v1`),  (lines 255–264),  (lines 677–680), and the remark following  (lines 691–692).
* **Note**: For infinite periodic commutative semigroups $S$ with $D(S/\mathcal{H}) < \infty$ (respectively $\sup \{D_{\bar{a}}(S/\mathcal{H}) \mid \varepsilon_a = 1\} < \infty$), the statements assert that $d(S, R) < \infty$ if and only if $d(\Gamma(H_a), R) < \infty$ for each $a \in S$. While $d(S, R) < \infty$ implies $d(\Gamma(H_a), R) < \infty$ pointwise (and indeed uniform boundedness $\sup_{a \in S} d(\Gamma(H_a), R) < \infty$), pointwise finiteness alone is insufficient when $S$ has infinitely many $\mathcal{H}$-classes with unbounded Schützenberger invariants. (In addition, the remark at line 691 prints "commutative periodic group" where the context and Conjecture `\ref{conjecture 1}` concern a commutative periodic semigroup.)
* **Counterexample** (`Papers/arxiv_2509_18724/FinitenessExamples.lean`):
  * `Papers.arxiv_2509_18724.DisjointZModSemigroup` is the commutative periodic semigroup obtained as the disjoint union of the cyclic groups $\mathbb{Z}/n\mathbb{Z}$ ($n \ge 1$) together with an absorbing zero element (`zero`), where addition inside $\mathbb{Z}/n\mathbb{Z}$ is group addition and sums across distinct components or with `zero` evaluate to `zero`.
  * Over $R = \mathbb{C}$, `isPeriodic_disjointZModSemigroup`, `epsilon_disjointZModSemigroup_eq_zero`, `davenportConstant_greenHQuot_disjointZModSemigroup_le` ($D(S/\mathcal{H}) \le 3 < \infty$), and `schutzenbergerInv_disjointZModSemigroup_lt_top` ($\forall a \in S,\, d(\Gamma(H_a), \mathbb{C}) < \infty$) all hold, while `enatAlgZeroSumConst_disjointZModSemigroup_eq_top` proves $d(\mathrm{DisjointZModSemigroup}, \mathbb{C}) = \infty$.
* **Amended statements** (`Papers/arxiv_2509_18724/GeneralBounds.lean`, `Papers/arxiv_2509_18724/FinitenessExamples.lean`): Replacing pointwise finiteness $\forall a \in S,\, d(\Gamma(H_a), R) < \infty$ by uniform boundedness $\sup_{a \in S} d(\Gamma(H_a), R) < \infty$ yields valid equivalences in `enatAlgZeroSumConst_lt_top_iff_of_bddAbove_relDavenport`, `enatAlgZeroSumConst_lt_top_iff_of_davenportConstant_quotient_lt_top`, and `enatAlgZeroSumConst_lt_top_iff_of_conjectureOne`, while `enatAlgZeroSumConst_lt_top_iff_forall_of_finite` proves the pointwise equivalence whenever $S$ is finite.

### 2. Upper bound formula for finite commutative elementary semigroups

* **Source location**: `Semigroupring.tex` (`arXiv:2509.18724v1`),  (lines 301–303).
* **Note**: The statement asserts
  $$d(S, K) = \max_{a \in S} \left\{\varepsilon_a D_{\bar{a}}(S/\mathcal{H}) + d(\Gamma(H_a), K)\right\} = \max_{a \in S} \left\{\varepsilon_a (\psi(a) + 1) + d(\Gamma(H_a), K)\right\}$$
  for every finite commutative elementary semigroup $S = G \sqcup N$. The first equality holds, whereas the second overstates each non-zero nilsemigroup term by $1$: since the identity $e_G \in G$ acts as an identity element on $S/\mathcal{H}$, any chain $(s) \subsetneq (s_1) \subsetneq \cdots \subsetneq (s_\psi) = G$ gives $D_{\bar{s}}(S/\mathcal{H}) = \psi(s)$ rather than $\psi(s) + 1$ for $s \in N \setminus \{z\}$ (consistent with the proof of , which constructs an algebraically independent sequence of length $\psi(s) + d(\Gamma(H_s), K)$).
* **Counterexample** (`Papers/arxiv_2509_18724/Elementary.lean`):
  * `Papers.arxiv_2509_18724.ElemThree` is the $3$-element commutative elementary semigroup $G \sqcup N$ with group part $G = \{e_G\}$, nilsemigroup part $N = \{x, z\}$ satisfying $x + x = z$, identity $e_G$, and absorbing zero $z$.
  * `isElementarySemigroup_elemThree` establishes that `ElemThree` is a finite commutative elementary semigroup, and `elemThree_counterexample` proves over $K = \mathbb{C}$ (a splitting field of `ElemThree`) that $d(\mathrm{ElemThree}, \mathbb{C}) = 1 = \max_{a \in S}(\varepsilon_a \psi(a) + d(\Gamma(H_a), \mathbb{C}))$, whereas $\max_{a \in S}(\varepsilon_a (\psi(a) + 1) + d(\Gamma(H_a), \mathbb{C})) = 2$.
* **Amended statement** (`Papers/arxiv_2509_18724/Elementary.lean`): `elementary_algZeroSumConst_eq` proves
  $$d(S, K) = \max_{a \in S}\left(\varepsilon_a D_{\bar{a}}(S/\mathcal{H}) + d(\Gamma(H_a), K)\right) = \max_{a \in S}\left(\varepsilon_a \psi(a) + d(\Gamma(H_a), K)\right)$$
  in both $\mathbb{N} \cup \{\infty\}$ and $\mathbb{N}$.

### 3. $k = 1$ edge case in the non-unital semigroup-ring factorization lemma

* **Source location**: `Semigroupring.tex` (`arXiv:2509.18724v1`),  (lines 715–717).
* **Note**: For $s = \sum_{i=1}^k a_i$ in a finite commutative semigroup $S$, the lemma states $X^s - X^{e(s)} = \sum_{i=1}^k \beta_i (X^{a_i} - X^{e(a_i)})$ with $\beta_i \in R[S]$ for all $k \ge 1$. When $k = 1$ and $S$ does not contain an identity (and $s \neq e(s)$ is indecomposable in $S$), the ring $R[S]$ lacks a unit $1 = X^0$, so $X^s - X^{e(s)}$ need not lie in $R[S] \cdot (X^s - X^{e(s)})$. Note that the proof of  applies this decomposition over a generating set $A$ with coefficients in $R[S^1]$ (equivalently scalar coefficient $1 \in R$ when $k = 1$ and semigroup-ring coefficients when $k \ge 2$), so  holds unconditionally.
* **Counterexample** (`Papers/arxiv_2509_18724/CharP.lean`):
  * `Papers.arxiv_2509_18724.factorization_k_one_counterexample` exhibits the $2$-element cyclic nilsemigroup $C_{2;1} = \{x, 2x\}$ (`Semigroup.FinMonogenic 2 1`) over $R = \mathbb{Z}/2\mathbb{Z}$, proving there is no $\beta \in R[C_{2;1}]$ with $X^x - X^{2x} = \beta (X^x - X^{2x})$.
* **Amended statements** (`Papers/arxiv_2509_18724/CharP.lean`): `factorization_sub_idemp_of_two_le` establishes the factorization in $R[S]$ for all $k \ge 2$, and `factorization_sub_idemp_withOne` establishes it in the unital semigroup ring $R[S^1]$ for all $k \ge 1$.

## Source & Attribution

* **Title**: *Semigroup rings and algebraically independent sequences with respect to idempotents in commutative semigroups*
* **Author**: Guoqing Wang
* **Copyright**: Copyright © 2025 Guoqing Wang (retained under CC BY 4.0)
* **Source**: [https://arxiv.org/abs/2509.18724](https://arxiv.org/abs/2509.18724) (`arXiv:2509.18724v1` / `arXiv:2509.18724v1`, arXiv `math.CO`, 2025; formalized from `Semigroupring.tex`)
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical URL [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), full legal code [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)
* **Disclaimer of Warranties**: Provided on an "as-is" basis without warranties or representations of any kind, as set out in Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
* **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (definitions, theorem statements, proofs, and statement-discrepancy repairs translated into Lean 4).
* **Non-Endorsement Notice**: No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope & Summary

The formalization covers Sections 1–5 of `Semigroupring.tex` (`arXiv:2509.18724v1`). Section 1 background theorems (`Theorem A`, `Theorem B`, $d^*(G)$, , and `Theorem C (i)–(iii)`) are formalized in the shared `PaperLib` foundations (`PaperLib.GroupTheory.FiniteAbelian.{Davenport,Olson}` and `PaperLib.Combinatorics.Additive.AlgebraicZeroSum`), while Sections 2–5 are formalized inside `namespace Papers.arxiv_2509_18724` built on those foundations plus `PaperLib.Combinatorics.Additive.SemigroupZeroSum`, `PaperLib.GroupTheory.Semigroup.Schutzenberger`, and `PaperLib.Algebra.MonoidAlgebra.SplitAbelian`:

1. **Invariants & Basic Transfers** (`Papers.arxiv_2509_18724.Defs`):
   * Semigroup ring algebraic zero-sum constant $d(S, R)$ (`IsAlgZeroSumFree`, `enatAlgZeroSumConst`, `algZeroSumConst`), reduction to finite abelian groups (`enatAlgZeroSumConst_eq_addCommGroup`, `algZeroSumConst_eq_addCommGroup`), and vanishing on bands (`enatAlgZeroSumConst_eq_zero_of_forall_isIdempotentElem`).
   * Group-cyclic indicator $\varepsilon_a$ (`epsilon`), principal-ideal chain depths $\psi(a)$ and $\Psi(S)$ (`idealChainDepth`, `finIdealChainDepth`, `maxIdealChainDepth`, `finMaxIdealChainDepth`), Schützenberger group invariant $d(\Gamma(H_a), R)$ (`schutzenbergerInv`, `finSchutzenbergerInv`), splitting field predicate `IsSplittingField`, generating idempotent complexity $\Lambda(S)$ (`genIdempComplexity`), elementary semigroup predicate `IsElementarySemigroup`, and idempotent distribution across sums (`idemp_finsetSum`).
2. **Lower-Cone Action & Stabilizer Homomorphisms** (`Papers.arxiv_2509_18724.LowerConeAction`):
   * Subsemigroup monotonicity (`enatAlgZeroSumConst_addSubsemigroup_le`, `algZeroSumConst_addSubsemigroup_le`), quotient Davenport bound $D_{\bar{a}}(S/\mathcal{H}) \le \psi(a) + 1$ (`relDavenportConstant_greenHQuot_le_idealChainDepth_add_one`), exponent divisibility and splitting-field descent (`exponent_schutzenbergerGroup_dvd_exponent`, `IsSplittingField.schutzenbergerGroup`).
   * Action of $\Gamma(H_s)$ on the lower cone $V_s$ (`lowerCone`, `lowerConeMulAction`), subset-sum inclusion lemmas (`subSum_idemp_mem_lowerCone`, `subSum_idemp_mem_greenHClass_sum_idemp`), and the stabilizer ring epimorphism $\widetilde{\pi}_s : R[\mathrm{St}(H_s)] \to R[\Gamma(H_s)]$ (`stabInAddMonoidAlgebraRingHom`, `stabInAddMonoidAlgebraRingHom_surjective`).
3. **General Bounds & Finiteness Criteria** (`Papers.arxiv_2509_18724.GeneralBounds`, `Papers.arxiv_2509_18724.FinitenessExamples`):
   * Representations $\varphi$ and $\psi$ on $R[V_s]$ with $\varphi = \psi \circ \widetilde{\pi}_s$ (`lowerConeActionRingHom`, `stabInActionRingHom`, `stabInActionRingHom_eq_comp`).
   * General double inequality $\sup_a d(\Gamma(H_a), R) \le d(S, R) \le \sup_a (\varepsilon_a D_{\bar{a}}(S/\mathcal{H}) + d(\Gamma(H_a), R))$ (`enatAlgZeroSumConst_between_iSup`), finiteness equivalences under uniform boundedness (`enatAlgZeroSumConst_lt_top_iff_of_bddAbove_relDavenport`, `enatAlgZeroSumConst_lt_top_iff_of_davenportConstant_quotient_lt_top`), and finite-semigroup specialization (`enatAlgZeroSumConst_lt_top_iff_forall_of_finite`, `finite_enatAlgZeroSumConst_lt_top_and_bounds`).
   * Infinite counterexample `DisjointZModSemigroup` showing pointwise finiteness of $d(\Gamma(H_a), \mathbb{C})$ does not force $d(S, \mathbb{C}) < \infty$ even when $D(S/\mathcal{H}) \le 3$ and $\varepsilon_a = 0$ everywhere (`enatAlgZeroSumConst_disjointZModSemigroup_eq_top`), the semilattice $(\mathbb{N}_{>1}, \mathrm{lcm})$ (`LcmNatGtOne`, `enatAlgZeroSumConst_lcmNatGtOne_eq_zero`, `davenportConstant_greenHQuot_lcmNatGtOne_eq_top`), and `ConjectureOne` (`enatAlgZeroSumConst_lt_top_iff_of_conjectureOne`).
4. **Special Classes of Finite Commutative Semigroups** (`SpecialClasses.lean`, `Elementary.lean`, `ProductCyclic.lean`):
   * Clifford semigroups (`clifford_epsilon_and_schutzenbergerGroup`, `clifford_algZeroSumConst_eq_iSup`).
   * Archimedean semigroups (`archimedean_subgroup_subset_uniqueIdempotent`, `archimedean_algZeroSumConst_eq_max`).
   * Elementary semigroups (`elementary_algZeroSumConst_eq`) with counterexample `elemThree_counterexample` documenting the $\psi(a)$ vs $\psi(a)+1$ discrepancy.
   * Direct products of finite cyclic semigroups $\prod_{i=1}^r C_{k_i; n_i}$ (`pi_additive_finMonogenic_algZeroSumConst`).
5. **Prime-Characteristic Semigroup Rings & Erdős–Burgess Constant** (`Papers.arxiv_2509_18724.CharP`):
   * Factorization of $X^s - X^{e(s)}$ (`factorization_sub_idemp_of_two_le`, `factorization_sub_idemp_withOne`, and the $k=1$ counterexample `factorization_k_one_counterexample`), prime-power nilpotency (`finsetProd_const_sub_idemp_eq_zero`), zero-product stabilizer intersection (`stabIn_inter_subsums_nonempty_of_prod_eq_zero`), and the main bound $d(S, R) \le \Lambda(S) - 1$ (`charP_prod_sub_idemp_eq_zero`, `charP_algZeroSumConst_le_genIdempComplexity_sub_one`).
   * Group complexity bound $\Lambda(G) \le d^*(G) + 1$ with equality iff $G$ is a finite abelian $p$-group (`genIdempComplexity_le_invariantFactorDavenportBound`, `genIdempComplexity_eq_invariantFactorDavenportBound_iff`).
   * Nonvanishing coefficient criterion over an integral domain (`coeff_prod_sub_idemp_ne_zero_of_disjoint`) and Erdős–Burgess upper bound $I(S) \le d(S, R) + 1$ when $\mathrm{St}(e) \subseteq E(S)$ for all $e \in E(S)$ (`isAlgZeroSumFree_of_isIdempotentSumFree`, `erdosBurgessConstant_le_enatAlgZeroSumConst_add_one`).
6. **Concluding Remarks & Conjecture 2** (`Papers.arxiv_2509_18724.Concluding`):
   * Clifford Erdős–Burgess equality $I(S) = d(S, K) + 1$ when connecting homomorphisms $\gamma_f^e$ are injective and $\exp(S) = p^t$ with $\mathrm{Char}(K) = p$ (`clifford_stabIn_idempotent_subset_idemp`, `clifford_erdosBurgessConstant_le`, `clifford_erdosBurgessConstant_eq`).
   * Open conjecture `ConjectureTwo` (`conjectureTwo_iff_algZeroSumConst`) and the separating finite semilattice union of $t$ cyclic nilsemigroups of order $n$ (`DisjointCyclicNil`, `exam_one_counterexample`).

## Source-to-Module Map

| Source section / label (`Semigroupring.tex`) | Formalization module & key declarations | Notes |
|:--- |:--- |:--- |
| Section 1, `Theorem A`, `Theorem B`, `\eqref{definition of d*(G)}`, , `Theorem C` | `PaperLib.GroupTheory.FiniteAbelian.Olson`: `invariantFactorDavenportBound`, `davenportConstant_eq_invariantFactorDavenportBound`; `PaperLib.Combinatorics.Additive.AlgebraicZeroSum`: `IsAlgZeroSumFree`, `enatAlgZeroSumConst`, `algZeroSumConst`, `davenportConstant_le_algZeroSumConst_add_one`, `algZeroSumConst_le_exp_sub_one_add_mul_log`, `IsAddCyclic.algZeroSumConst_eq_card_sub_one`, `IsAddPGroup.algZeroSumConst_eq_invariantFactorDavenportBound_sub_one`, `davenportConstant_le_exp_add_mul_log` | Shared `PaperLib` group-algebra zero-sum foundations imported by `Defs.lean` |
| Section 2, ,  | `Defs.lean`: `enatAlgZeroSumConst`, `algZeroSumConst`, `epsilon`, `idealChainDepth`, `schutzenbergerInv`, `IsSplittingField`, `genIdempComplexity`, `IsElementarySemigroup`, `idemp_finsetSum` | Built on canonical `Semigroup` and `AddCommGroup` invariants |
| – | `LowerConeAction.lean`: `enatAlgZeroSumConst_addSubsemigroup_le`, `relDavenportConstant_greenHQuot_le_idealChainDepth_add_one`, `IsSplittingField.schutzenbergerGroup`, `lowerConeMulAction`, `subSum_idemp_mem_*`, `stabInAddMonoidAlgebraRingHom_surjective` | Also proves `exponent_schutzenbergerGroup_dvd_exponent` |
| , `\eqref{equation represen1}`–`\eqref{equation composite}` | `GeneralBounds.lean`: `stabInActionRingHom_eq_comp`, `enatAlgZeroSumConst_between_iSup`, `enatAlgZeroSumConst_lt_top_iff_of_davenportConstant_quotient_lt_top`, `enatAlgZeroSumConst_lt_top_iff_forall_of_finite`; `FinitenessExamples.lean`: `DisjointZModSemigroup`, `enatAlgZeroSumConst_disjointZModSemigroup_eq_top` | Pointwise finiteness repaired to uniform boundedness on infinite semigroups (see `## Formalization Notes`) |
|  | `GeneralBounds.lean`: `finite_enatAlgZeroSumConst_lt_top_and_bounds` | Proved in both `ℕ∞` and `ℕ` |
| , , , remark | `GeneralBounds.lean`: `enatAlgZeroSumConst_lt_top_iff_of_bddAbove_relDavenport`, `algZeroSumConst_between_sSup_of_bddAbove_relDavenport`; `FinitenessExamples.lean`: `LcmNatGtOne`, `enatAlgZeroSumConst_lcmNatGtOne_eq_zero`, `davenportConstant_greenHQuot_lcmNatGtOne_eq_top`, `ConjectureOne`, `enatAlgZeroSumConst_lt_top_iff_of_conjectureOne` | Uniform-boundedness repair documented in `## Formalization Notes` |
| ,  | `SpecialClasses.lean`: `clifford_epsilon_and_schutzenbergerGroup`, `clifford_algZeroSumConst_eq_iSup`, `uniqueIdempotentPoset`, `archimedean_algZeroSumConst_eq_max` | Includes maximal-subgroup equivalence and cyclic/$p$-group Davenport equality cases |
|  | `Elementary.lean`: `elementary_algZeroSumConst_eq`, `ElemThree`, `elemThree_counterexample` | Repaired $\psi(a)$ formula; `ElemThree` witnesses discrepancy against $\psi(a) + 1$ (see `## Formalization Notes`) |
|  | `ProductCyclic.lean`: `pi_additive_finMonogenic_algZeroSumConst` | Models $C_{k_i; n_i}$ via `Semigroup.FinMonogenic` |
| Section 4 (line 703), – | `CharP.lean`: `genIdempComplexity_le_invariantFactorDavenportBound`, `genIdempComplexity_eq_invariantFactorDavenportBound_iff`, `factorization_sub_idemp_of_two_le`, `factorization_sub_idemp_withOne`, `factorization_k_one_counterexample`, `finsetProd_const_sub_idemp_eq_zero`, `charP_prod_sub_idemp_eq_zero`, `charP_algZeroSumConst_le_genIdempComplexity_sub_one`, `coeff_prod_sub_idemp_ne_zero_of_disjoint` | $k = 1$ non-unital case documented in `## Formalization Notes` |
| Section 5, ,  | `CharP.lean`: `isAlgZeroSumFree_of_isIdempotentSumFree`, `erdosBurgessConstant_le_enatAlgZeroSumConst_add_one`; `Concluding.lean`: `clifford_stabIn_idempotent_subset_idemp`, `clifford_erdosBurgessConstant_le`, `clifford_erdosBurgessConstant_eq` | Proved under standard Lean axioms |
| , remark,  | `Concluding.lean`: `ConjectureTwo`, `conjectureTwo_iff_algZeroSumConst`, `DisjointCyclicNil`, `exam_one_counterexample` | Exact match |
