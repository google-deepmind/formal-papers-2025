# Some Consistent Power Constructions (`arXiv:2503.06036`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chengyu Zhou and Qingguo Li, *Some Consistent Power Constructions* (`arXiv:2503.06036`, 2025), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

The paper develops a general framework of order-bound $D$-algebraic theories and sub o.b.d.algebra closures to modify total dcpo monads into partial ("consistent") monads, and constructs two concrete free consistent power domains:

1. **Modified strong Kleisli triple** (`ModifyMonad.lean`, Section 3): given a strong Kleisli triple $(\mathcal{P}, \eta, \dagger)$ arriving at $\mathbf{DCPO}\mathbb{T}$ and an order bound system $\Omega$, the generated sub o.b.d.algebra $(\mathcal{P}^*, \eta^*, \dagger^*)$ forms a strong Kleisli triple arriving at $\mathbf{DCPO}(\mathbb{T}, \Omega)$.
2. **Consistent Plotkin index power domain** (`ConsistentPlotkinIndex.lean`, Section 4): for any domain $L$, $IV^c_p(L) \subseteq IV_p(L)$ is a domain and the free consistent dcpo quasi-cone over $L$.
3. **Consistent probabilistic power domain** (`ProbabilisticPower.lean`, Section 5): for any nonempty domain $L$, $\mathcal{V}^c_{\leq 1}(L) \subseteq \mathcal{V}_{\leq 1}(L)$ is a domain and the free consistent kegelspitze over $L$; on the discrete two-element domain $\{a, b\}$, it is order-isomorphic to two unit intervals glued at $0$ (`Examples.lean`).

## Source & Attribution

- **Title**: *Some Consistent Power Constructions*
- **Author(s)**: Chengyu Zhou, Qingguo Li
- **Copyright**: Copyright © 2025 Chengyu Zhou, Qingguo Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.06036 (`arXiv:2503.06036v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

All declarations live in `namespace Papers.arxiv_2503_06036` and are re-exported by `Papers/arxiv_2503_06036.lean`.

| Module | Contents |
| :--- | :--- |
| `DomainTheory.lean` | Section 2.1: dcpos, Scott continuity, way-below, domains, bases, abstract bases, round-ideal completions, Zou's one-step property, Goubault-Larrecq's basis extension lemma, consistency transfer |
| `DAlgebraicTheory.lean` | Section 2.2: $D$-signatures, $D$-algebraic theories, total dcpo algebras, order bound systems, o.b.d.algebras, cone theory $\mathbb{C}$ and order bounds $\Omega^+_1, \Omega^+_2, \Omega^+_3$ |
| `ModifyMonad.lean` | Section 3: sub o.b.d.algebras, transfinite closure, restriction/co-restriction of homomorphisms, Kleisli triples and strengths on `DCPO`, counterexample to automatic strength, modified strong Kleisli triple $(\mathcal{P}^*, \eta^*, \dagger^*)$ |
| `PlotkinIndex.lean` | Section 4 (Part 1): positive reals, abstract basis $B_+(L)$, Plotkin index power domain $IV_p(L)$, operations and unit $\eta_L$, quasi-cone theory $\mathbb{QC}$, and counterexample to literal law (8) |
| `QuasiConeAlgebra.lean` | Section 4 (Algebraic API): partial addition, scalar multiplication, finite multiset sums, and directed-sup continuity in consistent dcpo quasi-cones |
| `ConsistentPlotkinIndex.lean` | Section 4 (Part 2): consistent basis, $IV^c_p(L)$ as a domain and sub o.b.d.algebra, closure characterization, and freeness theorem for $IV^c_p(L)$ |
| `Valuations.lean` | Section 5 (Part 1): Scott opens, continuous valuations, subprobability valuations $\mathcal{V}_{\leq 1}(L)$, simple valuations, and Jones's Splitting Lemma |
| `ValuationBasis.lean` | Section 5 (Part 2): simple valuations as a basis for $\mathcal{V}_{\leq 1}(L)$, way-below characterization, and way-below preservation by scalar multiplication and barycentric combinations |
| `Kegelspitze.lean` | Section 5 (Part 3): kegelspitze theory $\mathbb{K}$, counterexample to literal law (4), total kegelspitze structure on $\mathcal{V}_{\leq 1}(L)$, consistent kegelspitzen, and principal-ideal kegelspitze $\downarrow y$ |
| `KegelSums.lean` | Section 5 (Part 4): Jones's finite linear sums in total kegelspitzen and all equational laws (Proposition `KegelEqua` (i)–(iv)), plus term-evaluation equivalence |
| `ConsistentKegelSums.lean` | Section 5 (Part 5): splitting-lemma monotonicity, inductive linear sums `HasKegelLinearSum`, existence under an upper bound (`ConLinExRemark`), and homomorphism preservation |
| `ProbabilisticPower.lean` | Section 5 (Part 6): consistent simple valuation basis, $\mathcal{V}^c_{\leq 1}(L)$ as a domain and sub o.b.d.algebra, Corollaries 1–2 (and counterexample for unclosed $\eta_L(L)$), closure characterization, and freeness theorem for $\mathcal{V}^c_{\leq 1}(L)$ |
| `Examples.lean` | Section 5 closing example ($\mathcal{V}^c_{\leq 1}(\{a,b\}) \simeq_o V$) and unconditional non-degenerate non-vacuity witnesses for the main theorems of Sections 3, 4, and 5 |

**Upstream library reuse:** In `Valuations.lean`, Jones's Splitting Lemma (`splitting_lemma`) is proved unconditionally using Farkas's Lemma from `CslibFrontier` (`CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas.exists_nonneg_mulVec_eq_iff`), alongside `Mathlib` order, topology (`Topology.Order.ScottTopology`), category theory, multiset, and `ENNReal` APIs.

## Source Correspondence

All line numbers refer to `main.tex` (`arXiv:2503.06036`). Every declaration below lies in `namespace Papers.arxiv_2503_06036`.

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| §2.1 Domain theory basics (L85–123) | `IsDcpo`, `dSup`, `WayBelow`, `IsContinuousPoset`, `IsDomain`, `IsBasis`, `isContinuousPoset_iff_exists_basis`, `IsContinuousPoset.interpolation`, `wayBelow_prod_iff`, `instIsContinuousPosetProd`, `isDomain_subtype_of_isScottClosed` | `DomainTheory.lean` |
| Def. Abstract basis & round ideals (L125–133) | `AbstractBasis`, `IsRoundIdeal`, `RoundIdeal`, `principalRoundIdeal` | `DomainTheory.lean` |
| Prop. `AbsBasisPPT` (L134–145) | `instIsDcpoRoundIdeal`, `roundIdeal_wayBelow_iff`, `principalRoundIdeal_wayBelow`, `isBasis_principalRoundIdeals`, `instIsDomainRoundIdeal` | `DomainTheory.lean` |
| Def. $D$-algebraic theory & Example $\mathbb{C}$ (L152–183) | `DSignature`, `DTerm`, `DLaw`, `DTheory`, `DerivesLe`, `DerivesEq`, `coneSignature`, `coneTheory` | `DAlgebraicTheory.lean` |
| Defs. Dcpo $\mathbb{T}$-algebras & homomorphisms (L185–208) | `evalTotal`, `DcpoAlgebra`, `DcpoAlgebraHom` | `DAlgebraicTheory.lean` |
| Def. Order bound system & Rem. `UoDFuctors` (L210–230) | `OrderBound`, `OrderBound.toFunctor`, `totalOrderBound`, `OrderBoundSystem`, `totalOrderBoundSystem` | `DAlgebraicTheory.lean` |
| Def. `Obda` & Rem. total equivalence (L232–255) | `PartialScottContinuous`, `EvalRel`, `Obda`, `ObdaHom`, `DcpoAlgebra.toObda`, `obdaTotalEquivDcpoAlgebra`, `obdaTotalHomEquivDcpoAlgebraHom` | `DAlgebraicTheory.lean` |
| Example $\Omega^+_1, \Omega^+_2, \Omega^+_3$ on $\mathbb{C}$ (L256–264) | `upperConsistentBound`, `lowerConsistentBound`, `orderBounds_pairwise_ne`, `coneObda_zero_le`, `coneObdaLowerEquivTotal`, `exists_upperConsistentCone_carrier_not_total` *(see Formalization Note 1)* | `DAlgebraicTheory.lean` |
| Def. Sub o.b.d.algebra & Rem. `SubObdaIsObda` (L272–284) | `IsSubObda`, `subObda`, `subObdaInclusion` | `ModifyMonad.lean` |
| Prop. Intersection & closure $\langle S \rangle$ (L286–309) | `isSubObda_sInter`, `subObdaClosure`, `isSubObda_subObdaClosure`, `subObdaClosure_minimal` | `ModifyMonad.lean` |
| Prop. `GenSC` (L311–325) | `obdaOneStep`, `transfiniteClosureStep`, `transfiniteClosure`, `transfiniteClosure_eq_subObdaClosure` | `ModifyMonad.lean` |
| Lem. `RstrctandCoRstrct` (L327–333) | `ObdaHom.mapsTo_subObdaClosure`, `ObdaHom.restrictSubObdaClosure` | `ModifyMonad.lean` |
| Kleisli triple & Def. `StrgMonad` (L336–357) | `DcpoObj`, `ScottHom`, `DcpoKleisliTriple`, `DcpoKleisliTriple.toMonad`, `DcpoStrength` | `ModifyMonad.lean` |
| Lem. `EquaOfStrong` (L361–369) | `strength_eq_map_pair`, `exists_strength_iff_map_pair_scottContinuous`, `discCopyKleisliTriple`, `not_all_dcpo_monads_strong` *(see Formalization Note 2)* | `ModifyMonad.lean` |
| Def. Arriving at a category (L372–380) | `ArrivesAtTotal`, `ArrivesAtObda` | `ModifyMonad.lean` |
| Thm. Modified strong Kleisli triple (L382–429) | `modifiedCarrier`, `modifiedKleisliTriple`, `modifiedKleisliTriple_arrivesAt`, `modifiedKleisliTriple_strong`, `modifiedKleisliTriple_strong_val` | `ModifyMonad.lean` |
| §4 Quasi-cone theory $\mathbb{QC}$ & $IV_p(L)$ (L435–477) | `PosReal`, `indexWayBelow`, `indexAbstractBasis`, `PlotkinIndexPower`, `indexZero`, `indexAdd`, `indexSMul`, `indexUnit`, `indexUnit_scottContinuous`, `quasiConeTheory`, `literalQuasiConeTheory`, `plotkinIndexAlgebra`, `plotkinIndexPower_fails_add_smul` *(see Formalization Note 3)* | `PlotkinIndex.lean` |
| Rems. `IndexOpRemark` (i)–(iv) (L478–488) | `indexAdd_principal`, `indexSMul_principal_ofReal`, `indexSMul_zero`, `indexAdd_cofinal`, `indexSMul_cofinal`, `indexSMul_top_cofinal` | `PlotkinIndex.lean` |
| Prop. `EmbeddingOfEta` (L490–506) | `embeddingOfEta` | `PlotkinIndex.lean` |
| Def. & Prop. One-step property (L508–516) | `HasOneStepProperty`, `IsDomain.hasOneStepProperty` | `DomainTheory.lean` |
| Lem. `ExtMapFromBas` (L518–522) | `basisExtend`, `basisExtend_eq_dSup_of_cofinal`, `basisExtend_scottContinuous`, `basisExtend_le`, `basisExtend_greatest` | `DomainTheory.lean` |
| Def. Consistent dcpo quasi-cone (L524–527) | `ConsistentQuasiCone`, `qZero`, `qAdd`, `qSMul`, `qMultisetSum` | `PlotkinIndex.lean`, `QuasiConeAlgebra.lean` |
| Rem. `ConstCondTransToBasis` (L529–534) | `consistent_transfer_to_basis`, `consistent_transfer_to_abstractBasis` | `DomainTheory.lean` |
| Thm. Free consistent Plotkin index power domain (L536–653) | `IsConsistentIndexElem`, `ConsistentPlotkinIndexPower`, `mem_consistentPlotkinCarrier_iff` (Claim 1), `isBasis_consistentPlotkinIndexPower`, `isSubObda_consistentPlotkinCarrier` (Claim 2), `consistentPlotkinObda`, `indexUnitConsistent`, `consistentPlotkinCarrier_eq_subObdaClosure` (Claim 3), `consistentPlotkinIndexPower_free`, `consistentPlotkinIndexPower_fails_add_smul` | `ConsistentPlotkinIndex.lean` |
| §5 Kegelspitze theory $\mathbb{K}$ (L660–675) | `kegelSignature`, `kegelLaws`, `kegelTheory`, `subprobValuation_fails_literal_kegelspitze_law4` *(see Formalization Note 4)* | `Kegelspitze.lean` |
| Subprobability valuations $\mathcal{V}_{\leq 1}(L)$ & basis (L676–707) | `ScottOpen`, `ContValuation`, `SubprobValuation`, `subprobZero`, `subprobSMul`, `subprobBary`, `subprobDirac`, `subprobValuationAlgebra`, `IsSimpleValuation`, `isBasis_simpleValuations`, `instIsDomainSubprobValuation`, `simpleValuation_wayBelow_iff`, `simpleValuation_wayBelow_of_lt_wayBelow` (`SimpValuaApprox`), `wayBelow_subprobSMul`, `wayBelow_subprobBary` | `Valuations.lean`, `ValuationBasis.lean`, `Kegelspitze.lean` |
| Prop. `KegelEqua` (i)–(iv) (L709–726) | `kegelNormSum`, `kegelTotalSum`, `kegelTotalSum_bary` (i), `kegelTotalSum_bind` (ii), `kegelTotalSum_perm` (iii), `kegelTotalSum_smul` (iv), `kegelTotalSum_eq_evalTotal`, `kegelFinSum` | `KegelSums.lean` |
| Def. Consistent kegelspitze (L728–731) | `kegelOrderBoundSystem`, `ConsistentKegelspitze`, `principalIdealKegelspitze` | `Kegelspitze.lean` |
| Def. `LinearSumInConK` (L736–748) | `HasKegelLinearSum` | `ConsistentKegelSums.lean` |
| Lem. `SpltingLema1` (Splitting Lemma, L751–757) | `splitting_lemma` | `Valuations.lean` |
| Prop. $\mathcal{V}^c_{\leq 1}(L)$ is a domain & sub o.b.d.algebra (L761–784) | `consistentProbBasis`, `consistentProbCarrier`, `ConsistentProbPower`, `isBasis_consistentProbPower`, `instIsDomainConsistentProbPower`, `isSubObda_consistentProbCarrier`, `consistentProbObda`, `probUnitConsistent`, `probUnitConsistent_scottContinuous` | `ProbabilisticPower.lean` |
| Cors. 1 & 2 (L786–802) | `consistentProbBasis_closed_bary`, `consistentProbBasis_closed_smul`, `cofinal_bary_wayBelow_consistentProbBasis`, `cofinal_smul_wayBelow_consistentProbBasis`, `dirac_not_closed_smul` *(see Formalization Note 5)* | `ProbabilisticPower.lean` |
| Rem. Simple valuation characterization (L804–807) | `subprobSimpleVal_le_dirac_iff`, `mem_consistentProbBasis_iff` | `ProbabilisticPower.lean` |
| Prop. `ConLinExRemark` (L809–833) | `kConsistentSum`, `kConsistentSum_hasKegelLinearSum`, `kConsistentFinSum` | `ConsistentKegelSums.lean` |
| Prop. $\mathcal{V}^c_{\leq 1}(L) = \langle \eta_L(L) \rangle$ (L835–841) | `consistentProbCarrier_eq_subObdaClosure` | `ProbabilisticPower.lean` |
| Thm. Free consistent probabilistic power domain (L843–921) | `consistentProbPower_free` | `ProbabilisticPower.lean` |
| Example $\mathcal{V}^c_{\leq 1}(\{a, b\})$ (L923–936) | `DiscreteTwo`, `VUnitInterval`, `consistentProbPower_discreteTwo_orderIso` | `Examples.lean` |

## Formalization Notes

During formalization of `main.tex` (`arXiv:2503.06036`), five minor statement discrepancies were encountered in the compiled LaTeX source. In each case, a counterexample to the literal formulation is proved under standard Lean axioms alongside the sharpened statement used in the downstream development:

1. **Lower-bound order bound $\Omega^+_2$ on dcpo cones (`main.tex:256–264`, Example in §2.2):** The example states that the three categories $\mathbf{DCPO}(\mathbb{C}, \{\Omega^+_i\})$ for $i = 1, 2, 3$ are all distinct. While the three order bounds $\Omega^+_1, \Omega^+_2, \Omega^+_3$ are indeed pairwise distinct functors on `POS` (`Papers.arxiv_2503_06036.orderBounds_pairwise_ne`), in every $(\mathbb{C}, \Omega^+_2)$-algebra the cone laws $0 \star x = 0$, $1 \star x = x$, and monotonicity of $\star$ force $0 \le x$ for every $x$ (`Papers.arxiv_2503_06036.coneObda_zero_le`). Consequently, every pair $(x, y)$ has common lower bound $0$, so $\Omega^+_2(L) = L \times L$ on every carrier and $\mathbf{DCPO}(\mathbb{C}, \{\Omega^+_2\})$ coincides with $\mathbf{DCPO}(\mathbb{C}, \{\Omega^+_3\}) \simeq \mathbf{DCPO}\mathbb{C}$ (`Papers.arxiv_2503_06036.coneObdaLowerEquivTotal`), whereas $\mathbf{DCPO}(\mathbb{C}, \{\Omega^+_1\})$ genuinely admits strictly partial algebras (`Papers.arxiv_2503_06036.exists_upperConsistentCone_carrier_not_total`).
2. **Automatic strength of dcpo monads (`main.tex:361–369`, Lemma `EquaOfStrong`):** The lemma states that every monad on `DCPO` is strong, with strength $t_{A,B}(a, u) = \mathcal{P}(\lambda b.\,(a, b))(u)$. While any strength on a dcpo monad is uniquely determined by this formula (`Papers.arxiv_2503_06036.strength_eq_map_pair`), the induced map $(a, u) \mapsto \mathcal{P}(\lambda b.\,(a, b))(u)$ need not be Scott continuous in $a$: the monad `Papers.arxiv_2503_06036.discCopyKleisliTriple` sending $X$ to $X \sqcup \mathrm{Disc}(X)$ admits no Scott-continuous strength (`Papers.arxiv_2503_06036.not_all_dcpo_monads_strong`). The exact characterization `Papers.arxiv_2503_06036.exists_strength_iff_map_pair_scottContinuous` establishes that a dcpo Kleisli triple is strong iff $(a, u) \mapsto \mathcal{P}(\lambda b.\,(a, b))(u)$ is jointly Scott continuous, and the Section 3 main theorem (`Papers.arxiv_2503_06036.modifiedKleisliTriple_strong`) takes an explicit `t : DcpoStrength P` (matching the theorem's own hypothesis "a strong Kleisli triple").
3. **Distributivity laws in the quasi-cone theory $\mathbb{QC}$ (`main.tex:456`):** The paper defines $\mathbb{QC}$ by dropping law (7) $r \star (x + y) = r \star x + r \star y$ from $\mathbb{C}$ while retaining law (8) $(r + s) \star x = r \star x + s \star x$. However, in Plotkin's index power domain $IV_p(L)$ (and in $IV^c_p(L)$), scalar addition does not distribute over elements: for any nonempty domain $L$, $(1 + 1) \star \eta_L(x) \neq 1 \star \eta_L(x) + 1 \star \eta_L(x)$ because the left-hand side is generated by the singleton multiset $\{(2, x)\}$ whereas the right-hand side is generated by the two-element multiset $\{(1, x), (1, x)\}$ (`Papers.arxiv_2503_06036.plotkinIndexPower_fails_add_smul`, `Papers.arxiv_2503_06036.consistentPlotkinIndexPower_fails_add_smul`). Conversely, law (7) holds in $IV_p(L)$ (`Papers.arxiv_2503_06036.indexSMul_add`) and is used in the Section 4 proof (`main.tex:627`). The formalization defines `quasiConeTheory` with law (7) retained and law (8) omitted, matching Plotkin's quasi-cone axioms and all downstream proofs.
4. **Associativity coefficient in the kegelspitze theory $\mathbb{K}$ (`main.tex:670`, Law (4)):** Law (4) is printed as $(x +_r y) +_s z = x +_{rs} (y +_{(r - rs)/(1 - rs)} z)$ (with $r$ and $s$ swapped in the numerator and without the guard $rs < 1$). Evaluated on $\mathcal{V}_{\leq 1}(L)$ at $r = 1/2$, $s = 0$, the literal identity yields $\delta_z = \frac{1}{2}\delta_y + \frac{1}{2}\delta_z$, which fails on any domain with two distinct points (`Papers.arxiv_2503_06036.subprobValuation_fails_literal_kegelspitze_law4`). The formalization uses the standard Keimel–Plotkin coefficient $(s - rs)/(1 - rs)$ for $rs < 1$ (`kegelAssocCoeff`, `kegelTheory`), which holds in $\mathcal{V}_{\leq 1}(L)$ (`subprobValuationAlgebra`) and underlies Jones's linear-sum identities (`KegelSums.lean`).
5. **Downward closure in Corollaries 1 and 2 (`main.tex:786–802`, also `main.tex:781, 906`):** The statements of Corollaries 1 and 2 omit the downward-closure symbol $\downarrow$ in front of $\eta_L(L)$, writing $\eta_L(L) \cap \mathcal{V}_s(L)$ instead of $\downarrow\eta_L(L) \cap \mathcal{V}_s(L)$. The unclosed set $\eta_L(L) \cap \mathcal{V}_s(L)$ consists purely of Dirac valuations and is not closed under scalar multiplication $\frac{1}{2} \star \delta_a$ for any nonempty domain $L$ (`Papers.arxiv_2503_06036.dirac_not_closed_smul`). The formalization proves both corollaries for the intended consistent simple basis $B^c = \downarrow\eta_L(L) \cap \mathcal{V}_s(L)$ (`consistentProbBasis_closed_bary`, `consistentProbBasis_closed_smul`, `cofinal_bary_wayBelow_consistentProbBasis`, `cofinal_smul_wayBelow_consistentProbBasis`). Additionally, `ConsistentProbPower L` carries `[Nonempty L]` so that $0 \in \downarrow\eta_L(L)$ and the zero valuation belongs to $\mathcal{V}^c_{\leq 1}(L)$.
