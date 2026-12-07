# Regular Orders for Triangular Fuzzy Numbers and the Weak Law of Trichotomy

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete Lean 4 formalization of *Regular orders for triangular fuzzy numbers and the Weak Law of Trichotomy* (`arXiv:2504.21001v1`) by Jaime Cesar dos Santos Filho, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Regular orders for triangular fuzzy numbers and the Weak Law of Trichotomy*
- **Author(s)**: Jaime Cesar dos Santos Filho
- **Copyright**: Copyright © 2025 Jaime Cesar dos Santos Filho (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.21001 (`arXiv:2504.21001v1`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Axioms**: Every theorem and lemma is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.
- **Canonical carriers**:
  - Triangular fuzzy numbers $\mathbb{T}$ (`Papers.arxiv_2504_21001.TriangularFuzzy`) are realized as the subtype of `FuzzyNumber` (`PaperLib.Analysis.FuzzyNumber.Defs`, `PaperLib.Analysis.FuzzyNumber.Arithmetic`) consisting of triangular membership functions `FuzzyNumber.triangular a₁ a a₂`.
  - Zadeh's `MIN` and `MAX` operators (`fuzzyMin`, `fuzzyMax`) are defined on `FuzzyNumber` and proved equivalent to `FuzzySet.zadehExtensionMembership` (`PaperLib.Logic.ManyValued.FuzzySet`).
  - Preorders, partial orders, total orders, and lexicographic refinements build on `Mathlib.Order.Defs.Unbundled` and `PaperLib.Order.Extension.LexicographicRefinement`.
- **Source discrepancies**: Minor formula and hypothesis discrepancies in `arXiv:2504.21001v1` are documented in [Formalization Notes](#formalization-notes), together with compiling formal counterexamples and repaired statements.

## Module Map

- [`Papers/arxiv_2504_21001.lean`](Papers/arxiv_2504_21001/) — root module re-exporting all formalization components.
- [`Triangular.lean`](Papers/arxiv_2504_21001/Triangular.lean) — space $\mathbb{T}$ of triangular fuzzy numbers as a subtype of `FuzzyNumber`, coordinate/support API (`lo`, `mid`, `hi`, `triangular`, `crisp`), fuzzy addition, negation, Minkowski subtraction, scalar multiplication, $0$-symmetric set $I_0$, and nullifying sets $N_{\mathrm{ull}}(\alpha)$.
- [`OrderDefs.lean`](Papers/arxiv_2504_21001/OrderDefs.lean) — natural projection $\pi : \mathbb{T} \to \mathbb{R}$ and pullback preorder $\preceq_\pi$, strict part `StrictPart`, dual relations, positive sets $P_\preceq$, reasonable ranking methods (`def:MetodoRazoavel`), arithmetic compatibility (`def:CompatibilidadeOp.Aritm.`), weak law of trichotomy (`def:LFT`), compatibility with $\pi$ (`def:CompProjNatural`), fuzzy absolute value, fuzzy distance (`def:ValorAbsolutoDifuso`), exact zero-distance/symmetry/triangle properties, open/closed fuzzy balls, and order intervals.
- [`MinMax.lean`](Papers/arxiv_2504_21001/MinMax.lean) — Zadeh `MIN` and `MAX` operators on `FuzzyNumber`, equivalence with `FuzzySet.zadehExtensionMembership`, characterization of when $\mathrm{MIN}(\alpha, \beta)$ and $\mathrm{MAX}(\alpha, \beta)$ belong to $\mathbb{T}$ (`prop:TFNcomparaveis`), Klir–Yuan partial order $\le_{KY}$, `MIN-MAX` compatibility (`def:CompatibilidadeMinMax`), and regular orders (`def:OrdemRegular`).
- [`NullifyingAndWLT.lean`](Papers/arxiv_2504_21001/NullifyingAndWLT.lean) — dichotomy for $0$-symmetric numbers (`prop:CompatibilidadeComPositivos`), restriction of arithmetic-compatible total orders to nullifying sets (`th:OrdemNosAnuladores`), minimal and maximal elements of nullifying sets (`obs:ElementosMinimaisAnuladores`, `obs:Min(-alpha)`), norm-positivity corollary (`cor:PropriedadeNormaLTP`), reciprocity across distinct nullifying sets (`prop:PropriedadeReciproca`), interval characterization of nullifying sets (`cor:AnuladoresSaoIntervalos`), determination by positive sets (`thm:Compat.Op.AritmeticaseLFTePositivos`), and complete fiberwise characterization of regular WLT orders (`thm:OrdensCompativeisSobreAsFibras` and the Introduction main theorem).
- [`ConcreteOrders.lean`](Papers/arxiv_2504_21001/ConcreteOrders.lean) — definitions and properties of the six coordinate lexicographic orders $\le_{ijk}$ (`exa:Ordensijk`), pessimistic and optimistic preorders and orders $\preceq_P, \le_P, \preceq_O, \le_O$ (`exa:OrdensPessimistaeOtimista`), total sum preorder and orders $\preceq_T, \le_T, \le'_T$ (`exa:Pre-ordemT`), upper-sum and lower-sum orders $\le^+, \le_+$ (`eq:SomaSuperior`, `eq:SomaInferior`), and Molinari's relations $\preceq^w, \preceq^W$ (`exa:OrdemMolinari`).
- [`AbsoluteValue.lean`](Papers/arxiv_2504_21001/AbsoluteValue.lean) — induced fuzzy absolute value theorem (`thm:LFTeValorAbsoluto`), WLT-based fuzzy distance positivity/triangle/self-vanishing criteria, and minimal-distance remarks.
- [`BallsAndIntervals1.lean`](Papers/arxiv_2504_21001/BallsAndIntervals1.lean) — triangular fuzzy difference equations (`lem:SolucoesEquacoesDiferencas`) and order-interval characterizations of open and closed fuzzy balls under double margin bounds (`thm:BolaseIntervalos1`).
- [`BallsAndIntervals2.lean`](Papers/arxiv_2504_21001/BallsAndIntervals2.lean) — minimal-element distance inequalities (`lem:DesigualdadeComOsMinimais`) and general interval characterizations of open and closed fuzzy balls (`thm:BolasEIntervalos2`).
- [`NaturalProjection.lean`](Papers/arxiv_2504_21001/NaturalProjection.lean) — fiberwise characterization of projection-compatible orders (`lem:CaracOrdensPreservadasPelaProjNatural`), symmetric difference of positive sets, positive sets of regular projection-compatible orders (`prop:PositivosNumaOrdemNormal`), uniqueness of $\le^+$ and $\le_+$ (`thm:UnicidadeOrdemNormalLFT`), extensions of Molinari's total preorder $\preceq^W$ (`exa:OrdemMolinari`), and invariance of the induced fuzzy absolute value (`thm:OrdensRegularesCompativeisProjNatural`).
- [`Examples.lean`](Papers/arxiv_2504_21001/Examples.lean) — impossibility results for `StrictPart` extensions of $\preceq_P$ and $\preceq_O$ (`exa:OrdensPessimistaeOtimista`), WLT failure witness for $\le'_T$ (`exa:Pre-ordemT`), proof that $\le_{231}$ induces a fuzzy absolute value and fuzzy distance without WLT (`exa:Ordem231InduzValorAbsolutoDifuso`), and comparative numerical examples of Section 6 (`exa:1`–`exa:4`).

## Formalization Notes

This document records statement discrepancies identified while formalizing *Regular orders for triangular fuzzy numbers and the Weak Law of Trichotomy* (`arXiv:2504.21001v1`, `main.tex`) by Jaime Cesar dos Santos Filho. Every item below has a formal counterexample and a repaired theorem proved in `Papers/arxiv_2504_21001/` under standard Lean axioms.

### 1. Sum-Compatibility Direction in Reasonable Ranking Methods (`def:MetodoRazoavel` (iv), `main.tex:252-253`)

- **Source statement**: Property (iv) writes that if $\alpha \preceq \beta$, then $\beta + \gamma \preceq \alpha + \gamma$.
- **Discrepancy**: Reversing the inequality under translation contradicts property (vi) ($0 \prec 1$): reflexivity and (iv) with $\alpha = 0$, $\beta = 1$, $\gamma = 1$ would yield $1 \preceq 0$ (or $1 + 1 \preceq 0 + 1$ while $0 + 1 \prec 1 + 1$ by (vi)).
- **Formalization**: `TriangularFuzzy.IsReasonableRankingMethod` (`OrderDefs.lean`) uses the standard order-preserving translation condition $\alpha \preceq \beta \implies \alpha + \gamma \preceq \beta + \gamma$, while `TriangularFuzzy.isReasonableRankingMethod_reversedSum_empty` proves that no relation satisfies disjoint-support strictness together with the literal reversed translation inequality.

### 2. Nullifying Sets of Linear Combinations (`eq:Anuladores` Property 4, `main.tex:366`)

- **Source statement**: Property 4 states $N_{\mathrm{ull}}(\alpha + t\beta) = N_{\mathrm{ull}}(\alpha) + t N_{\mathrm{ull}}(\beta)$ for $\alpha, \beta \in \mathbb{T}$ and $t \in \mathbb{R}$.
- **Discrepancy**: Only the inclusion $N_{\mathrm{ull}}(\alpha) + t N_{\mathrm{ull}}(\beta) \subseteq N_{\mathrm{ull}}(\alpha + t\beta)$ holds in general (`TriangularFuzzy.add_smul_nullifyingSet_subset`, `Triangular.lean`). Every element of $N_{\mathrm{ull}}(\alpha)$ has modal value $a$, and adding $N_{\mathrm{ull}}(\alpha) + t N_{\mathrm{ull}}(\beta)$ constrains how the support endpoints can split between the two summands. For example, taking $\alpha = (0, 0, 2)$, $\beta = (-2, 0, 0)$, and $t = 1$, we have $\alpha + \beta = (-2, 0, 2)$, so $(0, 0, 0) \in N_{\mathrm{ull}}(\alpha + \beta)$, whereas every element of $N_{\mathrm{ull}}(\alpha) + N_{\mathrm{ull}}(\beta)$ has lower endpoint at most $-2 + 0 = -2$ and therefore cannot equal $(0, 0, 0)$.
- **Formalization**: `TriangularFuzzy.add_smul_nullifyingSet_subset` proves the valid inclusion, and `TriangularFuzzy.exists_nullifyingSet_add_ne` (`Triangular.lean`) constructs the counterexample above.

### 3. Triangularity of `MIN` and `MAX` When $a = b$ (`prop:TFNcomparaveis` (ii)–(iii), `main.tex:413-415`)

- **Source statement**: Given $\alpha = (a_1, a, a_2)$ and $\beta = (b_1, b, b_2)$ with $a \le b$, the proposition splits into (i) $a_1 \le b_1$ and $a_2 \le b_2$, (ii) $a = b$ and $a_1 < b_1 < b_2 < a_2$, and (iii) "otherwise, $\mathrm{MIN}(\alpha, \beta), \mathrm{MAX}(\alpha, \beta) \notin \mathbb{T}$."
- **Discrepancy**: Whenever $a = b$, both $\mathrm{MIN}(\alpha, \beta) = (\min(a_1, b_1), a, \min(a_2, b_2))$ and $\mathrm{MAX}(\alpha, \beta) = (\max(a_1, b_1), a, \max(a_2, b_2))$ are always triangular fuzzy numbers, even when neither (i) nor (ii) holds (for example, $\alpha = (0, 1, 2)$ and $\beta = (0, 1, 1)$, or $\alpha = (1/2, 1, 2)$ and $\beta = (0, 1, 3)$). Thus literal (iii) fails whenever $a = b$.
- **Formalization**: `TriangularFuzzy.prop_TFNcomparaveis_repaired` (`MinMax.lean`) separates $a = b$ from $a < b$ and characterizes membership of $\mathrm{MIN}(\alpha, \beta)$ and $\mathrm{MAX}(\alpha, \beta)$ in $\mathbb{T}$, while `TriangularFuzzy.prop_TFNcomparaveis_literal_counterexample` exhibits concrete counterexamples to literal (iii).

### 4. Truncated Scalar-Equality Condition for Zero Fuzzy Distance (`def:ValorAbsolutoDifuso` (i), `main.tex:510` and `main.tex:973`)

- **Source statement**: Line 510 prints "$D_\preceq(\alpha, \beta) = 0$ if and only if $\alpha = \beta \in$" (omitting $\mathbb{R}$), and line 973 states $\alpha = \beta \in \mathbb{R}$.
- **Discrepancy**: Because Minkowski subtraction satisfies $\alpha - \alpha = (a_1 - a_2, 0, a_2 - a_1)$, we have $D_\preceq(\alpha, \alpha) = 0$ if and only if $a_1 = a_2$, i.e., $\alpha$ is a scalar $(t, t, t) \in \mathbb{R}$. For any non-scalar $\alpha$ (such as $(-1, 0, 1)$), $D_\preceq(\alpha, \alpha) \in I_0$ is nonzero.
- **Formalization**: `TriangularFuzzy.fuzzyDist_eq_zero_iff` (`OrderDefs.lean`) proves `fuzzyDist r α β = 0 ↔ α = β ∧ ∃ t : ℝ, α = crisp t`, and `TriangularFuzzy.fuzzyDist_self_eq_zero_iff` (`AbsoluteValue.lean`) specializes this to `fuzzyDist r α α = 0 ↔ ∃ t : ℝ, α = crisp t`.

### 5. Missing Lower Tail in Closed Balls Under Margin Regime (iii) (`thm:BolasEIntervalos2` (iii), `main.tex:1383-1388`)

- **Source statement**: For a regular WLT order with $I_0 \subseteq P_\preceq$ and $\gamma \succ 0$, $\gamma \notin I_0$, when $b - b_1 \le c - c_1$ and $b_2 - b \le c_2 - c$ with $b - b_1 > c_2 - c$ or $b_2 - b > c - c_1$, the source states
  $$\overline{\mathcal{B}}(\beta, \gamma) = [\alpha_1, \alpha_2)_\preceq \setminus (\alpha_1 + I_0),$$
  where $\alpha_1 = (b_2 - c_2, b - c, b_1 - c_1)$ and $\alpha_2 = \min(N_{\mathrm{ull}}(\beta + \gamma))$.
- **Discrepancy**: The set $[\alpha_1, \alpha_2)_\preceq \setminus (\alpha_1 + I_0)$ omits the lower portion $[\min(N_{\mathrm{ull}}(\alpha_1)), \alpha_1)_\preceq$ of the nullifying set $N_{\mathrm{ull}}(\alpha_1)$. Every $\alpha \in N_{\mathrm{ull}}(\alpha_1)$ with $\alpha \prec \alpha_1$ satisfies $\alpha \prec \beta$ and $|\alpha - \beta|_\preceq = \beta - \alpha \prec \beta - \alpha_1 = \gamma$, so $\alpha \in \overline{\mathcal{B}}(\beta, \gamma)$. Concretely, for $\beta = (0, 0, 2)$, $\gamma = (0, 1, 4)$, and $\alpha = (-1, -1, -1)$, we have $\alpha_1 = (-2, -1, 0)$, $\alpha \in N_{\mathrm{ull}}(\alpha_1)$ with $\alpha \prec \alpha_1$, and $|\alpha - \beta|_\preceq = (1, 1, 3) \prec \gamma$, so $\alpha \in \overline{\mathcal{B}}(\beta, \gamma) \setminus [\alpha_1, \alpha_2)_\preceq$.
- **Formalization**: `TriangularFuzzy.thm_BolasEIntervalos2_iii` (`BallsAndIntervals2.lean`) proves the repaired identity with left endpoint $\min(N_{\mathrm{ull}}(\alpha_1))$, and `TriangularFuzzy.thm_BolasEIntervalos2_iii_literal_counterexample` proves that $(\beta, \gamma, \alpha) = ((0, 0, 2), (0, 1, 4), (-1, -1, -1))$ refutes the printed formula for every regular WLT order with $I_0 \subseteq P_\preceq$.

### 6. Positive-Set Inclusion for the Lower-Sum Order Without WLT (Section 5, `main.tex:1587-1588`)

- **Source statement**: Lines 1587–1588 state that $P_{\le_+} \subseteq P_\preceq$ for every regular order $\preceq$ compatible with the natural projection $\pi$.
- **Discrepancy**: Without the weak law of trichotomy, a regular $\pi$-compatible total order can order elements of $\pi^{-1}(0)$ with $a_1 + a_2 > 0$ below $0$: under the lexicographic order $\le_{213}$, $\alpha = (-1, 0, 2)$ satisfies $\alpha \in P_{\le_+}$ (since $a = 0$ and $-1 + 2 = 1 > 0$) yet $\alpha <_{213} 0$ (since $a_1 = -1 < 0$). Under WLT, the inclusion holds.
- **Formalization**: `TriangularFuzzy.lowerSumOrder_posSet_not_subset_every_regular_projCompat` (`NaturalProjection.lean`) establishes the counterexample $\le_{213}$ at $(-1, 0, 2)$, while `TriangularFuzzy.positiveSet_lowerSumOrder_subset_of_isWeakTrichotomy` proves $P_{\le_+} \subseteq P_\preceq$ whenever $\preceq$ also satisfies WLT.

### 7. Antisymmetry and Total-Order Extensions of Molinari's Relations (`exa:OrdemMolinari`, `main.tex:1609-1616` and `1634-1640`)

- **Source statement**:
  1. Lines 1609–1616 state that $(a_1, a, a_2) \preceq^w (b_1, b, b_2) \iff a \le b \text{ and } a_1 + 2a + a_2 \le b_1 + 2b + b_2$ defines a partial order on $\mathbb{T}$ (where partial orders are antisymmetric per `def:OrdemTotal`, `main.tex:288-292`).
  2. Lines 1636–1640 infer from `th:OrdemNosAnuladores` that there exist exactly two extensions of $\preceq^W$ to a total order on $\mathbb{T}$, namely $\le^+$ and $\le_+$.
- **Discrepancy**:
  1. On $\mathbb{T}$, $\preceq^w$ depends only on $a$ and $a_1 + a_2$, so distinct elements in the same nullifying class (such as $(-1, 0, 1)$ and $0$) are mutually $\preceq^w$-related; hence $\preceq^w$ is a regular preorder (`molinariPartialOrder_isPreorder`) rather than an antisymmetric partial order (`molinariPartialOrder_not_isPartialOrder`).
  2. Because `th:OrdemNosAnuladores` applies to arithmetic-compatible orders, $\le^+$ and $\le_+$ are the unique *arithmetic-compatible* total-order extensions of $\preceq^W$. Without arithmetic compatibility, ordering nullifying classes by $\le^+$ on fibers $a \ge 0$ and by $\le_+$ on fibers $a < 0$ defines a third total-order extension `molinariSplitOrder` of $\preceq^W$ that also induces a fuzzy absolute value.
- **Formalization**: `ConcreteOrders.lean` proves `molinariPartialOrder_isPreorder` and `molinariPartialOrder_not_isPartialOrder`; `NaturalProjection.lean` proves the arithmetic-compatible uniqueness (`molinari_arithCompat_extensions`, `molinari_unique_arithCompat_fuzzyAbs_extension`) and constructs `molinariSplitOrder` (`molinariSplitOrder_extends_molinari`, `molinariSplitOrder_ne_upper_and_lower`, `molinariSplitOrder_inducesFuzzyAbs`).
