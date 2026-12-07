# The Countable Condensation on Linear Orders

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Jennifer Brown and Ricardo Suárez**, *"The countable condensation on linear orders"*, `arXiv:2509.14614v1` (18 September 2025).

## Source & Attribution

- **Title**: *The countable condensation on linear orders*
- **Authors**: Jennifer Brown and Ricardo Suárez
- **Copyright**: Copyright © 2025 Jennifer Brown and Ricardo Suárez, retained under CC BY 4.0.
- **Source**: https://arxiv.org/abs/2509.14614 (`arXiv:2509.14614v1`, MSC 2020: `06A05`, `06A11`, `03E05`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided under `CC BY 4.0` without warranties of any kind (see Section 5 of the `CC BY 4.0` legal code at https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv-2509.14614/` (together with `Papers/arxiv-2509.14614.lean` and `README.md`) are an AI-generated formalization adapted from `arXiv:2509.14614v1`, translating the paper's definitions, statements, and proofs into machine-checked Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Mathematical Scope & Verification

Every compiled definition, lemma, proposition, corollary, and theorem of `arXiv:2509.14614v1` (Sections 1–5; Section 6 consists solely of open questions for future work) is formalized inside `namespace Papers.arxiv_2509_14614` and proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external `megatheorem` axioms, and zero unproven conditional hypotheses.

For a linear order $L$, the *countable condensation* $\sim_\omega$ identifies $x, y \in L$ whenever the closed interval $[\{x, y\}]$ between them has cardinality at most $\aleph_0$. Because equivalence classes of $\sim_\omega$ are order-convex intervals, the quotient $L / {\sim_\omega}$ carries a canonical linear order. Following the standard convention for linear orders in the source paper, statements asserting $L / {\sim_\omega} \simeq_o 1$ for suborders of $U$ (or products $L_1 \cdot_\omega L_2 \simeq_o 1$) make nonemptiness (`[Nonempty L]`) explicit in Lean alongside companion `Subsingleton` characterizations valid for possibly empty linear orders.

### Headline Results

1. **Universality of the $\omega_1$-lengthened rational line $U$** (`Papers.arxiv_2509_14614.OmegaOneRationalLine`, `Papers.arxiv_2509_14614.nonempty_countableCondensation_orderIso_punit_iff_orderEmbedding`):
   Constructing $U$ by inserting a copy of $\mathbb{Q}$ between consecutive spine points across $\omega_1^* + \omega_1$, a nonempty linear order $L$ satisfies $L / {\sim_\omega} \simeq_o 1$ if and only if $L$ order-embeds into $U$.
2. **Five-way characterization of right identities for $\cdot_\omega$** (`Papers.arxiv_2509_14614.rightIdentity_countableCondensation_tfae`):
   Under the lexicographic product modulo the countable condensation $M \cdot_\omega L := \mathrm{ot}((ML) / {\sim_\omega})$, the following are equivalent for any linear order $L$:
   - $(ML) / {\sim_\omega} \simeq_o M$ for every linear order $M$;
   - $L / {\sim_\omega} \simeq_o 1$ and ($\mathrm{cf}(L) = \aleph_1$ or $\mathrm{cf}^*(L) = \aleph_1$);
   - $L / {\sim_\omega} \simeq_o 1$ and ($L$ has no countable tail or $L$ has no countable head);
   - $L$ embeds into $U$ and admits a strictly monotone (increasing or decreasing) sequence of length $\omega_1$;
   - $L$ embeds into $U$ and is uncountable.
3. **Left-regular band of right identities and semigroup of suborders of $U$** (`Papers.arxiv_2509_14614.isLeftRegularBand_rightIdentities`, `Papers.arxiv_2509_14614.instInfiniteRightIdentities`, `Papers.arxiv_2509_14614.NonemptySubordersOfU.instSemigroup`, `Papers.arxiv_2509_14614.SubordersOfU.instSemigroup`):
   The set $\mathcal{S}$ of order types of right identities for $\cdot_\omega$ is an infinite non-commutative left-regular band ($x^2 = x$ and $x y x = x y$), while the set $\mathcal{X}$ of order types of suborders of $U$ forms a non-idempotent semigroup under $\cdot_\omega$ with $L_1 \cdot_\omega L_2 = L_1$ when $L_2$ is uncountable and $L_1 \cdot_\omega L_2 = 1$ when both are nonempty and $L_2$ is countable.

## Section-to-Module Mapping

| Paper Section | Lean Module | Contents |
| :--- | :--- | :--- |
| General foundations | `PaperLib.Order.Condensation.{Basic,OrderType,Product}`, `PaperLib.GroupTheory.Semigroup.Regular` | Order-convex condensations (`Order.Condensation`), quotient chains, $\kappa$-interval and countable condensations (`Order.CountableCondensation`), Hausdorff well-ordered cofinal/coinitial sequences, tails and heads (`Order.IsTail`, `Order.IsHead`), isomorphism types of linear orders (`Order.LinearOrderType`), condensed multiplication `Order.LinearOrderType.ccMul`, and left-regular bands (`Semigroup.IsLeftRegularBand`). |
| §2 Preliminaries, §3.1–3.2 Ordinals & Cantor, §4.1 $\omega_1$ Absorption | `Papers.arxiv_2509_14614.Preliminaries` | 1:1 recalls of general/countable condensations, monotonicity of $\alpha \mapsto \mathrm{ot}(\alpha / {\sim_\omega})$ on ordinals (`countableCondensationType_le_of_lt`), $\omega_1 / {\sim_\omega} \simeq_o 1$, $\lvert \alpha / {\sim_\omega} \rvert \ge 2$ for $\alpha > \omega_1$, $(\omega_1 + 1) / {\sim_\omega} \simeq_o 2$, $\omega_2 / {\sim_\omega} \simeq_o \omega_2$, Cantor's embedding into $\mathbb{Q}$, and right absorption $(M \omega_1) / {\sim_\omega} \simeq_o M$ and $(M \omega_1^*) / {\sim_\omega} \simeq_o M$. |
| §3 The $\omega_1$-lengthened rational line $U$ | `Papers.arxiv_2509_14614.RationalLongLine` | Construction of $U$ (`OmegaOneRationalLine`), spine and gap embeddings (`uPos`, `uNeg`, `qPos`, `qNeg`, `qMid`), five-way decomposition (`cases_on`, `univ_eq_union`), gap intervals, and ray unions. |
| §3 Self-duality, condensation & partitions for $U$ | `Papers.arxiv_2509_14614.RationalLongLineCondensation` | Self-duality $U^* \simeq_o U$ (`dualOrderIso`), cardinality `#U = ℵ₁`, $U / {\sim_\omega} \simeq_o 1$, condensation of suborders of $U$, and half-open interval-partition embeddings into $[u_0, \infty)$ and $(-\infty, -u_0]$. |
| §3 Sequence/cofinality bounds & §4.2 Tails & heads | `Papers.arxiv_2509_14614.CondensesToOne` | Bounds on monotone sequences, $\mathrm{cf}(L), \mathrm{cf}^*(L) \le \aleph_1$, $\lvert L \rvert \le \aleph_1$, uncountable cofinality dichotomy, and countable tail/head criteria for $\mathrm{cf}(L) = \aleph_1$ and $\mathrm{cf}^*(L) = \aleph_1$. |
| §3 Dedekind-cut cofinal/coinitial extensions | `Papers.arxiv_2509_14614.CofinalExtensions` | Dedekind-cut supremum extensions realizing $L' = \bigcup_{\alpha < \omega_1} [y_\alpha, y_{\alpha+1})$ (`exists_extension_iUnion_Ico_of_cof_eq_aleph_one`) and reverse half-open interval decompositions (`exists_extension_iUnion_Ioc_of_cof_dual_eq_aleph_one`). |
| §3 Universality theorem & §4 Right-identity TFAE | `Papers.arxiv_2509_14614.UniversalSet` | Embeddings of bounded-below $\mathrm{cf} = \aleph_1$ and bounded-above $\mathrm{cf}^* = \aleph_1$ linear orders into $U$ (with unconditional non-degenerate witnesses), the universality theorem $L / {\sim_\omega} \simeq_o 1 \iff L \preceq U$ (`nonempty_countableCondensation_orderIso_punit_iff_orderEmbedding`), and the 5-way `List.TFAE` for right identities (`rightIdentity_countableCondensation_tfae`). |
| §4.1 Right identities & §5 Left-regular band and semigroup | `Papers.arxiv_2509_14614.RightIdentities` | Right-identity characterization (`IsRightIdentityCC`), infinite non-commutative left-regular band `RightIdentities` (`isLeftRegularBand_rightIdentities`), countable right-factor absorption to $1$, non-idempotent semigroups `NonemptySubordersOfU` and `SubordersOfU`, and full multiplication-table laws. |
| Umbrella export | `Papers.arxiv_2509_14614` | Top-level module re-exporting all modules of the formalization. |
