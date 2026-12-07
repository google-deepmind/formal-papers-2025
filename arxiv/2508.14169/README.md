# Where Isomorphisms of Group Algebras Fail to Lift (`arXiv:2508.14169v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Leo Margolis and Taro Sakurai, *"Where isomorphisms of group algebras fail to lift"*, `arXiv:2508.14169v1` (`arXiv:2508.14169v1`, submitted 2025-08-19).

## Formalization Notes

Source: Leo Margolis and Taro Sakurai, *"Where isomorphisms of group algebras fail to lift"*, `arXiv:2508.14169v1` (`arXiv:2508.14169v1`, `mod4.tex`, submitted 2025-08-19).

All main results of `arXiv:2508.14169v1` — including Theorem A, Proposition 3.2, and Proposition 4.1 — hold as stated and are proved under standard Lean axioms. Two minor statement discrepancies in Section 2 of `mod4.tex` were identified during formalization; neither affects any downstream proof in Sections 2–4:

1. **Lemma 2.6 (`\label{lem:KummerBinomial}`, `mod4.tex`, lines 428–464)**:
   - **Printed statement**: For a prime $p$, a positive integer $n$, and $0 < i < p^n$, the $p$-adic valuation satisfies
     $$\nu\!\left(\binom{p^n}{i}\right) = (p - 1)(n - \nu(i)).$$
   - **Note**: In lines 456–461, Kummer's theorem (`\cite[p.~116]{Kummer1852}`) expresses $\nu_p\!\left(\binom{a + b}{a}\right)$ as the number of carries when adding $a$ and $b$ in base $p$, which equals $(s_p(a) + s_p(b) - s_p(a + b)) / (p - 1)$ rather than $s_p(a) + s_p(b) - s_p(a + b)$. Omitting division by $p - 1$ multiplies the right-hand side by $p - 1$. For instance, at $(p, n, i) = (3, 1, 1)$, $\nu_3\!\left(\binom{3}{1}\right) = \nu_3(3) = 1$, whereas $(3 - 1)(1 - \nu_3(1)) = 2$; more generally, the printed identity fails for every odd prime $p \ge 3$, $n \ge 1$, and $0 < i < p^n$.
   - **Formalization**: Both the concrete counterexample at $(p, n, i) = (3, 1, 1)$ (`Papers.arxiv_2508_14169.kummerBinomial_source_counterexample`) and the general odd-prime disproof (`Papers.arxiv_2508_14169.kummerBinomial_source_disproof_of_three_le`), together with the sharp identity $\nu_p\!\left(\binom{p^n}{i}\right) = n - \nu_p(i)$ (`Papers.arxiv_2508_14169.padicValNat_choose_prime_pow`), are proved in `Papers/arxiv_2508_14169/KummerAndCyclic.lean`. At $p = 2$ (the sole case invoked in Lemma 2.7, line 487), $p - 1 = 1$, so the two formulas coincide.

2. **Example 2.9 (`mod4.tex`, lines 573–603)**:
   - **Printed statement**: Let $S$ be a commutative ring with an ideal $\mathfrak{n}$ and $4S = 0$, $C_4 = \langle u \mid u^4 = 1 \rangle$, $U = u - 1 \in S C_4$, and $\Theta = \Delta(S C_4 : \mathfrak{n})$. Lines 589–590 and 599–600 list
     $$\Theta^3 = \mathfrak{n}^3 \oplus \mathfrak{n}^2 U \oplus \mathfrak{n} U^2 \oplus S U^3, \qquad \Theta^4 = \mathfrak{n}^4 \oplus \mathfrak{n}^3 U \oplus (\mathfrak{n}^2 + 2S) U^2 \oplus \mathfrak{n} U^3,$$
     along with the corresponding $S/\mathfrak{n}$-module quotients $\Theta^2/\Theta^3$ and $\Theta^3/\Theta^4$.
   - **Note**: Specializing Lemma 2.8 to $n = 2$ gives $(\mathfrak{n}^{k - i} + 2 \mathfrak{n}^{k - i - 2}) U^i$ for $i \in \{2, 3\}$. At $(k, i) = (3, 2)$ and $(k, i) = (4, 3)$, this coefficient ideal is $\mathfrak{n} + 2 \mathfrak{n}^{-1} = \mathfrak{n} + 2S$, which simplifies to $\mathfrak{n}$ only when $2 \in \mathfrak{n}$. Without $2 \in \mathfrak{n}$, take $S = \mathbb{Z}/4\mathbb{Z}$ and $\mathfrak{n} = (0)$: then $4S = 0$, yet $2 U^2 = U^4 \in \Theta^4 \subseteq \Theta^3$ has $U^2$-coordinate $2 \notin \mathfrak{n}$.
   - **Formalization**: The counterexample on $S = \mathbb{Z}/4\mathbb{Z}$, $\mathfrak{n} = (0)$ (`Papers.arxiv_2508_14169.example_c4_theta_three_disproof_without_two_mem`), the general $C_{2^n}$ decomposition and successive-quotient equivalence (`Papers.arxiv_2508_14169.relAugIdeal_pow_presentedCyclicPow_eq_sup`, `Papers.arxiv_2508_14169.relAugIdeal_stepQuot_presentedCyclicPow_equiv`), and the specialized $C_4$ decompositions and successive quotients (`relAugIdeal_pow_presentedCyclic_zero` through `five` and `relAugIdeal_stepQuot_presentedCyclic_zero_equiv` through `four_equiv`, adding $(2 : S) \in \mathfrak{n}$ where $\mathfrak{n} + 2S = \mathfrak{n}$ is used) are proved in `Papers/arxiv_2508_14169/KummerAndCyclic.lean`.

## Source & Attribution

- **Title**: *Where isomorphisms of group algebras fail to lift*
- **Author(s)**: Leo Margolis, Taro Sakurai
- **Copyright**: Copyright © 2025 Leo Margolis, Taro Sakurai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.14169 (`arXiv:2508.14169v1` / `arXiv:2508.14169v1`, submitted 2025-08-19); arXiv math.GR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, and worked examples in Sections 1–4 of `mod4.tex` (`arXiv:2508.14169v1`) are formalized in `namespace Papers.arxiv_2508_14169` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or external megatheorems. In particular:

- For integers $2 \le \ell < m < n$, the finite $2$-groups $G(n, m, \ell)$ (`GroupG`) and $H(n, m, \ell)$ (`GroupH`) of order $2^{n + m + \ell}$ are defined directly as `PresentedGroup`s from the paper's generator-and-relation presentations and proved isomorphic to explicit iterated semidirect-product models (`equivModelG`, `equivModelH`).
- Theorem A (`main_theorem_A`) is proved in both directions over arbitrary commutative rings $R$: if $R$ admits an ideal $\mathfrak{r}$ with $2 \notin \mathfrak{r}$ and $4 \in \mathfrak{r} \neq R$, then $R[G] \not\simeq_{\mathrm{alg}} R[H]$ (`main_theorem_char4_not_algEquiv`), whereas if $R$ has characteristic $2$, an explicit involutive $R$-algebra isomorphism $R[G] \simeq_{\mathrm{alg}} R[H]$ (`main_theorem_char2_algEquiv`, induced by $x \mapsto a$, $y \mapsto 1 + a + b$) is constructed directly without external axioms.
- Concrete arithmetic corollaries establish $(\mathbb{Z}/4\mathbb{Z})[G] \not\simeq (\mathbb{Z}/4\mathbb{Z})[H]$ (`not_algEquiv_zmod_four`), $(\mathbb{Z}/2^k\mathbb{Z})[G] \not\simeq (\mathbb{Z}/2^k\mathbb{Z})[H]$ for $k \ge 2$ (`not_algEquiv_zmod_two_pow`), $\mathbb{Z}[G] \not\simeq \mathbb{Z}[H]$ (`not_algEquiv_int`), and $(\mathbb{Z}/2\mathbb{Z})[G] \simeq (\mathbb{Z}/2\mathbb{Z})[H]$ (`nonempty_algEquiv_zmod_two`), together with a joint benchmark witness at $(n, m, \ell) = (4, 3, 2)$ (`benchmark_four_three_two` of order $512$).
- Proposition 4.1 (`complex_algEquiv_and_not_rat_algEquiv`) establishes $\mathbb{C}[G] \simeq_{\mathbb{C}} \mathbb{C}[H]$ (`nonempty_complex_algEquiv_groupG_groupH`) while $\mathbb{Q}[G] \not\simeq \mathbb{Q}[H]$ (`isEmpty_rat_ringEquiv_groupG_groupH`, `isEmpty_rat_algEquiv_groupG_groupH`) and $G \not\simeq H$ (`isEmpty_mulEquiv_groupG_groupH`) by computing $|\mathcal{C}(H)| - |\mathcal{C}(G)| = (n - m) 2^{m - 1} (2^{\ell - 1} - 1) > 0$.
- The paper concludes (`mod4.tex`, lines 1378–1383) with an unnumbered open question asking whether non-isomorphic finite $p$-groups can have isomorphic group algebras over every field; no theorem assumes an answer to this open question.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2508_14169.lean` | Umbrella module re-exporting all twelve leaf modules. |
| `Papers/arxiv_2508_14169/Defs.lean` | Commutator/conjugation conventions (`paperComm`, `paperConj`), `lowerCentral`, `omegaRel`, presentations `GroupG`, `GroupH`, `PresentedCyclicPow`, `PresentedCyclic`, `PresentedD16`, and semidirect models `ModelG`, `ModelH`. |
| `Papers/arxiv_2508_14169/ModelEquiv.lean` | Explicit group isomorphisms `equivModelG` and `equivModelH`, normal-form commutation identities, and `Finite` instances for `GroupG` and `GroupH`. |
| `Papers/arxiv_2508_14169/GroupStructure.lean` | Exact group orders $2^{n + m + \ell}$, `IsPGroup 2`, generator orders, centrality of squares, commutator and Frattini subgroups, minimal generating pairs, and rank $2$. |
| `Papers/arxiv_2508_14169/RelAugmentation.lean` | Augmentation and relative augmentation ideals (`augIdeal`, `relAugIdeal`), ring-to-algebra reduction, normalized isomorphism twists, and dimension subgroups `dimSubgroup`. |
| `Papers/arxiv_2508_14169/Jennings.lean` | Jennings' theorem on restricted $p$-central series, $D_{2,F}(G) = \Phi(G)$, and minimal-generator bases of $\Delta(FG)/\Delta(FG)^2$. |
| `Papers/arxiv_2508_14169/KummerAndCyclic.lean` | `\label{lem:DimensionSubgroupsAndGamma}`, prime-power binomial valuations, modulo-$4$ binomial congruences, $C_{2^n}$ relative augmentation powers, and the $C_4$ filtration example. |
| `Papers/arxiv_2508_14169/DihedralIdeals.lean` | Explicit $16$-element $S$-basis and relative augmentation power decomposition of $S[D_{16}]$ under $2 \in \mathfrak{n}$ and $4S = 0$. |
| `Papers/arxiv_2508_14169/Approximation.lean` | Step quotients $\Theta/\Theta^2$, commutator and $2$-power approximations (`\label{lem:commBA}` through `\label{lem:power}`), and cyclic/dihedral non-vanishing witnesses. |
| `Papers/arxiv_2508_14169/MainTheorem.lean` | Characteristic-$4$ obstruction, characteristic-$2$ involutive isomorphism, Theorem A, and corollaries over $\mathbb{Z}/4\mathbb{Z}$, $\mathbb{Z}/2^k\mathbb{Z}$, $\mathbb{Z}$, and $\mathbb{Z}/2\mathbb{Z}$. |
| `Papers/arxiv_2508_14169/RationalWedderburn.lean` | Conjugacy classes of cyclic subgroups (`CyclicSubgroupConjClasses`), triple-product counting, rational simple component count, and complex Wedderburn criterion for index-$2$ abelian subgroups. |
| `Papers/arxiv_2508_14169/CentralizerAndNormal.lean` | Structure of $C_\Gamma(\Gamma')$, $Z(\Gamma)$, and $\Omega_2(\Gamma : \Gamma')$, and classification of normal cyclic subgroups inside $C_\Gamma(\Gamma')$. |
| `Papers/arxiv_2508_14169/RationalComplex.lean` | Exact class difference $|\mathcal{C}(H)| - |\mathcal{C}(G)|$, $\mathbb{C}[G] \simeq_{\mathbb{C}} \mathbb{C}[H]$ vs. $\mathbb{Q}[G] \not\simeq \mathbb{Q}[H]$, and $G \not\simeq H$. |

## Building & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2508_14169'
lake exe axioms --module 'Papers.arxiv_2508_14169'
```
