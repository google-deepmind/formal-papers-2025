# Diagrammatics of Information (`arXiv:2502.01983v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Title**: *Diagrammatics of information*
- **Authors**: Mee Seong Im, Clement Kam, Caden Pici
- **Version**: `arXiv:2502.01983v1` (submitted 2025-02-03)

## Scope

This formalization covers all mathematical definitions, lemmas, propositions, theorems, remarks, and
diagrammatic constructions across Sections 2--10 of `arXiv:2502.01983v1` (Sections 1 and 11 are
introductory background and future-work outlook with no numbered mathematical claims). All
declarations live in `namespace Papers.arxiv_2502_01983` and are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with no extra axioms or conjectural
hypotheses.

Two discrepancies found in `arXiv:2502.01983v1` (the characteristic-$p$ relations in Section 2 and
index typos in the general $n \times m$ joint-entropy expansion in Theorem
`thm_relating_entropy_inner_2`) are documented with explicit counterexamples and amended theorems
in `## Formalization Notes`.

## Module Overview

| Module | Paper sections | Summary of formalized content |
|:--- |:--- |:--- |
| [`Cathelineau.lean`](Papers/arxiv_2502_01983/Cathelineau.lean) | Section 2 (2.1--2.3), Section 3.1 (char $p$) | Vector spaces $J(\mathbf{k})$, $\beta(\mathbf{k})$, and $H(\mathbf{k})$; basic bracket and four-term identities; characteristic-$0$ isomorphisms $H(\mathbf{k}) \simeq_{\mathbf{k}} J(\mathbf{k})$ (`rhoEquiv`) and $\beta(\mathbf{k}) \simeq_{\mathbf{k}} J(\mathbf{k})$ (`betaEquivJ`); characteristic-$p$ counterexamples over $\mathbb{F}_2$ and $\mathbb{F}_3$, nontrivial characteristic-$p$ quotient `CathelineauJCharP` (`instNontrivialCathelineauJCharP`), and repaired derivation for all $p > 0$ (`sum_bracketCharP_eq_zero`). |
| [`Entropy.lean`](Papers/arxiv_2502_01983/Entropy.lean) | Sections 3, 4, 8 (formulas), 9 | Extended real binary entropy on `Real.binEntropy`; Lemma `lemma_entropy_basic` and Proposition `prop:4_term_relation_entropy`; diagrammatic bracket `entropyBracket` and real evaluations `evalRealJ`, `evalRealEntropy`, `evalRealBeta`; nontriviality of $J(\mathbb{R})$, $\beta(\mathbb{R})$, $H(\mathbb{R})$; telescoping Shannon entropy expansions for one, two, and $u$ random variables on canonical `InformationTheory.finiteShannonEntropy`, `InformationTheory.pmfShannonEntropyReal`, and `InformationTheory.shannonEntropyReal`; counterexample and amended statement for Theorem `thm_relating_entropy_inner_2`; conditional entropy and mutual information identities on `InformationTheory.condEntropyReal` and `InformationTheory.mutualInfo`; scaling and non-linearity identities. |
| [`Diagrammatics.lean`](Papers/arxiv_2502_01983/Diagrammatics.lean) | Sections 5, 6, 7, 8 (diagrams) | Planar binary merge trees (`MergeTree`) and invariance of `evalJ` in $J(\mathbf{k})$; Shannon entropy evaluation for $3$, $4$, and $n$ strands (`prop_strands_merging_entropy`, `prop_entropy_4_strands`, `prop_entropy_general_case_n`); local symmetry identities (`fig8_008`); boundary-wall absorption (`boundaryWallAbsorb`) reproducing the $4$-term relation (`fig5_017`, `fig5_016`, `fig5_102`); monoidal category `Diagram` of oriented additive and co-oriented multiplicative strands with the Im--Khovanov boundary-invariance proposition (`jmath_eq_of_same_boundary`); explicit joint and conditional entropy diagrams (`fig8_003`, `fig7_005`, `fig7_001`, `fig7_002`). |
| [`DeformationFirst.lean`](Papers/arxiv_2502_01983/DeformationFirst.lean) | Section 10 (first proof) | Pre-Bloch group $P_A$ (`PreBloch`) on `Ring.BlochFlat A`; dual-number tangent space $TP(\mathbf{k})$ (`TP`) on `DualNumber k`; quadratic exterior-square map $\mu$ (`muMap`) into `Wedge2 (Multiplicative k)`; explicit $\mathbf{k}$-linear isomorphism $\varphi : \beta(\mathbf{k}) \simeq_{\mathbf{k}} TP(\mathbf{k})$ (`phiTPEquiv`, Proposition `prop_5_term_dilog_to_infinitesimal_dilog`); commutative triangle $\rho \circ \varphi = D$ into $\mathbf{k} \otimes_{\mathbb{Z}} \mathbf{k}^\times$ (`rhoTensor_comp_phiTP`); non-surjectivity of $\rho$ over $\mathbb{Q}(X)$ (`rhoTensor_not_surjective_ratFunc`). |
| [`DeformationSecond.lean`](Papers/arxiv_2502_01983/DeformationSecond.lean) | Section 10 (second proof) | Five-term $\mathbb{Q}$-vector space $\beta_2(A)$ (`BetaTwo`); dual-number elements $\langle a \rangle$ (`dualAngle`) and scaling action (`dualAction`); the four dual-number lemmas (`dualAngle_div`, `one_sub_dualAngle_div`, `one_sub_dualAngle_inv`, `one_sub_dualAngle_inv_div`); tangent space $T\beta_2(\mathbf{k})$ (`TBetaTwo`); deformation of the $5$-term relation (`betaTwo_five_term_dualAngle`) to the $4$-term relation (`tBetaTwoAngle_four_term`); scalar bracket identities (`tBetaTwo_dualAction`, `tBetaTwo_mul_inv`, `tBetaTwo_neg_one_sub`); explicit isomorphism $\beta(\mathbf{k}) \simeq_{\mathbf{k}} T\beta_2(\mathbf{k})$ (`betaEquivTBetaTwo`). |

All modules are re-exported from [`../arxiv-2502.01983.lean`](Papers/arxiv_2502_01983/).

## Formalization Notes

The following notes record two discrepancies found in the compiled LaTeX source of
*Diagrammatics of information* (`arXiv:2502.01983v1`, `main.tex`), together with the formal
counterexamples and amended theorems in this repository.

### 1. Characteristic-$p$ relations in $J(\mathbf{k})$ and $\beta(\mathbf{k})$

- **Source location**: `arXiv:2502.01983v1`, `main.tex:478-482` (Section 2.1, Eq.
  `eqn_char_p_Cathelineau`), `main.tex:520-523` (Section 2.2), and `main.tex:926-937` (Section 3.1).
- **Description**: In Section 2.1, the space $J(\mathbf{k})$ is defined by symmetry, scalar
  homogeneity, and the $2$-cocycle relation, and it is then stated that over a field of
  characteristic $p \ne 0$ one has $\sum_{n=1}^p \langle 1, n \cdot 1 \rangle = 0$. Similarly, in
  Section 2.2, $\beta(\mathbf{k})$ is defined by $[1] = 0$ (together with $[0] = 0$) and the
  $4$-term relation, and it is then stated that for characteristic $p \ne 0, 2$ one has
  $\sum_{n=2}^{p-1} [n \cdot 1] = 0$. Neither identity follows from the characteristic-$0$ defining
  relations alone in positive characteristic; rather, as in Cathelineau's original construction,
  these are additional defining relations that must be adjoined in positive characteristic to form
  the characteristic-$p$ quotient $J_p(\mathbf{k})$. Once Eq. `eqn_char_p_Cathelineau` is adjoined
  in $J_p(\mathbf{k})$, every step of the derivation at `main.tex:926-937` holds for every positive
  characteristic $p > 0$ (including $p = 2$, where the adjoined relation $\langle 1, 1 \rangle_2 =
  0$ gives $\langle 1, -1 \rangle_2 = 0$).
- **Counterexamples** (`Papers/arxiv_2502_01983/Cathelineau.lean`):
  - `charP_cathelineauJ_counterexample_two`: in $J(\mathbb{F}_2)$ with only the characteristic-$0$
    relations, $\sum_{n=1}^2 \langle 1, n \cdot 1 \rangle \ne 0$ (witnessed by the
    $\mathbb{F}_2$-linear functional $\langle a, b \rangle \mapsto a b$).
  - `charP_cathelineauJ_counterexample_three`: in $J(\mathbb{F}_3)$ with only the
    characteristic-$0$ relations, $\sum_{n=1}^3 \langle 1, n \cdot 1 \rangle \ne 0$ (witnessed by the
    Witt-polynomial functional $\langle a, b \rangle \mapsto a b (a + b)$).
  - `charP_cathelineauBeta_counterexample_three`: in $\beta(\mathbb{F}_3)$ with only the
    characteristic-$0$ relations, $\sum_{n=2}^2 [n \cdot 1] = [2] \ne 0$ (witnessed by the
    $\mathbb{F}_3$-linear functional $[2] \mapsto 1$, $[0] = [1] \mapsto 0$).
- **Repaired construction and statement** (`Papers/arxiv_2502_01983/Cathelineau.lean`):
  - `CathelineauJCharP` and `bracketCharP`: the characteristic-$p$ quotient
    $J_p(\mathbf{k}) := J(\mathbf{k}) / \langle \sum_{n=1}^p \langle 1, n \cdot 1 \rangle \rangle$
    (verified nontrivial over `RatFunc K` for every field `K`, and hence over `RatFunc (ZMod p)`
    of characteristic $p$, in `instNontrivialCathelineauJCharP` and `charP_ratFunc_of_charP`).
  - `sum_bracketCharP_eq_zero`: over any field $\mathbf{k}$ of positive characteristic $p > 0$
    (including $p = 2$), $\sum_{n=1}^p \langle n \cdot 1, 1 - n \cdot 1 \rangle_p = 0$ in
    $J_p(\mathbf{k})$.

### 2. Bound-index typos in the general $n \times m$ joint-entropy formula

- **Source location**: `arXiv:2502.01983v1`, `main.tex:1143-1151` (Section 4.1, Theorem
  `thm_relating_entropy_inner_2`).
- **Description**: The displayed identity in Theorem `thm_relating_entropy_inner_2` reads
  $$H(p_X, p_Y) = \sum_{i=1}^n \sum_{k=1}^{m-1} \Big\langle \sum_{j=1}^k p_{ij}, p_{i, j+1} \Big\rangle + \sum_{k=1}^{n-1} \Big\langle \sum_{i=1}^k \sum_{j=1}^m p_{ij}, \sum_{\ell=1}^m p_{i\ell} \Big\rangle.$$
  In both sums, the second argument of the bracket references the inner summation variable
  ($j + 1$ and $i$, respectively) outside the scope of the inner sum; the intended indices are the
  outer step index $k + 1$, namely $p_{i, k+1}$ in the first sum and $\sum_{\ell=1}^m p_{k+1,\ell}$
  in the second sum.
- **Counterexample** (`Papers/arxiv_2502_01983/Entropy.lean`):
  - `joint_entropy_literal_index_counterexample`: on the $2 \times 2$ probability distribution
    $p_{11} = p_{12} = 1/6$, $p_{21} = p_{22} = 1/3$ (strictly positive entries summing to $1$),
    evaluating the second sum with index $k$ in place of $k + 1$ yields a strictly different value
    (since $\langle 1/3, 2/3 \rangle = \log 3 - \frac{2}{3}\log 2 \ne \frac{2}{3}\log 2 = \langle 1/3, 1/3 \rangle$,
    as $3^3 = 27 \ne 16 = 2^4$).
- **Amended statements** (`Papers/arxiv_2502_01983/Entropy.lean`):
  - `jointShannonEntropy_eq_sum_entropyBracket` (and `pmfShannonEntropyReal_prod_eq_sum_entropyBracket`
    on `PMF (Fin n × Fin m)`): proves the telescoping identity with the corrected indices
    $p_{i, k+1}$ and $\sum_{\ell=1}^m p_{k+1,\ell}$ for all $n, m \in \mathbb{N}$.

## Source & Attribution

- **Original work**: Mee Seong Im, Clement Kam, Caden Pici, *Diagrammatics of information*,
  `arXiv:2502.01983v1`, <https://arxiv.org/abs/2502.01983>
- **Copyright notice**: Original paper copyright (c) 2025 the author(s).
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/>
  (full legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Warranty disclaimer**: Adapted material is provided as-is without warranties (Section 5 of CC
  BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications**: Mathematical definitions, statements, diagrammatic constructions, and proofs
  from `arXiv:2502.01983v1` have been translated and formalized in Lean 4 (AI-generated
  formalization), with the two discrepancies noted in `## Formalization Notes` resolved.
- **Non-endorsement**: No endorsement of this formalization by the original authors is implied.
