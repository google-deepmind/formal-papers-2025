# Distance Signless Laplacian Spectral Radius and Tough Graphs Involving Minimum Degree (`arXiv:2504.07501v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2504.07501v2` (`lu.tex`), proved
entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero
custom axioms or megatheorems.

## Formalization Notes

Source: Xiangge Liu, Yong Lu, Caili Jia, Qiannan Zhou, and Yue Cui, *Distance signless Laplacian
spectral radius and tough graphs involving minimun degree*, `arXiv:2504.07501v2`
(`lu.tex`).

Below is a factual record of statement discrepancies encountered when formalizing the compiled
source under standard Lean axioms, together with the verified counterexamples and repaired
statements included in `Papers/arxiv_2504_07501/`.

---

### 1. Theorem 1.1 (`lu.tex`, lines 102–105; Subcase 3.1, lines 621–684)

#### Compiled statement
For a connected graph $G$ of order $n \ge \max\{11\delta, \frac{1}{2}\delta^2 + 2\delta\}$ with
minimum degree $\delta \ge 2$, Theorem 1.1 states that if
$$\eta_1(G) \le \eta_1\big(K_\delta \vee (K_{n - 2\delta} + \delta K_1)\big),$$
then $G$ is $1$-tough unless $G \cong K_\delta \vee (K_{n - 2\delta} + \delta K_1)$.

#### Source of discrepancy and counterexample
In Subcase 3.1 ($s = 1$, `lu.tex` lines 656–678), comparing
$G_2 = K_1 \vee (K_{n - \delta - 1} + K_\delta)$ with
$G^\ast = K_\delta \vee (K_{n - 2\delta} + \delta K_1)$, the scalar
$$k = \frac{-n + \frac{3}{2}\delta + 2}{2\eta_1(G^\ast) - 2n - \delta + 4}$$
satisfies $k < -\frac{1}{4}$ for $n \ge 11\delta$ and $\delta \ge 2$. Consequently, the quadratic
expression $(k + \frac{1}{2})^2 + 2k = k^2 + 3k + \frac{1}{4}$ at lines 677–678 is negative rather
than positive.

In fact, for every integer $\delta \ge 2$ and every integer
$n \ge \max\{11\delta, \frac{1}{2}\delta^2 + 2\delta\}$, the connected graph
$$G_2 = K_1 \vee (K_{n - \delta - 1} + K_\delta)$$
has order $n$, minimum degree $\delta$, and satisfies the strict inequality
$$\eta_1(G_2) < \eta_1\big(K_\delta \vee (K_{n - 2\delta} + \delta K_1)\big),$$
while failing to be $1$-tough (deleting the single vertex of $K_1$ leaves $2$ connected components,
so $|S| = 1 < 1 \cdot 2$) and not being isomorphic to $K_\delta \vee (K_{n - 2\delta} + \delta K_1)$.

- **Lean counterexamples**:
  - `Papers.arxiv_2504_07501.distSignlessLapSpectralRadius_extremalJoinClique_one_lt_minDegree`
  - `Papers.arxiv_2504_07501.counterexample_theorem_1_1` (all $\delta \ge 2$ and
    $n \ge \max\{11\delta, \frac{1}{2}\delta^2 + 2\delta\}$)
  - `Papers.arxiv_2504_07501.not_theorem_1_1_fin_22` ($\delta = 2, n = 22$ on `Fin 22`)
  in `Papers/arxiv_2504_07501/ToughnessOne.lean`.

#### Amended theorems
Cases 1, 2, and Subcase 3.2 ($s \ge 2$) of the paper's proof are sound (aside from minor display
typos in intermediate polynomial coefficients at lines 529, 544, 649, 738, and 750). This yields two
complementary adjusted formulations in `Papers/arxiv_2504_07501/ToughnessOne.lean`:

1. **2-vertex-connected graphs (`isTough_one_or_iso_of_isVertexConnected_two`)**: If $G$ is
   $2$-vertex-connected (excluding $1$-vertex cuts $s = 1$, while retaining
   $K_\delta \vee (K_{n - 2\delta} + \delta K_1)$ since $\delta \ge 2$) of order
   $n \ge \max\{11\delta, \frac{1}{2}\delta^2 + 2\delta\}$ with minimum degree $\delta \ge 2$ and
   $\eta_1(G) \le \eta_1(K_\delta \vee (K_{n - 2\delta} + \delta K_1))$, then $G$ is $1$-tough
   unless $G \cong K_\delta \vee (K_{n - 2\delta} + \delta K_1)$.
2. **Connected graphs with adjusted extremal graph (`isTough_one_or_iso_of_connected`)**: If $G$ is
   a connected graph of order $n \ge \max\{11\delta, \frac{1}{2}\delta^2 + 2\delta\}$ with minimum
   degree $\delta \ge 2$ and $\eta_1(G) \le \eta_1(K_1 \vee (K_{n - \delta - 1} + K_\delta))$, then
   $G$ is $1$-tough unless $G \cong K_1 \vee (K_{n - \delta - 1} + K_\delta)$.

---

### 2. Lemma 4.1(a) and Lemma 4.1(b) (`lu.tex`, lines 989–999) and Section 4 (`lu.tex`, lines 1005–1038)

#### Compiled statement
Lemma 4.1 (`lu.tex`, lines 989–999), cited from H. Z. Chen, J. X. Li, and S. J. Xu, *Two Variants
of Toughness of a Graph and its Eigenvalues*, Graphs and Combinatorics 41 (2025), 1–23, states for a
connected graph $G$ of order $n$, size $m$, and minimum degree $\delta$:
- **(a)** For integers $t \ge 2$ and $n \ge 2t^2 + 2t$, if $m > \binom{n - 1}{2} + t - 1$, then $G$
  is $t$-tough.
- **(b)** For integers $\frac{1}{t} \ge 1$ and $\delta \ge t + 1$ with
  $n \ge \max\big\{\frac{2t^2 + 3t + 1}{t}\delta + \frac{1}{2t} + 5,
  \frac{1}{6}\big(\frac{\delta(\delta + 4) + 1}{t} + 9\delta + 6\big)\big\}$, if
  $m > \binom{n - \delta/t - 1}{2} + \frac{(\delta + t)\delta}{t}$, then $G$ is $t$-tough.

#### Source of discrepancy and counterexamples
In Chen, Li, and Xu (2025) (as noted in the surrounding prose at `lu.tex` lines 87, 150–153, and
986), these size bounds guarantee Enomoto's toughness variant
$$\tau'(G) = \min\left\{\frac{|S|}{c(G - S) - 1} : S \subseteq V(G),\ c(G - S) \ge 2\right\} \ge t$$
rather than Chvátal's toughness $\tau(G) = \min\{\frac{|S|}{c(G - S)} : c(G - S) \ge 2\} \ge t$:

- **Counterexample to Lemma 4.1(a) for $t$-toughness**: For every integer $t \ge 2$ and
  $n \ge 2t^2 + 2t$, the connected graph $K_t \vee (K_{n - t - 1} + K_1)$ has order $n$ and
  $m = \binom{n - 1}{2} + t > \binom{n - 1}{2} + t - 1$, yet deleting $V(K_t)$ leaves $2$ components
  with $|S| = t < 2t$ (for example, $K_2 \vee (K_9 + K_1)$ at $t = 2, n = 12$ has $m = 57 > 56$ and
  is not $2$-tough).
- **Counterexample to Lemma 4.1(b) for $t$-toughness**: For every integer $k = \frac{1}{t} \ge 1$,
  $\delta \ge 2$, and $n$ in the stated range, the connected graph
  $K_\delta \vee (K_{n - (k + 1)\delta} + (k\delta)K_1)$ has order $n$, minimum degree $\delta$, and
  $m = \binom{n - k\delta}{2} + k\delta^2 > \binom{n - k\delta - 1}{2} + \delta(k\delta + 1)$, yet
  deleting $V(K_\delta)$ leaves $1 + k\delta$ components with
  $|S| = \delta < \frac{1}{k}(1 + k\delta)$ (for example, $K_2 \vee (K_{18} + 2K_1)$ at
  $t = 1, \delta = 2, n = 22$ has $m = 194 > 177$ and is not $1$-tough).

- **Lean counterexamples**:
  - `Papers.arxiv_2504_07501.counterexample_lemma_4_1_a` and
    `Papers.arxiv_2504_07501.not_lemma_4_1_a_isTough_witness`
  - `Papers.arxiv_2504_07501.counterexample_lemma_4_1_b` and
    `Papers.arxiv_2504_07501.not_lemma_4_1_b_isTough_witness`
  in `Papers/arxiv_2504_07501/ErrataCounterexamples.lean`.

#### Amended Lemma 4.1 and unconditional validity of Theorem 1.3
- **Amended Lemma 4.1(a),(b)**: Replacing $t$-toughness (`IsTough G t`) in the conclusion of Lemma
  4.1(a),(b) with Enomoto's condition $\tau'(G) \ge t$ (`HasTauPrimeGe G t`) makes both parts hold
  at exact source generality (`hasTauPrimeGe_of_card_edgeFinset_gt_choose` and
  `hasTauPrimeGe_of_card_edgeFinset_gt_minDegree` in
  `Papers/arxiv_2504_07501/ErrataCounterexamples.lean`).
- **Theorem 1.3(a) and Theorem 1.3(b) remain true as stated for $t$-toughness**: Although the proofs
  in Section 4 (`lu.tex`, lines 1005–1038) invoke Lemma 4.1(a),(b), both Theorem 1.3(a) and Theorem
  1.3(b) hold unconditionally as stated for Chvátal's $t$-toughness (`IsTough G t`). On the boundary
  extremal clique joins where the edge count exceeds the Lemma 4.1 bound, the graph is not
  transmission-regular and the Perron–Frobenius spectral radius of its equitable quotient matrix
  strictly exceeds the Wiener lower bound $\frac{4W}{n}$, remaining strictly above the spectral
  thresholds of Theorem 1.3(a) and Theorem 1.3(b) (`isTough_of_distSignlessLapSpectralRadius_lt_order`
  and `isTough_of_distSignlessLapSpectralRadius_lt_minDegree` in
  `Papers/arxiv_2504_07501/ToughnessOrder.lean`).

---

### 3. Formalization Note on Lemma 2.5 (`lu.tex`, lines 233–238 and line 614)

Lemma 2.5 (`lu.tex`, line 234) includes the gap hypothesis $n_1 - n_2 \ge 2p$ (and both Lemma 2.4 at
line 213 and Lemma 2.5 at line 234 list an unused positive integer parameter $q$). When Lemma 2.5 is
applied in Case 3 (`lu.tex`, line 614), the component sizes
$n_1 \ge n_2 \ge \cdots \ge n_{s + 1} \ge \delta - s + 1$ need not satisfy
$n_1 - n_2 \ge 2(\delta - s + 1)$. Lemma 2.5 in fact holds unconditionally for all
$n_1 \ge n_2 \ge \cdots \ge n_c \ge p \ge 1$ without assuming $n_1 - n_2 \ge 2p$; this general form
is formalized and proved via 1-step clique-shift monotonicity in
`Papers.arxiv_2504_07501.distSignlessLapSpectralRadius_extremalJoinClique_le_joinCliqueUnion`
(`Papers/arxiv_2504_07501/CliqueJoinShift.lean`).

## Source & Attribution

- **Title**: *Distance signless Laplacian spectral radius and tough graphs involving minimun degree*
- **Author(s)**: Xiangge Liu, Yong Lu, Caili Jia, Qiannan Zhou, Yue Cui
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/2504.07501 (`arXiv:2504.07501v2`); arXiv math.CO (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every compiled definition, lemma, and theorem of `arXiv:2504.07501v2` (`lu.tex`, lines 1–1174) is
formalized inside `namespace Papers.arxiv_2504_07501` on canonical `SimpleGraph`,
`SimpleGraph.distSignlessLapSpectralRadius`, `SimpleGraph.wienerIndex`,
`SimpleGraph.componentsCard`, `SimpleGraph.joinCliqueUnion`, `SimpleGraph.extremalJoinClique`, and
`Matrix.IsEquitablePartition` carriers under standard Lean axioms:

- **Unconditionally verified as stated**:
  - **Lemmas 2.1, 2.2, 2.3, and 3.1** (`SpectralLemmas.lean`): strict increase of the distance
    signless Laplacian spectral radius $\eta_1(G)$ under connected edge deletion and spanning
    subgraphs; preservation of the largest eigenvalue $\rho(R(M)) = \rho(M)$ for equitable quotient
    matrices of nonnegative matrices; Xing–Zhou–Li Wiener lower bound $\eta_1(G) \ge \frac{4W(G)}{n}$
    with equality iff $G$ is transmission-regular; and Aouchiche–Hansen complete-graph lower bound
    $\eta_1(G) \ge 2n - 2$ with equality iff $G \cong K_n$.
  - **Lemmas 2.4 and 2.5** (`CliqueJoinShift.lean`): extremal clique-join spectral minimization and
    isomorphism equality characterization for $K_s \vee (K_{n_1} + \cdots + K_{n_c})$, proved for all
    $n_1 \ge n_2 \ge \cdots \ge n_c \ge p \ge 1$ (dropping the superfluous $n_1 - n_2 \ge 2p$
    hypothesis of Lemma 2.5), together with explicit $3 \times 3$ and $2 \times 2$ equitable
    quotient characteristic polynomials.
  - **Theorem 1.2** (`ToughnessReciprocal.lean`): for any integer $k = \frac{1}{t} \ge 1$ and any
    connected graph $G$ of order $n \ge \frac{2}{t^2} + \frac{3}{t} + 3t + 4$, if
    $\eta_1(G) \le \eta_1(K_1 \vee (K_{n - 1/t - 1} + \frac{1}{t}K_1))$, then $G$ is $t$-tough
    unless $G \cong K_1 \vee (K_{n - 1/t - 1} + \frac{1}{t}K_1)$.
  - **Theorem 1.3(a) and Theorem 1.3(b)** (`ToughnessOrder.lean`): both explicit order-based upper
    bounds on $\eta_1(G)$ guarantee Chvátal's $t$-toughness (`IsTough G t`) unconditionally as
    stated.
- **Statement discrepancies with counterexamples and adjusted formulations** (detailed in `## Formalization Notes`):
  - **Theorem 1.1** (`ToughnessOne.lean`): for every $\delta \ge 2$ and
    $n \ge \max\{11\delta, \frac{1}{2}\delta^2 + 2\delta\}$, the connected graph
    $K_1 \vee (K_{n - \delta - 1} + K_\delta)$ has minimum degree $\delta$, satisfies
    $\eta_1(K_1 \vee (K_{n - \delta - 1} + K_\delta)) < \eta_1(K_\delta \vee (K_{n - 2\delta} + \delta K_1))$,
    is not $1$-tough, and is not isomorphic to $K_\delta \vee (K_{n - 2\delta} + \delta K_1)$. Both
    adjusted formulations — assuming $2$-vertex-connectivity (`isTough_one_or_iso_of_isVertexConnected_two`)
    or replacing the threshold and unique exception with $K_1 \vee (K_{n - \delta - 1} + K_\delta)$
    on general connected graphs (`isTough_one_or_iso_of_connected`) — are proved.
  - **Lemma 4.1(a),(b)** (`ErrataCounterexamples.lean`): the cited edge-count bounds establish
    Enomoto's toughness variant $\tau'(G) \ge t$ (`HasTauPrimeGe G t`) rather than $t$-toughness
    (`IsTough G t`); general counterexample families for $t$-toughness and sharp $\tau'(G) \ge t$
    proofs are both formalized, while Theorem 1.3(a),(b) in `ToughnessOrder.lean` are proved directly
    for true $t$-toughness via equitable quotient characteristic polynomials on the boundary cases.

## Module Map

- `Papers/arxiv_2504_07501.lean`: top-level umbrella re-exporting all modules of the formalization.
- `Papers/arxiv_2504_07501/Defs.lean`: `IsTough`, `HasTauPrimeGe`, `IsTransmissionRegular`, distance
  monotonicity, $2$-connectivity cut bounds, and clique-join distance/component identities.
- `Papers/arxiv_2504_07501/SpectralLemmas.lean`: Lemmas 2.1, 2.2, 2.3, and 3.1, separated-partition
  spanning-supergraph bounds, and symmetric equitable quotient root bounds.
- `Papers/arxiv_2504_07501/CliqueJoinShift.lean`: 1-step clique-shift strict spectral inequality,
  Lemmas 2.4 and 2.5, and $3 \times 3$ / $2 \times 2$ equitable quotient characteristic polynomials.
- `Papers/arxiv_2504_07501/ErrataCounterexamples.lean`: counterexample families refuting Lemma
  4.1(a),(b) for $t$-toughness and sharp amended theorems for Enomoto's $\tau'(G) \ge t$.
- `Papers/arxiv_2504_07501/ToughnessOne.lean`: all-parameter counterexample to Theorem 1.1 as stated
  and both sharp amended theorems (`2`-connected and general connected).
- `Papers/arxiv_2504_07501/ToughnessReciprocal.lean`: Theorem 1.2 and intended-domain witnesses.
- `Papers/arxiv_2504_07501/ToughnessOrder.lean`: unconditional proofs of Theorem 1.3(a) and Theorem
  1.3(b) for $t$-toughness, Section 4 $\tau'$-corollaries, and intended-domain witnesses.
- `## Formalization Notes`: detailed mathematical documentation of compiled-source
  statement discrepancies, counterexamples, and repairs.
