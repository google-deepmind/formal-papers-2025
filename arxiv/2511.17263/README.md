# A Super-Multiplicative Inequality for Finite Unlabeled Arbitrary and $T_0$ Topologies (`arXiv:2511.17263v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of `arXiv:2511.17263v1`, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

**Paper:** Ibtsam A. R. Alroily and Brahim Chaourar, *"A super-multiplicative inequality for the number of finite unlabeled arbitrary and $T_0$ topologies"*, `arXiv:2511.17263v1` (`Axioms_TmnInequality.tex`).

All main results of `arXiv:2511.17263v1` (Theorem 2.12, Theorem 3.2, and Corollaries 3.3–3.6) hold unconditionally as stated. Below we record one proof-step and terminology clarification in Section 3, accompanied by compiling Lean 4 counterexamples on finite $T_0$ topologies and the exact bridging lemma used in the formal proof of Theorem 3.2.

---

### 1. Ambient Open-Set Equivalence in Lemma 3.1 and Left-Ground Uniqueness in Theorem 3.2

* **Source location:** `Axioms_TmnInequality.tex` (`arXiv:2511.17263v1`), Lemma 3.1 (`\label{subtopoIsomorphism}`, lines 187–198) and the proof of Theorem 3.2 (`\label{WsumInjective}`, lines 206–209).
* **Statement and proof discrepancy:**
  1. Lemma 3.1 assumes that $\tau_1, \tau_2$ are homeomorphic finite topologies and $X_1 \in \tau_1$, $X_2 \in \tau_2$ are "two homeomorphic open sets," concluding in part (iii) that the shift topologies $\tau_1 - X_1$ and $\tau_2 - X_2$ are homeomorphic. In lines 194–195 of the proof, an arbitrary homeomorphism $\varphi$ from $\tau_1$ to $\tau_2$ is fixed and restricted to $X_1$ with the justification *"Since $X_1$ and $X_2$ are homeomorphic, i.e., they have the same cardinality, $\varphi_{X_1}$ is bijective from $X_1$ to $X_2$."*
  2. If "homeomorphic open sets" were read intrinsically (that the subspace topologies $\tau_1 \cap X_1$ and $\tau_2 \cap X_2$ are homeomorphic, or that $|X_1| = |X_2|$), part (iii) of Lemma 3.1 would not hold: on the three-point ground set $E = \{0, 1, 2\}$, the finite $T_0$ topology
     $$\tau = \{\emptyset, \{0\}, \{1\}, \{0, 1\}, \{0, 2\}, \{0, 1, 2\}\}$$
     has singleton open sets $X_1 = \{0\}$ and $X_2 = \{1\}$ with homeomorphic subspace topologies $\tau \cap X_1 \cong \tau \cap X_2$ and $|X_1| = |X_2| = 1$, yet $\tau - \{0\} = \{\emptyset, \{1\}, \{2\}, \{1, 2\}\}$ (discrete topology on $\{1, 2\}$, four open sets) is not homeomorphic to $\tau - \{1\} = \{\emptyset, \{0\}, \{0, 2\}\}$ (Sierpiński topology on $\{0, 2\}$, three open sets). Even when there exists an ambient homeomorphism mapping $X_1$ onto $X_2$ (Definition 2.2, line 79), an *arbitrary* homeomorphism $\varphi : \tau_1 \to \tau_2$ need not satisfy $\varphi(X_1) = X_2$ (for example, the transposition of $\{0, 1\}$ on the two-point discrete $T_0$ topology with $X_1 = X_2 = \{0\}$), so the proof must restrict a witnessing homeomorphism $\varphi$ satisfying $\varphi(X_1) = X_2$.
  3. In the proof of Theorem 3.2 (`\label{WsumInjective}`, lines 206–209), Lemma 3.1(i) and (iii) are invoked on $E_{n1} \in \tau_1 = \tau_{n1} \oplus_w \tau_{m1}$ and $F_{n1} \in \tau_2 = \tau_{n2} \oplus_w \tau_{m2}$ knowing initially only that $\tau_1 \cong \tau_2$ and $|E_{n1}| = |F_{n1}| = n$. This step requires verifying that every homeomorphism $\psi : \tau_1 \to \tau_2$ maps $E_{n1}$ onto $F_{n1}$.
* **Lean counterexamples (satisfying all standing assumptions):**
  * `Papers.arxiv_2511_17263.exists_subspace_homeomorphic_opens_not_homeomorphic_shiftTopology` (`Papers/arxiv_2511_17263/FactorCancellation.lean`): exhibits the three-point $T_0$ topology $\tau$ above with $X_1, X_2 \in \tau$, $|X_1| = |X_2|$, $\tau \cong \tau$, and $\tau \cap X_1 \cong \tau \cap X_2$, for which $\tau - X_1$ and $\tau - X_2$ are not homeomorphic.
  * `Papers.arxiv_2511_17263.exists_homeomorph_imageSub_ne_of_areHomeomorphicOpens` (`Papers/arxiv_2511_17263/FactorCancellation.lean`): exhibits a two-point $T_0$ topology $\tau$, open sets $X_1, X_2 \in \tau$ related by an ambient homeomorphism (`Papers.arxiv_2511_17263.AreHomeomorphicOpens`), and a self-homeomorphism $\varphi$ of $\tau$ with $\varphi(X_1) \neq X_2$.
* **Resolution and repaired proof chain:**
  * Modeling Definition 2.2 (`\label{TopoIso}`, line 79) faithfully via `Papers.arxiv_2511_17263.AreHomeomorphicOpens` (existence of a homeomorphism $\varphi$ from $\tau_1$ to $\tau_2$ with $\varphi(X_1) = X_2$), all three parts of Lemma 3.1 hold without additional hypotheses (`AreHomeomorphicOpens.interTopology`, `AreHomeomorphicTopologies.coTopology`, and `AreHomeomorphicOpens.shiftTopology` in `Papers/arxiv_2511_17263/FactorCancellation.lean`).
  * For Theorem 3.2, every open set $U \in \tau_1 \oplus_w \tau_2$ on disjoint finite ground sets $E_1, E_2$ satisfies either $U \subseteq E_1$ (so $|U| \le |E_1|$ with equality iff $U = E_1$) or $U = O_2 \cup E_1$ with $O_2 \subseteq E_2$ (so $|U| = |O_2| + |E_1| \ge |E_1|$ with equality iff $O_2 = \emptyset$, i.e., $U = E_1$). Thus $E_1$ is the unique open set of cardinality $|E_1|$ in $\tau_1 \oplus_w \tau_2$ (`eq_left_ground_of_mem_wSum_ncard`), forcing every homeomorphism between $\tau_{n1} \oplus_w \tau_{m1}$ and $\tau_{n2} \oplus_w \tau_{m2}$ to map $E_{n1}$ onto $F_{n1}$ (`imageSub_left_ground_of_isTopologyHomeomorph_wSum`, `areHomeomorphicOpens_left_ground_of_wSum`) and yielding Theorem 3.2 unconditionally (`wSumUnlabeled_injective` in `Papers/arxiv_2511_17263/Supermultiplicative.lean`).

## Source & Attribution

* **Title:** *A super-multiplicative inequality for the number of finite unlabeled arbitrary and $T_0$ topologies*
* **Authors:** Ibtsam A. R. Alroily and Brahim Chaourar
* **Copyright:** Copyright © 2025 Ibtsam A. R. Alroily and Brahim Chaourar (retained under the Creative Commons license below)
* **Source:** https://arxiv.org/abs/2511.17263 (`arXiv:2511.17263v1`, submitted 2025-11-21; staged LaTeX file `Axioms_TmnInequality.tex`)
* **Source Paper License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical deed https://creativecommons.org/licenses/by/4.0/, full legal code https://creativecommons.org/licenses/by/4.0/legalcode
* **Disclaimer of Warranties:** As set forth in Section 5 of `CC BY 4.0` (https://creativecommons.org/licenses/by/4.0/legalcode), the original work is provided "as-is" and "as-available", without representations or warranties of any kind.
* **Modifications / Adaptation Notice:** The Lean 4 modules (`Papers/arxiv_2511_17263.lean` and `Papers/arxiv_2511_17263/*.lean`) together with `README.md` constitute an AI-generated formalization adapted from `arXiv:2511.17263v1`, translating the paper's mathematical definitions, statements, and proofs into machine-checked Lean 4 over `Mathlib`. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope & Overview

Let $T(n)$ and $f(n)$ denote the numbers of labeled topologies and unlabeled topologies (homeomorphism classes) on $n$ points, and let $T_0(n)$ and $f_0(n)$ denote the corresponding counts of $T_0$ (Kolmogorov) topologies. While the disjoint-union direct sum $\tau_1 \oplus \tau_2$ suffices to prove $T(n + m) \ge T(n) T(m)$ in the labeled setting, its commutativity ($\tau_1 \oplus \tau_2 = \tau_2 \oplus \tau_1$) prevents recovering ordered pairs of unlabeled topologies when $n = m$.

Alroily and Chaourar introduce the non-commutative **$w$-sum** (ordinal sum of topologies) on disjoint finite ground sets $E_1, E_2$:
$$\tau_1 \oplus_w \tau_2 = \tau_1 \cup (\tau_2 + E_1), \qquad \tau_2 + E_1 = \{ O \cup E_1 \mid O \in \tau_2 \}.$$
Every open set of $\tau_1 \oplus_w \tau_2$ either lies inside $E_1$ or contains $E_1$ as a subset, so:
1. $\tau_1 \oplus_w \tau_2$ is a topology on $E_1 \cup E_2$ of ground-set size $|E_1| + |E_2|$, and is $T_0$ if and only if both $\tau_1$ and $\tau_2$ are $T_0$;
2. both factors are recovered via the intersection topology $(\tau_1 \oplus_w \tau_2) \cap E_1 = \tau_1$ and shift topology $(\tau_1 \oplus_w \tau_2) - E_1 = \tau_2$;
3. $E_1$ is the unique open set of cardinality $|E_1|$ in $\tau_1 \oplus_w \tau_2$, so any homeomorphism between two $w$-sums with $|E_{11}| = |E_{12}| = n$ maps $E_{11}$ onto $E_{12}$ and induces homeomorphisms between the respective factors;
4. consequently, the induced operation $\varphi : \mathcal{T}(n) \times \mathcal{T}(m) \to \mathcal{T}(n + m)$ on homeomorphism classes is well-defined and injective (and restricts to an injection on $T_0$ homeomorphism classes), yielding the super-multiplicative inequalities
   $$f(n + m) \ge f(n) f(m), \quad T(n + m) \ge T(n) T(m), \quad f_0(n + m) \ge f_0(n) f_0(m), \quad T_0(n + m) \ge T_0(n) T_0(m)$$
   for all $n, m \in \mathbb{N}$, together with the recursive maximum-product bounds over $1 \le i \le n + m - 1$ for $n + m \ge 2$ and, via the bijection between finite $T_0$ topologies and finite posets, the analogous super-multiplicative inequalities for labeled and non-isomorphic posets.

All declarations live in `namespace Papers.arxiv_2511_17263`. The enumeration carriers $T(n), f(n), T_0(n), f_0(n)$ and $\mathcal{T}(n)$ are defined directly on canonical `Mathlib` types (`TopologicalSpace (Fin n)`, `{t : TopologicalSpace (Fin n) // @T0Space (Fin n) t}`, `PartialOrder (Fin n)`, and their quotients by `Homeomorph` and `OrderIso`), bridged bijectively to ground-set topologies `IsFiniteTopologyOn E τ` and `IsT0TopologyOn E τ`, and verified against exact small-$n$ OEIS values ($T(2) = 4$, $f(2) = 3$, $T_0(2) = 3$, $f_0(2) = 2$) and the exponential growth bounds $f(2k) \ge 3^k$ and $f_0(2k) \ge 2^k$.

## Section-to-Module Mapping

All Lean identifiers below are in `namespace Papers.arxiv_2511_17263`.

| Paper Section & Labels (`Axioms_TmnInequality.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| **Section 2, Defs. 2.1–2.2, Prop. 2.3** | `Papers/arxiv_2511_17263/Defs.lean` | `IsFiniteTopologyOn`, `groundTopologySize`, `finiteTopologyOnEquiv`, `IsTopologyHomeomorph`, `AreHomeomorphicOpens`, `AreHomeomorphicTopologies`, `topologyHomeomorphEquiv`, `areHomeomorphicTopologies_iff_nonempty_homeomorph`, `AreHomeomorphicOpens.ncard_eq` |
| **Section 1 (line 58) & Section 2, Defs. 2.4–2.5, 2.7, Lemmas 2.6 & 2.8** (direct sum, $\mathcal{T}(n)$, co-topology) | `Papers/arxiv_2511_17263/Operations.lean` | `UnlabeledTopology`, `UnlabeledT0Topology`, `labeledTopologyCount`, `unlabeledTopologyCount`, `labeledT0TopologyCount`, `unlabeledT0TopologyCount`, `directSumTopology`, `directSumTopology_comm`, `interTopology`, `shiftTopology`, `invShiftTopology`, `coTopology`, `shiftTopology_eq_coTopology_interTopology_coTopology`, `IsT0TopologyOn`, `isT0TopologyOn_iff_t0Space` |
| **Section 2, Def. 2.9, Prop. 2.10, Lemma 2.11, Thm. 2.12** | `Papers/arxiv_2511_17263/WSum.lean` | `wSum`, `exists_wSum_ne_comm`, `interTopology_wSum_eq_left`, `shiftTopology_wSum_eq_right`, `wSum_inter_and_shift_eq`, `IsFiniteTopologyOn.wSum`, `IsFiniteTopologyOn.wSum_and_size`, `isT0TopologyOn_wSum_iff`, `IsT0TopologyOn.wSum` |
| **Section 3, Lemma 3.1 & factor uniqueness** | `Papers/arxiv_2511_17263/FactorCancellation.lean` | `AreHomeomorphicOpens.interTopology`, `AreHomeomorphicTopologies.coTopology`, `AreHomeomorphicOpens.shiftTopology`, `eq_left_ground_of_mem_wSum_ncard`, `areHomeomorphicOpens_left_ground_of_wSum`, `areHomeomorphicTopologies_factors_of_wSum`, `AreHomeomorphicTopologies.wSum` |
| **Section 1 (lines 54–56) & Section 3, Thm. 3.2, Cors. 3.3–3.6** | `Papers/arxiv_2511_17263/Supermultiplicative.lean` | `wSumLabeled`, `wSumLabeled_injective`, `wSumUnlabeled`, `wSumUnlabeled_injective`, `wSumUnlabeledT0_injective`, `unlabeledTopologyCount_mul_le`, `max_unlabeledTopologyCount_mul_le`, `max_unlabeledTopologyCount_split_le`, `labeledTopologyCount_mul_le`, `max_labeledTopologyCount_mul_le`, `unlabeledT0TopologyCount_mul_le`, `max_unlabeledT0TopologyCount_mul_le`, `labeledT0TopologyCount_mul_le`, `max_labeledT0TopologyCount_mul_le` |
| **Section 1 (line 53) & Section 4 (Conclusion, line 237)** ($f(2) = 3$, growth bounds, finite $T_0$/poset bijection) | `Papers/arxiv_2511_17263/Benchmarks.lean` | `card_isFiniteTopologyOn_eq`, `card_isT0TopologyOn_eq`, `unlabeledTopologyCount_two`, `three_mul_unlabeledTopologyCount_sub_two_le`, `three_pow_le_unlabeledTopologyCount_two_mul`, `two_pow_le_unlabeledT0TopologyCount_two_mul`, `t0TopologyEquivPartialOrder`, `unlabeledT0TopologyEquivUnlabeledPoset`, `unlabeledPosetCount_mul_le`, `labeledPosetCount_mul_le` |
