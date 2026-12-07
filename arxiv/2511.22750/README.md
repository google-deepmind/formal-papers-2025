# The Index Problem for Subgroup Intersections (`arXiv:2511.22750`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Haran Mouli, *The Index Problem for Subgroup Intersections* (`arXiv:2511.22750`).

## Formalization Notes

1. **Section 4, Case (3) for odd $a$ (`main.tex`, line 355)**
   - **Compiled claim**: In Case (3) of the small-triple filtering procedure ($d = a - 2$ with $1 < d < a$, $d \nmid a$, and $a \mid db$), the text states:
     > "If $a$ is odd, this implies $a \mid b$, so $b = ae$ for some positive integer $e$. In this case, we have $(a, ae, a(a-2)e)$, which is not index-realizable by Theorem 3.5."
   - **Note**: Part (2) of Theorem 3.5 (`main.tex`, line 269) states that for odd $n > 2$ and $\ell \ge 1$, the triple $(n, n\ell, n(n-2)\ell)$ fails to be index-realizable *if and only if* $(n - 1) \nmid 2\ell$. Consequently, whenever $(a - 1) \mid 2e$, the triple $(a, ae, a(a-2)e)$ **is** index-realizable (indeed, line 372 of `main.tex` itself applies Theorem 3.5 to conclude that $(10, 5, 30)$ is index-realizable, which is $(5, 10, 30)$ after swapping the first two coordinates).
   - **Formalized counterexamples and repair** (`Papers/arxiv_2511_22750/SmallTriples.lean`):
     - `Papers.arxiv_2511_22750.indexRealizable_five_ten_thirty`: $(5, 10, 30)$ ($a = 5$, $e = 2$) is index-realizable.
     - `Papers.arxiv_2511_22750.indexRealizable_seven_twentyOne_hundredFive`: $(7, 21, 105)$ ($a = 7$, $e = 3$) is index-realizable.
     - `Papers.arxiv_2511_22750.indexRealizable_nine_thirtySix_twoHundredFiftyTwo`: $(9, 36, 252)$ ($a = 9$, $e = 4$) is index-realizable.
     - `Papers.arxiv_2511_22750.not_case3_odd_claim`: formal refutation of $\forall a\, e,\, 2 < a \to \mathrm{Odd}\, a \to 0 < e \to \neg\,\mathrm{IndexRealizable}(a, ae, a(a-2)e)$.
     - **Formalization**: For odd $a > 2$ and $b = ae$ ($e > 0$), $(a, ae, a(a-2)e)$ is index-realizable if and only if $(a - 1) \mid 2e$ (`Papers.arxiv_2511_22750.indexRealizable_mul_sub_two_mul_iff`). For $a \le 10$, every odd $a > 3$ has $p = a - 2 \in \{3, 5, 7\}$ prime with $p + 1 < a < 2p$, so Case (4) (`Papers.arxiv_2511_22750.indexRealizable_filter_prime_cycle_iff`) already gives the exact condition $\binom{a}{a-2} \mid b$, matching $(a - 1) \mid 2e$ and yielding the complete classification `Papers.arxiv_2511_22750.indexRealizable_iff_of_min_le_ten`.

## Source & Attribution

- **Title**: *The Index Problem for Subgroup Intersections*
- **Author(s)**: Haran Mouli
- **Copyright**: Copyright © 2025 Haran Mouli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.22750 (`arXiv:2511.22750v1`); arXiv math.GR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, lemma, proposition, theorem, and corollary from `main.tex` (Sections 1–4) is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Formalization notes:
  - The introduction (`main.tex`, line 131) previews a classification for $\min(a, b) \le 15$, whereas Section 4 (`main.tex`, lines 349 and 375) actually states and executes the classification for $\min(a, b) \le 10$; the formalization matches Section 4 (`min a b ≤ 10`).
  - In the proof of the backward direction of Theorem 3.4 (`main.tex`, line 259), selecting an arbitrary pair $(h, k) \in \eta \times \kappa$ only satisfies $\mathrm{Stab}(h) \cap \mathrm{Stab}(k) = \mathrm{Stab}(hk)$ when $hk \in E(\Gamma)$; the proof in `CosetGraph.lean` selects an incident pair $(h_0, k_0)$ from an edge of $\Gamma$.
  - In the even-$n$ case of Theorem 3.5(2) (`main.tex`, line 284), the second product factor is $(2, 2\ell, 4\ell)$ rather than $(2, 2\ell, 2\ell)$; `TwoRegularGraph.lean` uses $(2, 2\ell, 4\ell)$.
  - See `## Formalization Notes` for the statement discrepancy in Case (3) of Section 4 (`main.tex`, line 355) and its verified counterexamples.

## Module Map

| Module | Contents | Source (`main.tex`) |
|:--- |:--- |:--- |
| `Papers.arxiv_2511_22750.Defs` | `IndexRealizable`, `CompositumFeasibleOver`, finite-group and arbitrary-universe criteria, divisibility bounds, products, `(n, n, n(n-1))`, `(n, n, np)` for `p ∣ φ(n)` | §1–§2 (Definition 1.1, Propositions 2.1, 2.2, 2.4, Lemmas 2.3, 2.7, 2.8) |
| `Papers.arxiv_2511_22750.FieldCompositum` | Compositum-realizability for arbitrary (possibly imperfect) fields, realization of any finite group over a number field, and TFAE equivalence | §2 (Theorem 2.5, Corollary 2.6) |
| `Papers.arxiv_2511_22750.CosetGraph` | `cosetIntersectionGraph`, canonical edge bijection with `G ⧸ (H ⊓ K)`, vertex degrees, `bipartiteAut`, graph characterization | §3 (Definitions 3.1, 3.3, Proposition 3.2, Theorem 3.4) |
| `Papers.arxiv_2511_22750.TwoRegularGraph` | Characterization of `(n, n, n(n-2))` and `(n, n*l, n*(n-2)*l)` via 2-regular bipartite complements and multigraphs | §3 (Theorem 3.5) |
| `Papers.arxiv_2511_22750.PrimeCycleTriples` | Characterization of `(n, n, np)` and `(n, n*l, n*p*l)` for primes `p + 1 < n < 2p` via Sylow `p`-cycles and Jordan's theorem | §3 (Theorem 3.6) |
| `Papers.arxiv_2511_22750.GeometricTriples` | Complementary-subspace triples $(\binom{n}{d}_q, \binom{n}{d}_q, q^{d(n-d)}\binom{n}{d}_q)$ over `GaloisField` | §3 (Proposition 3.7) |
| `Papers.arxiv_2511_22750.SmallTriples` | Four filtering criteria, sporadic constructions for `a = 7..10`, complete `min a b ≤ 10` classification, and Case (3) counterexamples | §4 (Small Triples) |

## Main Declarations

- `Papers.arxiv_2511_22750.IndexRealizable`, `Papers.arxiv_2511_22750.CompositumFeasibleOver`
- `Papers.arxiv_2511_22750.indexRealizable_of_intermediateFields`
- `Papers.arxiv_2511_22750.indexRealizable_tfae_compositumFeasible`
- `Papers.arxiv_2511_22750.indexRealizable_iff_exists_bipartiteGraph`
- `Papers.arxiv_2511_22750.not_indexRealizable_two_sub_mul_iff`, `Papers.arxiv_2511_22750.not_indexRealizable_mul_sub_two_mul_iff`
- `Papers.arxiv_2511_22750.not_indexRealizable_mul_prime_of_lt_two_mul`, `Papers.arxiv_2511_22750.indexRealizable_mul_prime_mul_iff`
- `Papers.arxiv_2511_22750.indexRealizable_qBinom_of_isPrimePow`
- `Papers.arxiv_2511_22750.indexRealizable_iff_of_min_le_ten`, `Papers.arxiv_2511_22750.indexRealizable_iff_explicit_of_min_le_ten`
