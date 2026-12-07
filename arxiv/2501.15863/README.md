# Formalization of `arXiv:2501.15863v5` (*On $p$-summability in weighted Banach spaces of holomorphic functions*)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of M. G. Cabrera-Padilla,
A. Jiménez-Vargas, and A. Keten Çopur, *On $p$-summability in weighted Banach spaces of
holomorphic functions* (`arXiv:2501.15863v5`, compiled source `On-p-summability__v2,_March_24_2026_.tex`).

All formalized results, counterexamples, and disproofs are verified strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Two statements in Section 2 (`Proposition 2.3` converse equality $\|\gamma\| = \pi(\gamma)$ and `Theorem 2.8` surjectivity of $\Lambda$) are refuted under all standing hypotheses by explicit counterexamples on the open unit disk with weight $v(z) = 1 - |z|$; all sound results across Sections 1 and 2—including the sound inequalities/embeddings in `Proposition 2.3` and `Theorem 2.8`, as well as `Theorem 2.6`, `Proposition 2.7`, and `Corollary 2.9`—are proved unconditionally.

---

## Source & Attribution

- **Title**: *On p-summability in weighted Banach spaces of holomorphic functions*
- **Author(s)**: M. G. Cabrera-Padilla, A. Jiménez-Vargas, A. Keten Çopur
- **Copyright**: Copyright © 2026 M. G. Cabrera-Padilla, A. Jiménez-Vargas, A. Keten Çopur (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.15863 (`arXiv:2501.15863v5`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Module Map

### Reusable Weighted Holomorphic Background (`PaperLib/`)

| Module | Paper correspondence | Key declarations |
| :--- | :--- | :--- |
| `PaperLib/Analysis/BanachIdeal/WeightedHolomorphic.lean` | Preliminaries & Theorem 1.2 (`t0`) | `WeightedHolomorphicFunctions.HolomorphicWeight`, `WeightedHolomorphic`, `evalFunctional`, `geometricPredual`, `canonicalMap`, `predualDualEquiv`, `exists_norm_attaining_evalFunctional`, `linearization`, `linearizationEquiv` |

### Paper Modules (`Papers/arxiv_2501_15863/`)

| Module | Paper correspondence | Key declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2501_15863.lean` | Top-level public export | Public imports of all six paper modules |
| `Papers/arxiv_2501_15863/Basic.lean` | Definition 1.1, Remark 1, Theorem 1.3, Corollary 1.4, Proposition 1.5 | `IsWeightedHolomorphicSumming`, `weightedHolomorphicSummingNorm`, `WeightedHolomorphicSumming`, `weightedHolomorphic_of_summing_bound`, `isWeightedHolomorphicSumming_of_linearization`, `isWeightedHolomorphicSumming_postcomp_of_summing`, `isWeightedHolomorphicSumming_ideal`, `isWeightedHolomorphicSumming_ideal_subset`, `isWeightedHolomorphicSumming_of_isometry_comp` |
| `Papers/arxiv_2501_15863/PietschDomination.lean` | Theorems 1.6 (`Pietsch`) and 1.7 (`Pietsch2`) | `predualBall`, `pietsch_domination_iff`, `exists_pietsch_measure`, `weightedHolomorphicSummingNorm_eq_sInf_pietsch`, `canonicalContinuousMap`, `canonicalLinftyEmbedding`, `pietsch_factorization_one_imp_two`, `pietsch_factorization_two_imp_three`, `pietsch_factorization_norm_sandwich` |
| `Papers/arxiv_2501_15863/MaureyExtrapolation.lean` | Proposition 1.8 (`prop-1`) and Theorem 1.9 (`Pietsch3`) | `isWeightedHolomorphicSumming_of_le`, `weightedHolomorphicSumming_inclusion`, `weightedHolomorphicSummingTopEquiv`, `maurey_extrapolation_norm_le`, `maurey_extrapolation`, `maurey_extrapolation_of_subset` |
| `Papers/arxiv_2501_15863/Molecules.lean` | Proposition 2.1 (`prop-navidad`), Definition 2.2, Proposition 2.3 (`teo-L`) | `evalTensor`, `weightedEvalTensor`, `weightedMoleculeSpace`, `IsMoleculeRep`, `moleculeProjectiveNorm`, `norm_le_moleculeProjectiveNorm`, `standing_hypotheses_inhabited`, `exists_prop_projectiveNorm_ne`, `refute_prop_projectiveNorm_eq` |
| `Papers/arxiv_2501_15863/ChevetSaphar.lean` | Definitions 2.4–2.5, Theorem 2.6 (`teo-che-norms`), Proposition 2.7 (`1-nuclear-proj`) | `holderConj`, `chevetSapharNorm`, `IsReasonableCrossnorm`, `isReasonableCrossnorm_chevetSapharNorm`, `ChevetSapharSpace`, `chevetSapharNorm_one_eq_projective`, `chevetSapharNorm_top_eq_iSup_sum` |
| `Papers/arxiv_2501_15863/ChevetSapharDuality.lean` | Theorem 2.8 (`messi-10`/`theo-dual-classic-00`) and Corollary 2.9 (`theo-dual-classic`) | `chevetSapharDualMap`, `norm_chevetSapharDualMap`, `diskEvalZeroFunctional`, `diskEvalZeroFunctional_not_mem_range`, `refute_chevetSapharDualMap_surjective`, `weightedDualSpaceEquiv`, `moleculeCompletionEquiv`, `weightedDualCompletionEquiv` |

## Formalization Notes

### Mathematical Notes (`arXiv:2501.15863v5`)

Source: M. G. Cabrera-Padilla, A. Jiménez-Vargas, and A. Keten Çopur,
*On $p$-summability in weighted Banach spaces of holomorphic functions*, `arXiv:2501.15863v5`
(compiled TeX source `On-p-summability__v2,_March_24_2026_.tex`).

All formal claims, counterexamples, and disproofs below are proved in Lean 4 strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Two statements in Section 2 of `arXiv:2501.15863v5` fail in general under the standing hypotheses ($E, F$ complex Banach spaces, $U \subseteq E$ open, $v \colon U \to (0, \infty)$ continuous positive weight). In both cases, the sound direction is proved and the literal converse/surjectivity claim is negated under standard Lean axioms using the non-vacuity witness `Papers.arxiv_2501_15863.standing_hypotheses_inhabited` ($E = F = \mathbb{C}$, $U = \mathbb{D}$, $v(z) = 1 - |z|$). No additional compiled results remain unformalized: `Theorem 2.6`, `Proposition 2.7`, and `Corollary 2.9` hold unconditionally and are proved directly.

---

### 1. Proposition 2.3 (`teo-L`, `On-p-summability__v2,_March_24_2026_.tex:711`)

### Claimed Statement

For every $\gamma \in \mathrm{lin}((v\Delta_v)(U)) \otimes F$, the paper states $\|\gamma\| = \pi(\gamma)$, where
$$
\|\gamma\| = \sup\left\{|\gamma(f)| : f \in \mathcal{H}_v(U, F^*),\ \|f\|_v \le 1\right\}
$$
and
$$
\pi(\gamma) = \inf\left\{\sum_{i=1}^n |\lambda_i| v(x_i)\|\delta_{x_i}\|\|y_i\| : \gamma = \sum_{i=1}^n \lambda_i v(x_i)\delta_{x_i} \otimes y_i\right\}.
$$

### Mathematical Analysis and Formalization

* **Sound direction (`\|\gamma\| \le \pi(\gamma)`)**: Proved unconditionally in
  `Papers.arxiv_2501_15863.norm_le_moleculeProjectiveNorm`.
* **Converse equality (`\|\gamma\| = \pi(\gamma)`)**: Does not hold in general under the standing hypotheses of the paper (`E`, `F` complex Banach spaces, `U` open in `E`, and `v` a continuous positive weight on `U`).
* **Reason for discrepancy**: The proof of Proposition 2.3 invokes the claim that $\Delta_v \colon U \to \mathrm{lin}((v\Delta_v)(U))$ is holomorphic with derivative $D\Delta_v(a) \in \mathcal{L}(E, \mathrm{lin}((v\Delta_v)(U)))$. While $\Delta_v \colon U \to \mathcal{G}_v(U)$ is holomorphic into the closed subspace $\mathcal{G}_v(U) = \overline{\mathrm{lin}}((v\Delta_v)(U))$, its range does not stay inside a finite-dimensional subspace, so $\Delta_v$ does not admit Fréchet derivatives valued in the unclosed algebraic span $\mathrm{lin}((v\Delta_v)(U))$. Consequently, a functional $\eta \in (\mathrm{lin}((v\Delta_v)(U)) \otimes_\pi F)^*$ need not induce a holomorphic map $f_\eta \colon U \to F^*$.
* **Explicit counterexample and disproof**: Taking $E = F = \mathbb{C}$, $U = \mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$, and $v(z) = 1 - |z|$ (which satisfies all standing assumptions together with $\inf_{z \in \mathbb{D}} v(z) = 0$, witnessed by `Papers.arxiv_2501_15863.standing_hypotheses_inhabited`), consider the molecule
  $$
  \gamma = v(0)\delta_0 \otimes 1 - v(1/20)\delta_{1/20} \otimes 1
  $$
  (`Papers.arxiv_2501_15863.diskCounterexampleMolecule`). By Cauchy derivative estimates on $B(0, 1/2)$, $\|\gamma\| \le 3/5 < 1$ (`norm_diskCounterexampleMolecule_lt_one`), while testing any finite molecular representation against Lagrange interpolation polynomials at its support points shows $2 \le \pi(\gamma)$ (`two_le_moleculeProjectiveNorm_diskCounterexample`).
  - Witness: `Papers.arxiv_2501_15863.exists_prop_projectiveNorm_ne`
  - Refutation theorem: `Papers.arxiv_2501_15863.refute_prop_projectiveNorm_eq`

### Downstream Impact

Both Theorem 2.6 (`teo-che-norms`, `Papers.arxiv_2501_15863.isReasonableCrossnorm_chevetSapharNorm`) and Proposition 2.7 (`1-nuclear-proj`, `Papers.arxiv_2501_15863.chevetSapharNorm_one_eq_projective` and `chevetSapharNorm_top_eq_iSup_sum`) hold unconditionally and are formalized directly without using Proposition 2.3 or the auxiliary linear-independence assumption on $(v\Delta_v)(U)$.

---

### 2. Theorem 2.8 (`messi-10`/`theo-dual-classic-00`, `On-p-summability__v2,_March_24_2026_.tex:1006`)

### Claimed Statement

For $1 \le p \le \infty$, the paper states that the mapping $\Lambda \colon (\Pi_p^{\mathcal{H}_v}(U, F^*), \pi_p^{\mathcal{H}_v}) \to (\mathrm{lin}((v\Delta_v)(U)) \widehat{\otimes}_{d_{p^*}^{\mathcal{H}_v}} F)^*$, given on finite molecules by
$$
\Lambda(f)\left(\sum_{i=1}^n \lambda_i v(x_i)\delta_{x_i} \otimes y_i\right) = \sum_{i=1}^n \lambda_i v(x_i)\langle f(x_i), y_i\rangle,
$$
is an isometric isomorphism with inverse $\langle \Lambda^{-1}(\varphi)(x), y \rangle = \varphi(\delta_x \otimes y)$.

### Mathematical Analysis and Formalization

* **Sound isometric embedding**: $\Lambda$ is well-defined, linear, and an isometry into $(\mathrm{lin}((v\Delta_v)(U)) \widehat{\otimes}_{d_{p^*}^{\mathcal{H}_v}} F)^*$ for every $1 \le p \le \infty$, formalized in `Papers.arxiv_2501_15863.chevetSapharDualMap` and `Papers.arxiv_2501_15863.norm_chevetSapharDualMap`.
* **Failure of surjectivity**: Surjectivity of $\Lambda$ (and hence the existence of $\Lambda^{-1} \colon (\mathrm{lin}((v\Delta_v)(U)) \widehat{\otimes}_{d_{p^*}^{\mathcal{H}_v}} F)^* \to \Pi_p^{\mathcal{H}_v}(U, F^*)$) does not hold in general for any $1 \le p \le \infty$. The source proof refers back to the proof of Proposition 2.3 to conclude $f_\varphi \in \mathcal{H}_v(U, F^*)$.
* **Explicit counterexample and disproof**: On $E = F = \mathbb{C}$, $U = \mathbb{D}$, $v(z) = 1 - |z|$, for every $1 \le p \le \infty$, the linear functional
  $$
  \varphi_0\left(\sum_{i=1}^n \lambda_i v(x_i)\delta_{x_i} \otimes y_i\right) = \sum_{x_i = 0} \lambda_i v(0) y_i
  $$
  (`Papers.arxiv_2501_15863.diskEvalZeroFunctional`) is well-defined on algebraic molecules (by Lagrange interpolation) and bounded for $d_{p^*}^{\mathcal{H}_v}$ with $\|\varphi_0\| \le 1$ (since $g \equiv 1 \in B_{\mathcal{H}_v(\mathbb{D})}$). Because $\varphi_0(\delta_0 \otimes 1) = 1$ while $\varphi_0(\delta_z \otimes 1) = 0$ for every $z \in \mathbb{D} \setminus \{0\}$, any $f$ with $\Lambda(f) = \varphi_0$ would satisfy $f(0)(1) = 1$ and $f(z)(1) = 0$ for $z \neq 0$, contradicting continuity at $0$.
  - Witness: `Papers.arxiv_2501_15863.diskEvalZeroFunctional_not_mem_range`
  - Refutation theorems: `Papers.arxiv_2501_15863.refute_chevetSapharDualMap_surjective_at` (for each $1 \le p \le \infty$) and `Papers.arxiv_2501_15863.refute_chevetSapharDualMap_surjective`

### Downstream Impact

Corollary 2.9 (`theo-dual-classic`, `On-p-summability__v2,_March_24_2026_.tex`) states the isometric identification $(\mathcal{H}_v(U, F^*), \|\cdot\|_v) \simeq_{\mathrm{li}} (\mathrm{lin}((v\Delta_v)(U)) \widehat{\otimes}_{\|\cdot\|} F)^*$, where the space of molecules is equipped with the operator norm induced from $\mathcal{H}_v(U, F^*)^*$ (rather than $\pi$). That statement holds unconditionally and is formalized directly via `WeightedHolomorphicFunctions.linearizationEquiv` in `Papers.arxiv_2501_15863.weightedDualSpaceEquiv` (on `(weightedMoleculeSpace v F).topologicalClosure`) and `Papers.arxiv_2501_15863.weightedDualCompletionEquiv` (on `UniformSpace.Completion (weightedMoleculeSpace v F)` via `moleculeCompletionEquiv`), independently of Proposition 2.3 and Theorem 2.8 surjectivity.
