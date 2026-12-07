# Mean Li-Yorke Chaos for a Sequence of Operators on Banach Spaces (`arXiv:2511.06207v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the mathematical definitions, lemmas,
propositions, theorems, corollaries, examples, and formalizable remarks of J. Li, X. Wang, and
J. Zhao, *Mean Li-Yorke chaos for a sequence of operators on Banach spaces* (`arXiv:2511.06207v1`),
verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no
external megatheorems and no open-conjecture hypotheses.

## Formalization Notes

The notes below record two minor statement discrepancies encountered while formalizing Section 4 of
J. Li, X. Wang, and J. Zhao, *Mean Li-Yorke chaos for a sequence of operators on Banach spaces*
(`main.tex`, `arXiv:2511.06207v1`), together with the repaired
Lean 4 statements and compiling counterexamples on the infinite-dimensional separable Banach space
$\ell^1(\mathbb{N}, \mathbb{R})$ (`lp (fun _ : ℕ ↦ ℝ) 1`).

---

### 1. Divergence Condition $N_n \to \infty$ in Proposition 4.7

- **Source location**: `main.tex`, Proposition 4.7 (`\label{prop:inv}`,
  lines 1074–1081; proof at lines 1082–1101) in `arXiv:2511.06207v1`.
- **Source statement**: For an almost-commuting sequence $(T_i)_{i=1}^\infty$ of bounded linear
  operators on a Banach space $X$ and any sequence $(N_n)_n$ in $\mathbb{N}$, the set
  $$
  X_0 = \biggl\{x \in X \colon \lim_{n \to \infty} \frac{1}{N_n} \sum_{i=1}^{N_n} \|T_i x\| = 0\biggr\}
  $$
  is a $(T_i)_{i=1}^\infty$-invariant subspace of $X$.
- **Note**: The set $X_0$ is a linear subspace of $X$ unconditionally (`cesaroZeroSubmodule`),
  without assuming completeness of $X$, almost-commutativity of $(T_i)$, or divergence of $(N_n)$.
  However, in lines 1096–1099 of the proof, the Cesàro limit
  $$
  \lim_{n \to \infty} \frac{1}{N_n} \sum_{i=1}^{N_n} \|(T_i T_k - T_k T_i) x\| = 0
  $$
  is deduced from $\lim_{i \to \infty} (T_i T_k - T_k T_i) x = 0$. This Stolz–Cesàro step requires
  $\lim_{n \to \infty} N_n = \infty$. In the sole downstream application of Proposition 4.7
  (Theorem 4.8, lines 1128–1136), $(n_k)_k$ is chosen as a strictly
  increasing sequence of positive integers, so $n_k \to \infty$ holds automatically.
- **Formalization**: `Papers.arxiv_2511_06207.cesaroZeroSubmodule_invariant` includes the
  hypothesis `hN : Filter.Tendsto N Filter.atTop Filter.atTop` (accompanied by the specialization
  `cesaroZeroSubmodule_invariant_of_strictMono` for `StrictMono N`).
- **Counterexample to the literal statement**:
  `Papers.arxiv_2511_06207.exists_almostCommuting_l1_not_invariant_cesaroZeroSubmodule` in
  `Papers/arxiv_2511_06207/AlmostCommuting.lean` defines an operator sequence $(T_i)_{i=1}^\infty$
  on $\ell^1(\mathbb{N}, \mathbb{R})$ with $T_1(x) = x_1 e_1$, $T_2(x) = x_1 e_0 + x_0 e_1$, and
  $T_i = 0$ for all $i \ge 3$, together with the constant sequence $N_n = 1$. Since $T_i = 0$ for
  $i \ge 3$, $(T_i)_{i=1}^\infty$ is almost-commuting; moreover $e_0 \in X_0$ because $T_1 e_0 = 0$,
  whereas $T_2 e_0 = e_1 \notin X_0$ because $\|T_1 e_1\| = 1$.

---

### 2. Nonzero Vector Requirement $y_k \neq 0$ in Definition 4.10 and Theorem 4.11

- **Source location**: `main.tex`, Definition 4.10 (lines 1155–1165)
  and Theorem 4.11 (lines 1167–1180) in `arXiv:2511.06207v1` (adapting the single-operator mean
  Li-Yorke chaos criterion of N. C. Bernardes Jr., A. Bonilla, and A. Peris, *Mean Li-Yorke chaos
  in Banach spaces*, J. Funct. Anal. 278 (2020), no. 3, 108343).
- **Source statement**: Definition 4.10 says that $(T_i)_{i=1}^\infty$ satisfies the *mean Li-Yorke
  chaos criterion* if there exists $X_0 \subseteq X$ such that (1)
  $\liminf_{n\to\infty} \frac{1}{n} \sum_{i=1}^n \|T_i x\| = 0$ for all $x \in X_0$, and (2) there
  exist sequences $(y_k)_k$ in $\overline{\mathrm{span}(X_0)}$ and $(N_k)_k$ in $\mathbb{N}$ such
  that $\frac{1}{N_k} \sum_{i=1}^{N_k} \|T_i y_k\| \ge k \|y_k\|$ for every $k \in \mathbb{N}$.
  Theorem 4.11 states that an almost-commuting, submultiplicative sequence $(T_i)_{i=1}^\infty$ on
  a Banach space $X$ is mean Li-Yorke chaotic if and only if it satisfies this criterion.
- **Note**: Line 1172 of the sufficiency proof defines the normalized vectors
  $\tilde{y}_k = \frac{1}{\|y_k\|} y_k$, implicitly assuming $y_k \neq 0$ for every $k$ (or strict
  inequality $> k \|y_k\|$ in item (2)). Without $y_k \neq 0$, setting $X_0 = \{0\}$, $y_k = 0$,
  and $N_k = 1$ satisfies $\frac{1}{N_k} \sum_{i=1}^{N_k} \|T_i y_k\| = 0 \ge k \|y_k\|$ trivially
  for every operator sequence on $X$, including contractive sequences with zero Cesàro limits.
- **Formalization**: `Papers.arxiv_2511_06207.HasMeanLiYorkeChaosCriterion` in
  `Papers/arxiv_2511_06207/Defs.lean` requires `y k ≠ 0` for all `k : ℕ+`, under which sufficiency
  holds unconditionally on any Banach space (`isMeanLiYorkeChaotic_of_hasMeanLiYorkeChaosCriterion`)
  and equivalence holds for almost-commuting submultiplicative sequences
  (`isMeanLiYorkeChaotic_iff_hasMeanLiYorkeChaosCriterion`).
- **Counterexample to the unguarded statement**:
  `Papers.arxiv_2511_06207.exists_almostCommuting_submultiplicative_l1_not_chaotic_unguarded_criterion`
  in `Papers/arxiv_2511_06207/AlmostCommuting.lean` exhibits the commuting, submultiplicative
  sequence $T_i = 2^{-i} I$ on $\ell^1(\mathbb{N}, \mathbb{R})$, proves that it is not mean
  Li-Yorke chaotic, and verifies that $X_0 = \{0\}$, $y_k = 0$, $N_k = 1$ satisfies the unguarded
  inequality for all $k$.

## Source & Attribution

- **Title**: *Mean Li-Yorke chaos for a sequence of operators on Banach spaces*
- **Author(s)**: Jian Li, Xinsheng Wang, Jianjie Zhao
- **Copyright**: Copyright © 2025 Jian Li, Xinsheng Wang, Jianjie Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.06207 (`arXiv:2511.06207v1`, `arXiv:2511.06207v1`, submitted 2025-11-09); DOI: https://doi.org/10.1007/s10473-026-0308-x; *Acta Math. Sci. Ser. B (Engl. Ed.)* 46 (2026), no. 3, 1187–1207
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Axiom footprint**: Every declaration in `Papers.arxiv_2511_06207` and in the companion
  prerequisite `PaperLib.Topology.Baire.Mycielski` depends solely on the standard Lean axioms
  `propext`, `Classical.choice`, and `Quot.sound`.
- **Canonical mathematical carriers**:
  - Bounded linear operator sequences $T : \mathbb{N}^+ \to (X \to_L[\mathbb{K}] Y)$ and
    endomorphism sequences $T : \mathbb{N}^+ \to (X \to_L[\mathbb{K}] X)$ over any scalar field
    `[RCLike 𝕜]` (`ℝ` or `ℂ`), normed spaces `[NormedAddCommGroup X] [NormedSpace 𝕜 X]`, Banach
    spaces (`[CompleteSpace X]`), and separable Banach spaces
    (`[TopologicalSpace.SeparableSpace X]`).
  - Extended non-negative real limits (`ℝ≥0∞`) for upper Cesàro norm limits (`meanLimsup`), lower
    Cesàro norm limits (`meanLiminf`), and Cesàro norm suprema (`meanSup`), avoiding boundedness
    side-conditions on real `sSup`/`limsup`.
  - Canonical submodules (`Submodule 𝕜 X`, `Submodule.topologicalClosure`, `Submodule.subtypeL`)
    and the real sequence space $\ell^1(\mathbb{N}, \mathbb{R})$ (`lp (fun _ : ℕ ↦ ℝ) 1`).
  - Mycielski's dense $\sigma$-Cantor theorem for countable families of symmetric residual binary
    relations on separable completely metrizable spaces with no isolated points
    (`PaperLib.Topology.Baire.Mycielski`).
- **Statement discrepancies**: Two minor omitted hypotheses in Section 4 ($N_n \to \infty$ in
  Proposition 4.7 and $y_k \neq 0$ in Definition 4.10 / Theorem 4.11) are documented in
  `## Formalization Notes` alongside compiling counterexamples on $\ell^1(\mathbb{N}, \mathbb{R})$.
  Purely bibliographic remarks citing external literature examples without self-contained proofs
  (Remarks 2.6, 2.8, and 4.12) are not turned into axioms.

## Module Architecture & Theorem Inventory

All paper declarations reside in `namespace Papers.arxiv_2511_06207` and are re-exported by
`Papers/arxiv_2511_06207.lean`:

| Module | Source Coverage (`main.tex`) | Principal Lean Declarations |
|:--- |:--- |:--- |
| `PaperLib/Topology/Baire/Mycielski.lean` | Theorem 3.8 (`\label{Mycielski Theorem}`, lines 611–615) | `TopologicalSpace.IsSigmaCantor`, `TopologicalSpace.mycielski_sigmaCantor`, `TopologicalSpace.exists_dense_isSigmaCantor_prod_of_isGδ_dense` |
| `CesaroNorm.lean` | Cesàro norm averages & limits (Sections 2–4) | `cesaroNormAvg`, `cesaroNormAvgENN`, `meanLimsup`, `meanLiminf`, `meanSup`, `meanLimsup_lt_top_iff_meanSup_lt_top`, `meanLimsup_shift_eq` |
| `Defs.lean` | Definitions 2.1, 2.3, 3.1, 3.4, 3.5, 3.13, 4.1, 4.6, 4.10 | `IsMeanEquicontinuous`, `IsMeanSensitive`, `IsAbsCesaroBounded`, `IsMeanAsymptoticPair`, `IsMeanProximalPair`, `MAsym`, `MProx`, `MAsymCell`, `MProxCell`, `IsMeanLiYorkePair`, `IsMeanLiYorkeDeltaPair`, `IsMeanLiYorkeExtremePair`, `IsMeanLiYorkeChaotic`, `IsDenselyMeanLiYorkeChaotic`, `IsDenselyMeanLiYorkeDeltaChaotic`, `IsDenselyMeanLiYorkeExtremeChaotic`, `IsAbsMeanSemiIrregular`, `IsAbsMeanIrregular`, `IsAbsMeanIrregularManifold`, `IsSubmultiplicativeOpSeq`, `IsAlmostCommutingOpSeq`, `HasMeanLiYorkeChaosCriterion` |
| `MeanEquicontinuity.lean` | Section 2: Theorems 2.2, 2.4, 2.7; Example 2.5 (lines 132–419) | `isMeanEquicontinuous_or_isMeanSensitive`, `isMeanEquicontinuous_iff_not_isMeanSensitive`, `meanEquicontinuous_tfae`, `dyadicSpikeOpSeq`, `isAbsCesaroBounded_dyadicSpikeOpSeq`, `not_bddAbove_norm_dyadicSpikeOpSeq`, `meanSensitive_tfae` |
| `MeanLiYorke.lean` | Section 3: Lemmas 3.2, 3.3; Propositions 3.6, 3.7; Theorem 3.9; Remark 3.10 (lines 420–710) | `isGδ_MProxCell`, `isGδ_MProx`, `isGδ_setOf_ofReal_le_meanLimsup_prod`, `isGδ_setOf_meanLimsup_prod_eq_top`, `MAsymCell_eq_vadd_zero`, `MProxCell_eq_vadd_zero`, `dense_MAsymCell_zero_iff_dense_MAsym`, `MAsymCell_zero_eq_univ_of_mem_residual`, `dense_MProxCell_zero_iff_dense_MProx`, `meanLiYorkeChaotic_tfae`, `meanLiYorkeExtremeChaotic_tfae`, `meanLiYorkeExtreme_banach_tfae`, `denselyMeanLiYorkeExtremeChaotic_tfae` |
| `FactorialBlock.lean` | Example 3.11(1) & Remark 3.12(1) (lines 712–754, 793–795) | `factorialBlockOpSeq`, `meanLiminf_factorialBlockOpSeq`, `meanLimsup_factorialBlockOpSeq`, `exists_opSeq_real_forall_ne_zero_semiIrregular_no_irregular` |
| `CubicBlock.lean` | Example 3.11(2) & Remark 3.12(2) (lines 755–797) | `cubicBlockOpSeq`, `meanLiminf_cubicBlockOpSeq`, `meanLimsup_cubicBlockOpSeq_of_ne_zero`, `isAbsMeanIrregularManifold_top_cubicBlockOpSeq`, `exists_opSeq_real_forall_ne_zero_irregular` |
| `IrregularManifold.lean` | Theorem 3.14, Claim 3.15, Proposition 3.16 (lines 799–965) | `subseqLiminfZeroSet`, `mem_residual_subseqLiminfZeroSet`, `exists_dense_isAbsMeanIrregularManifold`, `l1BackwardShift`, `l1WeightedBackwardShift`, `l1WeightedBackwardShift_tfae` |
| `Submultiplicative.lean` | Section 4: Lemma 4.2, Corollary 4.3, Theorem 4.4, Remark 4.5 (lines 967–1064) | `isSubmultiplicativeOpSeq_smul_pow`, `restrictOpSeq`, `IsProximalPair.isMeanAsymptoticPair`, `IsMeanProximalPair.isMeanAsymptoticPair`, `isMeanSensitive_of_exists_isAbsMeanSemiIrregular`, `denselyMeanLiYorkeSubmultiplicative_banach_tfae`, `denselyMeanLiYorkeChaotic_submultiplicative_tfae` |
| `AlmostCommuting.lean` | Section 4: Proposition 4.7, Theorem 4.8, Corollary 4.9, Theorem 4.11, counterexamples & Rolewicz witness (lines 1065–1186) | `cesaroZeroSubmodule`, `cesaroZeroSubmodule_invariant`, `meanLiYorkeChaotic_almostCommuting_submultiplicative_tfae`, `absMeanSemiIrregular_subset_closure_absMeanIrregular`, `dense_absMeanIrregular_in_absMeanSemiIrregular`, `isMeanLiYorkeChaotic_of_hasMeanLiYorkeChaosCriterion`, `isMeanLiYorkeChaotic_iff_hasMeanLiYorkeChaosCriterion`, `rolewiczOpSeq_joint_witness` |
