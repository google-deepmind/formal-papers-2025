# Formalization of `arXiv:2509.04227` (`Papers.arxiv_2509_04227`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jian Lu, Wolfgang Steiner, and Yuru Zou, *Hausdorff dimension of
double‐base expansions and binary shifts with a hole*.

## Formalization Notes

The notes below record the six mathematical discrepancies and typographical slips identified during
formalization of Jian Lu, Wolfgang Steiner, and Yuru Zou, *Hausdorff dimension of double‐base
expansions and binary shifts with a hole* (`arXiv:2509.04227`, DOI
[10.1112/blms.70344](https://doi.org/10.1112/blms.70344), source file
`uniquehd.tex`). Each entry is backed by a compiling genuine-carrier
counterexample under standard Lean axioms together with the sharp amended statement proved in the
formalization.

1. **Proof of Lemma  (`uniquehd.tex`, lines 667 and 671)**:
   - *Printed text*: Line 667 defines $d_1 := \sum_{k=1}^n v_k \prod_{j=k+1}^n q_{u_j}$ (writing
     $q_{u_j}$ instead of $q_{v_j}$ for $\varphi(1) = v_1 \cdots v_n$), and line 671 deduces
     $\dim_H \pi_{q_0,q_1}(\varphi(\Omega_{\ba,\bb})) = \dim_H \pi_{q'_0,q'_1}(\Omega_{\ba,\bb})$
     from $\pi_{q_0,q_1}(\varphi(x)) = \frac{d_0}{q'_0 - 1} +
     \bigl(d_1 - d_0 \frac{q'_1 - 1}{q'_0 - 1}\bigr)\pi_{q'_0,q'_1}(x)$ (citing Lemma 3.1 of
     Komornik--Steiner--Zou, *Monatsh. Math.* 204 (2024), 513--542).
   - *Discrepancy*: Besides the subscript slip $q_{u_j} \mapsto q_{v_j}$, the affine slope
     $d_1 - d_0 \frac{q'_1 - 1}{q'_0 - 1}$ can vanish for suitable bases and substitutions. When the
     slope is $0$, $\pi_{q_0,q_1}(\varphi(\Omega_{\ba,\bb}))$ collapses to a singleton of Hausdorff
     dimension $0$, whereas $\dim_H \pi_{q'_0,q'_1}(\Omega_{\ba,\bb})$ can be strictly positive.
   - *Counterexample*: `Papers.arxiv_2509_04227.exists_dimH_image_doubleBaseEval_subst_lt`
     (`Papers/arxiv_2509_04227/CubicExample.lean`) exhibits $q_0 = q_1 = (1 + \sqrt{5})/2$,
     $\varphi(0) = 011$, $\varphi(1) = 100$, $\mathbf{a} = 01^\infty$, and $\mathbf{b} = 10^\infty$
     ($\Omega_{\mathbf{a},\mathbf{b}} = \{0,1\}^\mathbb{N}$), where
     `doubleBaseSubstSlope q₀ q₁ φ.w0 φ.w1 = 0`,
     `dimH (doubleBaseEval q₀ q₁ '' (φ.evalSeq '' holeShift a b)) = 0`, and
     `0 < dimH (doubleBaseEval q'₀ q'₁ '' holeShift a b)`.
   - *Repair*: `doubleBaseEval_subst_eq` and `dimH_image_doubleBaseEval_subst_le` (`DoubleBase.lean`)
     use the corrected word evaluation `doubleBaseWordEval` and prove the unconditional upper bound
     $\dim_H \pi_{q_0,q_1}(\varphi(S)) \le \dim_H \pi_{q'_0,q'_1}(S)$, which suffices for
     Lemma  (`toReal_dimH_image_evalSeq_le_holeDim` and
     `holeDim_evalSeq_eq_of_holeEntropy_eq_zero` in `DimensionFormula.lean`).

2. **Proof of Lemma  (`uniquehd.tex`, line 711)**:
   - *Printed text*: After introducing $\tilde{K}_{\ba,\bb}(t) =
     (\pi_{q_0^t,q_1^t}(\bb) - \pi_{q_0^t,q_1^t}(\ba))(q_1^t - 1)$ and the largest root $s > 0$
     "(when such a root exists)", line 711 states that $\tilde{K}_{\ba,\bb}(t)$ is strictly
     monotonically increasing for $t \ge s$.
   - *Discrepancy*: When no positive root exists ($s = 0$), $\tilde{K}_{\ba,\bb}$ is nondecreasing on
     $(0, \infty)$ but need not be strictly increasing: at $(\ba,\bb) = (0^\infty, 1^\infty) \in W$,
     one has $s = 0$ while $\tilde{K}_{0^\infty, 1^\infty}(t) = 1$ identically for all $t > 0$.
   - *Counterexample*: `Papers.arxiv_2509_04227.not_strictMonoOn_kneadingScaled_zeroSeq_oneSeq`
     and `Papers.arxiv_2509_04227.zeroSeq_oneSeq_kneadingScaled_counterexample`
     (`Papers/arxiv_2509_04227/RenormTogetherExamples.lean`).
   - *Repair*: `KneadingSeries.lean` proves both strict monotonicity for $s > 0$
     (`kneadingScaled_strictMono_of_pos`) and unconditional weak monotonicity for $s \ge 0$
     (`kneadingScaled_mono_of_ge`), which suffices for `continuousOn_holeDim_admissiblePairs`
     (`AdmissibleContinuity.lean`).

3. **Example  (`uniquehd.tex`, line 903)**:
   - *Printed text*: For $\ba = 01101(10)^2 1(10)^3\cdots$, $\bb = (10)^\infty$, and $\varphi_k$
     defined for $k \ge 1$ (line 902), line 903 writes $\varphi_k((10)^\infty) \searrow \bb$.
   - *Discrepancy*: At $k = 1$, $\varphi_1(0) = 0$ and $\varphi_1(1) = 1$, so $\varphi_1 =
     \mathrm{id}$ and $\varphi_1((10)^\infty) = \bb \prec \varphi_2((10)^\infty)$, meaning
     strict monotonic decrease holds starting at $k \ge 2$ rather than $k \ge 1$.
   - *Counterexample*: `Papers.arxiv_2509_04227.renormSubst_ex1Seq_10_one`
     (`Papers/arxiv_2509_04227/RenormExamples.lean`).
   - *Repair*: `toLex_lt_renormSubst_ex1Seq_10`, `strictAnti_renormSubst_ex1Seq_10`,
     `tendsto_renormSubst_ex1Seq_10`, and `continuousWithinAt_holeDim_ex1Seq` (`RenormExamples.lean`)
     establish strict antitone convergence for $k \ge 2$.

4. **Example  (`uniquehd.tex`, line 910)**:
   - *Printed text*: For $\ba = (011)^\infty$ and $\bb = (10)^\infty$, line 910 states that the
     dual substitution $\varphi'_k$ of Proposition  is given by
     $\varphi'_k(0) = (01)^k$ and $\varphi'_k(1) = 1$ ($m'_k = 1$) for $k \ge 1$, giving
     $\varphi'_k((01)^\infty) = ((01)^k 1)^\infty$.
   - *Discrepancy*: For every $k \ge 2$, the candidate split $m'_k = 1$ yields the pair
     $(((01)^k 1)^\infty, (1(01)^k)^\infty) \notin W$ (the shift $\sigma^2(((01)^k 1)^\infty)$ lies
     strictly inside ${]\varphi'_k((01)^\infty), \varphi'_k((10)^\infty)[}$), so it does not satisfy
     the admissibility condition $(\varphi'_k((01)^\infty), \varphi'_k((10)^\infty)) \in W$ of
     Proposition .
   - *Counterexample*: `Papers.arxiv_2509_04227.ex2_split_one_not_mem_admissiblePairs`
     (`Papers/arxiv_2509_04227/RenormCrossExample.lean`).
   - *Repair*: `renormSplit_ex2_dual` and `dualRenormSubst_ex2_w0_w1` (`RenormCrossExample.lean`)
     prove that the unique dual renormalization split is $m'_k = 2k - 1$, yielding $\varphi'_k(0) =
     01$ and $\varphi'_k(1) = (10)^{k-1} 1$, which still gives $\varphi'_k((10)^\infty) =
     ((10)^k 1)^\infty$ (`dualRenormSubst_ex2_evalSeq_10`) while keeping $\varphi'_k((01)^\infty) =
     (011(01)^{k-1})^\infty$ uniformly bounded away from the left of $(011)^\infty$
     (`dualRenormSubst_ex2_evalSeq_01_bounded_away`), completing `ex2_cross_mem_admissiblePairs` and
     `continuousWithinAt_holeDim_ex2`.

5. **Example  (`uniquehd.tex`, line 938)**:
   - *Printed text*: For $\ba = (011)^\infty$, $\bb = 10(011)^\infty$, and
     $(011)^k (01)^\infty \preceq \ba' \preceq (011)^k (10)^\infty$, line 938 states that for
     $10(011)^k(01)^\infty \preceq \bb' \preceq 10\ba'$, one has
     $r(\ba',\bb') = 10\,\ell(\ba',\bb')$.
   - *Discrepancy*: As proved in Proposition  (line 885), only the bounds
     $\bb' \preceq r(\ba',\bb') \preceq 10\,\ell(\ba',\bb')$ hold for $\bb' \preceq
     10\,\ell(\ba',\bb')$ (and the split to $r(\ba',\bb') = (10)^\infty$ occurs across
     $10\,\ell(\ba',\bb')$ rather than $10\ba'$). Whenever $(\ba',\bb') \in W$ with
     $\bb' \prec 10\ba'$, such as $\ba' = (011)^{k+1}(01)^\infty$ and $\bb' = 10(011)^k(01)^\infty$,
     one has $r(\ba',\bb') = \bb' \prec 10\ba' = 10\,\ell(\ba',\bb')$.
   - *Counterexample*: `Papers.arxiv_2509_04227.ex5_rightExt_lt_prependWord_leftExt`
     (`Papers/arxiv_2509_04227/RenormTogetherExamples.lean`).
   - *Repair*: `ex5_regime_le_prependWord_leftExt`, `ex5_regime_gt_prependWord_leftExt`, and
     `ex5_regime_gt_prependWord` (`RenormTogetherExamples.lean`) verify both regimes cleanly.

6. **Lemma  (`uniquehd.tex`, line 954)**:
   - *Printed text*: "Let $\ba \in 0\{0,1\}^\infty$, $\bb \in 0\{0,1\}^\infty$."
   - *Discrepancy*: This is a typographical slip for $\bb \in 1\{0,1\}^\infty$, matching the domain
     $0\{0,1\}^\infty \times 1\{0,1\}^\infty$ of $d_{q_0,q_1}$ (line 235) and the reduction
     $(\ell(\ba,\bb), r(\ba,\bb)) \in W$ invoked on line 959. Under the literal text
     $\ba, \bb \in 0\{0,1\}^\infty$, taking $\ba = 0^\infty$ and $\bb = 01^\infty$ yields
     $r(\ba,\bb) = \bb$ with $r(\ba,\bb)_0 = 0$, so $(\ell(\ba,\bb), r(\ba,\bb)) \notin W$.
   - *Counterexample*: `Papers.arxiv_2509_04227.leftExt_rightExt_not_mem_admissiblePairs_zero_zero`
     (`Papers/arxiv_2509_04227/RenormTogetherExamples.lean`).
   - *Repair*: `continuousOn_holeDim_bases` (`AdmissibleContinuity.lean`) establishes continuity of
     $(q_0, q_1) \mapsto d_{q_0,q_1}(\ba,\bb)$ on $(1, \infty)^2$ for all $\ba \in 0\{0,1\}^\infty$
     and $\bb \in 1\{0,1\}^\infty$.

## Source & Attribution

- **Title**: *Hausdorff dimension of double‐base expansions and binary shifts with a hole*
- **Author(s)**: Jian Lu, Wolfgang Steiner, Yuru Zou
- **Copyright**: Copyright © 2026 Jian Lu, Wolfgang Steiner, Yuru Zou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.04227 (`arXiv:2509.04227v2`); DOI: https://doi.org/10.1112/blms.70344; Bulletin of the London Mathematical Society
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, and examples compiled in
`uniquehd.tex` (`arXiv:2509.04227`) are formalized inside
`namespace Papers.arxiv_2509_04227` with zero `sorry`s and verified entirely under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized theorems or open
conjecture assumptions. Six local typographical or statement discrepancies in `uniquehd.tex` are
documented with compiling genuine-carrier counterexamples and amended statements in
`## Formalization Notes`. Figure 1 (, `dimH.pdf`) is a numerical plot illustrating
Theorem  rather than a formal mathematical theorem; all formal dimension, threshold,
and branching claims illustrated by Figure 1 and the inline dynamical diagram  are
proved rigorously.

## Shared Library Foundations

Paper-independent thermodynamic-pressure and Hausdorff-dimension machinery developed for this
formalization lives in `PaperLib` alongside existing `Mathlib`, `TauCeti`, and `PaperLib`
carriers:

- `PaperLib.Dynamics.SymbolicDynamics.WeightedDimension`: weighted prefix partition sums
  (`SymbolicDynamics.FullShift.weightedPrefixSum`), subadditive weighted subshift pressure
  (`weightedSubshiftPressure`), Bowen--Barreira dimension exponent (`weightedSubshiftDim`), exact
  Hausdorff dimension in `PiNat.weightedSymMetricSpace`, bi-Lipschitz coding transfer, and
  full-shift Moran--Hutchinson equations, proved under standard Lean axioms.
- Reused upstream carriers: `PaperLib.Dynamics.SymbolicDynamics.Entropy` (`coverEntropy`),
  `PaperLib.MeasureTheory.Geometric.SymbolicFrostman` (`PiNat.weightedSymMetricSpace`),
  `PaperLib.Combinatorics.Words.Christoffel`, `TauCeti.Topology.Instances.CantorSpace`, and
  Mathlib's `SymbolicDynamics.FullShift`, `Pi.Lex`, `MeasureTheory.dimH`, and complex-analytic
  isolated-zeros infrastructure.

## Paper Modules (`Papers/arxiv_2509_04227/`)

Root umbrella: [`Papers/arxiv_2509_04227.lean`](Papers/arxiv_2509_04227/).

1. `HoleSubshift.lean` — binary sequences, `BinSubst`, open-hole subshifts `holeShift` /
   `holeSubshift`, `holeLang`, extrema `leftExt` / `rightExt`, `admissiblePairs`, .
2. `HoleSubshiftDecomp.lean` — prefix-suffix decomposition , periodic
   reductions, substitution and
   periodic inclusion chains.
3. `CountableHoleShift.lean` — countability and local constancy of degenerate and alternating hole
   subshifts (`holeShift zeroSeq ...`, `(01)^∞` / `(10)^∞`, `0110^∞` / `1001^∞`).
4. `DoubleBase.lean` — double-base map `doubleBaseEval`, `doubleBaseSet`, `univoqueSet`,
   `uniqueExpSeqs`, expanding branches, substitution affine rescaling, joint
   continuity, and real-analytic `rpow` bounds.
5. `QuasiGreedy.lean` — quasi-greedy/quasi-lazy algorithms (`quasiGreedy`, `quasiLazy`,
   `quasiGreedyBase`, `quasiLazyBase`), bit-complement duality, and lexicographic extremality.
6. `Univoque.lean` — symbolic characterization of `uniqueExpSeqs`, strict monotonicity of
   `doubleBaseEval` on `uniqueExpSeqs`, base monotonicity, non-overlap dichotomy, and periodic
   perturbation dichotomy for .
7. `CylinderSeparation.lean` — `holeDim`, `holeEntropy`, , separated-cylinder
   bi-Lipschitz reduction to `weightedSubshiftDim`, and overlapping-cylinder interval filling.
8. `KneadingSeries.lean` — `kneadingScaled`, decomposition generating series `holeDecompSeries`,
   identities  / , and monotonicity of
   $\tilde{K}_{\mathbf{a},\mathbf{b}}$.
9. `DimensionFormula.lean` — `kneadingMaxRoot`, `kneadingEqualBaseMaxRoot`, ,
   , full-shift specializations, and substitution dimension bounds.
10. `Thresholds.lean` — generalized golden ratio `genGoldenRatio` $\mathcal{G}(q_0)$, generalized
    Komornik--Loreti threshold `genKomornikLoreti` $\mathcal{K}(q_0)$, and univoque dimension
    formulas across all $q_0, q_1 > 1$.
11. `CubicExample.lean` — cubic double-base calculation  and the zero-slope
    counterexample `exists_dimH_image_doubleBaseEval_subst_lt` for .
12. `PeriodicPerturbation.lean` — neighborhood constancy of `holeShift (quasiGreedyBase q₀ q₁)
    (quasiLazyBase q₀ q₁)` around non-periodic perturbation points for .
13. `AdmissibleContinuity.lean` — continuity on `admissiblePairs`, base
    continuity, and reduction to $W$.
14. `Renormalization.lean` — dual substitutions `flipSubst`, recursive cut-points `renormIdx`,
    optimal splits `renormSplit`, and dichotomy for .
15. `RenormTogether.lean` — mutual-shift and one-sided shift renormalization `togetherSubst` and
    right-extremum dichotomy for .
16. `PeriodicCrossOverlap.lean` — Fine--Wilf non-shift theorem for primitive words without
    conjugate splits and cross-overlap substitution construction for .
17. `EqualDimension.lean` — , , ,
    , zero-entropy sharpness witnesses, and uncountability-entropy equivalence.
18. `SubstitutionContinuity.lean` — , , continuity in
     and , and joint continuity .
19. `RenormExamples.lean` — shared renormalization helpers and quadratic-cut-point example
    .
20. `RenormCrossExample.lean` — periodic cross-approximation example  and admissibility
    disproof for $m'_k = 1$.
21. `FibonacciSubst.lean` — binary substitution composition `compSubst`, Fibonacci substitution
    `fibSubst`, fixed points `fibSeqA` / `fibSeqB`, and admissibility for .
22. `FibonacciRenormExample.lean` — shift-disjointness, cut-points, renormalization bracketing, and
    continuity at `(fibSeqA, fibSeqB)` for .
23. `RenormTogetherExamples.lean` — examples , ,  and the
    , ,  formalization notes witnesses.
24. `UnivoqueDimension.lean` — top-level assembly of , ,
    , boundary threshold equivalences, and joint verification on .

## Source-to-Lean Correspondence

| Source label | Description | Primary Lean declarations |
|:--- |:--- |:--- |
|  | Hausdorff dimension & entropy of $\mathcal{U}_{q_0,q_1}$ across all regimes | `holeEntropy_quasiGreedy_quasiLazy_of_le_genKomornikLoreti`, `toReal_dimH_univoqueSet_of_*`, `dimH_univoqueSet_eq_*_iff` |
|  | Dimension & entropy dichotomy on $W$ | `holeEntropy_and_dimH_of_forall_lt`, `holeEntropy_and_holeDim_of_not_forall_lt` |
|  | Continuity of $d_{q_0,q_1}$ on $0\{0,1\}^\infty \times 1\{0,1\}^\infty$ | `continuousOn_holeDim`, `continuousOn_holeDim_joint`, `continuousOn_holeEntropy` |
|  | Continuity of $(q_0,q_1) \mapsto \dim_H \mathcal{U}_{q_0,q_1}$ | `continuousOn_toReal_dimH_univoqueSet`, `continuousOn_dimH_univoqueSet` |
|  | Equal dimension & entropy on $(\mathbf{u}^\infty,\mathbf{v}^\infty)$ vs $(\mathbf{u}\mathbf{v}^\infty,\mathbf{v}\mathbf{u}^\infty)$ and one-sided extensions | `holeDim_periodicWord_eq_prependWord`, `holeDim_periodicWord_left_eq_prependWord`, `holeDim_periodicWord_right_eq_prependWord`, `holeEntropy_eq_of_periodic_rectangle` |
| ,  | Cylinder separation vs interval filling | `holeDim_eq_weightedSubshiftDim_of_max_lt_min`, `image_doubleBaseEval_holeShift_eq_Icc` |
| , ,  | Generating series & maximal-root formulas | `holeDecompSeries_mul_kneadingScaled`, `holeDim_eq_min_one_maxRoot`, `holeEntropy_eq_log_maxRoot` |
| , , ,  | Hole decomposition & extrema characterization | `holeLang_decomp_left`, `holeLang_decomp_right`, `holeShift_leftExt_rightExt`, `leftExt_eq_or_periodicWord`, `rightExt_eq_or_periodicWord` |
| -- | Substitution bounds, continuity on $W$, reduction & base continuity | `continuousOn_holeDim_of_continuousWithinAt_admissiblePairs`, `toReal_dimH_image_evalSeq_le_holeDim`, `continuousWithinAt_holeDim_of_subst_sandwich`, `continuousOn_holeDim_admissiblePairs`, `continuousWithinAt_holeDim_of_admissible_outer`, `continuousOn_holeDim_bases` |
| ,  | Renormalization dichotomies | `nontogether_renorm_dichotomy`, `continuousWithinAt_holeDim_of_nontogether`, `together_renorm_dichotomy`, `continuousWithinAt_holeDim_of_together` |
| , ,  | Periodic shift-orbit & cross-overlap machinery | `exists_prefix_holeShift_chain`, `holeDim_periodicWord_append_eq`, `exists_cross_overlap_subst_of_no_conj_split`, `holeDim_periodicWord_eq_prependWord_of_no_conj_split` |
| , -- | Cubic base and continuity/renormalization examples | `dimH_univoqueSet_cubicBase`, `continuousWithinAt_holeDim_ex1Seq`, `continuousWithinAt_holeDim_ex2`, `continuousWithinAt_holeDim_fibSeq`, `eventually_holeDim_eq_ex4Seq`, `continuousWithinAt_holeDim_ex5`, `continuousWithinAt_holeDim_ex6` |
