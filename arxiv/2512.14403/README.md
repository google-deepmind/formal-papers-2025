# On exponential Freiman dimension (`arXiv:2512.14403`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On exponential Freiman dimension*
- **Author(s)**: Jeck Lim, Akshat Mudgal, Cosmin Pohoata, Xuancheng Shao
- **Copyright**: Copyright © 2025 Jeck Lim, Akshat Mudgal, Cosmin Pohoata, Xuancheng Shao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.14403 (`arXiv:2512.14403v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization proves all sound definitions, constructions, intermediate inequalities, main theorems (Theorems 1.1 and 1.2), tightness families, equality witnesses, and positive Section 6 permutohedron bounds from `A+A_cubes_arxiv.tex` (`arXiv:2512.14403`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. Three mathematical discrepancies identified in the source preprint—the $k = 3$ boundary of Lemma 5.3, the Subsection 5.2 redistribution coefficient affecting $(k, m) = (15, 8)$, and the Section 6 prose remark bounding affine hypercubes inside the vertex set of $P_d$ by dimension $d/2$—are explicitly documented below under `## Formalization Notes` with compiling counterexamples, formal negation theorems, and verified repairs for the Section 5 items, with zero downstream theorems omitted.

## Module Map

### Supporting Reusable Infrastructure (`PaperLib`)

| Module | Summary |
| :--- | :--- |
| `PaperLib.Combinatorics.Additive.CoordCompression` | 1D ordered sumset lower bound ($\lvert A + B\rvert \ge \lvert A\rvert + \lvert B\rvert - 1$), coordinate down-sets, sumset closure of down-sets, single-coordinate and iterated coordinate compression, Boolean-cube preservation, sumset non-increase, and pullbacks to $\mathbb{N}^d$ |
| `PaperLib.Combinatorics.Additive.DiscreteBrunnMinkowski` | Discrete Boolean cubes $\{0, 1\}^\iota$ and $\{-1, 0\}^\iota$, shift-invariance, and the discrete Brunn–Minkowski inequality $\lvert X + Y + \{0, 1\}^\iota\rvert^{1/d} \ge \lvert X\rvert^{1/d} + \lvert Y\rvert^{1/d}$ via continuous Brunn–Minkowski |

### Paper Modules (`Papers/arxiv_2512_14403`)

| File | Summary |
| :--- | :--- |
| [Papers/arxiv_2512_14403.lean](Papers/arxiv_2512_14403/) | Top-level umbrella re-exporting all thirteen paper modules |
| [Defs.lean](Papers/arxiv_2512_14403/Defs.lean) | Sharp constant $C_d$ (`expFreimanConst`), `parallelepipedVertices`, `ContainsParallelepiped`, `expFreimanDim`, Hamming weight (`hammingWeight`), `basisVec`, `toGrid`, slice sums $X_s$ (`sliceSum`), strong inequality coefficients $D_s$ (`strongCoeff`), and `ValidCubeSeq` |
| [Parallelepiped.lean](Papers/arxiv_2512_14403/Parallelepiped.lean) | Closed-form branches and bounds for $C_d$, plus cardinality, monotonicity, linear-equivalence invariance, and finite-dimensional rank bounds for `ContainsParallelepiped` and `expFreimanDim` |
| [Preliminary.lean](Papers/arxiv_2512_14403/Preliminary.lean) | Section 3 power convexity bounds, hypergrid/slice API, Averaging Inequality (Lemma 3.1, `avgIneq`), Strong Inequality (Lemma 3.2, `strongIneq`), and weight redistribution (Lemma 3.3, `redistribution_mul`, `redistribution`) |
| [SmallDim.lean](Papers/arxiv_2512_14403/SmallDim.lean) | Boundary cases $k = 0$ (`mainIneq_k_zero`) and $k = d - 1$ (`mainIneq_k_pred`), and Theorem 1.2 for $1 \le d \le 5$ (`mainIneq_d_three`, `mainIneq_d_four`, `mainIneq_d_five`, `mainIneq_of_le_five`) |
| [Compression.lean](Papers/arxiv_2512_14403/Compression.lean) | Section 2 linear/2-Freiman isomorphism reduction (`parallelepiped_freimanIso_real`, `parallelepiped_reduction_real`), 1-to-1 coordinate compression recalls (`IsCoordDownSet`, `IsDownSet`, `isDownSet_add`, `coordCompress`, `fullCoordCompress`, `iteratedCompression_facts`), and extraction of $\mathbb{N}^d$ down-sets (`natDownSet_of_real`, `downSet_reduction_nat`) |
| [BlockDecomp.lean](Papers/arxiv_2512_14403/BlockDecomp.lean) | Section 2 block and fiber decompositions (`blockA`, `blockB`, `fiberA`, `fiberB`); Lemma 2.5 fiber sumset inclusions (`fiberSum_subset`, `fiberSum_shift_subset_right`, `fiberSum_shift_subset_left`); Lemma 2.6 discrete Brunn–Minkowski recall (`discrete_brunn_minkowski`); and the analytic reduction (`validCubeSeq_of_block`, `card_add_self_ge_of_analytic`) |
| [EvenDim.lean](Papers/arxiv_2512_14403/EvenDim.lean) | Section 4 proof of Theorem 1.2 for even dimensions $d = 2m \ge 6$ (`mainIneq_even`) |
| [OddModifiedIneq.lean](Papers/arxiv_2512_14403/OddModifiedIneq.lean) | Section 5 modified strong inequalities (Lemmas 5.1, 5.3, and 5.4: `strongIneq2`, `strongIneq3`, `strongIneq4`), middle slice $k = m + 1$ (`mainIneq_odd_mid`), and the $k = 3$ counterexample and negation (`strongIneq3_counterexample_k3`, `strongIneq3_false_at_k3`) for Lemma 5.3 |
| [OddModified.lean](Papers/arxiv_2512_14403/OddModified.lean) | Subsection 5.2 exception classification (Lemma 5.2: `kefPoly`, `kef_pos_iff`) and the odd-dimension $d = 2m + 1 \ge 7$ case of the analytic inequality (`mainIneq_odd`) |
| [MainTheorem.lean](Papers/arxiv_2512_14403/MainTheorem.lean) | Theorem 1.2 (`mainIneq`), generalized parallelepiped bound (`card_add_self_ge_of_containsParallelepiped`), Theorem 1.1 (`thm_Cd_main`, `thm_Cd_main_space`), and positivity of $3^d - 2^d C_d$ for $d \ge 12$ (`expFreimanConst_lt_three_halves_pow`, `card_add_self_gt_const_mul_card`) |
| [TightFamilies.lean](Papers/arxiv_2512_14403/TightFamilies.lean) | Section 1 upper-bound sharpness families (`tightFamilyOne`, `tightFamilyEven`, `tightFamilyOdd`, Equations (4)–(6)), exact cardinalities and sumsets, and asymptotic doubling limits |
| [Examples.lean](Papers/arxiv_2512_14403/Examples.lean) | Theorem 1.2 equality witnesses across all three dimension regimes (`mainIneq_tight_le_five`, `mainIneq_tight_even`, `mainIneq_tight_odd`) and concrete non-vacuity checks (`thm_Cd_main_nonvacuity`, `card_add_self_gt_const_mul_card_nonvacuity`, `modifiedStrongIneq_nonvacuity`) |
| [Permutohedron.lean](Papers/arxiv_2512_14403/Permutohedron.lean) | Section 6 permutohedron polytope (`permutohedron`, `extremePoints_permutohedron`), $C_{\lfloor d/2\rfloor}$ bound (`permutohedron_sumset_bound`, Eq. (22)), Lehmer-code coordinate compression to `staircaseBox d` and $C_{d-1}$ bound (`permutohedron_sumset_bound_improved`), and source discrepancy counterexamples/refutations |

## Main Results

- **Theorem 1.1 (`MainTheorem.lean`)**: `Papers.arxiv_2512_14403.thm_Cd_main` and `thm_Cd_main_space` establish $|A + A| \ge C_d (|A| - 2^d) + 3^d$ for every finite set $A$ of exponential Freiman dimension $d \ge 1$ in $\mathbb{R}^m$ (and in any real vector space $E$), where $C_d$ equals $2(3/2)^{d-1}$ for $d \le 5$, $2^{d/2 + 1} - 1$ for even $d \ge 6$, and $3 \cdot 2^{(d-1)/2} - 3/2$ for odd $d \ge 7$.
- **Theorem 1.2 (`MainTheorem.lean`)**: `Papers.arxiv_2512_14403.mainIneq` proves $\sum_{w \in \{0, 1, 2\}^k} y_w^{d-k} \ge C_d \sum_{u \in \{0, 1\}^k} x_u^{d-k}$ for all $0 \le k < d$ and monotone additive hypercube sequences `ValidCubeSeq k x y`.
- **Tightness & Non-Vacuity (`TightFamilies.lean`, `Examples.lean`)**: `tightFamilyOne_eq`, `tightFamilyOne_tendsto`, `tightFamilyEven_tendsto`, and `tightFamilyOdd_tendsto` show that $C_d$ is sharp in every dimension; `mainIneq_tight_le_five`, `mainIneq_tight_even`, and `mainIneq_tight_odd` give exact equality witnesses for Theorem 1.2; `thm_Cd_main_nonvacuity`, `card_add_self_gt_const_mul_card_nonvacuity`, and `modifiedStrongIneq_nonvacuity` verify Theorem 1.1 (including $d \ge 12$) and the modified strong inequalities on explicit non-degenerate witnesses.
- **Permutohedron Bounds (`Permutohedron.lean`)**: `permutohedron` and `extremePoints_permutohedron` identify the vertices of $P_d$; `permutohedron_sumset_bound` (and `_int`) proves the $C_{\lfloor d/2\rfloor}$ bound (Eq. (22)); `permutohedron_sumset_bound_improved` (and `_int`) upgrades the constant to $C_{d-1}$ via coordinate compression to the staircase down-set $\{0,\dots,d-1\} \times \cdots \times \{0\}$.

## Formalization Notes

Three mathematical discrepancies were identified in `A+A_cubes_arxiv.tex` (`arXiv:2512.14403`), and each is documented with compiling counterexamples, formal negations under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and verified repairs where applicable:

1. **Hypothesis range in Lemma 5.3 (`A+A_cubes_arxiv.tex:827–860`, `arXiv:2512.14403`)**:
   - *Source statement*: Stated for all $k \ge 3$ ($k < d$) with $D'_0 = D_0 - \binom{k}{2} - 2^{d-k+1} + 4$, $D'_1 = D_1 + 1$, $D'_2 = D_2 + 2^{d-k} - 1$, $D'_3 = D_3 - 2^{d-k} + 1$, and $D'_s = D_s$ for $s \ge 4$.
   - *Observation*: At $k = 3$, rule (1) selects $(1, 2, 3)$ and rule (3) at $l = 3$ selects $(2, 1, 3)$, modifying the same vector $e_1 + e_2 + e_3$ twice. At $k = 3, d = 4$, $x_u \equiv 1$, $y_w \equiv 2$, `ValidCubeSeq 3 x y` holds while $\sum y_w^1 = 54 < 56 = \sum_{s=0}^3 D'_s X_s$.
   - *Formalized witnesses & repair*: `Papers.arxiv_2512_14403.strongIneq3_counterexample_k3` and `Papers.arxiv_2512_14403.strongIneq3_false_at_k3` (`OddModifiedIneq.lean`); repaired for all $4 \le k < d$ in `Papers.arxiv_2512_14403.strongIneq3`. Because the paper only applies Lemma 5.3 at $(k, m) \in \{(5, 3), (6, 4), (7, 5)\}$ ($k \ge 5$), all downstream results hold.
   - *Downstream results omitted*: None.

2. **Redistribution coefficient in Subsection 5.2 (`A+A_cubes_arxiv.tex:734–745, 817–821`, `arXiv:2512.14403`)**:
   - *Source statement*: Claims one-step redistribution from $D_{k-m-2}$ to $D_{k-m-1}$ and $D_{k-m}$ succeeds whenever $f_1(k, m) \le 0$ (via $\frac{m+1}{k-m}(C_d - D_{k-m-1})$ on lines 735, 738, and 818).
   - *Observation*: Since $X_{k-m-1} \le \frac{m+2}{k-m-1} X_{k-m-2}$, the true coefficient multiplying $(C_d - D_{k-m-1})$ is $\frac{m+2}{k-m-1}$. At $(k, m) = (15, 8)$ ($d = 17$), $f_1(15, 8) = -87 \le 0$, whereas taking $x_u = \mathbf{1}_{|u| \le 7}$ and $y_w \equiv 2$ satisfies `ValidCubeSeq 15 x y` yet $\sum_{s \in \{5, 6, 7\}} (D_s - C_{17}) X_s = -65279.5 < 0$.
   - *Formalized witnesses & resolution*: Lemma 5.2 itself (`f_1(k, m) > 0` iff $(k, m)$ is in the 8-element list) is proved literally in `Papers.arxiv_2512_14403.kef_pos_iff` (`OddModified.lean`); the claimed one-step sufficiency is refuted in `Papers.arxiv_2512_14403.redistribution_step_counterexample_15_8` and `Papers.arxiv_2512_14403.redistribution_step_false` (`Permutohedron.lean`), and `Papers.arxiv_2512_14403.mainIneq_odd` uses the corrected numerator (`kefTrueInt`), placing $(15, 8)$ in the two-step redistribution branch (`mainIneq_odd_twoStep_cases`) alongside $(8, 5), (9, 5), (11, 6), (13, 7)$.
   - *Downstream results omitted*: None.

3. **Affine hypercube dimension inside permutohedron vertices (`A+A_cubes_arxiv.tex:969–970`, `arXiv:2512.14403`)**:
   - *Source statement*: Section 6 remarks that "any $k$-dimensional affine hypercube inside the vertex set of $P_d$ has dimension at most $d/2$."
   - *Observation*: Under the paper's notion of an affine copy of $\{0, 1\}^k$ (`ContainsParallelepiped`), the vertex set of $P_3$ contains a $2$-dimensional parallelepiped ($v_0 = (1, 2, 3)$, $v_1 = (1, -1, 0)$, $v_2 = (1, 1, -2)$) and the vertex set of $P_4$ contains an orthogonal $3$-dimensional parallelepiped ($v_0 = (1, 2, 3, 4)$, $v_1 = (1, -1, 0, 0)$, $v_2 = (0, 0, 1, -1)$, $v_3 = (2, 2, -2, -2)$) and has exponential Freiman dimension $3$.
   - *Formalized refutation & positive bounds*: `Papers.arxiv_2512_14403.permutohedron_three_contains_two_cube`, `Papers.arxiv_2512_14403.permutohedron_four_contains_three_cube`, `Papers.arxiv_2512_14403.permutohedron_dim_le_half_false`, `Papers.arxiv_2512_14403.permutohedron_even_dim_le_half_false`, and `Papers.arxiv_2512_14403.permutohedron_four_expFreimanDim` (`Permutohedron.lean`). Both positive Section 6 sumset results (`Papers.arxiv_2512_14403.permutohedron_sumset_bound`, Eq. (22), and `Papers.arxiv_2512_14403.permutohedron_sumset_bound_improved`) hold unconditionally.
   - *Downstream results omitted*: None.

*Minor notation notes (no change to theorem statements)*: In `A+A_cubes_arxiv.tex:271`, $N \in \mathbb{N}$ denotes positive integers $N \ge 1$ (`tightFamilyOne_expFreimanDim`, `tightFamilyEven_card`, `tightFamilyOdd_card`); at line 451 (Lemma 2.5 proof), $w = u \times \{1\}^{d-k}$ is intended; and at line 605 ($d = 5, k = 3$), the exact coefficient $D_3 = 25$ replaces $24$.
