# Robustness of Infinite Frames and Besselian Structures (`arXiv:2502.09862`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Robustness of infinite frames and Besselian structures*
- **Author(s)**: Shankhadeep Mondal, Geetika Verma, Ram Narayan Mohapatra
- **Copyright**: Copyright © 2025 Shankhadeep Mondal, Geetika Verma, Ram Narayan Mohapatra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.09862 (`arXiv:2502.09862v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of every compiled
definition, theorem, proposition, corollary, remark, and display identity in
`main.tex`, proved strictly under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with no extra axioms or megatheorems.

All results are stated on canonical `Mathlib` and `PaperLib` Hilbert-space and frame
carriers (`InnerProductSpace.IsBesselFamily`, `InnerProductSpace.IsHilbertFrame`,
`InnerProductSpace.IsParsevalFrame`, `analysisCLM`, `synthesisCLM`, `frameCLM`,
`frameEquiv`, `dualFamily`, `ContinuousLinearMap.posSqrt`, `HilbertBasis`, `lp`, and
`Submodule.starProjection`) over an arbitrary scalar field `[RCLike 𝕜]` (covering both
`ℝ` and `ℂ`).

Four compiled-source statements (Theorem 4.1, Proposition 4.5 / Corollary 4.6 under the
standard excess definition, Proposition 4.9's Besselian conclusion, and Proposition 4.10
for non-Parseval frames) require sharp hypotheses or disambiguation; for each, this
formalization commits both an explicit counterexample on $\ell^2(\mathbb{N}, \mathbb{C})$
and the sharp repaired theorem(s), documented in detail in [Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv-2502.09862.lean`](Papers/arxiv_2502_09862/): Umbrella re-export module.
- [`Defs.lean`](Papers/arxiv_2502_09862/Defs.lean): Core frame predicates (`IsFrame`, `IsDualFrame`,
  `IsExactFrame`, `SatisfiesMRC`, `IsErasureRobust`, `HasUniversalExpansionExcess`,
  `frameExcess`, `IsBesselianFrame`, `IsUncondBesselianFrame`), restriction and splitting
  API, finite-rank invertibility (`satisfiesMRC_iff_isUnit_complFrameCLM`,
  `satisfiesMRC_iff_isFrame_compl`), exact-frame bijectivity
  (`isExactFrame_bijective_synthesisCLM`, `isExactFrame_bijective_analysisCLM`), and
  dual-frame symmetry/perturbation characterizations.
- [`MRC.lean`](Papers/arxiv_2502_09862/MRC.lean): Section 3 (Minimal Redundancy Condition) — Theorem 3.1
  (`dualFamily_complFrameCLM_eq`, `satisfiesMRC_dualFamily_iff`), Theorem 3.2
  (`unitary_complFrameCLM_eq`, `satisfiesMRC_unitary_iff`), Proposition 3.3
  (`dual_complFrameCLM_eq`, `satisfiesMRC_dual_iff_isUnit_perturbation`), Corollary 3.4
  (`satisfiesMRC_dualFamily_iff_isUnit_sub`), and explicit infinite-dimensional witnesses
  on $\ell^2(\mathbb{N}, \mathbb{C})$.
- [`ErasureRobustness.lean`](Papers/arxiv_2502_09862/ErasureRobustness.lean): Section 4 (Robustness of Erasures) —
  Theorem 4.1 (`existsUnique_tail_coeff_of_isExactFrame`,
  `range_analysisCLM_eq_ker_gammaOp`, `counterexample_thm4_1_excess_two`), Proposition 4.2
  (`linearIndependent_cols_of_range_eq_ker`), Proposition 4.3
  (`isHilbertFrame_orthogonalProjection`, `isErasureRobust_orthogonalProjection`),
  Theorem 4.4 (`isErasureRobust_unitary_iff`), Proposition 4.5 & Corollary 4.6
  (`hasUniversalExpansionExcess_iff_isErasureRobust`,
  `hasUniversalExpansionExcess_iff_ordered`,
  `satisfiesMRC_and_isErasureRobust_of_hasUniversalExpansionExcess`,
  `counterexample_standardExcess_one_not_erasureRobust`,
  `counterexample_erasureRobust_one_standardExcess_ne_one`).
- [`BesselianErasure.lean`](Papers/arxiv_2502_09862/BesselianErasure.lean): Subsection 4.1 (Bridging sets &
  Besselian frames) — bridge matrix `bridgeMatrix` and nilpotent reduced-error operator
  (`reducedErrorCLM_comp_self_eq_zero`, `isUnit_partialReconCLM_add_bridgingSupplementCLM`),
  Remark 4.7 (`exists_isBridgeSet_iff_satisfiesMRC`,
  `exists_isBridgeSet_dualFamily_iff_satisfiesMRC`), Theorem 4.8
  (`isErasureRobust_one_iff_exists_nonzero_memℓp_hasSum_zero` via Baire category,
  `besselianFrame_isErasureRobust_one_iff`,
  `besselianFrame_isErasureRobust_one_iff_ordered`), Proposition 4.9
  (`orthogonalProjection_hilbertBasis_isErasureRobust_one_tfae`,
  `besselian_orthogonalProjection_hilbertBasis_isErasureRobust_one_tfae`,
  `counterexample_prop4_9_not_besselian`, `witness_besselian_erasureRobust_one`).
- [`NaimarkRepresentation.lean`](Papers/arxiv_2502_09862/NaimarkRepresentation.lean): Subsection 4.1 (Naimark
  dilation & unitary representation) — positive square roots `frameSqrtCLM`,
  `frameInvSqrtCLM`, canonical Parseval frame `canonicalParseval`, Naimark dilation
  (`naimarkDilation_of_isParsevalFrame`, `naimarkDilation_of_isHilbertFrame`), frame norm
  identity (`norm_sq_eq_tsum_naimark_inner_sq`, `norm_sq_eq_tsum_hilbertBasis_naimark`),
  and Proposition 4.10 (`parsevalFrame_unitarily_equivalent_naimark_expansion`,
  `exists_naimarkDilation_unitarily_equivalent_of_isParsevalFrame`,
  `canonicalParseval_unitarily_equivalent_naimark_expansion`,
  `exists_naimarkDilation_unitarily_equivalent_canonicalParseval`,
  `counterexample_prop4_10_non_parseval`).

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) (in `Papers.arxiv_2502_09862`) | Status |
| :--- | :--- | :--- |
| §2 Dual frame & canonical perturbation (`L100-104`) | `IsDualFrame`, `isDualFrame_symm`, `dualFrame_sub_dualFamily_orth` | Proved |
| §3 MRC ↔ frame complement (`L129`) | `SatisfiesMRC`, `satisfiesMRC_iff_isFrame_compl`, `satisfiesMRC_iff_isUnit_complFrameCLM` | Proved |
| Theorem 3.1 (`L138-149`) | `dualFamily_complFrameCLM_eq`, `satisfiesMRC_dualFamily_iff` | Proved |
| Theorem 3.2 (`L153-155`) | `unitary_complFrameCLM_eq`, `satisfiesMRC_unitary_iff` | Proved |
| Proposition 3.3 (`L167-180`) | `dual_complFrameCLM_eq`, `satisfiesMRC_dual_iff_isUnit_perturbation` | Proved (generalized to all finite `Λ`) |
| Corollary 3.4 (`L182-187`) | `satisfiesMRC_dualFamily_iff_isUnit_sub` | Proved |
| Theorem 4.1 (`L211-238`) | `existsUnique_tail_coeff_of_isExactFrame`, `range_analysisCLM_eq_ker_gammaOp`, `counterexample_thm4_1_excess_two` | Repaired + counterexample ([Formalization Notes](#formalization-notes) §1) |
| Proposition 4.2 (`L243-257`) | `linearIndependent_cols_of_range_eq_ker` | Proved |
| Proposition 4.3 (`L265-272`) | `isHilbertFrame_orthogonalProjection`, `isErasureRobust_orthogonalProjection` | Proved |
| Theorem 4.4 (`L276-278`) | `isErasureRobust_unitary_iff` | Proved |
| Proposition 4.5 (`L300-311`) | `hasUniversalExpansionExcess_iff_isErasureRobust`, `hasUniversalExpansionExcess_iff_ordered`, `counterexample_standardExcess_one_not_erasureRobust`, `counterexample_erasureRobust_one_standardExcess_ne_one` | Repaired + counterexamples ([Formalization Notes](#formalization-notes) §2) |
| Corollary 4.6 (`L313-317`) | `satisfiesMRC_and_isErasureRobust_of_hasUniversalExpansionExcess` | Proved under Def A ([Formalization Notes](#formalization-notes) §2) |
| Remark 4.7 & eq. (4.3) (`L322-348`) | `bridgeMatrix`, `IsBridgeSet`, `reducedErrorCLM_comp_self_eq_zero`, `exists_isBridgeSet_iff_satisfiesMRC`, `exists_isBridgeSet_dualFamily_iff_satisfiesMRC` | Proved |
| Theorem 4.8 (`L360-397`) | `isErasureRobust_one_iff_exists_nonzero_memℓp_hasSum_zero`, `besselianFrame_isErasureRobust_one_iff`, `besselianFrame_isErasureRobust_one_iff_ordered` | Proved (generalized to all frames via Baire category) |
| Proposition 4.9 (`L406-423`) | `orthogonalProjection_hilbertBasis_isErasureRobust_one_tfae`, `besselian_orthogonalProjection_hilbertBasis_isErasureRobust_one_tfae`, `counterexample_prop4_9_not_besselian`, `witness_besselian_erasureRobust_one` | Repaired + counterexample ([Formalization Notes](#formalization-notes) §3) |
| §4.1 Norm identity (`L425-428`) | `naimarkDilation_of_isHilbertFrame`, `norm_sq_eq_tsum_naimark_inner_sq`, `norm_sq_eq_tsum_hilbertBasis_naimark` | Proved |
| Proposition 4.10 (`L433-441`) | `parsevalFrame_unitarily_equivalent_naimark_expansion`, `canonicalParseval_unitarily_equivalent_naimark_expansion`, `counterexample_prop4_10_non_parseval` | Repaired + counterexample ([Formalization Notes](#formalization-notes) §4) |

## Formalization Notes

Source paper: Shankhadeep Mondal, Geetika Verma, and Ram Narayan Mohapatra,
*Robustness of infinite frames and Besselian structures* (`arXiv:2502.09862`,
compiled source `main.tex`).

Every counterexample below is formally proved in Lean 4 under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) on genuine infinite-dimensional Hilbert
space frames in $\ell^2(\mathbb{N}, \mathbb{C})$, and every affected result is
accompanied by its sharp repaired formalization.

---

### 1. Theorem 4.1 (`main.tex:211-238`): Exact-tail hypothesis required for $T\mathcal{H} = \mathcal{N}(\Gamma_F)$

- **Compiled statement**: Prior to Theorem 4.1 (`main.tex:211`), the text asserts that
  if $F = \{f_i\}_{i=1}^\infty$ is an $m$-erasure robust frame for $\mathcal{H}$, then
  the tail $\{f_i\}_{i=m+1}^\infty$ is an exact frame (basis) for $\mathcal{H}$, giving
  unique expansion coefficients $\{d_{i,j}\}_{j \ge m+1}$ for $1 \le i \le m$ and
  concluding $T\mathcal{H} = \mathcal{N}(\Gamma_F)$ (`main.tex:225-227`).
- **Discrepancy**: $m$-erasure robustness guarantees that $\{f_i\}_{i=m+1}^\infty$ is
  a *frame* for $\mathcal{H}$, not necessarily an *exact* frame. Whenever the tail
  retains positive excess (for instance, an excess-$2$ frame with $m = 1$), the tail
  expansion coefficients are non-unique and the $m$-row operator $\Gamma_F$ has strictly
  larger kernel than the range of the analysis operator $T$.
- **Formal counterexample**:
  `Papers.arxiv_2502_09862.counterexample_thm4_1_excess_two`
  (`Papers/arxiv-2502.09862/ErasureRobustness.lean`) constructs an explicit $1$-erasure
  robust frame $f : \mathbb{N} \to \ell^2(\mathbb{N}, \mathbb{C})$ (consisting of two
  geometric vectors $v_2 = (2^{-(k+1)})$ and $v_3 = (3^{-(k+1)})$ prepended to the
  standard orthonormal basis) whose tail $\{f_j\}_{j \ge 1}$ is not exact, and proves
  that $\mathrm{range}(\Theta_f) \neq \ker(\Gamma_d)$ for *every* $1$-row expansion
  operator $\Gamma_d$ associated to an $\ell^2$ tail expansion of $f_0$.
- **Sharp repair**: Assuming explicitly that the tail $\{f_j\}_{j \ge m}$ is an exact
  frame (`IsExactFrame`), both uniqueness of the tail coefficients
  (`Papers.arxiv_2502_09862.existsUnique_tail_coeff_of_isExactFrame`) and the exact
  characterization $\mathrm{range}(\Theta_f) = \ker(\Gamma_d)$
  (`Papers.arxiv_2502_09862.range_analysisCLM_eq_ker_gammaOp`) hold. (Note also that
  Proposition 4.2, `linearIndependent_cols_of_range_eq_ker`, holds directly for any
  $m$-erasure robust frame without requiring tail exactness.)

---

### 2. Section 4 (`main.tex:281-288`), Proposition 4.5 (`main.tex:300-311`), and Corollary 4.6 (`main.tex:313-317`): Inequivalence of the two excess definitions

- **Compiled statement**: Lines `main.tex:281-288` introduce two definitions of "excess
  $m$" linked by "In other words":
  - **Definition A (`main.tex:281-284`)**: for every subset $\Lambda \subset \mathbb{N}$
    with $|\Lambda| = m$ and every $i \in \Lambda$, $f_i = \sum_{j \notin \Lambda} a_{ij} f_j$
    (`HasUniversalExpansionExcess`).
  - **Definition B (`main.tex:287`)**: the standard Balan–Casazza–Heil–Landau excess
    $\mathcal{E}(F) = \sup\{|\alpha| : \alpha \subset F,\ \overline{\mathrm{span}}(F \setminus \alpha) = \overline{\mathrm{span}}(F)\}$
    (`frameExcess`).
  Proposition 4.5 (`main.tex:300-303`) then asserts that $F$ has excess $m$ if and only
  if $F_{\Lambda^c}$ is a frame for every $\Lambda$ with $|\Lambda| = m$, and
  Corollary 4.6 (`main.tex:313-317`) deduces $m$-erasure robustness.
- **Discrepancy**: Definitions A and B are inequivalent, and under the standard excess
  $\mathcal{E}(F)$ (Definition B) both implications of Proposition 4.5 (as well as
  Corollary 4.6) fail:
  1. A frame with standard excess $\mathcal{E}(F) = 1$ need not be $1$-erasure robust
     (duplicating a single basis vector yields excess $1$, yet removing any other basis
     vector breaks completeness).
  2. A $1$-erasure robust frame can have standard excess $\mathcal{E}(F) \ge 2$ (hence
     $\mathcal{E}(F) \neq 1$).
  (Additionally, in the proof of Proposition 4.5 at `main.tex:308`, the step
  $|\langle f, \sum_{j \in \Lambda^c} a_{ij} f_j \rangle|^2 = \sum_{j \in \Lambda^c} |a_{ij}|^2 |\langle f, f_j \rangle|^2$
  omits cross-terms/Cauchy–Schwarz.)
- **Formal counterexamples**:
  - `Papers.arxiv_2502_09862.counterexample_standardExcess_one_not_erasureRobust`
    (`Papers/arxiv-2502.09862/ErasureRobustness.lean`): proves that duplicating $e_0$
    in $\ell^2(\mathbb{N}, \mathbb{C})$ gives a frame with `frameExcess = 1` that is
    neither $1$-erasure robust nor of universal expansion excess $1$.
  - `Papers.arxiv_2502_09862.counterexample_erasureRobust_one_standardExcess_ne_one`
    (`Papers/arxiv-2502.09862/ErasureRobustness.lean`): proves that the excess-$2$
    frame from Item 1 is $1$-erasure robust (and has universal expansion excess $1$)
    while satisfying `2 ≤ frameExcess` and `frameExcess ≠ 1`.
- **Sharp repair**: Under Definition A (`HasUniversalExpansionExcess`), both
  Proposition 4.5 (`hasUniversalExpansionExcess_iff_isErasureRobust` and its ordered-sum
  variant `hasUniversalExpansionExcess_iff_ordered`) and Corollary 4.6
  (`satisfiesMRC_and_isErasureRobust_of_hasUniversalExpansionExcess`) hold unconditionally,
  proved via the finite-rank MRC characterization (`satisfiesMRC_iff_isFrame_compl`).

---

### 3. Proposition 4.9 (`main.tex:406-423`): Conditions (ii)/(iii) do not imply that $\{P e_i\}$ is Besselian

- **Compiled statement**: For an orthonormal basis $\{e_i\}_{i=1}^\infty$ of
  $\mathcal{H}$ and an orthogonal projection $P$, Proposition 4.9 (`main.tex:406-414`)
  claims equivalence of:
  (i) $\{P e_i\}_{i=1}^\infty$ is a *Besselian* frame robust to $1$-erasure;
  (ii) there exists an everywhere-nonzero sequence $\{a_i\} \in \ell^2$ with
       $\sum_{i=1}^\infty a_i P e_i = 0$;
  (iii) there exists $f \in (I - P)\mathcal{H}$ with $\langle f, e_i \rangle \neq 0$
        for all $i$.
- **Discrepancy**: While $\{P e_i\}_{i=1}^\infty$ is always a Parseval frame for
  $P\mathcal{H}$, conditions (ii) and (iii) only imply that $\{P e_i\}$ is $1$-erasure
  robust—they do *not* imply that $\{P e_i\}$ is Besselian when
  $\dim((I - P)\mathcal{H}) = \infty$ (by Holub's characterization, Besselian frames
  have finite excess).
- **Formal counterexample**:
  `Papers.arxiv_2502_09862.counterexample_prop4_9_not_besselian`
  (`Papers/arxiv-2502.09862/BesselianErasure.lean`) takes the infinite-dimensional
  closed paired-block subspace $K = \{x \in \ell^2(\mathbb{N}, \mathbb{C}) : \forall k,\ x(2k) = x(2k+1)\}$
  and standard orthonormal basis $e$. It proves that conditions (iii) and (ii) hold and
  that $\{P_K e_i\}$ is a $1$-erasure robust Parseval frame for $K$, yet $\{P_K e_i\}$
  is *not* Besselian: the alternating sequence $a(2k) = (k+1)^{-1/2}$,
  $a(2k+1) = -(k+1)^{-1/2}$ lies outside $\ell^2(\mathbb{N})$ (by divergence of the
  harmonic series) while its ordered partial sums $\sum_{i < N} a_i P_K e_i$ converge
  to $0$.
- **Sharp repairs**:
  - **Repair (a)** (`orthogonalProjection_hilbertBasis_isErasureRobust_one_tfae`):
    dropping the word "Besselian" from (i), $1$-erasure robustness of the Parseval frame
    $\{P e_i\}$, condition (ii), and condition (iii) are equivalent for every closed
    subspace $K$ and orthonormal basis $e$.
  - **Repair (b)** (`besselian_orthogonalProjection_hilbertBasis_isErasureRobust_one_tfae`):
    assuming as a standing hypothesis that $\{P e_i\}$ is a Besselian frame for $K$,
    conditions (i), (ii) (with ordered convergence), and (iii) are equivalent. Joint
    non-vacuity on an infinite-dimensional subspace is witnessed by
    `witness_besselian_erasureRobust_one`.

---

### 4. Proposition 4.10 (`main.tex:433-441`): Unitary equivalence requires a Parseval frame (or the canonical Parseval frame $S_F^{-1/2} F$)

- **Compiled statement**: Proposition 4.10 (`main.tex:433-435`) states that for any
  Besselian frame $F = \{f_i\}_{i=1}^\infty$ and any orthonormal basis
  $\{\phi_j\}_{j=1}^\infty$ of $\mathcal{H}$, $F$ is unitarily equivalent to
  $\{\sum_{j=1}^\infty \langle e_i, \phi_j \rangle e_j\}_{i=1}^\infty$, with the proof
  (`main.tex:437`) invoking a Naimark dilation $P e_i = f_i$.
- **Discrepancy**: Naimark's dilation theorem yields $P e_i = f_i$ precisely for
  *Parseval* frames (whereas for a general frame $F$, as written in `main.tex:425`,
  Naimark dilation applies to the canonical Parseval frame $S_F^{-1/2} F$). Since
  $\|\sum_j \langle e_i, \phi_j \rangle e_j\|^2 = \sum_j |\langle e_i, \phi_j \rangle|^2 \le \|e_i\|^2 = 1$,
  no unitary operator can map a frame element with $\|f_i\| > 1$ to such an expansion.
- **Formal counterexample**:
  `Papers.arxiv_2502_09862.counterexample_prop4_10_non_parseval`
  (`Papers/arxiv-2502.09862/NaimarkRepresentation.lean`) takes the scaled orthonormal
  basis $f_i = 2 \phi_i$ on $\ell^2(\mathbb{N}, \mathbb{C})$, proves it is a $(4,4)$
  Besselian frame, and proves that for *every* ambient Hilbert space $\mathcal{H}'$,
  isometric embedding $\iota : \mathcal{H} \to \mathcal{H}'$, orthonormal basis $e$ of
  $\mathcal{H}'$, and unitary $T : \mathcal{H} \simeq \mathcal{H}'$, the expansion
  $T f_i = \sum_j \langle \iota \phi_j, e_i \rangle e_j$ fails.
- **Sharp repairs**:
  - **Repair (a)** (`parsevalFrame_unitarily_equivalent_naimark_expansion`,
    `exists_naimarkDilation_unitarily_equivalent_of_isParsevalFrame`): holds verbatim
    for every Parseval frame $F$.
  - **Repair (b)** (`canonicalParseval_unitarily_equivalent_naimark_expansion`,
    `exists_naimarkDilation_unitarily_equivalent_canonicalParseval`): holds for the
    canonical Parseval frame $S_F^{-1/2} F$ of every Hilbert frame $F$.
