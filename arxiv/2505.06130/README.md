# Powers of Commutators in Infinite Groups (`arXiv:2505.06130v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Daan Heus, *"Powers of commutators in infinite groups"* (`arXiv:2505.06130v1`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record formalization notes and statement discrepancies identified in the compiled LaTeX source (`main.tex`, `arXiv:2505.06130v1`, Daan Heus, *"Powers of commutators in infinite groups"*).

### 1. Denominator Typo in Fiber-Cardinality Formula (Lemma 3.5, `main.tex:397–401`)

- **Source location**: `main.tex`, lines 397–401 (Lemma 3.5).
- **Note**: For integers $k, l, m \ge 2$ and integers $0 < a < k$, $0 < b < l$ with $\frac{a}{k} + \frac{b}{l} < 1$, the statement prints
  $$\# \left\{z \in \frac{1}{m}\mathbb{Z}/\mathbb{Z} \,\middle|\, \left(\frac{a}{k}, \frac{b}{l}, z\right) \in S\right\} = \left\lceil m - \frac{am}{k} - \frac{bm}{k} \right\rceil - 1,$$
  writing $k$ instead of $l$ in the denominator of the third term (and repeating the same typo at the end of line 401 after writing $0 < c < m - \frac{am}{k} - \frac{bm}{l}$ earlier in the same sentence). The intended expression is $\lceil m - \frac{am}{k} - \frac{bm}{l} \rceil - 1$.
- **Lean counterexample & amended statement**:
  - At $(k, l, m, a, b) = (2, 6, 6, 1, 1)$, the hypotheses $0 < 1 < 2$, $0 < 1 < 6$, and $\frac{1}{2} + \frac{1}{6} = \frac{2}{3} < 1$ hold, and the unique element $z \in \frac{1}{6}\mathbb{Z}/\mathbb{Z}$ with $(\frac{1}{2}, \frac{1}{6}, z) \in S$ is $z = \frac{1}{6}$, so the true fiber cardinality is $1$.
  - The printed expression gives $\lceil 6 - \frac{1 \cdot 6}{2} - \frac{1 \cdot 6}{2} \rceil - 1 = \lceil 0 \rceil - 1 = -1$ (truncating to `0` in `ℕ`), whereas the repaired expression gives $\lceil 6 - \frac{1 \cdot 6}{2} - \frac{1 \cdot 6}{6} \rceil - 1 = \lceil 2 \rceil - 1 = 1$.
  - Formalized and verified in [`MainTheorems.lean`](Papers/arxiv_2505_06130/MainTheorems.lean) (`ceiling_lemma_misprint_counterexample_and_repair`) and [`PSL2RMultipliers.lean`](Papers/arxiv_2505_06130/PSL2RMultipliers.lean) (`card_fiber_openSimplexTorus`).

### 2. Boundary Case $s = 0$ in Piecewise Reduced-Word Formula (Proposition 6.1, `main.tex:695–700`)

- **Source location**: `main.tex`, lines 695–700 (Proposition 6.1).
- **Clarification**: The piecewise display defines $u_0 = \varphi(v_0) p_{\epsilon_1}$ and $u_{2s} = (p_{-\epsilon_{2s-1}})^{-1}\varphi(v_{2s})$, where $\epsilon_{2i+1} \in \{\pm 1\}$ is defined for $0 \le i < s$. When $s = 0$ (i.e., $v = v_0 \in G$ has reduced-word length $0$), no $\epsilon_{2i+1}$ indices exist and the reduced word of $\psi(v_0) = \varphi(v_0)$ is simply $(u_0) = (\varphi(v_0))$. In [`FreeProductTwist.lean`](Papers/arxiv_2505_06130/FreeProductTwist.lean) (`twistWord`, `evenLetter_twistWord_of_len_zero`, `evenLetter_twistWord_cases`), the $s = 0$ and $1 \le s$ cases are separated explicitly.

### 3. Hyperbolic Hypothesis $\frac{1}{k} + \frac{1}{l} + \frac{1}{m} < 1$ in Lemma 3.6 (`main.tex:407–425`)

- **Source location**: `main.tex`, lines 407–425 (Lemma 3.6).
- **Clarification**: Lemma 3.6 states that if $r \in M$ maps every element of $H \cap S$ of the form $(\frac{1}{k}, \frac{1}{l}, z)$ into $H \cap S$, then $\lceil m - \frac{m}{k} - \frac{m}{l} \rceil = \lceil m - \frac{r_k m}{k} - \frac{r_l m}{l} \rceil$, and if $m \ge \max\{k, l\}$, then $r \equiv 1 \pmod{\mathrm{lcm}(k, l)}$. Without the hyperbolic hypothesis $\frac{1}{k} + \frac{1}{l} + \frac{1}{m} < 1$, the fiber $\{z \in \frac{1}{m}\mathbb{Z}/\mathbb{Z} \mid (\frac{1}{k}, \frac{1}{l}, z) \in S\}$ can be empty (for example, at $(k, l, m) = (2, 3, 6)$ and $r = -1$), making the universal premise hold vacuously while both $\lceil m - \frac{m}{k} - \frac{m}{l} \rceil = \lceil m - \frac{r_k m}{k} - \frac{r_l m}{l} \rceil$ and $r \equiv 1 \pmod{\mathrm{lcm}(k, l)}$ fail. In [`PSL2RMultipliers.lean`](Papers/arxiv_2505_06130/PSL2RMultipliers.lean) (`unitsMap_eq_one_of_mem_simplexMultipliers`), the intended hypothesis $\frac{1}{k} + \frac{1}{l} + \frac{1}{m} < 1$ is included explicitly.

## Source & Attribution

- **Title**: *Powers of commutators in infinite groups*
- **Author(s)**: Daan Heus
- **Copyright**: Copyright © 2025 Daan Heus (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.06130 (`arXiv:2505.06130v1`); arXiv `math.GR` (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, lemmas, propositions, and main classification theorems in `main.tex` (`arXiv:2505.06130v1`) under standard Lean axioms:

1. **Main Quasi-Burnside Classification (`quasiBurnside_tfae`, Theorem 1.2)**: For integers $k, l, m \ge 2$ and $r \in (\mathbb{Z}/\mathrm{lcm}(k,l,m)\mathbb{Z})^*$, every group is $(k, l, m, r)$-quasi-Burnside if and only if $\mathrm{PSL}_2(\mathbb{R})$ is $(k, l, m, r)$-quasi-Burnside, if and only if $\frac{1}{k} + \frac{1}{l} + \frac{1}{m} \ge 1$ or $r \in \{\pm 1\}$.
2. **Main Quasi-Honda Classification (`quasiHonda_tfae`, Theorem 1.1)**: For integers $k, m \ge 2$ and $r \in (\mathbb{Z}/\mathrm{lcm}(k,m)\mathbb{Z})^*$, every group is $(k, m, r)$-quasi-Honda if and only if every group is $(k, k, m, r)$-quasi-Burnside or ($\gcd(k, m) \le 2$ and every group is $(k, k, m, r^*)$-quasi-Burnside), if and only if $\frac{2}{k} + \frac{1}{m} \ge 1$, $r \in \{\pm 1\}$, or ($\gcd(k, m) \le 2$ and $r^* \in \{\pm 1\}$).
3. **Finite Groups & Pride's Groups**: Burnside's Theorem VII (1911) on conjugacy-class structure constants (`burnside_theorem_vii`), finite groups are quasi-Burnside, quasi-Honda, and Honda (`isQuasiBurnside_and_isQuasiHonda_and_isHonda_of_finite`), torsion in free products (`CoprodI.isConj_of_of_isOfFinOrder`), and Pride's groups $P_n$ ($n \ge 2$) are quasi-Burnside and quasi-Honda (`isQuasiBurnside_prideGroup`, `isQuasiHonda_prideGroup`).
4. **$\mathrm{PSL}_2(\mathbb{R})$ Analysis**: Elliptic and hyperbolic conjugacy in $\mathrm{SL}_2(\mathbb{R})$ and $\mathrm{PSL}_2(\mathbb{R})$, Orevkov's triple-product criterion (`one_mem_prod_pslRotClass_iff`), Thompson's commutator theorem (`exists_commutatorElement_eq`), determination of $M_{\mathrm{PSL}_2(\mathbb{R})}$ (`burnsideMultipliers_psl2r_eq_pair`), failure of the hemi-Burnside property for $\frac{2}{k} + \frac{1}{m} \le 1$ (`exists_mul_eq_not_hemiBurnside_psl2r`), and Honda / quasi-Honda properties of $\mathrm{PSL}_2(\mathbb{R})$ (`isHonda_psl2r`, `isQuasiHonda_psl2r`).
5. **Universal Groups & Free-Product Normal Forms**: Semidirect-product decompositions $G_{k,m} \rtimes \langle a \rangle \simeq^* B_{k,k,m}$ and $(G_{k,m} * \langle b \rangle) \rtimes \langle a \rangle \simeq^* H_{k,m}$, embedding $B_{k,k,m} \hookrightarrow H_{k,m}$, van der Waerden's alternating reduced words in $G * \langle b \rangle$, length-preserving twisting automorphisms, and reduction of the $\tau^r$-twisted conjugacy equation to $G_{k,m}$.

See `## Formalization Notes` for a minor typographical denominator correction in Lemma 3.5 (`main.tex:397`).

## Section-to-Module Mapping

| Paper Section / Result (`main.tex`) | Lean Module (`Papers/arxiv-2505.06130/`) | Key Declarations |
|:--- |:--- |:--- |
| §1 Introduction (`Theorem 1.1`, `Theorem 1.2`) | [`MainTheorems.lean`](Papers/arxiv_2505_06130/MainTheorems.lean) | `quasiHonda_tfae`, `forall_isParamsQuasiHonda_iff_forall_isParamsQuasiBurnside`, `forall_isParamsQuasiHonda_iff_arithmetic`, `quasiBurnside_tfae` |
| §2 Definitions, Lemma 2.2, Props. 2.1, 2.3 | [`Defs.lean`](Papers/arxiv_2505_06130/Defs.lean) | `IsHonda`, `IsQuasiHonda`, `IsQuasiBurnside`, `IsParamsQuasiBurnside`, `IsParamsQuasiHonda`, `exists_pos_modEq_not_dvd`, `isHonda_of_isQuasiHonda_of_isOfFinOrder` |
| §2 Props. 2.4, 2.7, 2.11; Lemmas 2.8, 2.9 | [`MultiplierSubgroups.lean`](Papers/arxiv_2505_06130/MultiplierSubgroups.lean) | `IsParamsQuasiBurnside.isParamsQuasiHonda`, `quasiHondaMultipliers`, `quasiBurnsideMultipliers`, `burnsideMultipliers`, `bijective_unitsMap_pair_iff`, `rStar`, `isParamsQuasiHonda_rStar` |
| §2 Prop. 2.12 (`B_{k,l,m}`, `H_{k,m}`) | [`UniversalPresentations.lean`](Papers/arxiv_2505_06130/UniversalPresentations.lean) | `UniversalBurnsideGroup`, `UniversalBurnsideGroup.equivTriangleGroup`, `UniversalHondaGroup`, `forall_isParamsQuasiBurnside_iff`, `forall_isParamsQuasiHonda_iff` |
| §2 Prop. 2.5 (Burnside Thm. VII) & `(3) ⇒ (1)` | [`BurnsideFinite.lean`](Papers/arxiv_2505_06130/BurnsideFinite.lean) | `burnside_theorem_vii`, `isQuasiBurnside_of_finite`, `isHonda_of_finite`, `forall_isParamsQuasiBurnside_of_inv_sum_ge_one_or_abs_eq_one` |
| §2 Prop. 2.6 (Pride's groups $P_n$) | [`PrideGroups.lean`](Papers/arxiv_2505_06130/PrideGroups.lean) | `CoprodI.isConj_of_of_isOfFinOrder`, `PrideGroup`, `prideSemidirectEquiv`, `isQuasiBurnside_prideGroup`, `isQuasiHonda_prideGroup` |
| §3 `SL(2, ℝ)` conjugacy, Lemma 3.2 (`PSL^Tor`) | [`PSL2RConjugacy.lean`](Papers/arxiv_2505_06130/PSL2RConjugacy.lean), [`PSL2RElliptic.lean`](Papers/arxiv_2505_06130/PSL2RElliptic.lean) | `ratCircleToRealCircle`, `existsUnique_isConj_rotation_of_abs_trace_lt_two`, `isConj_of_trace_eq_of_two_lt_trace`, `pslRot`, `pslRotClass`, `pslRotClassRatEquiv` |
| §3 Lemma 3.3 (Orevkov) & Thompson Thm. 3 | [`PSL2ROrevkovThompson.lean`](Papers/arxiv_2505_06130/PSL2ROrevkovThompson.lean) | `one_mem_prod_pslRotClass_iff`, `exists_commutatorElement_eq` |
| §3 Lemma 3.4, Prop. 3.1(a), Lemmas 3.5–3.7 | [`PSL2RMultipliers.lean`](Papers/arxiv_2505_06130/PSL2RMultipliers.lean) | `torusTorsionSubgroup`, `openSimplexTorus`, `simplexMultipliers`, `burnsideClassTriplesPSL2REquiv`, `burnsideMultipliers_psl2r_eq_simplexMultipliers`, `card_fiber_openSimplexTorus`, `unitsMap_eq_one_of_mem_simplexMultipliers`, `unit_eq_one_of_Icc_mul_eq` |
| §3 Prop. 3.1(b), `(2) ⇒ (3)`, Props. 3.8, 3.9 | [`PSL2RHemiHonda.lean`](Papers/arxiv_2505_06130/PSL2RHemiHonda.lean) | `burnsideMultipliers_psl2r_eq_pair`, `one_le_sum_inv_or_eq_pm_one_of_isParamsQuasiBurnside_psl2r`, `hemiBurnsideMultipliers`, `exists_mul_eq_not_hemiBurnside_psl2r`, `isHonda_psl2r`, `isQuasiHonda_psl2r` |
| §4 Universal groups (`G_{k,m}`, `σ`, `τ`, Props. 4.1, 4.3; Lemmas 4.2, 4.4) | [`UniversalGroupStructure.lean`](Papers/arxiv_2505_06130/UniversalGroupStructure.lean) | `UniversalCyclicGroup`, `sigmaAut`, `tauAut`, `universalBurnsideSemidirectEquiv`, `universalHondaSemidirectEquiv`, `universalBurnsideToHonda_injective`, `inl_cyclicPrefixProd_eq`, `forall_isParamsQuasiBurnside_diag_iff_cyclic`, `forall_isParamsQuasiBurnside_rStar_iff_cyclic`, `forall_isParamsQuasiHonda_iff_cyclic`, `not_exists_cyclic_hemi_or_demi` |
| §5 Reduced words in $G * \langle b \rangle$ (Prop. 5.2, Lemma 5.3, Prop. 5.5, Lemma 5.6) | [`FreeProductWords.lean`](Papers/arxiv_2505_06130/FreeProductWords.lean), [`FreeProductCancel.lean`](Papers/arxiv_2505_06130/FreeProductCancel.lean) | `AltWord`, `ReducedWord`, `ReducedWord.evalEquiv`, `joinWords_isReduced_iff`, `wordLength_inv`, `middle_letters` |
| §6 Twisting automorphisms & elimination of $b$ (Props. 6.1, 6.2) | [`FreeProductTwist.lean`](Papers/arxiv_2505_06130/FreeProductTwist.lean) | `twistAut`, `toReducedWord_twistAut`, `wordLength_twistAut`, `exists_twistAut_mul_inv_eq_conj_iff` |
| §6 Lemma 6.3 & proof of Theorem 1.1 `(1) ⇔ (2)` | [`MainTheorems.lean`](Papers/arxiv_2505_06130/MainTheorems.lean) | `exists_tauAut_pow_mul_inv_eq_conj_iff`, `exists_tauAut_pow_mul_inv_eq_conj_iff_of_two_lt_gcd`, `quasiHonda_tfae` |
