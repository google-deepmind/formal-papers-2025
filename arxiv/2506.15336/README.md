# Conjugate Reversibility in Complex Special Linear Groups (`arXiv:2506.15336`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Conjugate Reversibility in Complex Special Linear Groups* by Krishnendu Gongopadhyay and Rahul Mondal.

## Formalization Notes

The notes below record four mathematical statement discrepancies encountered while formalizing Krishnendu Gongopadhyay and Rahul Mondal, *Conjugate Reversibility in Complex Special Linear Groups* (`arXiv:2506.15336`, compiled source `main.tex`), together with the corresponding compiling Lean counterexamples and sharp repaired characterizations in `namespace Papers.arxiv_2506_15336`.

---

### 1. Projective `PSL(n, ℂ)` Lift Existence (`Section 1`, `main.tex` lines 132–133)

#### Source Statement
In Section 1 (`main.tex`, lines 132–133), the paper writes:

> Note that an element $g$ in $\mathrm{PSL}(n, \mathbb{C})$ is $c$-reversible if one of the lifts $\tilde g$ in $\mathrm{SL}(n, \mathbb{C})$ is $c$-reversible. It is easy to see that if $g$ is $c$-reversible, then there is always a lift $\tilde g$ that is $c$-reversible.

#### Note
The converse assertion—that every $c$-reversible element of $\mathrm{PSL}(n, \mathbb{C})$ admits a $c$-reversible lift in $\mathrm{SL}(n, \mathbb{C})$—does not hold in general. In $\mathrm{PSL}(n, \mathbb{C}) = \mathrm{SL}(n, \mathbb{C}) / Z(\mathrm{SL}(n, \mathbb{C}))$, any two lifts of $g$ differ by a scalar matrix $\omega I_n$ with $\omega^n = 1$ (hence $|\omega| = 1$ and $\overline{\omega}^{-1} = \omega$). Replacing a lift $\tilde g$ by $\omega \tilde g$ multiplies both $h \tilde g h^{-1}$ and $\overline{\tilde g}^{-1}$ by $\omega$, leaving the projective scalar obstruction $\zeta \in \mu_n(\mathbb{C})$ in $h \tilde g h^{-1} = \zeta \overline{\tilde g}^{-1}$ invariant.

#### Counterexample and Repaired Characterization (`CentralizerAndPSL.lean`)
- **Counterexample (`pslLiftCounterexample`)**: Consider
  $$g_0 = \begin{bmatrix} 2i & 0 \\ 0 & -i/2 \end{bmatrix} \in \mathrm{SL}(2, \mathbb{C}), \qquad h = \begin{bmatrix} 0 & 1 \\ -1 & 0 \end{bmatrix} \in \mathrm{SL}(2, \mathbb{C}).$$
  Then $h g_0 h^{-1} = \mathrm{diag}(-i/2, 2i) = -\overline{g_0}^{-1}$, so the image $[g_0] \in \mathrm{PSL}(2, \mathbb{C})$ is $c$-reversible (`isCReversiblePSL_pslLiftCounterexample`). However, its only lifts in $\mathrm{SL}(2, \mathbb{C})$ are $\pm g_0$, which have traces $\pm \frac{3}{2}i$ while $\overline{\pm g_0}^{-1}$ have traces $\mp \frac{3}{2}i$; since trace is invariant under conjugation, neither lift is $c$-reversible (`not_isCReversible_of_mk_eq_pslLiftCounterexample`).
- **Sharp characterization (`isCReversiblePSL_mk_iff`)**: For $n > 0$ and $\tilde g \in \mathrm{SL}(n, \mathbb{C})$, $[\tilde g] \in \mathrm{PSL}(n, \mathbb{C})$ is $c$-reversible if and only if there exist $\zeta \in \mathbb{C}$ with $\zeta^n = 1$ and $h \in \mathrm{SL}(n, \mathbb{C})$ such that $h \tilde g h^{-1} = \zeta \overline{\tilde g}^{-1}$.

---

### 2. Subgroup and Coset Structure of the Extended Centralizer (`Section 2`, `main.tex` lines 261, 266, 269–281)

#### Source Statement
In Section 2 (`main.tex`, lines 246–281), for $g \in \mathrm{SL}(n, \mathbb{C})$, the paper defines the centralizer $Z(g) = \{h \in \mathrm{SL}(n, \mathbb{C}) \mid gh = hg\}$, the set of $c$-reversers $R(g) = \{h \in \mathrm{SL}(n, \mathbb{C}) \mid hgh^{-1} = \overline{g}^{-1}\}$, and $\mathcal{E}(g) = Z(g) \cup R(g)$, and states:
1. (`main.tex`, line 261): "It is easy to see that $\mathcal{E}(g)$ is a subgroup of $G$."
2. (`main.tex`, line 266): "$h_1 g h_1^{-1} = \bar{g}^{-1} = h_2 g h_2^{-1} \Rightarrow h_2 h_1^{-1} g (h_2 h_1^{-1})^{-1} = g \Rightarrow h_2 h_1^{-1} \in Z(g)$."
3. (`main.tex`, lines 269–281): "$Z(g)$ is a normal subgroup of the extended centralizer of $\mathcal{E}(g)$ of index atmost two."

#### Note
Because $x \mapsto \overline{x}^{-1}$ is twisted by complex conjugation, $h_1 g h_1^{-1} = h_2 g h_2^{-1}$ implies $h_1^{-1} h_2 \in Z(g)$, so $R(g)$ is a **left** coset $h_0 Z(g)$ rather than a right coset $Z(g) h_0$. Consequently, inside $\mathrm{SL}(n, \mathbb{C})$, $\mathcal{E}(g) = Z(g) \cup R(g)$ need not be closed under multiplication or inversion, and conjugation by elements of $R(g)$ need not preserve $Z(g)$.

#### Counterexamples and Repaired Characterizations (`CentralizerAndPSL.lean`)
- **Failure of subgroup closure (`extendedCentralizer_not_mul_closed`)**: For
  $$g = \begin{bmatrix} 1 & 1 + i \\ 0 & 1 \end{bmatrix} \in \mathrm{SL}(2, \mathbb{C}), \qquad h = \begin{bmatrix} e^{i\pi/4} & 0 \\ 0 & e^{-i\pi/4} \end{bmatrix} \in \mathrm{SL}(2, \mathbb{C}),$$
  we have $h \in R(g)$ (with $h \overline{h} = I$), whereas $h^2 = \mathrm{diag}(i, -i) \notin \mathcal{E}(g)$ and $h^{-1} \notin \mathcal{E}(g)$.
- **Failure of normality (`centralizer_not_conj_invariant_by_cReverser`)**: For
  $$g = \begin{bmatrix} 2 & -3i/2 \\ 0 & 1/2 \end{bmatrix} \in \mathrm{SL}(2, \mathbb{C}), \qquad h = \begin{bmatrix} 1 & 0 \\ i & 1 \end{bmatrix} \in \mathrm{SL}(2, \mathbb{C}),$$
  we have $h \in R(g)$ and $g \in Z(g)$, while $h g h^{-1} = \overline{g}^{-1} \notin Z(g)$.
- **Sharp characterizations**:
  - `cReverserSet_eq_leftCoset`: Whenever $h_0 \in R(g)$, $R(g) = h_0 Z(g)$.
  - `extendedCentralizerSet_isSubgroup_iff` and `centralizerSubgroup_normal_and_index_le_two`: $\mathcal{E}(g)$ is a subgroup of $\mathrm{SL}(n, \mathbb{C})$ if and only if $R(g) = \emptyset$ or there exists $h \in R(g)$ with $h^2 \in Z(g)$ and $h Z(g) h^{-1} = Z(g)$; in that case $Z(g)$ is normal in $\mathcal{E}(g)$ of index at most $2$.
  - `twistedExtendedCentralizer`, `centralizerSubgroup_normal_in_twistedExtendedCentralizer`, and `centralizerSubgroup_index_le_two_in_twistedExtendedCentralizer`: In the semidirect product $\mathrm{SL}(n, \mathbb{C}) \rtimes \mathbb{Z}/2\mathbb{Z}$ where the nontrivial element acts by entrywise complex conjugation (`conjMulAct`), the twisted extended centralizer is unconditionally a subgroup containing the embedded centralizer $Z(g)$ as a normal subgroup of index at most $2$.

---

### 3. Converse of the Characteristic and Minimal Polynomial Criterion (`Section 1`, `main.tex` lines 134–136; `Section 3`, `main.tex` lines 314–319)

#### Source Statement
Theorem `\label{CM}` (`main.tex`, lines 134–136; proof on lines 298–319) states:

> An element $A \in \mathrm{SL}(n, \mathbb{C})$ is $c$-reversible if and only if the minimal and characteristic polynomials of $A$ are $c$-reciprocal.

#### Note
Every $c$-reversible element $A \in \mathrm{SL}(n, \mathbb{C})$ has $c$-reciprocal characteristic and minimal polynomials (`IsCReversible.charpoly_and_minpoly_isCReciprocal`). However, the converse does not hold for $n \ge 8$: the characteristic polynomial $\chi_A$ and minimal polynomial $m_A$ record only the total algebraic multiplicity and the maximum Jordan block size at each eigenvalue $\lambda$, which do not uniquely determine the Jordan partition when an eigenvalue $\lambda$ with $|\lambda| \ne 1$ has algebraic multiplicity at least $4$.

#### Counterexample and Repaired Characterization (`JordanStructure.lean`)
- **Counterexample (`cmCounterexample`, `cmCounterexample_counterexample`)**: In $\mathrm{SL}(8, \mathbb{C})$, let
  $$A = J(2, 2) \oplus J(2, 2) \oplus J(1/2, 2) \oplus J(1/2, 1) \oplus J(1/2, 1) \in \mathrm{SL}(8, \mathbb{C}).$$
  Then $\chi_A(x) = (x - 2)^4 (x - 1/2)^4$ and $m_A(x) = (x - 2)^2 (x - 1/2)^2$ are both $c$-reciprocal, yet $A$ has two Jordan blocks of size $2$ at $\lambda = 2$ and only one Jordan block of size $2$ at $\overline{2}^{-1} = 1/2$, so $A$ is not $c$-reversible by Proposition `\label{JB}` (`isCReversible_iff_jordanBlocks_map_eq`).
- **Sharp characterization**:
  - `isCReversible_iff_charpoly_and_minpoly_isCReciprocal_of_rootMultiplicity_le_three`: If every non-unit-modulus eigenvalue of $A \in \mathrm{SL}(n, \mathbb{C})$ has algebraic multiplicity at most $3$, then $A$ is $c$-reversible if and only if both $\chi_A$ and $m_A$ are $c$-reciprocal.
  - `isCReversible_iff_charpoly_and_minpoly_isCReciprocal_of_le_four`: In particular, the biconditional holds unconditionally for all $n \le 4$ (preserving the application to Theorem `\label{CT}` in $\mathrm{SL}(4, \mathbb{C})$).

---

### 4. Loxodromic Case of the Dynamical Class Corollary (`Section 3`, `main.tex` lines 321–323)

#### Source Statement
Corollary `\label{EPL}` (`main.tex`, lines 321–323) states:

> Let $A \in \mathrm{SL}(n, \mathbb{C})$ such that $A$ is either elliptic, parabolic or loxodromic then $A$ is $c$-reversible.

#### Note
Every elliptic element (`IsElliptic.isCReversible`) and every parabolic element (`IsParabolic.isCReversible`) has all eigenvalues on the unit circle ($|\mu| = 1$, so $\overline{\mu}^{-1} = \mu$) and is therefore $c$-reversible. By Definition `\label{def:classification}(3)` (`main.tex`, line 116), however, a loxodromic element is any semisimple element of $\mathrm{SL}(n, \mathbb{C})$ having at least one eigenvalue of modulus $\ne 1$; its non-unit-modulus eigenvalues need not pair with their conjugate reciprocals $\overline{\lambda}^{-1}$.

#### Counterexample and Repaired Characterization (`JordanStructure.lean`)
- **Counterexample (`eplLoxodromicCounterexample`, `eplLoxodromicCounterexample_counterexample`)**: The diagonal matrix
  $$A = \mathrm{diag}(2, 1/4, 2) \in \mathrm{SL}(3, \mathbb{C})$$
  is semisimple with eigenvalue $2$ ($|2| \ne 1$), hence loxodromic, yet its characteristic polynomial $\chi_A(x) = (x - 2)^2 (x - 1/4)$ is not $c$-reciprocal, so $A$ is not $c$-reversible.
- **Sharp characterization (`isLoxodromic_isCReversible_iff_charpoly_isCReciprocal`)**: A loxodromic element $A \in \mathrm{SL}(n, \mathbb{C})$ is $c$-reversible if and only if its characteristic polynomial $\chi_A$ is $c$-reciprocal.

## Source & Attribution

- **Title**: *Conjugate Reversibility in Complex Special Linear Groups*
- **Author(s)**: Krishnendu Gongopadhyay, Rahul Mondal
- **Copyright**: Copyright © 2025 Krishnendu Gongopadhyay, Rahul Mondal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.15336 (`arXiv:2506.15336v1`; `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all compiled definitions, lemmas, propositions, theorems, and corollaries in `main.tex` (`arXiv:2506.15336`), isolated inside `namespace Papers.arxiv_2506_15336` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization builds on canonical matrix, polynomial, and Jordan normal form structures from `Mathlib`, `TauCeti`, and `PaperLib`:

- `Matrix.SpecialLinearGroup (Fin n) ℂ` (`SL(n, ℂ)`) and `Matrix.ProjectiveSpecialLinearGroup (Fin n) ℂ` (`PSL(n, ℂ)`),
- `Module.End.IsSemisimple`, `Polynomial.charpoly`, `minpoly`, and `Polynomial.resultant`,
- `PaperLib.LinearAlgebra.JordanNormalForm.Block` and `PaperLib.LinearAlgebra.JordanNormalForm.Canonical` (`Matrix.jordanFormBlock`, `Module.End.jordanBlocks`, `Matrix.exists_sl_conj_eq_iff_jordanBlocks_eq`).

Four statement discrepancies in Sections 1–3 of `arXiv:2506.15336` (concerning projective lifts in $\mathrm{PSL}(n, \mathbb{C})$, the subgroup structure of $\mathcal{E}(g) = Z(g) \cup R(g)$, the converse of the characteristic/minimal polynomial criterion for $n \ge 8$, and the loxodromic case of the dynamical class corollary) are resolved with compiling Lean counterexamples and sharp repaired characterizations; see `## Formalization Notes`.

## Module Map

| Source section (`main.tex`) | Lean module | Main results formalized |
|:--- |:--- |:--- |
| Section 1 (`lines 93–96, 107–126`) & Section 2 (`lines 206–243`) | [`Defs.lean`](Papers/arxiv_2506_15336/Defs.lean) | `IsCReciprocal`, `IsCReversible`, `IsStronglyCReversible`, `IsInvolutoryCSymmetry`, `IsElliptic`, `IsParabolic`, `IsLoxodromic`, `IsLoxoparabolic`, `classification_exhaustive_exclusive`, `IsRegular`, `IsKLoxodromic`, conjugacy invariance (`IsCReversible.conj`, `IsStronglyCReversible.conj`), involution product (`isStronglyCReversible_iff_exists_mul_involutoryCSymmetry`) |
| Section 1 (`lines 132–133`) & Section 2 (`lines 246–281`) | [`CentralizerAndPSL.lean`](Papers/arxiv_2506_15336/CentralizerAndPSL.lean) | Centralizer `centralizerSubgroup`, left coset `cReverserSet_eq_leftCoset`, subgroup criterion `extendedCentralizerSet_isSubgroup_iff`, semidirect-product subgroup `twistedExtendedCentralizer`, projective criterion `isCReversiblePSL_mk_iff`, and counterexamples `extendedCentralizer_not_mul_closed`, `centralizer_not_conj_invariant_by_cReverser`, `pslLiftCounterexample` |
| Section 3 (`\label{JB}`, `lines 285–325`) | [`JordanStructure.lean`](Papers/arxiv_2506_15336/JordanStructure.lean) | Jordan block partition (`isCReversible_iff_jordanBlocks_map_eq`, `isCReversible_iff_exists_jordanBlocks_partition`), polynomial criterion (`IsCReversible.charpoly_and_minpoly_isCReciprocal`, `isCReversible_iff_charpoly_and_minpoly_isCReciprocal_of_rootMultiplicity_le_three`, `cmCounterexample`), dynamical corollaries (`IsElliptic.isCReversible`, `IsParabolic.isCReversible`, `isLoxodromic_isCReversible_iff_charpoly_isCReciprocal`, `eplLoxodromicCounterexample`) |
| Section 3 (`\label{BL1}`, `lines 328–594`) | [`StrongReversibility.lean`](Papers/arxiv_2506_15336/StrongReversibility.lean) | Binomial identities (`binomial_identity_one`, `binomial_identity_two`), explicit block symmetries (`jordanBlockCSymmetry`, `jordanBlockCSymmetry_four_example`, `jordanPairCSymmetry`), and equivalence of `c`-reversibility and strong `c`-reversibility (`isCReversible_iff_isStronglyCReversible`) |
| Section 4 (`\label{RT}`, `lines 139–162, 596–680`) | [`ResultantCharacterization.lean`](Papers/arxiv_2506_15336/ResultantCharacterization.lean) | Resultant `charpolyDerivResultant`, pairwise root-difference factorizations, determinant phase cancellation, and sign characterization (`isRegular_even_isKLoxodromic_iff_resultant_pos`, `isRegular_odd_isKLoxodromic_iff_resultant_neg`, `not_isRegular_iff_resultant_eq_zero`) |
| Section 4 (`\label{CT}` intro & parts (1)–(2), `lines 169–188, 685–737`) | [`SL4NormalForms.lean`](Papers/arxiv_2506_15336/SL4NormalForms.lean) | Coefficient reciprocity (`sl4_charpoly_isCReciprocal_iff`, `not_isCReversible_of_coeff_ne`), bounded trace sequence equivalence (`hasBoundedTraceSeq_iff_forall_root_norm_eq_one`), part (1) (`sl4_isCReversible_of_hasBoundedTraceSeq`), and part (2) (`sl4_isCReversible_of_not_hasBoundedTraceSeq_of_minpoly_natDegree_ne_three`) |
| Section 4 (`\label{CT}` part (3), `lines 189–201, 738–855`) | [`SL4Characterization.lean`](Papers/arxiv_2506_15336/SL4Characterization.lean) | Degree-`3` minimal polynomial dichotomy (`sl4_deg3_jordanBlocks_dichotomy`), part (3)(a) (`sl4_isCReversible_of_minpoly_natDegree_eq_three_of_re_im_ne_zero`), part (3)(b) (`sl4_isCReversible_iff_of_minpoly_natDegree_eq_three_of_trace_im_eq_zero`, `sl4_isCReversible_iff_of_minpoly_natDegree_eq_three_of_trace_re_eq_zero`), and concrete witnesses (`sl4_characterization_witnesses`) |
| Umbrella module | [`../arxiv-2506.15336.lean`](Papers/arxiv_2506_15336/) | Re-exports all seven formalization modules |
| Statement discrepancies | `## Formalization Notes` | Detailed analysis, Lean counterexamples, and amended statements for Sections 1–3 |
