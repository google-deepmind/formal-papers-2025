# Geometry of Dyadic Polygons II: Isomorphisms of Dyadic Triangles (`arXiv:2510.07244`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of A. Mućka and A. B. Romanowska, *"Geometry of dyadic polygons II: isomorphisms of dyadic triangles"* (`arXiv:2510.07244`, source file `AMAR2_GDP2__ArXiv.tex`).

## Source & Attribution

- **Title**: *Geometry of dyadic polygons II: isomorphisms of dyadic triangles*
- **Author(s)**: A. Mućka, A. B. Romanowska
- **Copyright**: Copyright © 2025 A. Mućka, A. B. Romanowska (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.07244 (`arXiv:2510.07244v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All sections, definitions, lemmas, propositions, theorems, corollaries, examples, remarks, Question 5.22, and the geometric content of Figures `F:1` and `F:2` in `AMAR2_GDP2__ArXiv.tex` are formalized cleanly inside `namespace Papers.arxiv_2510_07244` strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero imported external megatheorems and zero `sorry`s.

Four minor literal statement discrepancies found in the source preprint are formally disproved via concrete counterexamples under standard Lean axioms and proved in sharp repaired form; see [Formalization Notes](#formalization-notes).

## Shared Foundations

- `PaperLib.Data.Rat.DyadicRing`: dyadic ring API (`Dyadic`), odd integer divisibility in `𝔻`, and 2-adic gcd/rational-range characterizations.
- `PaperLib.Geometry.Convex.Polytope.DyadicMode`: commutative binary modes (`Convex.IsCommBinaryMode`), homomorphisms (`Convex.IsCommBinaryModeHom`), and isomorphisms (`Convex.CommBinaryModeEquiv`).
- `TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic`: presentation recognition (`TauCeti.dihedralGroupMulEquiv`) for `D_3 ≃* S_3`.

## Module Map

| Module | Sections | Main Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2510_07244.lean` | Umbrella | Public export of all paper modules |
| `Defs.lean` | §§2–3 | `DyadicPlane`, `DyadicAffineGroup`, `CBModeIso`, `dyadicInterval`, `dyadicSegment`, `dyadicTriangleSet`, `hatTriangle`, `rightHat`, `pointedTriangle`, `triangleArea`, encoding parameters |
| `IntervalsAndHulls.lean` | §§2, 3.1 | Convex hulls, extreme points of intervals and 2-simplices, dyadic interval classification |
| `AffineGroups.lean` | §§2, 3.1, 4 | Dyadic affine operations `dyadicAffineOp`, `rowAffineEquiv`, interior step lemmas |
| `AffineExtension.lean` | §4 | Vertex permutation lemma (`cbModeIso_perm_points`), unique affine extension (`existsUnique_affineEquiv_of_cbModeIso`, `cbModeIso_iff_exists_affineEquiv`) |
| `SideTypesAndBoundary.lean` | §§3.2, 4 | Side types (`sideType`), Pythagoras/gcd formula (`sideType_int_vec_of_odd_gcd`), boundary types (`boundaryType`), equal-or-opposite invariance |
| `HatReductions.lean` | §§3.2–4 | Reductions to hats, representative hats, `κ`-reflection (`kappaIso`), even-parameter hats, area transformation (`triangleArea_cbModeIso_eq_of_almostRep`) |
| `RepresentativeHats.lean` | §§3.2–4 | `T:reprhats`, `C:nonisomhats`, pointed encoding characterization (`T:charactdyadtrs`), necessary invariants (`prop_necconds`) |
| `TriangleAut.lean` | §5 | `TriangleAut`, vertex-permutation embedding `autPermHom`, `|Aut(T)| ∈ {1, 2, 3, 6}`, conjugation and `ZMod 2`/`ZMod 3`/`D_3` recognition |
| `AutomorphismsBasic.lean` | §§5.1–5.2 | Simplex uniqueness, `L:autssimplex`, `L:mmm`, `L:sidetypes`, `C:difftypes`, `C:twoequal`, `Ex:rrm`, `P:sixauts`, Remark 5.8, and right-hat classification (Prop. 5.9) |
| `AutomorphismsTwoEqual.lean` | §5.3 | `C:double`, `L:autfixB`, `C:rrm`, `T_{15,9,21}`, `L:autfixA`, `C:msm`, Remark L694–697 (disproof + repair), `T_{21,9,3}`, `L:itom-i`, `C:rmm`, `Ex:15,9,3` |
| `AutomorphismsThreeEqual.lean` | §5.4 | `T_{5m,3m,m}`, `C:mmm`, `R:mmm` (disproof + repair), `P:mmm` (disproof + sharp repair), Question 5.22, `Ex:mmm1` (`T_{3,7,1}`), `Ex:mmm2` (`T_{21,15,3}`) |
| `Isomorphisms.lean` | §6 | `MapsVertices`, Example 6.1 (`T_{3,27,21} ≇ T_{39,27,21}`), `P:equivrepr`, `T:arhathat` (disproof + sharp 6-case characterization), Example 6.4 & `F:2` (`example_iso_1_3_5`) |

## Formalization Notes

Notes on statement discrepancies and minor typographical details encountered while formalizing A. Mućka and A. B. Romanowska, *"Geometry of dyadic polygons II: isomorphisms of dyadic triangles"* (`arXiv:2510.07244`, `AMAR2_GDP2__ArXiv.tex`). All counterexamples and repaired statements below are formally proved in Lean 4 under standard Lean axioms.

### Statement Discrepancies and Sharp Repairs

1. **Remark on odd `k ≠ ±3` (`AMAR2_GDP2__ArXiv.tex:695–697`)**
   - **Source statement**: *"For all $k$ different from $\pm 3$, there are finitely many odd positive integers $l$ such that $(1 - k^2)/l$ is a dyadic number, and infinitely many $l$ such that $(1 - k^2)/l$ is not."*
   - **Discrepancy**: The exceptional cases $k = \pm 1$ are omitted. When $k = \pm 1$, we have $(1 - k^2)/l = 0 \in \mathbb{D}$ for *every* odd positive integer $l$, so infinitely many odd $l > 0$ give a dyadic number and zero odd $l > 0$ fail.
   - **Formal counterexample**: `Papers.arxiv_2510_07244.remark_k_ne_pm3_literal_counterexample` (`AutomorphismsTwoEqual.lean`).
   - **Sharp repair**: `Papers.arxiv_2510_07244.remark_k_ne_pm1_finite_solutions` proves the dichotomy for all odd $k \neq \pm 1$ (since $k = \pm 3$ have no odd $l > 1$ divisors of $1 - k^2 = -8$, i.e. only finitely many solutions too — specifically $l = 1$ — while every odd $k \neq \pm 1$ has $1 - k^2 \neq 0$ and thus finitely many odd positive divisors $l$).

2. **Remark `\label{R:mmm}` (`AMAR2_GDP2__ArXiv.tex:770–772`)**
   - **Source statement**: *"If $k > m$, then $i = (n+1)m = km$, whence $n = k-1$."*
   - **Discrepancy**: In Corollary `\label{C:mmm}`, $i = km$ and $m - i = nm$ hold with $m > 0$. Substituting $i = km$ into $m - i = nm$ yields $(1 - k)m = nm$, so $n = 1 - k$ (not $k - 1$) regardless of whether $k > 1$ or $k < 0$. Notice also that the condition in the remark should compare $k$ against $1$ (or $i$ against $m$) rather than $k > m$.
   - **Formal counterexample**: `Papers.arxiv_2510_07244.remark_mmm_literal_counterexample` (`AutomorphismsThreeEqual.lean`) verifies $T_{5,3,1}$ satisfies all hypotheses of Corollary `C:mmm` with $k = 5 > m = 1$, while the unique integer $n$ solving $1 - 5 = n \cdot 1$ is $n = -4 \neq k - 1 = 4$.
   - **Sharp repair**: `Papers.arxiv_2510_07244.remark_mmm_repair` proves $n = 1 - k$ and `IsCrookedHatParam i m` for every case satisfying Corollary `C:mmm`.

3. **Proposition `\label{P:mmm}` `(a)` (`AMAR2_GDP2__ArXiv.tex:788–792`)**
   - **Source statement**: Introduces *"Let $\varphi: T \rightarrow T$ be a mapping"* and asserts in `(a)` that *"The mapping $\varphi$ is an automorphism of the hat $T$ taking either $A$ to $B$, $B$ to $C$ and $C$ to $A$ or $A$ to $C$, $B$ to $A$ and $C$ to $B$ precisely when $l$ divides $k^2 - k + 1$."*
   - **Discrepancy**: An arbitrary set mapping (even a bijection) permuting the three vertices in a $3$-cycle need not preserve the dyadic midpoint operation (`Convex.IsCommBinaryModeHom`). The arithmetic condition $l \mid k^2 - k + 1$ instead characterizes the *existence* of a $\mathcal{CB}$-mode automorphism realizing each vertex $3$-cycle.
   - **Formal counterexample**: `Papers.arxiv_2510_07244.prop_mmm_literal_counterexample` (`AutomorphismsThreeEqual.lean`) exhibits a bijection $\varphi : T_{3,7,1} \to T_{3,7,1}$ sending $A \mapsto B \mapsto C \mapsto A$ (where $k = 3$, $l = 7$, and $7 \mid 3^2 - 3 + 1$) that fixes the midpoint of $A$ and $B$ and therefore fails to be a $\mathcal{CB}$-mode homomorphism.
   - **Sharp repair**: `Papers.arxiv_2510_07244.prop_mmm` states parts `(a1)`–`(a3)`, `(b)`, and `(c)` in terms of `TriangleAut t`.

4. **Theorem `\label{T:arhathat}` (`AMAR2_GDP2__ArXiv.tex:922–949`)**
   - **Source statement**: Introduces *"Let $\iota: T \rightarrow T'$ be a mapping taking the set $V(T)$ of vertices of $T$ onto the set $V(T')$ of vertices of $T'$*" and states equivalences `(a)`–`(f)` asserting that $\iota$ is an isomorphism precisely when the corresponding arithmetic relations hold.
   - **Discrepancy**: As in `\label{P:mmm}`, a bare mapping (even a bijection) inducing the target vertex bijection need not preserve the $\mathcal{CB}$-mode operation; the arithmetic conditions characterize the existence of a $\mathcal{CB}$-mode isomorphism realizing that vertex bijection.
   - **Formal counterexample**: `Papers.arxiv_2510_07244.theorem_arhathat_literal_counterexample` (`Isomorphisms.lean`) constructs a vertex-fixing bijection $\iota : T_{1,3,5} \to T_{1,3,5}$ swapping two edge midpoints that satisfies all stated conditions of `(a)` while failing `Convex.IsCommBinaryModeHom`.
   - **Sharp repair**: `Papers.arxiv_2510_07244.arhathat_case_a`–`arhathat_case_f`, `Papers.arxiv_2510_07244.theorem_arhathat_of_cbModeIso`, and `Papers.arxiv_2510_07244.theorem_arhathat` characterize the existence of a `CBModeIso` realizing each of the six vertex permutations, and deduce the six-case classification for arbitrary isomorphisms.

### Minor Proof and Typographical Notes

- **Lemma `\label{L:autfixA}` (`AMAR2_GDP2__ArXiv.tex:672`)**: The $(2,2)$ entry of $M_A$ in the final displayed matrix is printed as $\frac{i}{m}$ instead of $-\frac{i}{m}$ (the preceding product at lines 662–669 computes $-\frac{i}{m}$, which also satisfies $\det M_A = -1$).
- **Example `\label{Ex:15,9,3}` (`AMAR2_GDP2__ArXiv.tex:738`)**: Writes *"Since $j = 3$ divides $2i - m = 3$..."* for $T_{15,9,3}$; here $i = 15$, $j = 9$, and $m = 3$, so $j = 9$ divides $2i - m = 27$ (the conclusion that $T_{15,9,3}$ has six automorphisms holds and is formalized in `Papers.arxiv_2510_07244.example_aut_15_9_3`).
- **Proposition `\label{P:mmm}` proof (`AMAR2_GDP2__ArXiv.tex:827–840`)**: Line 827 writes that $M'$ maps *"from the hat $T'$ onto the hat $T$"*, whereas the left matrix at lines 831–834 uses $A - B = (-i,-j)$ and $C - B = (m-i,-j)$ (translating by $-B$ rather than $-C$); at line 840 the $(1,1)$ entry omits parentheses as `i-m/m` for $(i-m)/m = k - 1$ (written correctly as $k-1$ at line 844).
- **Example `\label{Ex:mmm2}` (`AMAR2_GDP2__ArXiv.tex:874`)**: Refers to *"the symmetric group $C_2$"* (meaning the cyclic group $C_2 \cong S_2$ of order $2$).
- **Theorem `\label{T:arhathat}` proof (`AMAR2_GDP2__ArXiv.tex:1024`)**: Prints $C' = (n - k, l)$ instead of $C' = (n - am, l)$ in case `(e)` (cf. $A' = (n - am, l)$ in case `(f)` at line 1029).
