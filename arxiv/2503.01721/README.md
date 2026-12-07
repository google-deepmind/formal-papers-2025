# Diameter and Girth of Representation Graphs of Quadratic Forms (`arXiv:2503.01721v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nico Lorenz and Marc Christian Zimmermann, *Diameter and Girth of
Representation Graphs of Quadratic Forms* (`arXiv:2503.01721v1`, submitted 2025-03-03).

All compiled theorems, propositions, lemmas, corollaries, examples, remarks, and boundary-case
counterexamples are formalized and proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorems. All
paper-specific declarations live inside `namespace Papers.arxiv_2503_01721`, stated on canonical
shared carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`QuadraticForm`,
`QuadraticMap.IsometryEquiv`, `TauCeti.QuadraticMap.orthogonalGroup`,
`QuadraticMap.similarityFactorGroup`, `QuadraticMap.IsRound`, `QuadraticForm.arfInvariant`,
`SimpleGraph.addCayley`, `SimpleGraph.ediam`, `SimpleGraph.egirth`, and
`SimpleGraph.cycleCount`).

## Source & Attribution

- **Title**: *Diameter and Girth of Representation Graphs of Quadratic Forms*
- **Author(s)**: Nico Lorenz, Marc Christian Zimmermann
- **Copyright**: Copyright © 2025 Nico Lorenz, Marc Christian Zimmermann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.01721 (`arXiv:2503.01721v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  `Papers.arxiv_2503_01721.HyperbolicPlaneDiameterConjecture` (`Prop` definition representing the
  open large-field branch $|F| \ge 11 \implies \mathrm{ediam}(\mathcal{G}_{\mathbb{H}, a}) = 3$
  of Conjecture 3.2 in `arXiv:2503.01721v1`).

## Scope and Overview

Every compiled mathematical result in `main.tex` (Sections 2–4,
including Tables 1–6, Figure 1 over $\mathbb{F}_2$ and $\mathbb{F}_4$, and all worked examples)
is formalized in full. Six boundary-case discrepancies in the compiled preprint—affecting
Conjecture 3.2 ($f \le 9$), Lemma 3.12(c)–(d) (isotropic $a \neq b$), Lemma 4.1
($\mathrm{char}(F) = 3$), Theorem 4.2 Table 5 ($\mathbb{F}_{3^m}$ with $m \ge 2$), Lemma 4.5(b)
($\mathrm{char}(F) = 3$), and the concluding $4$-cycle remark on $\mathbb{H} \perp [1, 1]$ over
$\mathbb{F}_2$—are documented under `## Formalization Notes` below, witnessed by compiling
counterexample theorems in `Papers/arxiv_2503_01721/ErrataCounterexamples.lean`, and paired with
their sharp repaired statements. The open large-field branch of Conjecture 3.2 ($|F| \ge 11 \implies
\mathrm{ediam}(\mathcal{G}_{\mathbb{H}, a}) = 3$) is recorded as the `Prop` definition
`Papers.arxiv_2503_01721.HyperbolicPlaneDiameterConjecture` without axiomatization.

## Module Structure

- **`Papers/arxiv_2503_01721/Basic.lean`** (Section 2): binary forms `[a, b]` (`binaryQuadForm`),
  characteristic-free hyperbolic plane `ℍ = [0, 0]` (`hyperbolicPlane₂`), polar non-degeneracy
  `IsNondegeneratePolar`, orthogonal splitting, Witt transitivity in arbitrary characteristic
  (Corollary 2.4, `exists_orthogonalGroup_apply_eq`), representation graphs `repGraph`
  (Definition 2.5), connected-component index formula (Lemma 2.6), and affine/similarity graph
  automorphisms.
- **`Papers/arxiv_2503_01721/FiniteClassification.lean`** (Section 2.1): classification of
  non-degenerate quadratic forms over finite fields in characteristics $\neq 2$ and $= 2$
  (Theorem 2.1) and Remark 2.2 (determinant / Arf-invariant classification, universality in
  dimension $\ge 2$, binary dichotomy, and roundness in even dimension).
- **`Papers/arxiv_2503_01721/ValueSetCounts.lean`** (Section 2.1): exact representation counts
  $|V_{q, 0}|$ and $|V_{q, a}|$ for finite-field quadratic forms (Proposition 2.3, Table 1) and
  the odd-dimension similarity group $\mathsf{G}(q) = F^{\ast 2}$ (Remark 2.2(4)).
- **`Papers/arxiv_2503_01721/StructureAndHyperbolic.lean`** (Sections 3.1, 3.3–3.5): $1$-dimensional
  forms, hyperbolic planes over $\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_4, \mathbb{F}_5$ (including
  Figure 1), anisotropic $[1, 1]$ over $\mathbb{F}_2$, symmetry reduction (Lemma 3.4), hyperbolic
  embedding and diameter upper bound (Lemma 3.5, Corollary 3.6), orthogonal-sum and universal
  extensions (Proposition 3.7), the $a = 0$ diameter (Proposition 3.8), and hyperbolic-plane
  generation, connectedness, and diameter bounds $3 \le \mathrm{ediam}(\mathcal{G}_{\mathbb{H}, a})
  \le 4$ (Lemma 3.9, Proposition 3.10, Lemma 3.11).
- **`Papers/arxiv_2503_01721/LengthTwoPaths.lean`** (Section 3.6): binary sum-set decomposition
  bounds, reflection characterization, Table 3–4 cardinalities under `q.Anisotropic ∨ a = b`, exact
  isotropic $a \neq b$ counts (Lemma 3.12), and length-$2$ path endpoint criteria via squares and
  the Arf invariant (Proposition 3.13).
- **`Papers/arxiv_2503_01721/DiameterFiniteFields.lean`** (Sections 3.1–3.2, 3.7): exact diameters
  for dimension $1$, anisotropic binary forms (Lemmas 3.14–3.15), dimension $3$ and $\ge 4$ over
  finite fields and fields with $u$-invariant $2$ (Lemmas 3.16–3.17, Remark 3.18), complete
  diameter and connectedness classifications (Theorems 3.1 and 3.3, Table 2), Conjecture 3.2
  (`HyperbolicPlaneDiameterConjecture`), and exact hyperbolic-plane diameters over
  $\mathbb{F}_5, \mathbb{F}_7, \mathbb{F}_8, \mathbb{F}_9$.
- **`Papers/arxiv_2503_01721/GirthAndTriangles.lean`** (Sections 4.1–4.2): triangle
  characterization (Lemma 4.1), complete finite-field girth classification (Theorem 4.2, Table 5),
  clique-number remark, `3`-cycle double-counting (Proposition 4.3), and isotropic `3`-cycle counts
  (Lemma 4.4).
- **`Papers/arxiv_2503_01721/TrianglesNonzero.lean`** (Section 4.2): finite-field Witt
  cancellation, nonzero `3`-cycle counts via $\langle a \rangle \perp q'$ and
  $[a, a^{-1}] \perp q'$ (Lemma 4.5, including the sharp characteristic-$3$ repair), and the
  complete worked computation for $q = \langle 1, 1, 1, 1 \rangle$ over $\mathbb{F}_5$ yielding
  $c_1 = 0$, $c_2 = 1200$, and $250000$ triangles (Example 4.6).
- **`Papers/arxiv_2503_01721/CyclesLength4.lean`** (Section 4.3): diagonal perpendicularity and
  classification in $4$-cycles (Proposition 4.8), complete $4$-cycle counts for $2$-dimensional
  forms over finite fields (Theorem 4.7, Table 6), and the higher-dimensional non-uniqueness
  example on $\langle 1, 1, 1 \rangle$ over $\mathbb{F}_5$.
- **`Papers/arxiv_2503_01721/ErrataCounterexamples.lean`**: compiling counterexamples under
  standard Lean axioms for all six compiled-source boundary cases documented under
  `## Formalization Notes` below.

## Shared Library Additions

- **`PaperLib/GroupTheory/Geometric/CayleyComponents.lean`**: reusable Cayley-graph
  connected-component index formula (`[G : ⟨S⟩]`), vertex transitivity, eccentricity/diameter/radius
  identities, and unoriented `SimpleCycle` vertex-counting / vertex-transitive `cycleCount`
  identities (`SimpleGraph.cycleCount_addCayley_eq_div`).

## Formalization Notes

All items below concern compiled statements in `main.tex`
(*Diameter and Girth of Representation Graphs of Quadratic Forms*, Nico Lorenz and Marc Christian
Zimmermann, `arXiv:2503.01721v1`, submitted 2025-03-03). Each discrepancy is witnessed under all
standing and local hypotheses of the paper by a compiling counterexample theorem proved under
standard Lean axioms in `Papers/arxiv_2503_01721/ErrataCounterexamples.lean`, together with the
corresponding sharp repaired theorem formalized across the paper modules.

### 1. Conjecture 3.2 (`main.tex:485–492`): Small-Field Range `f ≤ 9`

- **Compiled statement**: For a finite field $F$ with $|F| = f$ elements and $a \in F^\ast$,
  Conjecture 3.2 proposes $\mathrm{diam}(\mathcal{G}_{\mathbb{H}, a}) = 4$ if $f \le 9$ and $3$ if
  $f \ge 11$.
- **Discrepancy**:
  1. For $f \in \{2, 3, 4\}$ (all satisfying $f \le 9$), $\mathcal{G}_{\mathbb{H}, a}$ is
     disconnected by Theorem 3.3 and Proposition 3.10, so its extended diameter is
     $\infty \neq 4$.
  2. For $f = 8$ ($F = \mathbb{F}_8$, $8 \le 9$), $\mathcal{G}_{\mathbb{H}, a}$ is connected with
     exact diameter $3 \neq 4$.
- **Counterexamples**:
  - `Papers.arxiv_2503_01721.ediam_hyperbolicPlane₂_eq_top_of_card_le_four`
  - `Papers.arxiv_2503_01721.counterexample_conjecture_3_2_small_fields`
  - `Papers.arxiv_2503_01721.ediam_hyperbolicPlane₂_gf8`
  - `Papers.arxiv_2503_01721.counterexample_conjecture_3_2_gf8`
- **Sharp formulation**: The small-field branch with diameter $4$ is $f \in \{5, 7, 9\}$ (all
  proved unconditionally in `Papers/arxiv_2503_01721/DiameterFiniteFields.lean`:
  `ediam_repGraph_hyperbolicPlane₂_card_five`, `ediam_repGraph_hyperbolicPlane₂_card_seven`,
  `ediam_repGraph_hyperbolicPlane₂_card_nine`), while `ediam_repGraph_hyperbolicPlane₂_card_eight`
  establishes $\mathrm{ediam}(\mathcal{G}_{\mathbb{H}, a}) = 3$ for $|F| = 8$. The large-field
  open assertion $f \ge 11 \implies \mathrm{ediam}(\mathcal{G}_{\mathbb{H}, a}) = 3$ is defined as
  `Papers.arxiv_2503_01721.HyperbolicPlaneDiameterConjecture`.

### 2. Lemma 3.12(c)–(d) (Tables 3–4, `main.tex:703–731`): Isotropic Case with $a \neq b$

- **Compiled statement**: For a $2$-dimensional non-degenerate quadratic form $q$ over a finite
  field $F$ and $a, b \in F^\ast$, part (c) states that if $w \in (V_a + V_b) \setminus \{0\}$ has
  a unique decomposition $w = u + v$ ($u \in V_a, v \in V_b$), then $ab \in F^{\ast 2}$, and that
  the counts of unique-decomposition vectors and $|V_a + V_b|$ are given by Tables 3 and 4.
- **Discrepancy**: The proof relies on part (b), which assumes $q(w) \neq 0$. When $q$ is
  anisotropic or $a = b$ (by Lemma 3.11), every nonzero $w \in V_a + V_b$ satisfies $q(w) \neq 0$,
  so Tables 3 and 4 hold verbatim. When $q \cong \mathbb{H}$ is isotropic and $a \neq b$, however,
  every nonzero isotropic vector $w$ on either coordinate axis ($2k = 2(f-1)$ vectors in total)
  admits a unique decomposition $w = u + v$ in $V_a \times V_b$ regardless of whether
  $ab \in F^{\ast 2}$, adding $2k$ unique-decomposition vectors (and increasing $|V_a + V_b|$ by
  $k$):
  - Over $\mathbb{F}_3$ with $q = \mathbb{H}$, $a = 1, b = 2$ ($ab = 2 \notin \mathbb{F}_3^{\ast 2}$,
    $k = 2$): there are $4 = 2k \neq 0$ unique-decomposition vectors and
    $|V_1 + V_2| = 4 \neq k^2/2 = 2$.
  - Over $\mathbb{F}_5$ with $q = \mathbb{H}$, $a = 1, b = 4$ ($ab = 4 \in \mathbb{F}_5^{\ast 2}$,
    $a \neq b$, $k = 4$): there are $16 = 4k \neq 2k = 8$ unique-decomposition vectors and
    $|V_1 + V_4| = 16 \neq k(k+2)/2 = 12$.
  - Over $\mathbb{F}_4$ with $q = \mathbb{H}$, $a = 1$, $b \notin \{0, 1\}$ ($\mathrm{char}(F) = 2$,
    $k = 3$): there are $9 = 3k \neq k = 3$ unique-decomposition vectors and
    $|V_1 + V_b| = 9 \neq k(k+1)/2 = 6$.
- **Counterexamples**:
  - `Papers.arxiv_2503_01721.counterexample_lemma_3_12_zmod_three`
  - `Papers.arxiv_2503_01721.counterexample_lemma_3_12_zmod_five`
  - `Papers.arxiv_2503_01721.counterexample_lemma_3_12_gf4`
- **Sharp repair**: In `Papers/arxiv_2503_01721/LengthTwoPaths.lean`, the literal Table 3–4
  formulas are proved under the sharp condition `q.Anisotropic ∨ a = b`
  (`isSquare_mul_of_mem_uniqueSumSet`, `natCard_uniqueSumSet_of_anisotropic_or_eq`,
  `natCard_add_valueSet_of_anisotropic_or_eq`), and the exact repaired formulas for the isotropic
  $a \neq b$ regime (`+ 2k` unique decompositions, `+ k` to $|V_a + V_b|$) are proved in
  `natCard_uniqueSumSet_of_not_anisotropic_of_ne` and
  `natCard_add_valueSet_of_not_anisotropic_of_ne`. All downstream results in the paper only apply
  Lemma 3.12 with $q$ anisotropic or $a = b$ and therefore remain completely unaffected.

### 3. Lemma 4.1 (`main.tex:941–951`): Characteristic `3` in Dimension `2`

- **Compiled statement**: For $a \in \widetilde{\mathsf{D}}(q) \setminus \{0\}$, distinct
  $v, w \in V_a \setminus \{0\}$, and $W = \operatorname{span}(v, w)$, Lemma 4.1 states that there
  exists a triangle in $\mathcal{G}_{q, a}$ with vertices in $W$ if and only if
  $q|_W \cong [a, a^{-1}]$ or ($q|_W \cong \langle a \rangle$ and $\mathrm{char}(F) = 3$).
- **Discrepancy**: When $\mathrm{char}(F) = 3$ and $v, w \in V_a$ are linearly independent
  ($\dim W = 2$), the $1$-dimensional triangle $(0, v, -v, 0)$ lies inside $W$ because
  $q(v - (-v)) = q(2v) = 4a = a$, even though $\dim W = 2 \neq 1$ (so $q|_W \not\cong \langle a \rangle$)
  and $q|_W$ can be polar-nondegenerate (hence $q|_W \not\cong [a, a^{-1}]$, which is
  polar-degenerate in characteristic $3$ since $4 a a^{-1} = 1$).
- **Counterexample**:
  - `Papers.arxiv_2503_01721.counterexample_lemma_4_1_zmod_three` ($q = \langle 1, 1 \rangle$
    over $\mathbb{F}_3$, $a = 1$, $W = \operatorname{span}(e_1, e_2) = \top$).
- **Sharp repair**: In `Papers/arxiv_2503_01721/GirthAndTriangles.lean`, we prove both:
  1. `exists_spanning_triangle_iff`: a triangle whose vertices *span* $W$ exists in $W$ iff
     $q|_W \cong [a, a^{-1}]$ or ($q|_W \cong \langle a \rangle$ and $\mathrm{char}(F) = 3$); and
  2. `exists_triangle_in_span_iff`: a triangle with vertices contained in $W$ exists iff
     $q|_W \cong [a, a^{-1}]$ or $\mathrm{char}(F) = 3$.

### 4. Theorem 4.2 (Table 5, `main.tex:983–988`): Characteristic `3` Extensions (`|F| = 3^m`, `m ≥ 2`)

- **Compiled statement**: In Table 5 for $a \neq 0$ and $\dim(q) = 2$, the third sub-row lists the
  condition "$F = \mathbb{F}_3$" (with girth $3$), placing all non-prime fields of characteristic
  $3$ with $q \not\cong [a, a^{-1}]$ into the "otherwise" row with girth $4$.
- **Discrepancy**: For every finite field $F$ of characteristic $3$ (including $\mathbb{F}_{3^m}$
  with $m \ge 2$) and every $a \in \mathsf{D}(q)$, any $v \in V_a$ gives the $1$-dimensional
  triangle $(0, v, -v, 0)$ since $q(2v) = 4a = a$, so $\mathsf{g}(\mathcal{G}_{q, a}) = 3$.
- **Counterexample**:
  - `Papers.arxiv_2503_01721.counterexample_theorem_4_2_table_5_gf9` ($q = \mathbb{H}$ over
    $\mathbb{F}_9 = \mathrm{GaloisField}\ 3\ 2$, $a = 1$, where $|F| = 9 \neq 3$ and
    $q \not\cong [1, 1]$, yet $\mathrm{egirth}(\mathcal{G}_{\mathbb{H}, 1}) = 3 \neq 4$).
- **Sharp repair**: Replace the condition "$F = \mathbb{F}_3$" in Table 5 by
  "$\mathrm{char}(F) = 3$", formalized in `Papers/arxiv_2503_01721/GirthAndTriangles.lean`
  (`egirth_repGraph_dim_two_of_finite` and `egirth_repGraph_table_of_finite`).

### 5. Lemma 4.5(b) (`main.tex:1088–1090`): Characteristic `3` Zero-Vector Term

- **Compiled statement**: For $\mathrm{char}(F) \neq 2$ and $q = \langle a \rangle \perp q'$
  ($a \in \mathsf{D}(q)$), Lemma 4.5(b) states $c_2 = \tfrac{1}{2} |V_{q, a}| \cdot |V_{q', 3a}|$.
- **Discrepancy**: In the proof, $w = \tfrac{1}{2} v + w_0$ with $w_0 \perp v$ and
  $q'(w_0) = \tfrac{3}{4} a$ spans a $2$-dimensional subspace with $v$ if and only if
  $w_0 \neq 0$. When $\mathrm{char}(F) \neq 3$, $3a \neq 0$ automatically excludes $w_0 = 0$; when
  $\mathrm{char}(F) = 3$, $3a = 0$ so $w_0 = 0 \in V_{q', 0}$ produces $w = \tfrac{1}{2} v = -v$,
  which is a $1$-dimensional triangle already counted in $c_1$ rather than in $c_2$.
- **Counterexample**:
  - `Papers.arxiv_2503_01721.counterexample_lemma_4_5_b_zmod_three` ($q = \langle 1, 1 \rangle \cong
    \langle 1 \rangle \perp \langle 1 \rangle$ over $\mathbb{F}_3$, $a = 1$:
    $\tfrac{1}{2} |V_{q, 1}| \cdot |V_{\langle 1 \rangle, 3}| = \tfrac{1}{2} \cdot 4 \cdot 1 = 2$,
    whereas $c_1 = 2$ and $c_2 = 0 \neq 2$).
- **Sharp repair**: Replacing $|V_{q', 3a}|$ with $|V_{q', 3a} \setminus \{0\}|$ makes the formula
  exact for all $\mathrm{char}(F) \neq 2$ (`two_mul_cCount_two_eq_of_split_one`,
  `cCount_two_eq_div_two_of_split_one` in `Papers/arxiv_2503_01721/TrianglesNonzero.lean`), while
  recovering the literal formula verbatim whenever $\mathrm{char}(F) \neq 3$
  (`cCount_two_eq_div_two_of_split_one_of_char_ne_three`).

### 6. Concluding 4-Cycle Example (`main.tex:1263–1269`): `$a = 1$` vs. `$a = 0$` on `ℍ ⊥ [1, 1]` over `𝔽_2`

- **Compiled statement**: Referring back to the sole higher-dimensional girth-$4$ exception in
  Table 5 (which is $\mathbb{H} \perp [1, 1]$ over $\mathbb{F}_2$ with $a = 0$, `main.tex:974`),
  the concluding discussion at `main.tex:1263–1269` writes "$a = 1$" and computes $15$ opposite
  vertices $w$, $6$ length-$2$ paths from $0$ to each $w$, $15 \cdot \binom{6}{2} = 225$ $4$-cycles
  through $0$, and $\frac{16}{4} \cdot 225 = 900$ total $4$-cycles.
- **Discrepancy**: For $q = \mathbb{H} \perp [1, 1]$ over $\mathbb{F}_2$:
  - With $a = 1$, the enumerated counts ($15$ opposite vertices, $6$ length-$2$ paths each, $225$
    $4$-cycles through $0$, and $900$ total $4$-cycles) are all exact, but the girth is $3 \neq 4$
    (since $\dim(q) = 4 \ge 3$ and $a \neq 0$, matching Table 5).
  - With $a = 0$ (the actual Table 5 girth-$4$ exception), the girth is indeed $4$, and the exact
    $4$-cycle counts are $10$ through $0$ and $40$ in total.
- **Formal verification**:
  - `Papers.arxiv_2503_01721.counterexample_concluding_remark_zmod_two` verifies both $a = 1$
    ($\mathrm{egirth} = 3$, $6$ paths per nonzero $w$, `cycleCountAt 4 0 = 225`,
    `cycleCount 4 = 900`) and $a = 0$ ($\mathrm{egirth} = 4$, `cycleCountAt 4 0 = 10`,
    `cycleCount 4 = 40`).
