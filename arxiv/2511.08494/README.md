# Formalization of `arXiv:2511.08494v1` — First-Order Axiom Systems $\mathscr{E}_d$ and $\mathscr{E}_{da}$ Extending Tarski's $\mathscr{E}_2$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This package formalizes the two-sorted first-order languages $L(\mathscr{E}_d)$ and $L(\mathscr{E}_{da})$, Definitions 1–8, real closed field axioms $\mathrm{RCF1}\text{–}\mathrm{RCF17}$, geometric axioms $\mathrm{D1}\text{–}\mathrm{D7}$, $\mathrm{D6'}$, $\mathrm{D6\text{-}n}$, $\mathrm{D7\text{-}n}$, $\mathrm{A1}\text{–}\mathrm{A4}$, $\mathrm{D5\text{-}h}$, Tarski's $\mathscr{E}_2$ ($\mathrm{T1}\text{–}\mathrm{T11}$), and the Section 6.1 syntactical translation from `mathematics-3796789.tex` (`arXiv:2511.08494v1`).

**Mathematical scope notice:** While $\mathscr{E}_d$ (`edTheory`) and $\mathscr{E}_d^n$ (`ednTheory n`, $n \ge 2$) are satisfiable (witnessed both by Euclidean spaces $(\mathbb{R}^n, \|\cdot\|_2)$ and by the strictly convex non-Hilbertian Banach spaces $(\mathbb{R}^n, \|\cdot\|_4)$) and all valid Section 2 theorems (`D6'`, Theorem 1 $\mathrm{SSS}\to\mathrm{AAA}$, Theorem 2 $\mathrm{SAS}$, Corollary 1 isosceles base angles, and Theorem 6 interior angle sum) hold in every model $M \models \mathscr{E}_d$ (with Theorem 4 proved in every metric model $M \models \mathscr{E}_d$ satisfying the triangle inequality, including both $(\mathbb{R}^2, \|\cdot\|_2)$ and $(\mathbb{R}^2, \|\cdot\|_4)$), **several theorems and consistency/conservativity/completeness statements in `arXiv:2511.08494v1` do not hold as written under the stated axioms and definitions**. All valid definitions, models, and theorems are proved in full, each statement that does not hold as written has a counterexample formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and downstream results that depend on those statements are omitted rather than formalized under unsatisfied hypotheses. See below for full details.

This document records the statements that do not hold as stated identified in:

- **Source paper**: Hongyu Guo, *First-Order Axiom Systems $\mathscr{E}_{d}$ and $\mathscr{E}_{da}$ Extending Tarski's $\mathscr{E}_{2}$ with Distance and Angle Function Symbols for Quantitative Euclidean Geometry*, *Mathematics* 2025, 13(21), 3462 (`arXiv:2511.08494v1`, file `mathematics-3796789.tex`).

Every entry below holds under **all** standing hypotheses of the paper's proposed first-order theories (`edTheory`, `ednTheory n`, `edaTheory`, `hdaTheory`, `edanTheory n`) and has a counterexample formalized in `namespace Papers.arxiv_2511_08494` using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Degeneracy and Non-Transitivity of Definition 5 Angle Congruence, Theorem 3 ($\mathrm{ASA}$), and Theorem 5 ($\mathrm{AA}$ Similarity)

- **Compiled locations (`arXiv:2511.08494v1`)**:
  - Definition 5 (`def:Angle-congruence`, `mathematics-3796789.tex:896-907`)
  - Theorem 3 (`ASA`, `mathematics-3796789.tex:1120-1131`)
  - Theorem 5 (`AA` similarity, `thm:Triangle-similarity-criterion-AA`, `mathematics-3796789.tex:1252-1262`)
- **Mathematical analysis**:
  - Definition 5 defines $\angle pvq \equiv \angle p'v'q'$ by the existence of $p'', q''$ with $\triangle p''v'q'' \equiv \triangle pvq$, $B(v'p''p') \lor B(v'p'p'')$, and $B(v'q''q') \lor B(v'q'q'')$, without excluding degenerate vertices ($p = v$, $q = v$, $p'' = v'$, or $q'' = v'$).
  - In the standard Euclidean plane $(\mathbb{R}^2, \|\cdot\|_2)$ (`edRealEucStructure`), taking $p'' = v'$ and $q'' = q'$ shows that every degenerate angle $\angle 00q$ with $\|q\| = d(v', q')$ satisfies $\angle 00q \equiv \angle p'v'q'$ for *arbitrary* $p', v', q'$. Consequently, angle congruence is not transitive: $\angle (1,0)(0,0)(0,1) \equiv \angle (0,0)(0,0)(1,0)$ and $\angle (0,0)(0,0)(1,0) \equiv \angle (1,0)(0,0)(-1,0)$, yet $\angle (1,0)(0,0)(0,1) \not\equiv \angle (1,0)(0,0)(-1,0)$.
  - For Theorem 3 ($\mathrm{ASA}$), because the formal sentence omits a non-collinearity hypothesis (`¬ L(a b c)`), it fails even on pairwise-distinct collinear triples $(0,0),(1,0),(2,0)$ and $(0,0),(1,0),(3,0)$ in $(\mathbb{R}^2, \|\cdot\|_2)$: they share side $d((0,0),(1,0)) = 1$ and have congruent angles at $(0,0)$ and $(1,0)$ (with non-degenerate docking witnesses), yet $d((2,0),(0,0)) = 2 \ne 3 = d((3,0),(0,0))$.
  - For Theorem 5 ($\mathrm{AA}$ similarity), taking $a = (0,0), b = (3,0), c = (2,0), b' = (1,0), c' = (1,0)$ in $(\mathbb{R}^2, \|\cdot\|_2)$ satisfies $a \ne b$, $a \ne b'$, $B(ab'b)$, $B(ac'c)$, and $\angle ab'c' \equiv \angle abc$, yet $d(ab') \cdot d(ac) = 1 \cdot 2 = 2 \ne 3 = 1 \cdot 3 = d(ac') \cdot d(ab)$.
- **Formal Lean disproofs (`Papers/arxiv_2511_08494/EdRefutations.lean`)**:
  - `Papers.arxiv_2511_08494.edRealEuc_degenerate_angleCong`
  - `Papers.arxiv_2511_08494.edRealEuc_not_angleCong_trans`
  - `Papers.arxiv_2511_08494.edRealEuc_not_models_thm3Asa` and `Papers.arxiv_2511_08494.not_edTheory_entails_thm3Asa`
  - `Papers.arxiv_2511_08494.edRealEuc_not_models_thm5SimAa` and `Papers.arxiv_2511_08494.not_edTheory_entails_thm5SimAa`

---

### 2. Non-Hilbertian Banach Models $(\mathbb{R}^n, \|\cdot\|_4) \models \mathscr{E}_d^n$, Refuting Theorem 7 (Pythagoras), Theorem 9 (Five Segments), Section 6.1 Translation, and Section 7/9 Completeness

- **Compiled locations (`arXiv:2511.08494v1`)**:
  - Theorem 7 (Pythagoras, `thm:(Pythagoras)`, `mathematics-3796789.tex:1336-1344`)
  - Theorem 9 (Axiom of five segments, `thm:Five-segments`, `mathematics-3796789.tex:1495-1505`)
  - Section 6.1 syntactical translation from $\mathscr{E}_2$ to $\mathscr{E}_d$ (`mathematics-3796789.tex:2066-2107`) and Section 6 mutual interpretability (`L2060-2061`)
  - Section 7 completeness and decidability of $\mathscr{E}_d$ (`mathematics-3796789.tex:2300-2306`) and Section 9 higher-dimensional theories $\mathscr{E}_d^n$ (`sec:Geometry-of-Higher`, `mathematics-3796789.tex:2343-2372`)
- **Mathematical analysis**:
  - Axioms $\mathrm{D1}\text{–}\mathrm{D5}$ together with $\mathrm{RCF1}\text{–}\mathrm{RCF17}$ hold in *every* nontrivial strictly convex real normed vector space (`Papers.arxiv_2511_08494.normed_models_edBaseGeom`), because norm homogeneity gives Axiom D5 (similarity) and strict convexity characterizes metric betweenness as collinear segment order. Moreover, $(\mathbb{R}^n, \|\cdot\|_4)$ ($n \ge 2$) contains an equilateral set of cardinality $n+1$ (`piLpSimplex`) and no equilateral set of cardinality $n+2$ (by strict convexity), so `edRealL4NStructure n` models `ednTheory n` for all $n \ge 2$ (`Papers.arxiv_2511_08494.edRealL4NStructure_models_ednTheory`) and `edRealL4Structure` models `edTheory` (`Papers.arxiv_2511_08494.edRealL4Structure_models_edTheory`).
  - **Refutation of Theorem 7 (Pythagoras)**: In $(\mathbb{R}^n, \|\cdot\|_4)$ ($n \ge 2$), the basis vectors $a = 0$, $b = e_0$, $c = e_1$ satisfy $R(bac)$ (witnessed by $b' = -e_0$, since $\|e_1 - (-e_0)\|_4 = 2^{1/4} = \|e_1 - e_0\|_4$), yet $d(ab)^2 + d(ac)^2 = 1 + 1 = 2 \ne 2^{1/2} = d(bc)^2$.
  - **Refutation of Theorem 9 (Five segments) & Section 6.1 translation**: In $(\mathbb{R}^2, \|\cdot\|_4)$, let $a = (-2,-1)$, $b = (0,0)$, $c = (2,0)$, $d = (2,1)$, and $a'=a, b'=b, d'=d, c'=(x_0,y_0)$ where $x_0 \in [0, 1.9]$ solves $(x_0+2)^4 + ((16-x_0^4)^{1/4}+1)^4 = 257$ and $y_0 = (16-x_0^4)^{1/4}$. Then all hypotheses of Theorem 9 (and Tarski's $\mathrm{T5}$ under `tarskiToEdSentence`) hold, while $d(cd) = 1 \ne d(c'd')$.
  - **Refutation of Section 7 & Section 9 completeness**: Because `thm7PythagorasSentence` holds in $(\mathbb{R}^n, \|\cdot\|_2) \models \mathscr{E}_d^n$ and fails in $(\mathbb{R}^n, \|\cdot\|_4) \models \mathscr{E}_d^n$, neither $\mathscr{E}_d$ nor $\mathscr{E}_d^n$ ($n \ge 2$) is complete.
- **Formal Lean disproofs (`Papers/arxiv_2511_08494/EdRefutations.lean`)**:
  - `Papers.arxiv_2511_08494.edRealL4N_not_models_thm7Pythagoras`, `Papers.arxiv_2511_08494.edRealL4_not_models_thm7Pythagoras`, `Papers.arxiv_2511_08494.not_edTheory_entails_thm7Pythagoras`, `Papers.arxiv_2511_08494.not_ednTheory_entails_thm7Pythagoras`
  - `Papers.arxiv_2511_08494.edRealL4_not_models_thm9FiveSegments`, `Papers.arxiv_2511_08494.not_edTheory_entails_thm9FiveSegments`
  - `Papers.arxiv_2511_08494.edRealL4_not_models_tarskiToEd_t5`, `Papers.arxiv_2511_08494.not_edTheory_entails_tarskiToEd_t5`
  - `Papers.arxiv_2511_08494.not_edTheory_isComplete`, `Papers.arxiv_2511_08494.not_ednTheory_isComplete`

---

### 3. First-Order Inconsistency of $\mathscr{E}_{da}$, $\mathscr{H}_{da}$, and $\mathscr{E}_{da}^n$, Failure of Lemma 1, Non-Conservativity, and Section 5 Eq. (3)

- **Compiled locations (`arXiv:2511.08494v1`)**:
  - Section 4 theory $\mathscr{E}_{da}$ (`Axioms A1–A4`, `mathematics-3796789.tex:1733-1831`) and conservative extension claim (`mathematics-3796789.tex:1755-1768`, `1907-1911`)
  - Lemma 1 (`lem:Lemma1`, `mathematics-3796789.tex:1845-1857`)
  - Section 5 consistency of $\mathscr{E}_{da}$ and coordinate angle definition Eq. (3) (`eq:Def-of-Angle-in-Model`, `mathematics-3796789.tex:2017-2058`)
  - Section 8 hyperbolic theory $\mathscr{H}_{da}$ and Axiom D5-h (`mathematics-3796789.tex:2308-2342`)
  - Section 9 higher-dimensional theory $\mathscr{E}_{da}^n$ (`mathematics-3796789.tex:2343-2372`)
- **Mathematical analysis**:
  - **Inconsistency of `edaTheory`, `hdaTheory`, and `edanTheory n` ($n \ge 2$)**: By Axiom D6 (or D6-n) and Axiom D4, there exist points $p, v, q$ with $B(pvq)$, $p \ne v$, and $q \ne v$, so Axiom A4 yields $a(pvq) = 180$. By Definition 5 (witnessed by $p'' = v, q'' = v$) together with RCF2 and D2, $\angle vvv \equiv \angle pvq$, so Axiom A2 yields $a(vvv) = a(pvq) = 180$. Applying Axiom A4 in reverse forces $v \ne v$, a contradiction. The exact same contradiction applies to `hdaTheory` and `edanTheory n` ($n \ge 2$). Consequently, `edaTheory` entails `⊥` and is not conservative over the satisfiable theory `edTheory`.
  - **Incompatibility of Axiom A3 with Lemma 1**: For any point $v$, $B(vvv)$ holds by D2 and RCF2, so Definition 6 (`geomAngleAddCommon v v v v`) is false (Case 1 requires $\neg B(vvv)$ and Case 2 requires $v \ne v$). By Axiom A3, $a(vvv) + a(vvv) \ne a(vvv)$, giving a counterexample to Lemma 1 ($a(svs) = 0$).
  - **Totalization-free refutation of Section 5 Eq. (3) (`Papers.arxiv_2511_08494.paperEq3Angle`)**: Eq. (3) (`L2031, L2054`) specifies $a(p, v, q)$ on non-degenerate triples $p \ne v \land q \ne v$. Independently of how $a$ is totalized when $p = v$ or $q = v$ (and independently of any division-by-zero convention), **every** total extension $a$ agreeing with `Papers.arxiv_2511_08494.paperEq3Angle` on $p \ne v \land q \ne v$ violates both Axiom A2 (since $\angle(0,0)(0,0)(1,0)$ is congruent both to $\angle(1,0)(0,0)(2,0)$ of measure $0$ and to $\angle(1,0)(0,0)(-1,0)$ of measure $180$, forcing $0 = 180$) and Axiom A3 (taking $v = (0,0), p = (1,0), q = (0,1)$, `geomAngleAddCommon` holds for $(p,v,p,v)$, $(q,v,q,v)$, $(p,v,q,v)$, and $(q,v,p,v)$, forcing $a(p,v,v)+a(v,v,p)=0$, $a(q,v,v)+a(v,v,q)=0$, $a(p,v,v)+a(v,v,q)=90$, and $a(q,v,v)+a(v,v,p)=90$, whence $0 = 180$). Moreover, no angle function $a$ on $\mathbb{R}^2$ at all makes `edRealEucWithAngle a` a model of `edaTheory`.
  - **Section 8 $\mathscr{H}_{da}$ and Axiom D5-h**: The inconsistency of `hdaTheory` (`hdaTheory_inconsistent`) refutes Section 8 directly; additionally, every total extension of Eq. (3) on $(\mathbb{R}^2, \|\cdot\|_2)$ violates `D5-h` on pairwise-distinct collinear triples $(0,0),(1,0),(2,0)$ and $(0,0),(2,0),(4,0)$ (both having angle triples $(0, 180, 0)$ with unequal side lengths $1 \ne 2$), illustrating both separation from Euclidean geometry and the omitted non-collinearity guard in `D5-h`.
- **Formal Lean disproofs (`Papers/arxiv_2511_08494/EdaHdaRefutations.lean`)**:
  - `Papers.arxiv_2511_08494.edaTheory_inconsistent_def5_a2_a4` and `Papers.arxiv_2511_08494.not_edaTheory_isSatisfiable`
  - `Papers.arxiv_2511_08494.a3Sentence_forces_self_vertex_nonzero` and `Papers.arxiv_2511_08494.a3Sentence_not_compatible_with_lem1`
  - `Papers.arxiv_2511_08494.edaTheory_not_conservative_over_ed`
  - `Papers.arxiv_2511_08494.not_edRealEucWithAngle_models_edaTheory`
  - `Papers.arxiv_2511_08494.edRealEucWithAngle_eq3_ext_not_models_a2` and `Papers.arxiv_2511_08494.edRealEucWithAngle_eq3_ext_not_models_a3`
  - `Papers.arxiv_2511_08494.hdaTheory_inconsistent`, `Papers.arxiv_2511_08494.not_hdaTheory_isSatisfiable`, and `Papers.arxiv_2511_08494.edRealEucWithAngle_eq3_ext_not_models_d5h`
  - `Papers.arxiv_2511_08494.edanTheory_inconsistent` and `Papers.arxiv_2511_08494.not_edanTheory_isSatisfiable`

---

### 4. Dependent Results of Refuted Claims and Proof-Gap Notes

The following results in `mathematics-3796789.tex` depend strictly on the refuted theorems or inconsistent theories above and are therefore excluded as theorems in `Papers.arxiv_2511_08494` (with formal sentences retained in `Papers/arxiv_2511_08494/Sentences.lean` where applicable):

- **Theorem 8 (`thm:(Triangle-inequality)`, `mathematics-3796789.tex:1416-1422`) and Theorem 10 (`thm:Axiom-of-Pasch`, `mathematics-3796789.tex:1571-1576`)**: Proofs at `L1434-1494` and `L1588-1661` rely directly on the refuted Theorem 7 (Pythagoras) and perpendicular-foot existence in $\mathscr{E}_d$. (In metric spaces, `realEd_models_thm8TriangleInequality` verifies `thm8TriangleInequalitySentence` directly.)
- **Section 3 schematic line-equation equivalence (`mathematics-3796789.tex:1719-1727`)**: Schematic display (`∧ ⋯⋯` at `L1725`) depending on Euclidean right-angle coordinate projections and Theorem 7 (Pythagoras).
- **Section 4 Theorem 11, Lemma 1, Theorem 12, and Theorem 13 (`mathematics-3796789.tex:1834-1944`)**: Proved in the inconsistent theory $\mathscr{E}_{da}$, or (in the alternative $\mathscr{E}_d$ proof of Theorem 13 at `L1915-1944`) invoking Theorem 12 and the refuted transitivity of Definition 5 angle congruence.
- **Section 7 decidability of $\mathscr{E}_d$ (`mathematics-3796789.tex:2300-2306`)**: Deduced in the paper from Section 6.1 mutual interpretability with Tarski's $\mathscr{E}_2$, which is shown not to hold as stated by `not_edTheory_entails_tarskiToEd_t5`.

Separately, two items are not downstream of refuted theorems and are handled distinctly:

- **Theorem 4 (`thm:Similar-triangle-equal-angles`, `mathematics-3796789.tex:1215-1227`)**: The proof at `L1244-1246` assumes interior segment construction (`∃ u, B(aub) ∧ d(ub) = d(ab')` and `∃ v, B(bvc) ∧ d(bv) = d(b'c')`), which is absent from outward-only Axiom D4 (`L698-703`). Specializing `c = b, c' = b'` in `thm4SimSssAaaSentence` strictly requires segment reversal (`B(ab'b) → ∃ u, B(aub) ∧ d(ub) = d(ab')`). In `EdSoundTheorems.lean` and `Models.lean`, we prove that interior segment construction (`edTheory_interior_segment_of_triangleIneq`) and Theorem 4 (`edTheory_models_thm4SimSssAaa_of_triangleIneq`) hold in every metric model `M ⊨ edTheory` satisfying `thm8TriangleInequalitySentence` — instantiated on both $(\mathbb{R}^2, \|\cdot\|_2)$ (`edRealEucStructure_models_thm4SimSssAaa`) and $(\mathbb{R}^2, \|\cdot\|_4)$ (`edRealL4Structure_models_thm4SimSssAaa`) — whereas unconditional derivability in `edTheory` lacks an interior-segment axiom.
- **Section 6.2 converse sketch ($\mathscr{E}_d \to \mathscr{E}_2$, `mathematics-3796789.tex:2108-2299`)**: Informal converse sketch (`L2142` omits formal sentences) for interpreting $\mathscr{E}_d$ into $\mathscr{E}_2$; independent of Section 6.1, whereas Section 6's *mutual* interpretability claim (`L2060-2061`) is shown not to hold as stated by Section 6.1.

## Source & Attribution

- **Title**: *First-Order Axiom Systems $\mathscr{E}_{d}$ and $\mathscr{E}_{da}$ Extending Tarski's $\mathscr{E}_{2}$ with Distance and Angle Function Symbols for Quantitative Euclidean Geometry*
- **Author(s)**: Hongyu Guo
- **Copyright**: Copyright (c) 2025 the author(s)
- **Source**: https://arxiv.org/abs/2511.08494 (`arXiv:2511.08494v1`); DOI: https://doi.org/10.3390/math13213462; *Mathematics* 2025, 13(21), 3462
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Module Architecture

| File | Description |
|:--- |:--- |
| [Papers/arxiv_2511_08494.lean](Papers/arxiv_2511_08494/) | Root export module importing all seven submodules. |
| [Syntax.lean](Papers/arxiv_2511_08494/Syntax.lean) | Two-sorted languages `edLang` and `edaLang`, language inclusion `edToEda`, structure operations (`geomDist`, `geomAdd`, `geomMul`, `geomZero`, `geomOne`, `geomLt`, `geomLe`, `geomAngle`), and Definitions 1–8 (`geomBetween` .. `geomRightAngle`). |
| [Axioms.lean](Papers/arxiv_2511_08494/Axioms.lean) | First-order sentences for `RCF1`–`RCF17`, `D1`–`D7`, `D6'`, `D6-n`, `D7-n`, `A1`–`A4`, `D5-h`, and theories `rcfTheory`, `edBaseGeomTheory`, `edTheory`, `edTheoryD6Prime`, `edaAngleTheory`, `edaTheory`, `hdaTheory`, `ednTheory`, `edanTheory`. |
| [Sentences.lean](Papers/arxiv_2511_08494/Sentences.lean) | Tarski's single-sorted language `tarskiLang` and axioms `T1`–`T11` (`tarskiTheory`), Section 6.1 translation `tarskiToEdSentence` + `realize_tarskiToEdSentence`, and formal sentences for Theorems 1–13, Corollary 1, and Lemma 1. |
| [EdSoundTheorems.lean](Papers/arxiv_2511_08494/EdSoundTheorems.lean) | Ordered-field derivation from `RCF1`–`RCF16`, sound proofs in arbitrary models `M ⊨ edTheory` of `D6 → D6'`, ray/segment uniqueness, Theorem 1 (`SSS → AAA`), Theorem 2 (`SAS`), Corollary 1 (isosceles base angles), angle doubling, Theorem 6 (interior angle sum), and interior segment construction + Theorem 4 (`SSS → AAA` similarity) in metric models `M ⊨ edTheory` satisfying `thm8TriangleInequalitySentence`. |
| [Models.lean](Papers/arxiv_2511_08494/Models.lean) | Real-valued coordinate structures `realEdStruct`, `edRealEucNStructure n`, `edRealL4NStructure n`, and `edRealEucWithAngle a`, proving `rcf_models_real`, `normed_models_edBaseGeom`, `edRealEucNStructure_models_ednTheory`, `edRealL4NStructure_models_ednTheory`, Euclidean Pythagoras/five-segments, Theorem 4 in $(\mathbb{R}^2, \|\cdot\|_2)$ and $(\mathbb{R}^2, \|\cdot\|_4)$, and Tarski's `tarskiTheory` in $(\mathbb{R}^2, \|\cdot\|_2)$. |
| [EdRefutations.lean](Papers/arxiv_2511_08494/EdRefutations.lean) | Satisfiability of `edTheory` and `ednTheory n` (`n ≥ 2`), degeneracy and non-transitivity of Definition 5 angle congruence in $(\mathbb{R}^2, \|\cdot\|_2)$, and formal refutations of Theorem 3 (`ASA`), Theorem 5 (`AA`), Theorem 7 (Pythagoras), Theorem 9 (five segments), Section 6.1 `tarskiToEdSentence t5Sentence`, and Section 7/9 completeness. |
| [EdaHdaRefutations.lean](Papers/arxiv_2511_08494/EdaHdaRefutations.lean) | Formal inconsistency proofs of `edaTheory`, `hdaTheory`, and `edanTheory n` (`n ≥ 2`), incompatibility of Axiom A3 with Lemma 1, non-conservativity of `edaTheory` over `edTheory`, and totalization-free refutations of every extension of Section 5 Eq. (3) (`paperEq3Angle`) against Axioms A2, A3, and D5-h. |

---

## Paper-to-Lean Fidelity Table

| Paper Item | Source (`mathematics-3796789.tex`) | Lean Declaration (`Papers.arxiv_2511_08494.*`) | Carrier / Context | Status | Summary | Audit Notes |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Languages $L(\mathscr{E}_d), L(\mathscr{E}_{da})$ | `L621-659`, `L1742-1749` | `GeomSort`, `edLang`, `edaLang`, `edToEda` | Two-sorted `MSLanguage` | Proved / Defined | Point/number sorts, $d, +, \cdot, 0, 1, <$, and $a$. | Exact 2-sorted signature. |
| Axioms $\mathrm{RCF1}\text{–}\mathrm{RCF17}$ | `appendix:a`, `L2387-2441` | `rcf1Sentence` .. `rcf17Sentence`, `rcfTheory` | `edLang.MSSentence` / `MSTheory` | Proved / Defined | Ordered field axioms + definable cut schema `RCF17`. | Parameterized formula schema `rcf17Sentence Γ Φ Ψ`. |
| Axioms $\mathrm{D1}\text{–}\mathrm{D7}, \mathrm{D6'}$ | `L678-795` | `d1Sentence` .. `d7Sentence`, `d6PrimeSentence`, `edTheory` | `edLang.MSSentence` / `MSTheory` | Proved / Defined | Metric, extension, similarity, and 2D simplex bounds. | `edTheory_models_d6Prime` proves `D6 → D6'` under `edTheory`. |
| Definition 1 (`Between`) | `def:Between`, `L819-830` | `betweenFml`, `geomBetween` | `M .point → M .point → M .point → Prop` | Proved / Defined | $B(abc) :\iff d(ac) = d(ab) + d(bc)$. | Non-strict metric betweenness. |
| Definition 2 (`Collinear`) | `def:Collinear`, `L838-852` | `collinearFml`, `geomCollinear` | `M .point → M .point → M .point → Prop` | Proved / Defined | $L(abc) :\iff B(abc) \lor B(bca) \lor B(cab)$. | Three-way betweenness disjunction. |
| Definition 3 (`△ ≡ △`) | `def:TriAngle-congruence`, `L855-866` | `triCongFml`, `geomTriCong` | `6`-ary predicate on `M .point` | Proved / Defined | $\triangle abc \equiv \triangle a'b'c'$ by equality of three side lengths. | Exact SSS definition. |
| Definition 4 (`△ ∼ △`) | `def:Similar-triangles`, `L868-883` | `triSimFml`, `geomTriSim` | `6`-ary predicate on `M .point` | Proved / Defined | $\exists k \ne 0$, proportional corresponding sides. | Exact existential ratio-factor definition. |
| Definition 5 (`∠ ≡ ∠`) | `def:Angle-congruence`, `L896-907` | `angleCongFml`, `geomAngleCong`, `edRealEuc_degenerate_angleCong`, `edRealEuc_not_angleCong_trans` | `6`-ary predicate on `M .point` | Defined; transitivity refuted (Case 2) | Docking definition allows $p''=v'$ or $q''=v'$, collapsing degenerate angles and breaking transitivity. | Witnessed in $(\mathbb{R}^2, \|\cdot\|_2)$. |
| Definition 6 (`∠ ≡ ∠ +̃ ∠`) | `def:Sum-angles`, `L925-987` | `angleAddCommonFml`, `geomAngleAddCommon`, `angleAddFml`, `geomAngleAdd` | `4`-ary and `9`-ary predicates on `M .point` | Proved / Defined | Non-supplementary + supplementary angle addition. | Exact 2-case union + general-vertex extension. |
| Definition 7 (`∠ ≤̃ ∠`, `∠ <̃ ∠`) | `def:Angles-comparison`, `L991-1006` | `angleLeFml`, `geomAngleLe`, `angleLtFml`, `geomAngleLt` | `6`-ary predicates on `M .point` | Proved / Defined | Angle order via `geomAngleAdd` and non-congruence. | Exact syntactic and semantic definitions. |
| Definition 8 (`Right angle`) | `def:Perpendicular`, `L1012-1022` | `rightAngleFml`, `geomRightAngle` | `M .point → M .point → M .point → Prop` | Proved / Defined | $a \ne b \land a \ne c \land b \ne c \land \exists a', B(aba') \land d(ba)=d(ba') \land d(ca)=d(ca')$. | Exact reflection definition of $R(abc)$. |
| Theorem 1 ($\mathrm{SSS} \to \mathrm{AAA}$) | `thm:(SSS-AAA)`, `L1033-1050` | `thm1SssAaaSentence`, `edTheory_models_thm1SssAaa` | Arbitrary `M ⊨ edTheory` | Proved | Congruent triangles have congruent corresponding angles. | Proved from `D3` and `RCF2`. |
| Theorem 2 ($\mathrm{SAS}$) | `thm:(SAS)`, `L1055-1119` | `thm2SasSentence`, `edTheory_models_thm2Sas` | Arbitrary `M ⊨ edTheory` | Proved | Two equal sides and included congruent angle imply $\triangle bac \equiv \triangle b'a'c'$. | Uses ray uniqueness via `D2` and `D5`. |
| Theorem 3 ($\mathrm{ASA}$) | `L1120-1131` | `thm3AsaSentence`, `edRealEuc_not_models_thm3Asa`, `not_edTheory_entails_thm3Asa` | $(\mathbb{R}^2, \|\cdot\|_2) \models \mathscr{E}_d$ | Refuted (Case 2) | Missing non-collinearity guard; fails on distinct collinear triples $(0,0),(1,0),(2,0)$ and $(0,0),(1,0),(3,0)$. | Disproved under standard Lean axioms. |
| Corollary 1 (`Isosceles`) | `thm:(Isosceles-triangle)`, `L1179-1213` | `cor1IsoscelesSentence`, `edTheory_models_cor1Isosceles` | Arbitrary `M ⊨ edTheory` | Proved | $d(ca) = d(cb) \to \angle cab \equiv \angle cba$. | Follows from `edTheory_models_thm1SssAaa`. |
| Theorem 4 ($\mathrm{SSS} \to \mathrm{AAA}$ sim.) | `thm:Similar-triangle-equal-angles`, `L1215-1227` | `thm4SimSssAaaSentence`, `edTheory_interior_segment_of_triangleIneq`, `edTheory_models_thm4SimSssAaa_of_triangleIneq`, `edRealEucStructure_models_thm4SimSssAaa`, `edRealL4Structure_models_thm4SimSssAaa` | Metric models `M ⊨ edTheory` + `thm8` | Proved in metric models; gap in `edTheory` | Proof at `L1244-1246` assumes interior segment construction absent from outward-only `D4`; proved in every metric model of `edTheory`, incl. $(\mathbb{R}^2, \|\cdot\|_2)$ and $(\mathbb{R}^2, \|\cdot\|_4)$. | See `## Formalization Notes` §4. |
| Theorem 5 ($\mathrm{AA}$ similarity) | `thm:Triangle-similarity-criterion-AA`, `L1252-1262` | `thm5SimAaSentence`, `edRealEuc_not_models_thm5SimAa`, `not_edTheory_entails_thm5SimAa` | $(\mathbb{R}^2, \|\cdot\|_2) \models \mathscr{E}_d$ | Refuted (Case 2) | Fails for $a=(0,0), b=(3,0), c=(2,0), b'=(1,0), c'=(1,0)$. | Disproved under standard Lean axioms. |
| Theorem 6 (`Interior angle sum`) | `thm:Interior-angle-sum`, `L1288-1326` | `thm6InteriorAngleSumSentence`, `edTheory_models_thm6InteriorAngleSum` | Arbitrary `M ⊨ edTheory` | Proved | Midpoint triangle angles match $\angle cvq, \angle qvp, \angle pvb$. | Proved in full via `D5` and `geomAngleCong_double`. |
| Theorem 7 (`Pythagoras`) | `thm:(Pythagoras)`, `L1336-1344` | `thm7PythagorasSentence`, `edRealL4_not_models_thm7Pythagoras`, `not_edTheory_entails_thm7Pythagoras` | $(\mathbb{R}^n, \|\cdot\|_4) \models \mathscr{E}_d^n$ ($n \ge 2$) | Refuted (Case 2) | Holds in $(\mathbb{R}^n, \|\cdot\|_2)$ (`edRealEucStructure_models_thm7Pythagoras`), fails in $(\mathbb{R}^n, \|\cdot\|_4)$. | Disproved under standard Lean axioms. |
| Theorem 8 (`Triangle inequality`) | `thm:(Triangle-inequality)`, `L1416-1422` | `thm8TriangleInequalitySentence`, `realEd_models_thm8TriangleInequality` | `edLang.MSSentence` / metric spaces | Dependent on refuted result | Statement formalized (and verified in metric spaces); `edTheory` proof skipped (depends on refuted Theorem 7 Pythagoras). | Documented in `## Formalization Notes`. |
| Theorem 9 (`Five segments`) | `thm:Five-segments`, `L1495-1505` | `thm9FiveSegmentsSentence`, `edRealL4_not_models_thm9FiveSegments`, `not_edTheory_entails_thm9FiveSegments` | $(\mathbb{R}^2, \|\cdot\|_4) \models \mathscr{E}_d$ | Refuted (Case 2) | Holds in $(\mathbb{R}^n, \|\cdot\|_2)$, fails in $(\mathbb{R}^2, \|\cdot\|_4)$ via IVT witness. | Disproved under standard Lean axioms. |
| Theorem 10 (`Pasch`) | `thm:Axiom-of-Pasch`, `L1571-1576` | `thm10PaschSentence` | `edLang.MSSentence` | Dependent on refuted result | Statement formalized; proof skipped (depends on refuted Theorem 7 Pythagoras). | Documented in `## Formalization Notes`. |
| Axioms $\mathrm{A1}\text{–}\mathrm{A4}$, Theory $\mathscr{E}_{da}$, Lemma 1, Thm 11–13 | `L1733-1944` | `a1Sentence` .. `a4Sentence`, `edaTheory`, `edaTheory_inconsistent_def5_a2_a4`, `a3Sentence_not_compatible_with_lem1`, `edaTheory_not_conservative_over_ed` | `edaLang` structures | Refuted (Case 2) | `edaTheory` is inconsistent (`Def. 5 + A2 + A4`) and non-conservative over `edTheory`; `A3` contradicts `Lemma 1`. | Disproved under standard Lean axioms. |
| Section 5 Consistency & Eq. (3) | `sec:Consistency`, `eq:Def-of-Angle-in-Model`, `L1946-2058` | `edRealEucStructure_models_edTheory`, `edTheory_isSatisfiable`, `not_edRealEucWithAngle_models_edaTheory`, `paperEq3Angle`, `edRealEucWithAngle_eq3_ext_not_models_a2`, `edRealEucWithAngle_eq3_ext_not_models_a3` | $(\mathbb{R}^2, \|\cdot\|_2)$ | Proved / Refuted (Case 2) | $\mathscr{E}_d$ is consistent; no angle function models $\mathscr{E}_{da}$, and every total extension of Eq. (3) on $p \ne v \land q \ne v$ violates `A2` and `A3`. | Totalization-free refutations. |
| Section 6.1 $\mathscr{E}_2 \to \mathscr{E}_d$ Translation | `L2066-2107`, `appendix:b` | `tarskiTheory`, `tarskiToEdSentence`, `realize_tarskiToEdSentence`, `edRealL4_not_models_tarskiToEd_t5` | `tarskiLang` $\to$ `edLang` | Refuted (Case 2) | Translation and semantic equivalence proved, but `tarskiToEdSentence t5Sentence` fails in $(\mathbb{R}^2, \|\cdot\|_4) \models \mathscr{E}_d$. | Refutes Section 6 mutual interpretability. |
| Section 7 Completeness of $\mathscr{E}_d$ | `L2300-2306` | `not_edTheory_isComplete` | `edTheory : edLang.MSTheory` | Refuted (Case 2) | `thm7PythagorasSentence` is independent of `edTheory`. | Separated by $(\mathbb{R}^2, \|\cdot\|_2)$ vs. $(\mathbb{R}^2, \|\cdot\|_4)$. |
| Section 8 Theory $\mathscr{H}_{da}$ & $\mathrm{D5\text{-}h}$ | `L2308-2342` | `d5hSentence`, `hdaTheory`, `hdaTheory_inconsistent`, `not_hdaTheory_isSatisfiable`, `edRealEucWithAngle_eq3_ext_not_models_d5h` | `edaLang` structures | Refuted (Case 2) | `hdaTheory` is inconsistent (`Def. 5 + A2 + A4`); every Eq. (3) extension violates `D5-h` on distinct collinear triples. | Disproved under standard Lean axioms. |
| Section 9 Theories $\mathscr{E}_d^n, \mathscr{E}_{da}^n$ ($n \ge 2$) | `sec:Geometry-of-Higher`, `L2343-2372` | `d6nSentence`, `d7nSentence`, `ednTheory`, `edanTheory`, `ednTheory_isSatisfiable`, `not_ednTheory_isComplete`, `not_edanTheory_isSatisfiable` | $n \ge 2$ dimensions | Proved / Refuted (Case 2) | `ednTheory n` is satisfiable (`edRealEucNStructure n` and `edRealL4NStructure n`) and incomplete; `edanTheory n` is inconsistent. | Uses `PaperLib.Geometry.EquilateralSet.Basic` and `PaperLib.Geometry.EquilateralSet.UpperBound`. |
