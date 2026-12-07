# The Logic of Quasi-MV\* Algebras (`arXiv:2503.14081v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the algebraic and proof-theoretic results of *"The logic of quasi-MV\*
algebras"* by Lei Cai, Yingying Jiang, and Wenjuan Chen (`arXiv:2503.14081v1`).

## Formalization Notes

All notes below refer to the compiled LaTeX source `main.tex` of
Lei Cai, Yingying Jiang, and Wenjuan Chen, *"The logic of quasi-MV\* algebras"* (`arXiv:2503.14081v1`).

### 1. Typographical Variable Swap in Meet Monotonicity (`\label{l0.4}`, Item (5))

- **Source location**: Section 3, Corollary 3.19(5) (`\label{l0.4}`, `main.tex` line 1149,
  `arXiv:2503.14081v1`). Note: `main.tex` uses a single shared theorem counter per section, so
  `\label{l0.4}` is item 3.19 in the sequential environment count of Section 3 (`\label{l0.3}` in
  Section 2 is Lemma 2.7).
- **Note**: Corollary 3.19 restates the quasi-order properties of Lemma 2.7 for quasi-Wajsberg\* algebras via term equivalence. Whereas Lemma 2.7(7)
  (`main.tex` line 350) states that $x \le y$ and $u \le v$ imply $x \wedge u \le y \wedge v$,
  Corollary 3.19(5) (`main.tex` line 1149) exchanges $x$ and $y$ in the conclusion, reading:
  > *(5) If $x \le y$ and $u \le v$, then $y \wedge u \le x \wedge v$.*

  Because $\wedge$ is order-preserving rather than contravariant in its first argument, the literal
  inequality $y \wedge u \le x \wedge v$ holds universally in a quasi-Wajsberg\* algebra $\mathbf{W}$
  if and only if $\mathbf{W}$ is flat ($0 = 1$); for example, taking $x = 0$, $y = 1$, and
  $u = v = 1$ in either $[-1, 1]$ (`StandardWajsbergStar`) or the Cartesian-square quasi-Wajsberg\*
  algebra on $[-1, 1] \times [-1, 1]$ gives $0 \le 1$ and $1 \le 1$, while
  $y \wedge u = 1 \not\le 0 = x \wedge v$.
- **Counterexamples & characterization in Lean** (`Papers/arxiv_2503_14081/TermEquivalence.lean`):
  - `Papers.arxiv_2503_14081.forall_qwsInf_swap_le_iff_isFlat`
  - `Papers.arxiv_2503_14081.not_forall_qwsInf_swap_le_cartesianSquareQWS`
  - `Papers.arxiv_2503_14081.not_forall_qwsInf_swap_le_standardWajsbergStar`
- **Amended statement in Lean** (`Papers/arxiv_2503_14081/TermEquivalence.lean`):
  - `Papers.arxiv_2503_14081.qwsInf_mono`:
    `qwsLe x y → qwsLe u v → qwsLe (qwsInf x u) (qwsInf y v)`.

### 2. Diagonal Map in the Subdirect Representation Proof

- **Source location**: Section 4, Proof of Proposition 4.12 (`\label{CL9}`, `main.tex` lines
  1280–1283, `arXiv:2503.14081v1`).
- **Proof-step discrepancy**: Proposition 4.12 (`\label{CL9}`, `main.tex` line 1275) states that
  every quasi-Wajsberg\* algebra $\mathbf{W}$ is representable as a subdirect product of linear
  quasi-Wajsberg\* algebras (which holds unconditionally). In the proof (`main.tex` lines 1280–1281),
  after embedding $\mathbf{W}$ into $\mathbf{M} \times \mathbf{F}$ (with $\mathbf{M} = \mathbf{W}/\mu$
  and $\mathbf{F} = \mathbf{W}/\tau$) and $\mathbf{M}$ into $\prod_{i \in I} \mathbf{M}_i$, the map
  $$\Bigl(\prod_{i \in I} \mathbf{M}_i\Bigr) \times \mathbf{F} \longrightarrow \prod_{i \in I} (\mathbf{M}_i \times \mathbf{F}), \qquad ((x_i)_{i \in I},\, y) \longmapsto (x_i, y)_{i \in I}$$
  is described as an isomorphism. Whenever $|I| \ge 2$ and $\mathbf{F}$ has at least two elements
  (for instance when $\mathbf{W}$ is the non-regular Cartesian-square quasi-Wajsberg\* algebra of
  Example 3.2, so $\mathbf{F} = \mathbf{W}/\tau$ is nontrivial), this diagonal-in-$\mathbf{F}$
  homomorphism is not surjective because every element in its image has a constant $\mathbf{F}$
  component across $i \in I$ (and when $I = \varnothing$ and $\mathbf{F}$ is nontrivial, it is not
  injective). Choosing a nonempty index set $I$ (using the 1-factor product when $\mathbf{M}$ is
  trivial) makes the map an injective homomorphism, yielding an embedding of $\mathbf{W}$ into the
  direct product $\prod_{i \in I} (\mathbf{M}_i \times \mathbf{F})$ of linear quasi-Wajsberg\*
  algebras; corestricting each factor to its homomorphic image subalgebra (which inherits linearity)
  then gives the full Birkhoff subdirect-product representation of Proposition 4.12.
- **Counterexamples in Lean** (`Papers/arxiv_2503_14081/Subdirect.lean`):
  - `Papers.arxiv_2503_14081.not_surjective_prodPiQuasiWajsbergStarHom`
  - `Papers.arxiv_2503_14081.not_surjective_prodPiQuasiWajsbergStarHom_cartesianSquareQWS`
  - `Papers.arxiv_2503_14081.not_injective_prodPiQuasiWajsbergStarHom_of_isEmpty`
- **Repaired proof & full theorem in Lean** (`Papers/arxiv_2503_14081/Subdirect.lean`):
  - `Papers.arxiv_2503_14081.prodPiQuasiWajsbergStarHom_injective` (injective homomorphism for
    `[Nonempty ι]`)
  - `Papers.arxiv_2503_14081.exists_linear_prod_tauQuotient_embedding` (direct-product embedding
    into $\prod_{i \in \iota} (M_i \times W/\tau)$)
  - `Papers.arxiv_2503_14081.exists_subdirect_linear_quasiWajsbergStar_embedding` (Proposition 4.12
    in full subdirect-product strength: injective homomorphism into $\prod_{i \in \iota} L_i$ with
    linear factors $L_i$ and surjective coordinate projections).

## Source & Attribution

- **Title**: *The logic of quasi-MV\* algebras* (arXiv metadata title: *The logic of quasi MV star algebras*)
- **Author(s)**: Lei Cai, Yingying Jiang, and Wenjuan Chen
- **Copyright**: Copyright © 2025 Lei Cai, Yingying Jiang, and Wenjuan Chen (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2503.14081 (`arXiv:2503.14081v1`, `math.LO`, 2025-03-18)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed under CC BY 4.0 without warranties of
  any kind, as set forth in Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode.
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2503_14081.lean` and
  `Papers/arxiv_2503_14081/*.lean`, together with `Papers/arxiv_2503_14081/README.md` and
  `## Formalization Notes`, are an AI-generated mathematical formalization adapted and
  translated from `arXiv:2503.14081v1`. No endorsement by or affiliation with the original authors
  or copyright holders is implied.

## Mathematical Scope & Foundations

Every compiled mathematical definition, example, remark, lemma, proposition, theorem, and corollary
in `arXiv:2503.14081v1` (Sections 2–5; Section 1 is introductory motivation and Sections 6–7 are
concluding remarks and declarations) is formalized inside `namespace Papers.arxiv_2503_14081`
**under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom
axioms, megatheorems, or open-conjecture hypotheses:

1. **Concrete Algebraic Models and MV\*-Algebra Filters** (`CartesianModels.lean`,
   `QuasiMVStar.lean`):
   MV\*-algebras on $[-1, 1]$ (`StandardMVStar`, `val_msAdd_eq_min_max`), the Cartesian-square
   quasi-MV\* algebra on $[-1, 1] \times [-1, 1]$ (`cartesianSquareQMV`), the
   7-element quasi-MV\* algebra (`SevenElemQuasiMVStar`), the Cartesian-square
   quasi-Wajsberg\* algebra on $[-1, 1] \times [-1, 1]$ (`cartesianSquareQWS`),
   MV\*-algebra subtraction and filters (`msSub`, `IsMVStarFilter`), all 15 equational identities
   of Lemma 2.6, all 13 quasi-order properties of Lemma 2.7, and
   Chang's logic $\mathcal{L}^*$ (`ChangStarLogic`).
2. **Quasi-Wajsberg\* Algebras and Mutual Term Equivalence** (`QuasiWajsbergStar.lean`,
   `TermEquivalence.lean`):
   Axioms `(QW*1)`–`(QW*12)` (`QuasiWajsbergStarAlgebra`), the complete equational calculus of
   Remark 3.3, Proposition 3.4, Remark 3.5,
   Proposition 3.6, Lemma 3.7, Proposition 3.8,
   Proposition 3.9, and Proposition 3.10, the quasi-lattice
   structure (`IsQuasiLattice`, `isQuasiLattice_qwsSup_qwsInf`), sign predicates and cones
   (`IsQWSNonneg`, `IsQWSNonpos`, `IsQWSPos`, `IsQWSNeg`), mutually inverse term equivalences
   between quasi-MV\* and quasi-Wajsberg\* algebras
   and between MV\*-algebras and Wajsberg\*-algebras, non-isomorphism
   of the induced and direct Cartesian-square models (Examples 3.13 & 3.15), and all 10 quasi-order
   properties of Corollary 3.19.
3. **Direct Products, Congruences $\mu$ and $\tau$, and Subdirect Representation**
   (`Congruences.lean`, `Subdirect.lean`):
   Binary and indexed direct products, regular elements $R(W)$, congruences $\mu$ and $\tau$
   (`\label{p0.1}`, `\label{l0.5}` including `muTauGen_eq_top` and `comp_muCon_tauCon_eq_top_iff`),
   quotient Wajsberg\* algebra $\mathbf{W}/\mu$ and flat linear quotient $\mathbf{W}/\tau$, canonical embedding into
   $(\mathbf{W}/\mu) \times (\mathbf{W}/\tau)$, and Birkhoff subdirect product
   representations of Wajsberg\* algebras (`exists_subdirect_linear_wajsbergStar_embedding`) and quasi-Wajsberg\* algebras
   (`exists_subdirect_linear_quasiWajsbergStar_embedding`) by linear algebras.
4. **The Propositional Logic $\mathrm{q}\mathcal{L}^*$** (`Deduction.lean`, `Metatheorems.lean`,
   `Lindenbaum.lean`):
   Free formula algebra `QuasiWajsbergStarTerm V` (`existsUnique_evalOps`), Hilbert system
   $\mathrm{q}\mathcal{L}^*$ (`QuasiMVStarLogic.IsAxiom` `(Q1)`–`(Q11)`,
   `QuasiMVStarLogic.Derivable` `(R1)`–`(R3)`, finite proof sequences
   `QuasiMVStarLogic.ExistsProofSeq`, and $\mathrm{q}\mathcal{L}^*$-theories
   `QuasiMVStarLogic.IsTheory`), all 12 metatheorems of Proposition 5.4 including
   subformula replacement (`IsSubformula`, `TermContext`,
   `provablyEquiv_of_subformulaReplacement`), the Lindenbaum–Tarski algebra $[F(V)]_\sim$
   (`QuasiMVStarLogic.LindenbaumAlgebra V`) as a quasi-Wajsberg\* algebra,
   quasi-MV\* algebra, and MV\*-algebra (`LindenbaumAlgebra.instMVStarAlgebra`),
   the MV\*-filter theorem for $\mathrm{q}\mathcal{L}^*$-theories
   (`QuasiMVStarLogic.isMVStarFilter_theoryQuotientSet`), theorem equivalence with Chang's
   $\mathcal{L}^*$ on $R(F(V))$ (`QuasiMVStarLogic.isTheorem_iff_changStarLogic_isTheorem`), and
   $[-1, 1] \times [-1, 1]$ valuation semantics and soundness (`QuasiMVStarLogic.IsValuation`,
   `QuasiMVStarLogic.IsTautology`, `QuasiMVStarLogic.isTautology_of_isTheorem`).

## Section-to-Module Mapping

| Paper Section (`arXiv:2503.14081v1`) | Lean Module | Key Declarations (`namespace Papers.arxiv_2503_14081`) |
|:--- |:--- |:--- |
| Umbrella re-export | `Papers/arxiv_2503_14081.lean` | Re-exports all nine modules below |
| §2 Examples 2.2, 2.4, 2.5; §3 Example 3.2; §5 MV\*-filters | `Papers/arxiv_2503_14081/CartesianModels.lean` | `val_msAdd_eq_min_max`, `cartesianSquareQMV`, `SevenElemQuasiMVStar`, `cartesianSquareQWS`, `msSub`, `IsMVStarFilter` |
| §2 Lemmas 2.6 & 2.7 | `Papers/arxiv_2503_14081/QuasiMVStar.lean` | `qmvSup_eq_pos_neg`, `qmvInf_eq_pos_neg`, `qmvAdd_zero_eq_pos_add_negPart`, `qmvAdd_mono`, `qmvSup_mono`, `qmvInf_mono`, `qmvLe_iff_qmvInf_eq` |
| §3 Equational calculus & quasi-lattice | `Papers/arxiv_2503_14081/QuasiWajsbergStar.lean` | `qwsNeg_qwsImp_eq_qwsImp_qwsNeg`, `qwsImp_qwsInf`, `qwsSup_eq_imp_pos_neg`, `qwsPos_qwsSup`, `IsQuasiLattice`, `isQuasiLattice_qwsSup_qwsInf` |
| §3 Sign cones, term equivalence & quasi-order | `Papers/arxiv_2503_14081/TermEquivalence.lean` | `IsQWSNonneg`, `existsUnique_quasiWajsbergStar_of_quasiMVStar`, `existsUnique_quasiMVStar_of_quasiWajsbergStar`, `quasiMVStar_quasiWajsbergStar_roundTrip`, `mvStar_wajsbergStar_roundTrip`, `qwsImp_mono` |
| §4 Direct products, congruences $\mu,\tau$ & quotients (`\label{p0.1}`–`\label{CL7}`) | `Papers/arxiv_2503_14081/Congruences.lean` | `existsUnique_congruence_mu`, `existsUnique_congruence_tau`, `muTauGen_eq_top`, `comp_muCon_tauCon_eq_top_iff`, `existsUnique_wajsbergStarAlgebra_muQuotient`, `exists_wajsbergStar_prod_flat_embedding` |
| §4 Linearity & subdirect representations (`\label{CL8}`–`\label{CL9}`) | `Papers/arxiv_2503_14081/Subdirect.lean` | `IsWajsbergStarLinear`, `IsQuasiWajsbergStarLinear`, `isQuasiWajsbergStarLinear_tauQuotient`, `exists_subdirect_linear_wajsbergStar_embedding`, `exists_subdirect_linear_quasiWajsbergStar_embedding` |
| §5 Free formulas, Hilbert system & theories | `Papers/arxiv_2503_14081/Deduction.lean` | `existsUnique_evalOps`, `toWajsbergStarTerm`, `QuasiMVStarLogic.IsAxiom`, `QuasiMVStarLogic.Derivable`, `QuasiMVStarLogic.ExistsProofSeq`, `QuasiMVStarLogic.IsTheory` |
| §5 Syntactic metatheorems & replacement | `Papers/arxiv_2503_14081/Metatheorems.lean` | `QuasiMVStarLogic.IsSubformula`, `QuasiMVStarLogic.TermContext`, `QuasiMVStarLogic.provablyEquiv_of_subformulaReplacement`, `QuasiMVStarLogic.provablyEquiv_neg_neg` |
| §5 Lindenbaum algebra, filter theorem, $\mathcal{L}^*$ & soundness (`\label{QL2}`–`\label{cor1}`) | `Papers/arxiv_2503_14081/Lindenbaum.lean` | `QuasiMVStarLogic.LindenbaumAlgebra`, `QuasiMVStarLogic.isMVStarFilter_theoryQuotientSet`, `QuasiMVStarLogic.isTheorem_iff_changStarLogic_isTheorem`, `QuasiMVStarLogic.IsValuation`, `QuasiMVStarLogic.IsTautology`, `QuasiMVStarLogic.isTautology_of_isTheorem` |

See `## Formalization Notes` for two minor statement/proof-step discrepancies noted
during formalization along with their Lean counterexamples and amended formulations.
