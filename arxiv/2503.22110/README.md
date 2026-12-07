# Equivalences and Distinctions in Lexicographic Shellability of Posets (`arXiv:2503.22110v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Stephen Lacina and Grace Stadnyk,
*"Equivalences and Distinctions in Lexicographic Shellability of Posets"* (`arXiv:2503.22110v1`).
Every sound definition, construction, lemma, proposition, and theorem across Sections 2–6 —
including the graded and nongraded CC-not-CL separations (`thm:cc but not cl posets`), the
equivalence of TCL-shellability and CC-shellability (`thm: tcl iff cc`), the conditional
RFAS-to-shellability theorem given a linear extension of $\mathcal{M}_\Omega$, and the
equivalence of TCL-shellability and LCRFAS (`thm: tcl iff RFAS`) together with `ex:RFAS not
LCRFAS` — is formalized under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`). Unconditional RFAS termination, global antisymmetry of $\mathcal{M}_\Omega$, and
unconditional RFAS sufficiency for shellability in Section 5 (`prop:all paths lead to first atom
chain`, `prop:compatible max chain order from RFAS`, and the unconditional claim of
`thm:RFAS implies shellable`) do not hold as stated and are formally refuted under standard Lean
axioms in `Papers/arxiv_2503_22110/Refutations.lean` (see `## Formalization Notes`).

## Formalization Notes

This document records mathematical discrepancies and formalization repairs observed in Stephen
Lacina and Grace Stadnyk, *"Equivalences and Distinctions in Lexicographic Shellability of Posets"*,
`arXiv:2503.22110v1` (`ct-hershstadnyk.tex`), together with the
corresponding Lean 4 refutations, counterexamples, and amended statements proved under standard Lean
axioms.

All standing hypotheses for Sections 5–6 (a nontrivial finite bounded poset `P` admitting an RFAS,
a TCL-labeling, and an LCRFAS) are jointly inhabited on the 4-element Boolean diamond in
`Papers.arxiv_2503_22110.nonvacuity_standing_hypotheses`
(`Papers/arxiv_2503_22110/Refutations.lean`).

---

### 1. Non-Termination of Arbitrary Pseudo-Descent Replacement (Proposition 5.11, `prop:all paths lead to first atom chain`, `ct-hershstadnyk.tex:1107`)

- **Compiled statement**: Let $P$ be a finite, bounded poset with an RFAS $\Omega$. Proposition 5.11
  (`prop:all paths lead to first atom chain`, `ct-hershstadnyk.tex:1107–1109`) asserts that any
  sequence of maximal chains obtained by repeatedly replacing pseudo descents in maximal chains of
  $P$ with the corresponding first atom chains must eventually reach $c(\{\hat{0}\}, \hat{0},
  \hat{1})$.
- **Discrepancy on genuine carriers**: The inductive proof on `L1111–1116` proceeds by bounding the
  longest path from $c(\{\hat{0}\}, \hat{0}, \hat{1})$ to $m$; in the base case (`L1113`), it
  deduces $m' \neq c(\{\hat{0}\}, \hat{0}, \hat{1})$ after replacing a pseudo descent above $y$,
  which relies on knowing that $m'$ cannot cycle back to $m$ via distinct pseudo descents. In
  general, an RFAS satisfies only conditions (i) and (ii) of `def:RFAS`, which do not forbid cyclic
  sequences of `RFASStep` moves. On the 9-element complete layered poset `P_9` (rank profile
  `1-2-3-2-1`) equipped with the verified RFAS `Omega_9`, there is an explicit `6`-cycle of
  maximal chains `m9 0 ← m9 1 ← m9 2 ← m9 3 ← m9 4 ← m9 5 ← m9 0` under `RFASStep Omega_9`, none
  of whose members is `firstAtomChain Omega_9 [.bot] .bot .top = [.bot, .a 0, .b 0, .c 0, .top]`.
- **Counterexample**:
  `Papers.arxiv_2503_22110.not_all_paths_lead_to_first_atom_chain`
  (`Papers/arxiv_2503_22110/Refutations.lean`, using `isRFAS_omega9`).

---

### 2. Antisymmetry of $\mathcal{M}_\Omega$ (Proposition 5.12, `prop:compatible max chain order from RFAS`, `ct-hershstadnyk.tex:1118`)

- **Compiled statement**: Let $P$ be a finite, bounded poset with an RFAS $\Omega$, and let
  $\mathcal{M}_\Omega$ be the reflexive-transitive closure of $m \to m'$ (`def:max chain order from
  RFAS`, `L1087–1089`). Proposition 5.12 (`prop:compatible max chain order from RFAS`,
  `ct-hershstadnyk.tex:1118–1120`) asserts that $\mathcal{M}_\Omega$ is a partial order with
  unique minimal element $c(\{\hat{0}\}, \hat{0}, \hat{1})$.
- **Discrepancy on genuine carriers**: The proof (`L1122–1124`) deduces antisymmetry directly from
  `prop:all paths lead to first atom chain`. Because `RFASStep Omega_9` on `P_9` admits the
  `6`-cycle above, the reflexive-transitive closure `RFASPreorder Omega_9` fails antisymmetry:
  `m9 0 ≠ m9 1`, yet both `RFASPreorder Omega_9 (m9 0) (m9 1)` and `RFASPreorder Omega_9 (m9 1)
  (m9 0)` hold.
- **Counterexample**:
  `Papers.arxiv_2503_22110.not_compatible_max_chain_order_from_RFAS`
  (`Papers/arxiv_2503_22110/Refutations.lean`).
- **Note on downstream Section 6 (`lem: RFAS has compatible labeling`)**: Condition (LC) of
  `def:LCRFAS` (`L1152–1159`) explicitly requires existence of a linear extension $\Gamma$ of
  $\mathcal{M}_\Omega$; consequently `IsLCRFAS.antisymm` holds for every LCRFAS, and Section 6
  (`lem:TCL implies RFAS`, `lem: RFAS has compatible labeling`, `thm: tcl iff RFAS`) does not
  depend on `prop:compatible max chain order from RFAS` once interval reachability
  (`prop:exists path to first atom chain`, formalized in
  `Papers.arxiv_2503_22110.exists_interval_path_to_firstAtomChain`) is used directly in the
  proof of `isLCRFAS_implies_exists_compatible` (`Papers/arxiv_2503_22110/Lcrfas.lean`).

---

### 3. Linear-Extension Existence and Unconditional RFAS Sufficiency (Theorem 5.13, `thm:RFAS implies shellable`, `ct-hershstadnyk.tex:99, 129, 193, 1126, 1128`)

- **Compiled statements**:
  - Theorem 5.13 (`thm:RFAS implies shellable`, `ct-hershstadnyk.tex:1128–1130`) states: *"Suppose finite, bounded
    poset $P$ admits an RFAS $\Omega$. Let $M_\Omega$ be as defined in Definition 5.8. Then any
    linear extension of $M_\Omega$ gives a shelling of the order complex $\Delta(P)$."*
  - Abstract (`L99`), Figure 1 (`fig:implications`, `L129`), Introduction (`L193`), and Section 5
    prose (`L1126`) further assert unconditionally that admitting an RFAS implies shellability of
    $P$ (`AdmitsRFAS P → (orderComplex P).IsNonpureShellable`).
- **Separation of conditional vs. unconditional claims**:
  - *Conditional part (holds and formalized)*: Whenever an RFAS `Omega` on a finite bounded poset `P`
    does admit a linear extension `Gamma` of $\mathcal{M}_\Omega$, `Gamma` produces a non-pure
    shelling order of `orderComplex P` (`Papers.arxiv_2503_22110.rfas_linearExtension_isNonpureShellingOrder`,
    `Papers.arxiv_2503_22110.isNonpureShellable_of_isRFASLinearExtension`), with restriction set
    characterized by pseudo descents (`Papers.arxiv_2503_22110.rfas_linearExtension_mem_restrictionSet_iff`,
    `Papers/arxiv_2503_22110/Rfas.lean`). This proof uses only `prop:exists path to first atom chain`
    and does not require global antisymmetry of $\mathcal{M}_\Omega$.
  - *Linear-extension existence (refuted)*: On `(P_9, Omega_9)`, the cycle in `RFASPreorder Omega_9`
    precludes any linear extension `Gamma` of $\mathcal{M}_{\Omega_9}$.
  - *Unconditional RFAS sufficiency (refuted)*: Not every finite bounded poset admitting an RFAS is
    shellable. The 33-element graded bounded face poset `P_rp2` of the 6-vertex minimal
    triangulation of the real projective plane $\mathbb{R}P^2$ (with $6$ vertices, $15$ edges, $10$
    triangles, $\hat{0}$, and $\hat{1}$) admits the verified root-independent RFAS `Omega_rp2`
    (`isRFAS_omega_rp2`), yet `orderComplex P_rp2` is not non-pure shellable: removing $\hat{0}$ and
    $\hat{1}$ yields the barycentric subdivision `sdRP2`, a pure $2$-dimensional complex with no free
    ridge whose reduced Euler characteristic is $0$, contradicting `reducedEulerChar_ofFacets` for
    any shelling order.
- **Verified counterexamples**:
  - `Papers.arxiv_2503_22110.exists_rfas_no_linear_extension` (`P_9`, `Omega_9`)
  - `Papers.arxiv_2503_22110.not_rfas_implies_shellable` (`P_rp2`, `Omega_rp2`, via
    `Papers.arxiv_2503_22110.not_isNonpureShellable_orderComplex_rp2`)
  (`Papers/arxiv_2503_22110/Refutations.lean`).
- **Downstream results not formalized** (depend on `prop:all paths lead to first atom chain` and
  `prop:compatible max chain order from RFAS`): unconditional existence of a linear extension of
  $\mathcal{M}_\Omega$ and the unconditional implication "every finite bounded poset admitting an
  RFAS is shellable" (`ct-hershstadnyk.tex:99, 129, 193, 1126, 1128`). The conditional statement of
  `thm:RFAS implies shellable` assuming a linear extension `Gamma` of $\mathcal{M}_\Omega$ exists
  (`Papers.arxiv_2503_22110.rfas_linearExtension_isNonpureShellingOrder` and
  `Papers.arxiv_2503_22110.isNonpureShellable_of_isRFASLinearExtension`), Remark `L1144-1146`
  (`Papers.arxiv_2503_22110.rfas_linearExtension_mem_restrictionSet_iff`), and all of Section 6
  (`lem:TCL implies RFAS`, `lem: RFAS has compatible labeling`, `rmk:only need compatible with RFAS to get TCL`,
  `thm: tcl iff RFAS`, and `ex:RFAS not LCRFAS`) are true independently of the refuted propositions
  and are formalized in full without assuming them.

---

### 4. Descending-Chain Count in `[0̂, x]` of `PGrad` (`ct-hershstadnyk.tex:634`)

- **Compiled statement**: In Section 3 (`ct-hershstadnyk.tex:634`), for the graded 15-element poset
  $P$ of `fig: ccnotclex` (`PGrad`) and the rank-3 element $x$ of degree $7$ (vertex `⟨11⟩`), the
  prose states that $[\hat{0}, x]$ has *"three topologically descending chains, namely the saturated
  chains labeled $(1,6,1)$, $(1,7,1)$, and $(1,9,1)$"*.
- **Discrepancy on genuine carriers**: Under the EC-labeling `pGradEC` of `fig: ccnotclex`
  (`L378–428`), the interval $[\hat{0}, x]$ actually contains **four** maximal chains all of whose
  consecutive edge pairs are topological descents: `(1,6,1)`, `(1,7,1)`, `(1,9,1)`, and `(1,11,1)`
  (via `[⟨0⟩, ⟨3⟩, ⟨8⟩, ⟨11⟩]`). Thus $(\hat{0}, x)$ is homotopy equivalent to a wedge of four
  $1$-spheres rather than three; the qualitative conclusion on `L634` (that `PGrad` is not the face
  lattice of a regular CW-complex) still holds.
- **Verified theorem**:
  `Papers.arxiv_2503_22110.pGrad_c1_four_descending_chains`
  (`Papers/arxiv_2503_22110/ExamplesBasic.lean`).

---

### 5. Descent-Set Equivalence Scope (`rmk: descent sets`, `ct-hershstadnyk.tex:235–238`)

- **Compiled statement**: Remark `rmk: descent sets` (`ct-hershstadnyk.tex:235–238`) states that if
  $\lambda$ is a TCL-labeling of $P$ and $\lambda'$ is another CE-labeling with the exact same
  topological descents (and hence topological ascents) at all $u \lessdot v \lessdot w$, then
  $\lambda'$ must also be a TCL-labeling of $P$.
- **Discrepancy on genuine carriers**: Matching topological ascents/descents preserves the
  existence and uniqueness of a topologically ascending chain in every rooted interval
  (`Papers.arxiv_2503_22110.hasUniqueTopAscending_of_topAsc_iff`), and when $\Lambda'$ is linearly
  ordered and distinct maximal chains in every rooted interval have distinct, prefix-free label
  sequences, it preserves CC- and TCL-labeling (`Papers.arxiv_2503_22110.isCCLabeling_of_topAsc_iff_of_noPrefix`).
  Without prefix-freedom / distinctness, however, matching topological ascents/descents need not
  preserve the requirement that the unique topologically ascending chain lexicographically precede
  all other maximal chains in $[x, y]_r$: on the 6-element poset `SameAscP`, modifying `sameAscLam`
  to `sameAscLam'` preserves every topological ascent and descent while making `[⊥, a1, b1, ⊤]`
  (`labelSeq = [9, 1, 1]`) lose to `[⊥, v, ⊤]` (`labelSeq = [2, 9]`).
- **Counterexample and amended theorems**:
  `Papers.arxiv_2503_22110.exists_same_topAsc_not_lexFirst`,
  `Papers.arxiv_2503_22110.hasUniqueTopAscending_of_topAsc_iff`, and
  `Papers.arxiv_2503_22110.isCCLabeling_of_topAsc_iff_of_noPrefix`
  (`Papers/arxiv_2503_22110/LabelingTheory.lean`).

---

### 6. Minor Notational Notes

- **Subscript in `def:RFAS` (ii)(c) (`ct-hershstadnyk.tex:839`, repeated `L1102`)**: Condition
  (ii)(c) writes "$b_i$ is the first atom of $[a_{i+1}, y]_{r \cup a_i}$". Because $a_{i+1}$ is the
  atom covering $x$ at the bottom of $[a_{i+1}, y]$, a root of $[a_{i+1}, y]$ is a maximal chain of
  $[\hat{0}, a_{i+1}]$, i.e. $r \cup \{a_{i+1}\}$ (as illustrated in `fig:RFAS condition ii` and
  used in `L1104`). `Papers.arxiv_2503_22110.IsRFAS` (`Papers/arxiv_2503_22110/Defs.lean`) uses
  the repaired root `r ++ [as k.succ]`.
- **Lexicographic minimality in `def:CC` and `def:TCL` (`ct-hershstadnyk.tex:224, 230`)**: For
  general partial label posets $\Lambda$, `rmk:lin ext of label set preserves tcl` (`L241`) and
  `thm: tcl iff RFAS` (`L1327`) assume that in every rooted interval $[x, y]_r$, the unique
  topologically ascending maximal chain strictly lexicographically precedes all other maximal
  chains; `Papers.arxiv_2503_22110.IsTCLLabeling` and `IsCCLabeling` include this clause
  explicitly (see also `Papers.arxiv_2503_22110.HasUniqueTopAscending` and
  `exists_same_topAsc_not_lexFirst`).
- **Index swap in proof of `lem:lex cc from tcl gives shelling` (`ct-hershstadnyk.tex:802`)**: The
  prose writes $l < k$ where $k < l$ is intended; the statement itself holds and is proved in
  `Papers.arxiv_2503_22110.ccRelabel_isCCLabeling` (`Papers/arxiv_2503_22110/TclEquivCc.lean`).

## Source & Attribution

- **Title**: *Equivalences and Distinctions in Lexicographic Shellability of Posets*
- **Author(s)**: Stephen Lacina, Grace Stadnyk
- **Copyright**: Copyright © 2025 Stephen Lacina, Grace Stadnyk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.22110 (`arXiv:2503.22110v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Repairs and formalization notes**:
  - Condition (ii)(c) of `def:RFAS` (`ct-hershstadnyk.tex:839`, repeated `L1102`) writes
    `r ∪ a_i` instead of `r ∪ {a_{i+1}}`; `Papers.arxiv_2503_22110.IsRFAS` formalizes the
    intended root `r ++ [as k.succ]`.
  - Section 3 (`ct-hershstadnyk.tex:634`) counts three topologically descending maximal chains in
    $[\hat{0}, x]$ at the rank-3 degree-7 element of `PGrad`; in fact there are four
    (`(1,6,1)`, `(1,7,1)`, `(1,9,1)`, `(1,11,1)`), verified in
    `Papers.arxiv_2503_22110.pGrad_c1_four_descending_chains`.
  - Remark `rmk: descent sets` (`ct-hershstadnyk.tex:235-238`) preserves unique topologically
    ascending chains unconditionally (`hasUniqueTopAscending_of_topAsc_iff`) and `IsCCLabeling`
    under prefix-free distinct label sequences (`isCCLabeling_of_topAsc_iff_of_noPrefix`), while
    without prefix-freedom the global lexicographic-first condition can fail
    (`exists_same_topAsc_not_lexFirst`).
  - Section 2 (`rmk:cc not ec li`) briefly mentions adapting an example of Li (`\cite{liclnotel}`),
    and Section 7 (`sec:open questions`) states prose open questions rather than formal claims.

## Module Map

| Module | Contents |
|:--- |:--- |
| `PaperLib/AlgebraicTopology/SimplicialComplex/NonpureShellability.lean` | Reusable non-pure shellability (`IsNonpureShellingOrder`, `IsNonpureShellable`), prefix-attachment characterization, equivalence with pure shellability for pure complexes, injective relabeling transport, and cone-vertex insertion/erasure invariance. |
| `Papers/arxiv_2503_22110/Defs.lean` | Chain splicing (`chainSplice`, `chainDown`, `chainUp`), `orderComplex` facet correspondence, EL/CL/CC/EC/TCL/self-consistent TCL labelings, RAO/graded RAO/GRAO, `IsRFAS` (`def:RFAS` with `r ++ [as k.succ]`), `firstAtomChain`, `IsPseudoDescent`, `RFASStep`, `RFASPreorder`, `IsLCRFAS`, and `IsCompatibleRFAS`. |
| `Papers/arxiv_2503_22110/LabelingTheory.lean` | Lexicographic-shellability implications (`EC → CC → TCL`, `EL → CL → TCL`, `SelfConsistentTCL → TCL`), `rmk: descent sets` theorems and counterexample, `rmk:lin ext of label set preserves tcl` reduction to `ℕ` and diamond counterexample, and atom-ordering condition (2) necessity for RAO/GRAO/CL-shellability. |
| `Papers/arxiv_2503_22110/ExamplesBasic.lean` | Section 2 `ExLabelingsP` (`fig: labelings`, `ex: labelings`) and Section 3 graded 15-element poset `PGrad` (`fig: ccnotclex`), including `isECLabeling_pGradEC`, `not_isCLShellable_pGrad`, `isELLabeling_pGradDualEL`, and `pGrad_c1_four_descending_chains`. |
| `Papers/arxiv_2503_22110/PGradCW.lean` | Section 3 Figure 4 poset `Fig4Poset` (`ordercmplxaboveanatom`, isomorphic to `Set.Ioo x ⊤` above each atom `x` of `PGrad`), non-sphere theorems for `(x, ⊤)` and `(⊥, ⟨11⟩)`, and regular-CW non-face-lattice theorems (`pGrad_not_orderIso_faceLattice`, `pGradDual_not_orderIso_faceLattice`). |
| `Papers/arxiv_2503_22110/Examples.lean` | Section 3 nongraded 12-element poset `QNongrad` (`nongradedccnotclex`), ordinal sums via `P ⊕ₗ Q` (`Sum.Lex`, `L629`), and `thm_cc_but_not_cl_posets` (`thm:cc but not cl posets`). |
| `Papers/arxiv_2503_22110/TclEquivCc.lean` | Section 4 relabeling (`ccRelabel`, `def:cc label from tcl`), Properties `L702-781`, `ccRelabel_isCCLabeling` (`lem:lex cc from tcl gives shelling`), and `isTCLShellable_iff_isCCShellable` (`thm: tcl iff cc`). |
| `Papers/arxiv_2503_22110/Rfas.lean` | Section 5 `ExWhyNeedDefP` (`ex: why we need def`), `ExNotShellableQ` (`ex:not shellable but RFASi`), `IsRFAS.restrict` (`rmk: restriction of rfas is rfas`), `firstAtomChain` and `IsPseudoDescentIn` theory, `exists_rfasPreorder_firstAtomChain` (`prop:exists path to first atom chain`), and conditional `thm:RFAS implies shellable` (`isNonpureShellable_of_isRFASLinearExtension`, `rfas_linearExtension_mem_restrictionSet_iff`). |
| `Papers/arxiv_2503_22110/Lcrfas.lean` | Section 6 `IsLCRFAS.antisymm`, `isTCLShellable_implies_admitsLCRFAS` (`lem:TCL implies RFAS`), `isLCRFAS_implies_exists_compatible` (`lem: RFAS has compatible labeling`), `isTCLLabeling_of_isRFAS_of_isCompatibleRFAS` (`rmk:only need compatible with RFAS to get TCL`), `isTCLShellable_iff_admitsLCRFAS` & `isCCShellable_iff_admitsLCRFAS` (`thm: tcl iff RFAS`), and `ex:RFAS not LCRFAS` on `(P_15, Omega_15)`. |
| `Papers/arxiv_2503_22110/Refutations.lean` | `nonvacuity_standing_hypotheses` (`Diamond4`), `(P_9, Omega_9)` disproofs of `prop:all paths lead to first atom chain`, `prop:compatible max chain order from RFAS`, and linear-extension existence, plus `(P_rp2, Omega_rp2)` disproof of unconditional RFAS sufficiency for shellability. |
| `Papers/arxiv_2503_22110.lean` | Public umbrella module re-exporting all nine paper modules. |
