# Normality in the Square of the Sorgenfrey Line

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematics preprint *"Normality in the square of the Sorgenfrey line"*
(`arXiv:2511.12327v2`) by Paul Szeptycki and Hongwei Wen.

## Source & Attribution

- **Title**: *Normality in the square of the Sorgenfrey Line*
- **Author(s)**: Paul Szeptycki, Hongwei Wen
- **Copyright**: Copyright © 2026 Paul Szeptycki, Hongwei Wen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.12327 (`arXiv:2511.12327v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

The notes below record the minor statement refinements encountered while formalizing
`arXiv:2511.12327v2` (`main.tex`), together with compiling
counterexamples and repaired theorems proved under standard Lean axioms. (The earlier `v1`
omissions regarding coordinate projections in `\label{setE}` and the identity map in
`\label{thm:E^2normal}` were resolved by the authors in `v2`.)

---

### 1. Continuum vs. $\omega_1$ Indexing and Continuum Hypothesis in `\label{lem:entangled}` (`main.tex:388-395`, `arXiv:2511.12327v2`)

- **Source location**: `arXiv:2511.12327v2`, `main.tex:388-395` (`\label{lem:entangled}`, citing
  Todorčević 1985, property (5) in the proof of Theorem 1).
- **Statement in compiled TeX**:
  > *"Let $E \subseteq \mathbb{R}$ be such that for any continuous function $f$ from a $G_\delta$
  > subset of $\mathbb{R}^n$ into $\mathbb{R}$ ($n < \omega$) there is an $\alpha < 2^\omega$
  > such that $\forall \beta \ge \alpha, f(\{r_\gamma : \gamma < \beta\}^n) \cap E \subseteq
  > \{r_\gamma : \gamma < \beta\}$. Then $E$ is entangled."*
- **Note**: The statement omits the explicit assumption that $\{r_\gamma : \gamma < \kappa\}$
  enumerates $E$ and replaces Todorčević's $\omega_1$-indexing ($\alpha < \omega_1$) with
  $\alpha < 2^\omega$. When $\neg \mathrm{CH}$ holds ($\aleph_1 < 2^\omega$), placing a
  non-$2$-entangled subset $S = D \cup (D + 1)$ of size $\aleph_1$ in the first $\omega_1$
  coordinates and diagonalizing over stages $\gamma \ge \omega_1$ satisfies the continuum-indexed
  closure property while failing $2$-entangledness.
- **Compiling Lean counterexample**:
  `Papers.arxiv_2511_12327.exists_not_isEntangled_hasTodorcevicClosureProp_continuum_of_not_ch`
  (`Papers/arxiv_2511_12327/EntangledCriterion.lean`) proves under `¬ Cardinal.ContinuumHypothesis`
  that there exist $E \subseteq \mathbb{R}$ and a bijection
  $r : \mathfrak{c}.\mathrm{ord}.\mathrm{ToType} \simeq E$ satisfying
  `HasTodorcevicClosureProp Cardinal.continuum E` such that `¬ IsNEntangled 2 E` and
  `¬ IsEntangled E`.
- **Formalized statements**: Both Todorčević's ZFC $\omega_1$-indexed criterion
  (`Papers.arxiv_2511_12327.isEntangled_of_hasTodorcevicClosureProp_aleph_one`) and the
  CH-conditional continuum-indexed criterion
  (`Papers.arxiv_2511_12327.isEntangled_of_hasTodorcevicClosureProp_continuum_of_ch`, used for
  `\label{setE}`) are proved in full.

---

### 2. Universal Quantification and Closure-Disjointness in `\label{lem:przymusinski}` Part (2) (`main.tex:466-474`, `arXiv:2511.12327v2`)

- **Source location**: `arXiv:2511.12327v2`, `main.tex:466-474`.
- **Statement in compiled TeX**: Fixes a single pair of Sorgenfrey-closed sets
  $A, B \subseteq X^2$ and an open cover $\mathcal{A}$ of $A$, and states in Part (2):
  > *"If every $G_q$ can be covered by countably many Sorgenfrey open sets in $\mathcal{A}$, then
  > $X[\leq]^2$ is normal."*
- **Note**: As read literally, (i) fixing a single pair $(A, B)$ (such as $A = B = \emptyset$,
  $\mathcal{A} = \emptyset$) does not force normality of $(X[\leq])^2$ on $X = \mathbb{R}$; and
  (ii) even quantifying over all disjoint closed pairs $(A, B)$, normality requires
  $\overline{U}^\sigma \cap B = \emptyset$ for every $U \in \mathcal{A}$ (without
  closure-disjointness, $\mathcal{A} = \{X^2\}$ satisfies every hypothesis trivially on
  $X = \mathbb{R}$). In addition, Part (1) tacitly assumes $A \cap B = \emptyset$.
- **Compiling Lean counterexamples**:
  `Papers.arxiv_2511_12327.not_lem_przymusinski_literal_part2` and
  `Papers.arxiv_2511_12327.not_lem_przymusinski_without_closure_disjoint`
  (`Papers/arxiv_2511_12327/NoMonotoneNormality.lean`).
- **Formalized statements**: `Papers.arxiv_2511_12327.lem_przymusinski_part1` and
  `Papers.arxiv_2511_12327.normalSpace_of_przymusinski_covering`
  (`Papers/arxiv_2511_12327/NoMonotoneNormality.lean`) formalize Part (1) and the sharp repaired
  Part (2).

---

### 3. Countable Subsets under Uncountable $Q$-Sets in `\label{normalconverse}` and `\label{Prop2.5}` (`main.tex:247`, `335-344`, `arXiv:2511.12327v2`)

- **Source location**: `arXiv:2511.12327v2`, `main.tex:247` ($Q$-set definition), `main.tex:335-337`, and `main.tex:342-344`.
- **Note**: In `v2`, `main.tex:247` defines a $Q$-set to be an *uncountable* subset of $\mathbb{R}$
  whose subsets are all relatively $G_\delta$. Under that definition, countable sets such as
  $\mathbb{Q} \subseteq \mathbb{R}$ have normal Sorgenfrey square and admit the strictly decreasing
  Euclidean self-homeomorphism $x \mapsto -x$, yet neither $\mathbb{Q}$ nor $\mathbb{Q} \setminus C$
  is uncountable.
- **Compiling Lean counterexample**:
  `Papers.arxiv_2511_12327.not_isQSet_rat_with_strictAnti_homeomorph`
  (`Papers/arxiv_2511_12327/PartialConverses.lean`).
- **Formalized statements**: `PartialConverses.lean` proves both the unguarded relative-$G_\delta$
  conclusions (`hasEverySubsetRelativelyGδ_of_normalSpace_sorgenfreySquare_of_strictAnti_homeomorph`,
  `exists_countable_sdiff_hasEverySubsetRelativelyGδ_of_normalSpace_sorgenfreySquare_of_strictAnti`)
  and the `IsQSet` versions carrying the explicit uncountability hypothesis `¬ X.Countable`
  (`isQSet_of_normalSpace_sorgenfreySquare_of_strictAnti_homeomorph`,
  `exists_countable_sdiff_isQSet_of_normalSpace_sorgenfreySquare_of_strictAnti`).

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Cardinal.ContinuumHypothesis` (`PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom`) and `Order.BaumgartnerAxiom` (`PaperLib.SetTheory.Cardinal.BaumgartnerAxiom`) are passed as explicit `Prop` hypotheses to the theorems that assume CH or Baumgartner's Axiom in the source paper.

## Mathematical Scope

Every definition, lemma, proposition, corollary, and theorem of `arXiv:2511.12327v2` is
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
external megatheorem axioms:

- **Axiomatic hypotheses matching the source**: Results in the paper that assume independent
  set-theoretic axioms — specifically Baumgartner's Axiom (`Order.BaumgartnerAxiom`, defined in
  `PaperLib.SetTheory.Cardinal.BaumgartnerAxiom` following Baumgartner 1973) and the Continuum
  Hypothesis (`Cardinal.ContinuumHypothesis`, defined in
  `PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom`) — carry those canonical
  `Prop` predicates as explicit hypotheses. All other results hold unconditionally in Lean with
  standard axioms.
- **Carriers**: For a subset $X \subseteq \mathbb{R}$, the Sorgenfrey subspace $X[\leq]$
  (`SorgenfreySubspace X`) is modeled as the topological subspace of the lower-limit real line
  `TopologicalSpace.SorgenfreyLine` (`PaperLib.Topology.Order.SorgenfreyLine`), and $(X[\leq])^2$
  (`SorgenfreySquare X`) is equipped with the product topology.
- **Open questions**: The two open questions at the end of the paper (`main.tex:682-687`) are
  open research questions rather than theorem claims; the closing deduction connecting them
  (`main.tex:685`) is formalized in `MainResults.lean`.

## Section-to-Module Mapping

| Source section (`main.tex` v2) | Lean module | Key formalized results |
| :--- | :--- | :--- |
| Section 1: Introduction & Definitions (`main.tex:247-280`, `625`) | `Papers/arxiv_2511_12327/Defs.lean` | `SorgenfreySubspace`, `SorgenfreySquare`, hereditary Lindelöfness of `SorgenfreyLine` and $X[\leq]$, `HasCoveringProperty` (shoelace equivalence), `sorgenfreySquareBasicNhds`, `sorgenfreyGraph` (closedness and discreteness for strictly decreasing partial maps) |
| Section 1–2: Set Properties & Entangled Sets (`main.tex:247`, `255`, `384`, `420-423`, `462`, `477`) | `Papers/arxiv_2511_12327/SetProperties.lean` | `IsQSet` (uncountable), `HasEverySubsetRelativelyGδ`, `IsLambdaSet`, `IsConcentratedOnRationals`, `IsPseudonormalSpace`, `IsNEntangled`, `IsEntangled` |
| Section 2: Monotone & $G_\delta$ Extensions (`main.tex:286-290`, `375-382`, `425-445`, `462`, `575-597`) | `Papers/arxiv_2511_12327/MonotoneExtension.lean` | Countable preimage/domain removal yielding Euclidean homeomorphisms (`\label{lem:homeo}`, `exists_countable_diff_preimage_homeomorph_of_antitone`, `exists_countable_diff_homeomorph_of_strictAnti`), strictly decreasing homeomorphism extensions to $\overline{A}^E \setminus C$ (`\label{lem:extend}`, `exists_countable_closure_diff_strictAnti_homeomorph_extension`), Kuratowski $G_\delta$ extensions, continuum cardinality bounds, and Baire category fiber countability |
| Section 2: Partial Converses & Baumgartner's Axiom; Section 3: $\lambda$-Sets (`main.tex:299-369`, `603-657`) | `Papers/arxiv_2511_12327/PartialConverses.lean` | Relative $F_\sigma$ graph separation lemma (`\label{clm:closure}`, `isRelativelyFσ_of_strictAnti_homeomorph_prod_separated`), partial converses for normality (`\label{normalconverse}`, `isQSet_of_normalSpace_sorgenfreySquare_of_strictAnti_homeomorph`, `exists_countable_sdiff_isQSet_of_normalSpace_sorgenfreySquare_of_strictAnti`, `not_isQSet_rat_with_strictAnti_homeomorph`), Baumgartner's Axiom corollary (`\label{BA}`, `exists_uncountable_isQSet_subset_of_baumgartnerAxiom`), pseudonormality of $(X[\leq])^2$ for $\lambda$-sets (`isPseudonormalSpace_sorgenfreySquare_of_isLambdaSet`), its partial converse (`isLambdaSet_of_isPseudonormalSpace_sorgenfreySquare_of_strictAnti_homeomorph`), and non-normality of $(\mathbb{R}[\leq])^2$ |
| Section 2: Anti-Diagonal Lemma & Normality Criterion (`main.tex:466-481`) | `Papers/arxiv_2511_12327/NoMonotoneNormality.lean` | Przymusiński's anti-diagonal lemma (`\label{lem:przymusinski}`, `lem_przymusinski_part1`, `normalSpace_of_przymusinski_covering`, `not_lem_przymusinski_literal_part2`, `not_lem_przymusinski_without_closure_disjoint`) and normality of $(E[\leq])^2$ without uncountable strictly decreasing maps (`\label{thm:E^2normal}`, `normalSpace_sorgenfreySquare_of_forall_strictAnti_countable`, `normalSpace_sorgenfreySquare_of_isTwoEntangled`, `normalSpace_sorgenfreySquare_of_isEntangled`) |
| Section 2: Entangledness Criterion & CH Constructions (`main.tex:388-395`, `413-450`, `567-598`) | `Papers/arxiv_2511_12327/EntangledCriterion.lean` & `Papers/arxiv_2511_12327/EntangledConstructions.lean` | Todorčević's $G_\delta$-closure criterion (`\label{lem:entangled}`, `isEntangled_of_hasTodorcevicClosureProp_aleph_one`, `isEntangled_of_hasTodorcevicClosureProp_continuum_of_ch`, `exists_not_isEntangled_hasTodorcevicClosureProp_continuum_of_not_ch`), CH construction of an entangled set concentrated on $\mathbb{Q}$ (`\label{setE}`, `exists_concentrated_entangled_set_of_continuumHypothesis`), and CH construction of a non-$2$-entangled set concentrated on $\mathbb{Q}$ without uncountable strictly decreasing self-maps (`exists_not_twoEntangled_concentrated_no_strictAnti_of_continuumHypothesis`) |
| Przymusiński's Theorem & Combined Headline Results (`main.tex:231-236`, `247`, `413-422`, `476-481`, `567-598`, `685`) | `Papers/arxiv_2511_12327/MainResults.lean` & `Papers/arxiv_2511_12327.lean` | Przymusiński's theorem (`normalSpace_sorgenfreySquare_of_hasEverySubsetRelativelyGδ`, `normalSpace_sorgenfreySquare_of_isQSet`), combined CH theorems `exists_entangled_concentrated_normalSpace_sorgenfreySquare_of_ch` and `exists_not_twoEntangled_concentrated_normalSpace_sorgenfreySquare_of_ch`, closing Baumgartner's Axiom deduction `not_normalSpace_sorgenfreySquare_of_baumgartnerAxiom_of_no_isQSet`, and top-level umbrella export |
