# $\mu$-Elements: An Extension of Essential Elements (`arXiv:2503.06739v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *$\mu$-elements: An extension of essential elements* by Elena
Caviglia, Amartya Goswami, and Luca Mesiti (`arXiv:2503.06739v1`), built on canonical `Mathlib` and
`PaperLib` carriers and verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero custom axioms or external megatheorems.

## Formalization Notes

The notes below record mathematical statement discrepancies encountered while formalizing Elena
Caviglia, Amartya Goswami, and Luca Mesiti, *$\mu$-elements: An extension of essential elements*,
`arXiv:2503.06739v1` (`muel.tex`). All counterexamples below are
proved on genuine quantale and frame carriers satisfying the paper's standing assumptions under
standard Lean axioms.

### 1. Arbitrary Meets of $\mu$-Elements in $\mathbb{Z}$ (`muel.tex`, Section 3, Remark 3.10 `\label{remoperations}`, line 245)

- **Source statement**: Remark 3.10 states that in the ideal quantale of $\mathbb{Z}$, the
  prime ideals $p\mathbb{Z}$ are $\mu$-elements whose meet satisfies $\bigwedge_p p\mathbb{Z} = 0$,
  presented as an example showing that an arbitrary meet of $\mu$-elements may not be a
  $\mu$-element.
- **Note**: In any quantale (by Proposition 3.7(1)/(3)), $0 = \bot$ is itself a
  $\mu$-element. Thus $\bigwedge_p p\mathbb{Z} = 0$ in `Ideal ℤ` fails to be an *essential*
  element, but does not fail to be a $\mu$-element. Exhibiting an infinite family of $\mu$-elements
  (even essential elements) whose meet is not a $\mu$-element requires a different quantale, such
  as the open-set frame `TopologicalSpace.Opens (Fin 3 × ℕ)` with the discrete-by-cofinite
  topology, where $U_n = \{(i, m) \mid m \neq n \lor i \in \{0, 1\}\}$ is dense (hence essential
  and a $\mu$-element) for every $n \in \mathbb{N}$ while $\bigwedge_n U_n = \{0, 1\} \times
  \mathbb{N}$ is not a $\mu$-element.
- **Formalization & replacement counterexample (`Papers/arxiv_2503_06739/MuElements.lean`)**:
  - `isMuElement_bot`: $\bot$ is a $\mu$-element in every bounded meet-semilattice.
  - `isMuElement_span_prime_int_and_iInf_eq_bot`: proves $p\mathbb{Z}$ is essential (hence a
    $\mu$-element) in `Ideal ℤ` and $\bigwedge_p p\mathbb{Z} = \bot$ is not essential.
  - `exists_iInf_isMuElement_not_isMuElement`: proves that `TopologicalSpace.Opens (Fin 3 × ℕ)`
    admits essential $\mu$-elements $U_n$ whose infimum $\bigwedge_n U_n$ is not a $\mu$-element.

### 2. Restriction to Intermediate Upsets (`muel.tex`, Section 3, Proposition 3.11, lines 259--261)

- **Source statement**: Let $L$ be a frame and $a, c, d \in L$. If $a \leadsto_\mu c^\uparrow$ and
  $c \le d \le a$, then $a \leadsto_\mu d^\uparrow$. (No proof is given beyond "the proof is
  obvious.")
- **Note**: While the dual statement for downsets ($a \leadsto_\mu c^\downarrow$ and
  $a \le d \le c \implies a \leadsto_\mu d^\downarrow$) holds unconditionally because the bottom
  element $\bot$ is unchanged, passing from $c^\uparrow$ to $d^\uparrow$ replaces the bottom
  element $c$ of $c^\uparrow$ with $d$. In the topological frame `TopologicalSpace.Opens (Fin 4)`
  where a nonempty subset is open iff it contains `0`, taking $c = \emptyset$, $d = \{0\}$, and
  $a = \{0, 1, 2\}$ satisfies $c \le d \le a$ and $a \leadsto_\mu c^\uparrow$ ($a$ is even
  essential in $c^\uparrow$), yet $a$ is not a $\mu$-element in $d^\uparrow$ since $y = \{0, 1, 3\}$
  and $z = \{0, 2, 3\}$ satisfy $y \wedge z = \{0, 3\} > d$, $a \wedge y = \{0, 1\} > d$, and
  $a \wedge z = \{0, 2\} > d$, while $a \wedge (y \wedge z) = \{0\} = d$.
- **Counterexample & adjusted formulations (`Papers/arxiv_2503_06739/MuElements.lean`)**:
  - Counterexamples: `exists_opens_isMuElementUp_and_not_isMuElementUp_of_le` and
    `not_forall_isMuElementUp_of_le_frame`.
  - Adjusted formulations: `IsMuElementDown.of_le` (unconditional downset restriction) and
    `IsMuElementUp.of_le_of_isMuClosed` / `IsMuElementUp.isEssentialUp_of_isMuClosed` (intermediate
    upset restriction when $d$ is $\mu$-closed in $c^\uparrow$).

### 3. Contractions Along Injective Quantale Homomorphisms (`muel.tex`, Section 3, Proposition 3.13, lines 268--287)

- **Source statement**: Let $\varphi : L \to L'$ be an injective quantale homomorphism. If $y$ is a
  $\mu$-element in $L'$, then $\varphi^{-1}(y)$ is a $\mu$-element in $L$.
- **Note**: On line 282 of the proof, the equality $\varphi(\varphi^{-1}(y)) \wedge
  \varphi(x_k) = y \wedge \varphi(x_k)$ is asserted, whereas the Galois connection $\varphi \dashv
  \varphi^{-1}$ only gives the inequality $\varphi(\varphi^{-1}(y)) \le y$; on line 285,
  $y \wedge \varphi(x_1) \wedge \varphi(x_2) \neq 0$ is pushed through $\varphi^{-1}$ as if
  $\varphi^{-1}$ had trivial kernel, even though $\varphi^{-1}(z) = 0$ whenever no nonzero
  $\varphi(u)$ lies below $z$. Concretely, let $L = \mathcal{P}(\{0, 1, 2\})$ and let
  $L' = \mathrm{Open}(\{0, 1, 2, 3\})$ with `{0, 1, 2, 3}` carrying the Alexandrov topology in
  which $2 \in U \implies 3 \in U$. Pulling back along $q = [0, 1, 2, 2]: \mathrm{Fin}\ 4 \to
  \mathrm{Fin}\ 3$ defines an injective (even binary-meet-preserving) quantale homomorphism
  $\varphi : L \to L'$. The open set $y = \{0, 1, 3\} \in L'$ is dense (hence essential and a
  $\mu$-element in $L'$), yet its contraction is $\varphi^{-1}(y) = \{0, 1\}$, which is not a
  $\mu$-element in $\mathcal{P}(\{0, 1, 2\})$.
- **Counterexample & adjusted formulations (`Papers/arxiv_2503_06739/MuElements.lean`)**:
  - Counterexample: `exists_injective_quantaleHom_not_isMuElement_contraction`.
  - Adjusted formulations: `QuantaleHom.isMuElement_contraction` (when $\varphi^{-1}$ reflects nonzero
    elements) and `QuantaleHom.isMuElement_of_map_inf` (when $y = \varphi(x)$ lies in the image of
    an injective meet-preserving quantale homomorphism).

### 4. Proper $\mu$-Elements and $\bot$ (`muel.tex`, Section 2 line 118; Proposition 3.19(2), lines 398--413; Corollary 4.4(2) `\label{css}`, lines 487, 496)

- **Source statement**: Section 2 defines $x$ to be *proper* when $x \neq 1$, and Proposition 3.7(1)
  proves that $0$ is always a $\mu$-element. Corollary 4.4(2) and Proposition
  3.19(2) assume "$L$ has no proper $\mu$-elements."
- **Note**: In any nontrivial quantale ($0 \neq 1$), $0$ itself is a proper $\mu$-element,
  making "no proper $\mu$-elements" hold literally only in the trivial one-element quantale
  ($0 = 1$). Both proofs clearly intend "no *nonzero* proper $\mu$-elements" (in Corollary 4.4(2),
  applying $\mu$-complement existence to $x \neq 0$ produces $x \vee y \neq 0$, which must equal
  $1$).
- **Repairs (`Papers/arxiv_2503_06739/MuElements.lean`, `Complements.lean`)**:
  Both the literal properness formulation (`socle_eq_top_of_forall_isProper_not_isMuElement`,
  `complementedLattice_of_forall_isProper_not_isMuElement`) and the non-vacuous nonzero proper
  formulation (`socle_eq_top_of_forall_ne_bot_isProper_not_isMuElement`,
  `complementedLattice_of_forall_ne_bot_isProper_not_isMuElement`) are proved, along with the
  analogous nonzero-meet socle bound `sInf_ne_bot_isMuElement_le_socle`.

### 5. Modularity in the Compactly Generated Socle Results (`muel.tex`, Section 3, Proposition 3.19, lines 398--413)

- **Source statement**: "Suppose $L$ is a compactly generated quantale. Then: (1) $\bigwedge
  \{\mu\text{-elements of } L\} \le \mathrm{Soc}(L)$; (2) If $L$ does not have any proper
  $\mu$-elements, then $\mathrm{Soc}(L) = 1$." The proof invokes `\cite[Theorem 5.1]{Cal00}`,
  `Corollary \ref{css}` (Corollary 4.4(2)), and `\cite[Theorem 6.7]{Cal00}`.
- **Note**: Both cited theorems of Călugăreanu (`\cite[Theorem 5.1]{Cal00}` and
  `\cite[Theorem 6.7]{Cal00}`) as well as Corollary 4.4(2) hold in *modular*
  compactly generated lattices, whereas Proposition 3.19 omits modularity. Without modularity:
  1. For part (1) in nonzero form ($\bigwedge \{x \neq 0 \mid x \text{ is a }\mu\text{-element}\}$
     — since the literal meet over all $\mu$-elements is vacuously $0 \le \mathrm{Soc}(L)$), and
     for `\cite[Theorem 5.1]{Cal00}` ($\bigwedge \{\text{essential elements}\} = \mathrm{Soc}(L)$):
     let $P = \mathrm{RevPrefix} \times \mathrm{RevPrefix}$, where $\mathrm{RevPrefix}$ is the
     reverse-prefix binary tree with adjoined $\bot$. Then $M = \mathrm{AdjoinTopQuantale}(P)$ is
     a nontrivial, compactly generated (well-founded GT), atomless ($\mathrm{Soc}(M) = 0$)
     non-modular integral commutative quantale whose only nonzero $\mu$-elements (and essential
     elements) are $\mathrm{of}(\top)$ and $1$, so $\bigwedge \{x \neq 0 \mid x \text{ is a
     }\mu\text{-element}\} = \bigwedge \{\text{essential elements}\} = \mathrm{of}(\top) \not\le
     0 = \mathrm{Soc}(M)$.
  2. For `\cite[Theorem 6.7]{Cal00}` ("complemented compactly generated $\implies \mathrm{Soc}(L)
     = 1$") and the lattice-level statement of part (2): the complemented compactly generated
     non-modular lattice $L_\infty = \{\bot < q_{n+1} < q_n < \top\} \cup \{m\}$ satisfies
     $\mathrm{Soc}(L_\infty) = m \neq \top$, while `RevPrefix × RevPrefix` is compactly generated
     with no nonzero proper $\mu$-elements yet $\mathrm{Soc} = \bot \neq \top$.
- **Counterexamples & adjusted formulations (`Papers/arxiv_2503_06739/SocleCounterexamples.lean`, `MuElements.lean`)**:
  - Quantale counterexample for Proposition 3.19(1) (nonzero form) & `[Cal00, Thm 5.1]`:
    `not_sInf_ne_bot_isMuElement_le_socle_of_nonmodular_quantale`.
  - Lattice counterexamples for `[Cal00, Thm 6.7]` & lattice-level Proposition 3.19(2):
    `not_socle_eq_top_of_complemented_compactlyGenerated_nonmodular` and
    `not_socle_eq_top_of_forall_ne_bot_isProper_not_isMuElement_nonmodular`.
  - Repaired modular theorems (`[IsModularLattice L]`): `sInf_isEssentialElement_eq_socle`,
    `sInf_ne_bot_isMuElement_le_socle`, and `socle_eq_top_of_forall_ne_bot_isProper_not_isMuElement`
    (alongside literal `sInf_isMuElement_le_socle`).

### 6. Upper Continuity in Modular $\mu$-Complement Existence (`muel.tex`, Section 4, Theorem 4.3 `\label{mcm}` & Corollary 4.4(1)-(2) `\label{emms}`, lines 469--497)

- **Source statement**: If $L$ is a modular quantale and $x, y \in L$ satisfy $x \wedge y = 0$,
  then $y$ has a $\mu$-complement containing $x$; in particular, every element of a modular
  quantale has a $\mu$-complement, and if $L$ has no proper $\mu$-elements then $L$ is complemented.
- **Note**: Line 476 applies Zorn's Lemma to $\mathcal{A} = \{y' \in L \mid y \wedge y' = 0,
  \, x \le y'\}$, which requires $y \wedge \bigvee C = 0$ for chains $C \subseteq \mathcal{A}$.
  While Călugăreanu (`\cite{Cal00}`) assumes upper continuity for this step (automatically
  satisfied by all frames, all ideal quantales `Ideal R`, and all compactly generated quantales), an
  arbitrary modular integral commutative quantale need not be upper continuous: adjoining an
  isolated multiplicative identity $\top$ above the coframe `TopologicalSpace.Closeds ℝ` yields a
  distributive (hence modular) integral commutative quantale `AdjoinTopQuantale (Closeds ℝ)` in
  which $y = \{0, 1\}$ satisfies $0 \wedge y = 0$ yet admits no $\mu$-complement $y'$ (any closed
  $F \subseteq \mathbb{R}$ disjoint from $\{0, 1\}$ misses a third real $p \notin \{0, 1\}$, and
  testing against $\{0, p\}$ and $\{1, p\}$ refutes `IsMuElement (y ⊔ F)`). Because Corollary
  4.4(2) relies on Corollary 4.4(1), both the modular $\mu$-complement existence
  theorems and `complementedLattice_of_forall_ne_bot_isProper_not_isMuElement` assume
  `[IsUpperContinuousLattice L]`.
- **Counterexample & adjusted formulations (`Papers/arxiv_2503_06739/Complements.lean`)**:
  - Counterexample: `not_exists_isMuComplement_closeds_real`.
  - Adjusted formulations: `exists_isEssentialElement_sup_of_inf_eq_bot`, `exists_isMuComplement_ge`,
    `exists_isMuComplement`, and `complementedLattice_of_forall_ne_bot_isProper_not_isMuElement`
    (under `[IsUpperContinuousLattice L]`, with automatic instances for `[IsCompactlyGenerated L]`
    and `[Order.Frame L]`). Note that Corollary 4.4(3) (`IsPseudocomplement.isMuComplement`)
    requires neither completeness nor upper continuity.

### 7. Greatest Disjoint vs. Maximal Disjoint Pseudo-Complements (`muel.tex`, Section 2 line 118 & Section 4, Proposition 4.5 `\label{proppseudocompl}`, lines 503--509)

- **Source statement**: Section 2 defines a *pseudo-complement* of $x$ as the *greatest* element $y$
  satisfying $x \wedge y = 0$. Proposition 4.5 states that in a modular quantale $L$, every
  $\mu$-closed element $a$ is a pseudo-complement of some element in $L$, citing
  `\cite[Corollary 4.3]{Cal00}`.
- **Note**: In Călugăreanu (`\cite{Cal00}`), a "pseudo-complement" (or complement relative
  to disjointness) means an element *maximal* among those disjoint from $b$, whereas in a
  non-distributive modular quantale a greatest disjoint element need not exist unless the element is
  $0$ or $1$. In the finite (hence compactly generated and upper continuous) modular quantale
  `AdjoinTopQuantale (Submodule (ZMod 2) (Fin 3 → ZMod 2))`, the 2-dimensional plane $a = \{v \mid
  v_2 = 0\}$ is $\mu$-closed, yet for every $c$ with $c \wedge a = 0$ there is another line
  disjoint from $c$ not contained in $a$, so $a$ is not the greatest disjoint element of any $c$.
- **Counterexample & adjusted formulations (`Papers/arxiv_2503_06739/Complements.lean`)**:
  - Counterexample: `isMuClosed_and_not_exists_isPseudocomplement_finite_modular`.
  - Adjusted formulations: `IsMuClosed.exists_maximal_inf_eq_bot` (every $\mu$-closed element in an upper
    continuous modular complete lattice is maximal disjoint from some $b$) and
    `IsMuClosed.isPseudocomplement_compl` / `IsMuClosed.exists_isPseudocomplement_frame` (in every
    frame, every $\mu$-closed element is the greatest-disjoint pseudo-complement of $a^c$).

## Source & Attribution

- **Title**: *$\mu$-elements: An extension of essential elements*
- **Author(s)**: Elena Caviglia, Amartya Goswami, Luca Mesiti
- **Copyright**: Copyright © 2025 Elena Caviglia, Amartya Goswami, Luca Mesiti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.06739 (`arXiv:2503.06739v1`); arXiv math.RA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Canonical Carriers

All definitions, propositions, theorems, corollaries, examples, and counterexample remarks in
Sections 2--5 of `muel.tex` (`arXiv:2503.06739v1`) are formalized
inside `namespace Papers.arxiv_2503_06739` under standard Lean axioms:

- **Quantales, frames, and intervals**: stated on `CompleteLattice`, `IsQuantale`,
  `MultiplicativeLattice.IsIntegral`, `Order.Frame`, `Set.Iic` ($b^\downarrow$), and `Set.Ici`
  ($b^\uparrow$), with contractions defined via `sSupHom.rightAdjoint`.
- **Commutative algebra**: ideal quantales `Ideal R`, `Ideal (ZMod n)`, `Ideal ℤ`, and quotients
  `Ideal (R ⧸ Ideal.span {a})` of principal ideal domains (`IsPrincipalIdealRing R`), including
  `Polynomial ℝ ⧸ Ideal.span {X ^ 2 * (X + 1) * (X + 2)}`.
- **Point-set and pointfree topology**: open-set frames `TopologicalSpace.Opens X`, `Dense`,
  `IsPreirreducible`, `IsIrreducible`, `TopologicalSpace.Closeds ℝ`, and power-set frames `Set X`.
- **Modular lattices**: `IsModularLattice`, `IsCompactlyGenerated`, `IsAtom`, `IsAtomic`,
  `ComplementedLattice`, `sSupIndep`, and `Submodule`.

Several results in Sections 3 and 4 require mild additional hypotheses (such as upper continuity
for Zorn-lemma $\mu$-complement existence or meet-preservation/kernel-reflection for contractions);
both the sharp amended theorems and genuine-carrier counterexamples to the unguarded statements are
formalized and documented in `## Formalization Notes`.

## Module Structure

- `Papers/arxiv_2503_06739.lean`: top-level umbrella module re-exporting all formalization modules.
- `Papers/arxiv_2503_06739/Defs.lean`: core Section 2--5 definitions (`QuantaleHom`,
  `IsPseudocomplement`, `IsRegularQuantaleElement`, `socle`, `IsUpperContinuousLattice`,
  `IsEssentialElement`, `IsMuElement`, `IsMuElementDown`, `IsMuElementUp`, `kappaUp`,
  `IsMuComplement`, `IsMuClosed`, `IsIrreducibleLattice`, `IsIrreducibleElement`,
  `AdjoinTopQuantale`) and foundational equivalences (`IsEssentialElement.isMuElement`,
  `isMuElement_iff_forall_two`, `IsAtom.isMuElement`, `IsMuElement.isMuElementDown_inf`).
- `Papers/arxiv_2503_06739/MuElements.lean`: Section 3 results on canonical classes of
  $\mu$-elements, binary meets, concrete witnesses separating essential and $\mu$-elements, failure
  of closure under arbitrary meets, joins, complements, and strict upper bounds, intermediate
  downset/upset restriction, contractions along injective quantale homomorphisms, frame regularity
  (`Heyting.IsRegular`) via $\kappa_a$, pseudo-complement extensions, and socle bounds.
- `Papers/arxiv_2503_06739/SocleCounterexamples.lean`: non-modular compactly generated
  counterexamples for Section 3, Proposition 3.19 and `[Cal00, Thm 5.1, Thm 6.7]`
  (`AdjoinTopQuantale (RevPrefix × RevPrefix)`, `RevPrefix × RevPrefix`, and `InftyComplemented`).
- `Papers/arxiv_2503_06739/Complements.lean`: Section 4 results on $\mu$-complements, downset
  restriction, existence of $\mu$-complements in upper continuous modular lattices,
  complementedness without nonzero proper $\mu$-elements, $\mu$-closedness and pseudo-complements,
  upward $\mu$-element transfer, and counterexamples on `AdjoinTopQuantale (Closeds ℝ)` and
  `AdjoinTopQuantale (Submodule (ZMod 2) (Fin 3 → ZMod 2))`.
- `Papers/arxiv_2503_06739/QuotientPID.lean`: Section 5 prime-exponent characterizations of
  essential, irreducible, and $\mu$-elements in `Ideal (R ⧸ Ideal.span {a})` for a PID $R$ and in
  `Ideal (ZMod n)`, together with worked examples in $\mathbb{Z}_{900}$, $\mathbb{Z}_{180}$, and
  $\mathbb{R}[X] / (X^2(X + 1)(X + 2))$.
- `Papers/arxiv_2503_06739/ModularCharacterization.lean`: Section 5 characterizations of
  $\mu$-elements in `TopologicalSpace.Opens X`, `Set X`, and arbitrary modular lattices/quantales,
  socle and independent-subset characterizations, characterization of $\mu$-closedness, and
  transitivity of $\mu$-closedness across downsets.
- `## Formalization Notes`: collegial formalization notes and counterexample index.
