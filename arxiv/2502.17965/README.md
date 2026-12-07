# On Derivations and Semiprime Ideal of Rings

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (under standard Lean axioms `propext`, `Classical.choice`, and
`Quot.sound` only) of every definition, lemma, theorem, and corollary of Gurninder Singh Sandhu
and Nadeem Ur Rehman, *"On derivations and semiprime ideal of rings"*, `arXiv:2502.17965v3`
(preprint dated `2025-11-26`).

## Formalization Notes

The notes below record three statement discrepancies in the source paper by Gurninder Singh Sandhu
and Nadeem Ur Rehman, *"On derivations and semiprime ideal of rings"*, `arXiv:2502.17965v3`
(preprint dated `2025-11-26`, `arXiv.tex`). Each statement discrepancy is accompanied by a
machine-checked counterexample on canonical ring carriers satisfying all standing and local
hypotheses of the paper, alongside the sharp amended theorem.

---

### 1. $2$-Torsion-Freeness vs. Additive Characteristic $\neq 2$ on Semiprime Quotients (Lemma 2.9)

- **Source location**: `arXiv:2502.17965v3` (`arXiv.tex`), Theorem 2.1 (lines 73–75, 90–95,
  183–188), Corollary 2.2 (lines 194–196), Theorem 2.5 (lines 231–233, 255–260), Corollary 2.6
  (lines 273–275), Lemma 2.8 (lines 286–288), Lemma 2.9 (lines 327–329, 341–346), Theorem 2.10
  (lines 373–375), Theorem 2.11 (lines 528–530), and Corollary 2.12 (lines 537–539).
- **Note**: For a prime ideal $P$ of a unital ring $R$ (Corollaries 2.3, 2.4, and 2.7), the
  condition $\mathrm{char}(R / P) \neq 2$ (`ringChar (R ⧸ P) ≠ 2`) is equivalent to $2$-torsion-freeness
  of $R / P$ (`TwoSidedIdeal.IsPrime.ringChar_quotient_ne_two_iff`). For a general semiprime ideal
  $T$, however, $R / T$ need not be prime and can have characteristic $0 \neq 2$ while possessing
  nonzero $2$-torsion (for instance, a direct product of a characteristic-$2$ prime ring with a
  characteristic-$0$ domain). Throughout the semiprime proofs, the hypothesis $\mathrm{char}(R / T) \neq 2$
  is used specifically to cancel multiplication by $2$ modulo $T$ ($2 u \in T \implies u \in T$).
  In particular, Lemma 2.9 (which also contains a minor typographical slip writing $P \subsetneq I$
  for $T \subsetneq I$ at line 328) does not hold under literal additive characteristic
  $\mathrm{char}(R / T) \neq 2$: on the unital associative ring
  $R = M_2(\mathbb{Z} / 2\mathbb{Z}) \times \mathbb{Q}$ with semiprime ideal $T = \{(0, 0)\}$ and
  nonzero ideal $I = R$ ($T \subsetneq I$), the quotient $R / T \cong R$ has characteristic $0 \neq 2$,
  and the inner derivation $d(A, q) = ([A, E_{0,1}], 0)$ satisfies $d^2 = 0$ (since $E_{0,1}^2 = 0$
  and $2 = 0$ in $\mathbb{Z} / 2\mathbb{Z}$), so $[d^2(x), x] x = 0 \in T$ for all $x \in I$,
  whereas at $x = (E_{0,0} + E_{1,0}, 0) \in I$ one has $[d(x), x] \notin T$.
- **Lean counterexample**:
  `Papers.arxiv_2502_17965.exists_ringChar_ne_two_forall_lie_apply_apply_mul_mem_not_isIdealCommutingOn`
  (`Papers/arxiv_2502_17965/SemiprimeWitnesses.lean`).
- **Amended formalization**: In the semiprime-ideal and semiprime-ring statements, $\mathrm{char}(R / T) \neq 2$
  (resp. $\mathrm{char}(R) \neq 2$) is formalized as $2$-torsion-freeness `∀ x : R ⧸ T, (2 : ℕ) • x = 0 → x = 0`
  (resp. `∀ x : R, (2 : ℕ) • x = 0 → x = 0`), while the prime-ideal and prime-ring corollaries
  (Corollaries 2.3, 2.4, and 2.7) retain literal `ringChar R ≠ 2` and `ringChar (R ⧸ P) ≠ 2` over
  `[Ring R]`.

---

### 2. Ideal-Level Centrality $d(I) \subseteq Z(R)$ vs. Global $d(R) \subseteq Z(R)$ (Corollaries 2.2 & 2.6)

- **Source location**: `arXiv:2502.17965v3` (`arXiv.tex`), Corollary 2.2 (lines 194–196) and
  Corollary 2.6 (lines 273–275).
- **Note**: Corollaries 2.2 and 2.6 state that if $R$ is a semiprime ring with
  $\mathrm{char}(R) \neq 2$, $I$ is a nonzero ideal of $R$, and $d : R \to R$ is a derivation such
  that $x \mapsto [d(x), x]$ is commuting (resp. centralizing) on $I$, then $d$ is a commuting map
  on $I$, *"and hence maps $R$ into $Z(R)$"*. When $I$ is a proper nonzero ideal of a non-prime
  semiprime ring $R$, a derivation commuting on $I$ maps $I$ into $Z(R)$, and maps $R$ into $Z(R)$
  when $I = R$, but need not map all of $R$ into $Z(R)$. Specifically, on the characteristic-$0$,
  $2$-torsion-free unital semiprime ring $R = \mathbb{Q} \times M_2(\mathbb{Q})$ with nonzero ideal
  $I = \mathbb{Q} \times \{0\}$ and inner derivation $d(q, A) = (0, [A, E_{0,1}])$, $d$ vanishes
  identically on $I$ (so $x \mapsto [d(x), x]$ is both commuting and centralizing on $I$), yet
  $d(0, E_{1,0}) = (0, E_{1,1} - E_{0,0}) \notin Z(R)$.
- **Lean counterexamples**:
  `Papers.arxiv_2502_17965.exists_lie_isCommutingOn_ideal_not_apply_mem_center`
  (`Papers/arxiv_2502_17965/Corollaries.lean`) and
  `Papers.arxiv_2502_17965.exists_lie_isCentralizingOn_ideal_not_apply_mem_center`
  (`Papers/arxiv_2502_17965/Centralizing.lean`).
- **Amended formalization**:
  `Papers.arxiv_2502_17965.isCommutingOn_and_apply_mem_center_of_lie_isCommutingOn` and
  `Papers.arxiv_2502_17965.isCommutingOn_and_apply_mem_center_of_lie_isCentralizingOn` prove that
  $d$ is commuting on $I$ and satisfies `∀ x ∈ I, d x ∈ Set.center R`, accompanied by the global
  `Set.univ` specializations
  `Papers.arxiv_2502_17965.isCommutingOn_and_apply_mem_center_of_lie_isCommutingOn_univ`
  and `Papers.arxiv_2502_17965.isCommutingOn_and_apply_mem_center_of_lie_isCentralizingOn_univ`
  establishing `∀ x : R, d x ∈ Set.center R` when the hypothesis holds on all of $R$.

---

### 3. Nonvanishing Hypothesis $d(I) \neq \{0\}$ in the Bell–Martindale Corollary (Corollary 2.12)

- **Source location**: `arXiv:2502.17965v3` (`arXiv.tex`), Corollary 2.12 (lines 535–539).
- **Note**: Corollary 2.12 states that if $R$ is a semiprime ring with characteristic
  different from $2$, $I$ is a nonzero ideal of $R$, and $d : R \to R$ is a derivation satisfying
  $[d(x), x] d(x) = 0$ (or $d(x) [d(x), x] = 0$) for all $x \in I$, then $[d(x), x] = 0$ for all
  $x \in I$, *"hence $R$ contains a nonzero central ideal"*, citing Bell and Martindale (1987).
  Theorem 3 of Bell and Martindale (1987) requires that $d$ be nonzero on $I$ ($d(I) \neq \{0\}$)
  in order to construct a nonzero central ideal: even when $d \neq 0$ on $R$ and $I \neq \{0\}$,
  $d$ can vanish on $I$ in a centerless semiprime ring. Concretely, on the characteristic-$0$,
  $2$-torsion-free unital semiprime ring $R = M_2(\mathbb{Q}) \times M_2(\mathbb{Q})$, whose center
  is $\mathbb{Q} I_2 \times \mathbb{Q} I_2$ and which contains no nonzero central two-sided ideal
  (since $M_2(\mathbb{Q})$ is simple and noncommutative), take $I = M_2(\mathbb{Q}) \times \{0\} \neq \{0\}$
  and $d(A, B) = (0, [B, E_{0,1}]) \neq 0$. Then $d$ vanishes on $I$, so $[d(x), x] d(x) = 0$ and
  $d(x) [d(x), x] = 0$ for all $x \in I$, yet every central two-sided ideal of $R$ is $\{0\}$.
- **Lean counterexample**:
  `Papers.arxiv_2502_17965.exists_ne_zero_lie_mul_apply_eq_zero_no_central_ideal`
  (`Papers/arxiv_2502_17965/SemiprimeWitnesses.lean`).
- **Amended formalization**:
  `Papers.arxiv_2502_17965.isCommutingOn_of_forall_lie_mul_apply_eq_zero_or_apply_mul_lie_eq_zero`
  proves the unconditional conclusion `Ring.IsCommutingOn d I`, and
  `Papers.arxiv_2502_17965.isCommutingOn_and_exists_central_ideal_of_lie_mul_apply_eq_zero_or`
  proves both `Ring.IsCommutingOn d I` and the existence of a nonzero central two-sided ideal
  `J ≠ ⊥` under the explicit hypothesis `(hdI : ∃ x ∈ I, d x ≠ 0)`.

## Source & Attribution

- **Title**: On derivations and semiprime ideal of rings
- **Authors**: Gurninder Singh Sandhu and Nadeem Ur Rehman
- **Copyright**: Copyright © 2025 Gurninder Singh Sandhu and Nadeem Ur Rehman (retained under the
  source license)
- **Source**: https://arxiv.org/abs/2502.17965v3 (`arXiv:2502.17965v3`, dated `2025-11-26`;
  `math.AC`, `math.RA`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided under `CC BY 4.0` without warranties
  of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of
  https://creativecommons.org/licenses/by/4.0/legalcode.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2502_17965.lean` and
  `Papers/arxiv_2502_17965/*.lean`) together with `README.md` constitute an
  AI-generated formalization adapted from the source preprint, translating its mathematical
  definitions, statements, and proofs into machine-checked Lean 4 code and documenting minor
  statement refinements in `## Formalization Notes`. No endorsement by or affiliation with the original authors
  or copyright holders is implied.

## Mathematical Scope

Let $R$ be an associative (possibly non-unital) ring, $I$ a two-sided ideal of $R$, $T$ a semiprime
two-sided ideal of $R$, and $d : R \to R$ an additive derivation (`RingDerivation R`). Following the
paper, $d$ is *$T$-commuting on $K \subseteq R$* (`Ring.IsIdealCommutingOn d T K`) if
$[d(x), x] \in T$ for all $x \in K$. Without assuming $d$-invariance $d(I) \subseteq I$ (and
generalizing the semiprime-ideal theorems by omitting unused side conditions $I \neq \{0\}$ and
$T \subsetneq I$), this formalization covers the entire paper under standard Lean axioms:

1. **Nested Engel identity (Theorem 2.1) and Corollaries 2.2, 2.3, and 2.4**: If $R / T$ is
   $2$-torsion-free and $[[d(x), x], x] \in T$ for all $x \in I$, then $d$ is $T$-commuting on $I$.
   This yields semiprime ideal-commuting and central-image corollaries ($d(I) \subseteq Z(R)$, and
   $d(R) \subseteq Z(R)$ when $I = R$), Vukman's theorem ($d = 0$ on noncommutative prime rings of
   characteristic $\neq 2$), and the prime-ideal Engel dichotomy ($d(R) \subseteq P$ or $R / P$ is
   commutative when $\mathrm{char}(R / P) \neq 2$).
2. **Centralizing Engel identity (Theorem 2.5) and Corollaries 2.6 and 2.7**: If $R / T$ is
   $2$-torsion-free and the coset of $[[d(x), x], x]$ lies in $Z(R / T)$ for all $x \in I$, then
   $d$ is $T$-commuting on $I$. Using an exact third-commutator elimination step that avoids
   dividing by $3$, Corollary 2.7 holds on every noncommutative prime ring of characteristic
   $\neq 2$, including characteristic $3$ (verified on $M_2(\mathbb{Z} / 3\mathbb{Z})$).
3. **Multiplicative differential identities (Lemmas 2.8 and 2.9, Theorems 2.10 and 2.11) and the
   Bell–Martindale corollary (Corollary 2.12)**: If $R / T$ is $2$-torsion-free, each of the
   identities $[d(x), x] x \in T$, $[d^2(x), x] x \in T$, $[d(x), x] d(x) \in T$, and
   $d(x) [d(x), x] \in T$ for all $x \in I$ implies that $d$ is $T$-commuting on $I$. On a
   $2$-torsion-free semiprime ring $R$, $[d(x), x] d(x) = 0$ (or $d(x) [d(x), x] = 0$) on $I$
   forces $[d(x), x] = 0$ on $I$, and produces a nonzero central two-sided ideal whenever
   $d(I) \neq \{0\}$.

Three minor statement discrepancies in the preprint (concerning $2$-torsion-freeness vs. literal
additive characteristic on non-prime semiprime quotients, $d(I) \subseteq Z(R)$ vs.
$d(R) \subseteq Z(R)$ when $I \neq R$, and the nonvanishing hypothesis $d(I) \neq \{0\}$ in
Bell–Martindale's central-ideal theorem) are documented with machine-checked counterexamples in
`## Formalization Notes`.

## Section-to-Module Mapping

All paper theorems live inside `namespace Papers.arxiv_2502_17965`.

| Source location (`arXiv.tex`) | Mathematical content | Lean module |
|:--- |:--- |:--- |
| Abstract & Section 1 (lines 51–69) | Associative ring derivations `RingDerivation R`, inner derivations, commuting/`T`-commuting/centralizing maps (`Ring.IsIdealCommutingOn`), semiprime ideal sandwich descent, Posner/Almahdi–Mamouni–Tamekkante dichotomy, Bell–Martindale Theorem 3 | `PaperLib/RingTheory/Derivation/RingDerivation/{Basic,Constructions,Posner}.lean` |
| Section 2, Theorem 2.1 (lines 73–191) | Semiprime-ideal Vukman commuting derivation theorem under $[[d(x), x], x] \in T$ | `Papers/arxiv_2502_17965/VukmanCommuting.lean` |
| Section 2, Corollaries 2.2–2.4 (lines 194–230) | Semiprime ideal/global centrality, Vukman's prime-ring theorem, and prime-ideal Engel dichotomy | `Papers/arxiv_2502_17965/Corollaries.lean` |
| Section 2, Theorem 2.5 & Corollaries 2.6–2.7 (lines 231–282) | Semiprime-ideal centralizing Engel theorem $\overline{[[d(x), x], x]} \in Z(R / T)$, semiprime centrality, and characteristic-3-inclusive prime-ring vanishing | `Papers/arxiv_2502_17965/Centralizing.lean` |
| Section 2, Lemmas 2.8–2.9 & Theorems 2.10–2.11 (lines 283–533) | Multiplicative differential identities $[d(x), x] x \in T$, $[d^2(x), x] x \in T$, $[d(x), x] d(x) \in T$, and $d(x)[d(x), x] \in T$ | `Papers/arxiv_2502_17965/ProductIdentities.lean` |
| Section 2, Corollary 2.12 (lines 535–540) | Semiprime commuting and Bell–Martindale central-ideal corollaries, sharpness counterexamples, and joint non-vacuity witnesses | `Papers/arxiv_2502_17965/SemiprimeWitnesses.lean` |
| Top-level entry point | Module re-exporting all formalization modules | `Papers/arxiv_2502_17965.lean` |
