# Structures of $(m, n)$-Seminearring (`arXiv:2501.02678v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Muhsang Sudadama Lieko Liedokto, *Structures of $(m,n)$-seminearring* (`arXiv:2501.02678v1`, `main.tex`).

## Formalization Notes

Notes on Muhsang Sudadama Lieko Liedokto, *Structures of $(m,n)$-seminearring* (`arXiv:2501.02678v1`, `arXiv:2501.02678v1` dated 2025-01-05, `main.tex`).

### 1. Exact $t$-Index Range in Example 3(3) (`main.tex:146`)

- **Source location**: Section 3.1, Example (3) (`main.tex`, line 146, `arXiv:2501.02678v1`).
- **Note**: Example (3) defines $T = \mathbb{R} \times \mathbb{R}$ with $f((a_1, b_1), (a_2, b_2)) = (a_1 + a_2, b_1 + b_2)$ and $g((a_1, b_1), (a_2, b_2), (a_3, b_3)) = (a_1 a_2 a_3, b_1 a_2 a_3 + b_2 a_3 + b_3)$, and writes that $(T, f, g)$ is a "$t$-$(2, 3)$-seminearring ... but is not $(m, n)$-semiring because $g$ is not right distributive with respect to $f$". However, $g$ is distributive with respect to $f$ only at the left-distributive ($3$-rd, 0-based index `2`) slot: it fails both $1$-distributivity (right distributivity, 0-based slot `0`) and $2$-distributivity (0-based slot `1`), as taking $a_1 = a_2 = (0, 0)$ and $(b_1, b_2, b_3) = ((0, 0), (0, 0), (0, 1))$ gives $g(f(a_1, a_2), b_2, b_3) = (0, 1) \neq (0, 2) = f(g(a_1, b_2, b_3), g(a_2, b_2, b_3))$ and $g(b_1, f(a_1, a_2), b_3) = (0, 1) \neq (0, 2) = f(g(b_1, a_1, b_3), g(b_1, a_2, b_3))$. Thus $(T, f, g)$ is specifically a left ($3$-)$(2, 3)$-seminearring and not a $1$- or $2$-$(2, 3)$-seminearring.
- **Lean counterexamples**: `Papers.arxiv_2501_02678.not_isRightDistributive_ex33` and `Papers.arxiv_2501_02678.not_isTDistributive_one_ex33` in [DefsAndExamples.lean](Papers/arxiv_2501_02678/DefsAndExamples.lean).
- **Amended formalization**: `Papers.arxiv_2501_02678.ex33Seminearring` (`LeftMNSeminearring (ℝ × ℝ) 2 3`, i.e. $3$-$(2, 3)$-seminearring) and `Papers.arxiv_2501_02678.not_isMNSemiring_ex33` in [DefsAndExamples.lean](Papers/arxiv_2501_02678/DefsAndExamples.lean).

### 2. Arity Guard $n \ge 2$ in Section 3.4 Ideal-Unity Absorption (`main.tex:228–233`)

- **Source location**: Section 3.4, second theorem (`main.tex`, lines 228–233, `arXiv:2501.02678v1`).
- **Note**: The theorem states without an explicit restriction $n \ge 2$ that if $(R, f, g)$ is an $(m, n)$-seminearring with unity $1 \in R$ and $(I, f, g)$ is an $(m, n)$-ideal with $1 \in I$, then $I = R$ (since $a = g(a, 1^{n-1}) \in I$ for every $a \in R$). When $n = 1$, $1^{n-1}$ is empty and $g(a) = a$ absorbs only elements already in $I$. For the ring-induced $(2, 1)$-seminearring $(\mathbb{Z}, +, \mathrm{id})$, $1$ is a unity (`g(a) = a`) and $I = \{k \in \mathbb{Z} \mid k \ge 1\}$ is a nonempty $(2, 1)$-ideal containing $1$, yet $0 \notin I$, so $I \ne \mathbb{Z}$.
- **Lean counterexample**: `Papers.arxiv_2501_02678.erratum_ideal_unity_unary_false` in [Unity.lean](Papers/arxiv_2501_02678/Unity.lean).
- **Amended formalization**: `MNSeminearring.IsUnity.ideal_eq_univ_of_mem` includes the explicit hypothesis `2 ≤ n`. (Note likewise that Section 3.4's definition of $g$-inverse `g(a, b, 1^{n-2}) = g(b, a, 1^{n-2}) = 1` and its subsequent cancellation/closure theorems `main.tex:234–305` implicitly operate at arity $n \ge 2$, and unities need not be unique when $n \ge 3$, as witnessed by $1$ and $-1$ in $(\mathbb{Z}, +, abc)$ via `Papers.arxiv_2501_02678.intTernarySeminearring_distinct_unities` in [Unity.lean](Papers/arxiv_2501_02678/Unity.lean).)

### 3. Minor Source Typographical Notes (Informal Proof/Notation Only)

- `main.tex:83–84`: In the set-theoretic preliminaries, writes $(y, z) \in X$ for $(y, z) \in \rho$ (`main.tex:83`) and $x \in \rho$ for $x \in \rho(x)$ (`main.tex:84`).
- `main.tex:87`: Writes $a_1, a_2, \ldots, a_j, b_{i+1}, \ldots$ (meaning $a_i$) and $f(a_1^j, b^{j-i}, c_{j+1}^m)$ (meaning $a_1^i$).
- `main.tex:93`: Missing operation name $f$ before $(a_i^{m+i-1})$ on the left-hand side of the associativity law (`f(a_1^{i-1}, f(a_i^{m+i-1}), a_{m+i}^{2m-1})`).
- `main.tex:128`: Writes "If $g$ is $n$-distributive with respect to $f$, then $g$ is called distributive with respect to $f$" instead of "*left* distributive" (whereas line 137 states that $n$-$(m, n)$-seminearring is called left $(m, n)$-seminearring).
- `main.tex:142`: Example 3(1) writes $A_1^m, B_1^m \in 2^A$ instead of $B_1^n \in 2^A$.
- `main.tex:334`: Missing left parentheses on $(\varphi \circ \psi)(a_2), \dots, (\varphi \circ \psi)(a_m)$.
- `main.tex:382–384`: Writes $f'$ in the proof of the kernel congruence theorem where `main.tex:375` writes $f_2$.
- `main.tex:389`: Theorem `\label{faktor}` omits the phrase "an $(m, n)$-seminearring" after "Then $(R/\rho, f', g')$ is" (completed in the proof at line 422).
- `main.tex:412`: In the proof of `\label{faktor}`, states left distributivity of $g'$ over $f'$ yet displays slot $1$ in lines 414–419 (`g'(f'(\rho(a_1), \dots, \rho(a_m)), \rho(b_2), \dots, \rho(b_n))`) rather than slot $n$ (`g'(\rho(b_1), \dots, \rho(b_{n-1}), f'(\rho(a_1), \dots, \rho(a_m)))`). The Lean formalization proves $t$-distributivity on `R / ρ` for arbitrary `t : Fin n`.

## Source & Attribution

- **Title**: Structures of $(m,n)$-seminearring
- **Author(s)**: Muhsang Sudadama Lieko Liedokto (Universitas Negeri Malang)
- **Source**: [https://arxiv.org/abs/2501.02678](https://arxiv.org/abs/2501.02678) (version `arXiv:2501.02678v1`, dated `2025-01-05`; source DOI `10.17632/vjf88c86gr.1`; proceedings note in TeX header: *Seminar Nasional Pendidikan Matematika (SNPM)* Vol. 1 (2023), pp. 540–552, `doi.org/10.31219/osf.io/7x3ks`)
- **Copyright**: Copyright © 2025 Muhsang Sudadama Lieko Liedokto (retained by the author under the license)
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint and this adaptation are provided as-is and without warranties of any kind (see Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2501_02678.lean`, `Papers/arxiv_2501_02678/*.lean`, and `README.md`) is an AI-generated adaptation derived from `main.tex`, translating the definitions, examples, lemmas, and theorems into machine-checked Lean 4 declarations (with verified statement discrepancies documented in `## Formalization Notes`).
- **Non-Endorsement**: Nothing in this formalization implies endorsement by, or affiliation with, the original author or copyright holder.

## Scope & Foundational Assumptions

- **Axioms**: Every declaration across all modules is proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no external or unproven axioms.
- **Generality**: All algebraic theorems are formalized for arbitrary nonempty carriers `R : Type u`, arbitrary arities `m n : ℕ`, and an arbitrary distributivity slot `t : Fin n` (specializing immediately to right $1$-$(m, n)$-seminearrings at slot `0` and left $n$-$(m, n)$-seminearrings at slot `n - 1`).
- **Statement discrepancies (`## Formalization Notes`)**: Example 3(3) on $\mathbb{R} \times \mathbb{R}$ is formalized as a left ($3$-)$(2, 3)$-seminearring together with disproofs of $1$- and $2$-distributivity, and the Section 3.4 theorem on $(m, n)$-ideals containing a unity includes the sharp arity hypothesis $n \ge 2$ (disproved at $n = 1$ on $(\mathbb{Z}, +, \mathrm{id})$).

## Module Structure & Source Correspondence

| Source Section (`main.tex`) | Reusable Theory (`PaperLib`) | Paper Module (`Papers/arxiv_2501_02678/`) | Key Declarations |
|:--- |:--- |:--- |:--- |
| Sec. 3–3.1: Polyadic laws, $t$-$(m,n)$-seminearrings, $(m,n)$-semirings, Examples 1–3 (lines 86–158) | `PaperLib/Algebra/MNSeminearring/Defs.lean` | [DefsAndExamples.lean](Papers/arxiv_2501_02678/DefsAndExamples.lean) | `MNSeminearring`, `MNSemiring`, `MNSeminearring.powerset`, `MNSemiring.powerset`, `Papers.arxiv_2501_02678.ringExample`, `Papers.arxiv_2501_02678.ringAddCommSemigroup`, `Papers.arxiv_2501_02678.ex33Seminearring`, `Papers.arxiv_2501_02678.not_isRightDistributive_ex33`, `Papers.arxiv_2501_02678.not_isTDistributive_one_ex33`, `Papers.arxiv_2501_02678.not_isMNSemiring_ex33` |
| Sec. 3.2: Subseminearrings & intersections (`\label{lemma-subseminearring}`, lines 159–179) | `PaperLib/Algebra/MNSeminearring/Substructure.lean` | [Substructure.lean](Papers/arxiv_2501_02678/Substructure.lean) | `MNSeminearring.IsSubseminearring`, `MNSeminearring.IsSubseminearring.toMNSeminearring`, `MNSeminearring.exists_restricted_mnSeminearring_iff`, `MNSeminearring.isSubseminearring_iInter`, `MNSeminearring.isSubseminearring_sInter`, `Papers.arxiv_2501_02678.ex33FstZeroSeminearring` |
| Sec. 3.3: $i$-$(m,n)$-ideals & intersections (`\label{lemma-ideals}`, lines 180–203) | `PaperLib/Algebra/MNSeminearring/Substructure.lean` | [Substructure.lean](Papers/arxiv_2501_02678/Substructure.lean) | `MNSeminearring.IsSlotIdeal`, `MNSeminearring.IsIdeal`, `MNSeminearring.isIdeal_iff_add_and_absorb`, `MNSeminearring.isIdeal_iInter`, `MNSeminearring.isIdeal_sInter`, `Papers.arxiv_2501_02678.ex33_fstZero_isIdeal`, `Papers.arxiv_2501_02678.ex33_sndZero_isSubseminearring_not_isIdeal` |
| Sec. 3.4: Unities, derived binary monoids, & invertible elements (`\label{xx-1}`, lines 205–305) | `PaperLib/Algebra/MNSeminearring/Unity.lean` | [Unity.lean](Papers/arxiv_2501_02678/Unity.lean) | `MNSeminearring.IsUnity`, `MNSeminearring.IsUnity.mul_insertAt_eq`, `MNSeminearring.IsUnity.ideal_eq_univ_of_mem`, `Papers.arxiv_2501_02678.erratum_ideal_unity_unary_false`, `MNSeminearring.IsInverse`, `MNSeminearring.IsInvertible`, `MNSeminearring.invertibleSet`, `MNSeminearring.IsUnity.mul_consTwo_eq_snocTwo_one`, `MNSeminearring.IsUnity.isInvertible_mul`, `Papers.arxiv_2501_02678.ex33_invertible_witness` |
| Sec. 3.5–3.6: Homomorphisms, kernels, & factor seminearrings (`\label{faktor}`, lines 307–425) | `PaperLib/Algebra/MNSeminearring/Hom.lean` | [Homomorphism.lean](Papers/arxiv_2501_02678/Homomorphism.lean) | `MNSeminearringHom`, `MNSeminearringHom.comp`, `MNSeminearringHom.range_isSubseminearring`, `MNSeminearringHom.image_isIdeal_of_surjective`, `MNSeminearringCongruence`, `MNSeminearringHom.kerCongruence`, `MNSeminearringCongruence.quotient`, `MNSeminearringHom.quotientKerEquivOfSurjective`, `Papers.arxiv_2501_02678.ex33FstProjHom` |
| Root export module | `PaperLib/Algebra/MNSeminearring/{Defs,Substructure,Unity,Hom}.lean` | [../arxiv-2501.02678.lean](Papers/arxiv_2501_02678/) | `Papers.arxiv_2501_02678` |
