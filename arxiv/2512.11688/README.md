# Chein Automorphisms of Free Metabelian Anticommutative Algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Ruslan Nauryzbaev, Ivan Shestakov, and Ualbai Umirbaev,
*"Chein Automorphisms of Free Metabelian Anticommutative Algebras"* (`arXiv:2512.11688v1`).

## Source & Attribution

- **Title**: *Chein Automorphisms of Free Metabelian Anticommutative Algebras*
- **Author(s)**: Ruslan Nauryzbaev, Ivan Shestakov, Ualbai Umirbaev
- **Copyright**: Copyright © 2025 Ruslan Nauryzbaev, Ivan Shestakov, Ualbai Umirbaev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.11688 (`arXiv:2512.11688v1`); arXiv math.RA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, lemma, corollary, and theorem of `arXiv:2512.11688v1` (Sections 1–7, Lemmas 1–7,
Corollary 1, and Theorem 1) is formalized over an arbitrary base field $K$ (with no restriction on
characteristic).

## Module Structure

### Paper Formalization (`Papers/arxiv_2512_11688/`)

- `Papers/arxiv_2512_11688.lean`: Top-level module re-exporting all formalization modules.
- `Papers/arxiv_2512_11688/Representations.lean` (Section 2): Left-normed monomial basis of the
  commutator ideal $A^2$, Umirbaev's faithful semidirect representation
  $\rho : A \hookrightarrow Y \oplus T$ (`lemma1_umirbaevRep_injective`,
  `lemma1_leftNormed_basis`), and Fox partial derivatives on $A$ (`lemma2_iff`,
  `last_foxDeriv_eq`, `last_foxDeriv_unique`).
- `Papers/arxiv_2512_11688/Jacobian.lean` (Section 3): Jacobian matrices $J(\phi) \in M_n(U)$,
  chain rule $J(\phi \circ \psi) = J(\phi)(J(\psi))^{\tilde{\phi}}$ (`jacobian_comp`),
  invertibility criterion for automorphisms (`lemma3_end_is_aut_iff_isUnit_jacobian`), and the
  group embedding $J : \mathrm{IAut}(A) \hookrightarrow SL_n(U)$
  (`corollary1_jacobian_iaut_embedding`).
- `Papers/arxiv_2512_11688/CheinRankTwo.lean` (Sections 1, 4, and 5): Elementary (`IsElementaryAut`),
  tame (`tameSubgroup`), Chein (`IsCheinAut`), and almost tame (`almostTameSubgroup`)
  automorphisms; structural characterization of Chein automorphisms via
  $\partial f / \partial x_1 = 0$ (`lemma4_foxDeriv_zero_eq_zero_iff`,
  `lemma5_cheinFirstEnd_is_aut_iff`, `isCheinAut_iff_decomp`, `cheinEnd_linear_add_is_aut_iff`);
  and tameness in rank $n = 2$ (`lemma6_rankTwo_tame_eq_top`, `rankTwo_tame_equiv_GL`).
- `Papers/arxiv_2512_11688/RankTwo.lean` (Section 5): Linear representation
  $\mathrm{Aut}(A) \to^* GL_n(K)$ (`linearAutHom`, `glToAut`), triviality of $\mathrm{IAut}(A)$ in
  rank $n = 2$ (`lemma6_rankTwo_iaut_eq_bot`), isomorphism $\mathrm{Aut}(A) \simeq^* GL_2(K)$
  (`lemma6_rankTwo_aut_equiv_GL`), and rank-$1$ classifications $\mathrm{Aut}(A) \simeq^* GL_1(K)$
  (`rankOne_aut_equiv_GL`) and $\mathrm{Aut}(A) \simeq^* K^\times$ (`rankOne_aut_equiv_units`).
- `Papers/arxiv_2512_11688/Filtration.lean` (Sections 6 and 7): Power-series filtration monoids
  $\mathrm{IE}(B, k)$ (`ieSubmonoid`, `ieSubmonoid_zero_eq_top`, `ieSubmonoid_decomp`), tangent
  derivations $T_i(\phi)$ (`tangentDeriv`), non-vanishing divergence of $T(\sigma)$
  (`lemma7_divergence_tangent_sigma_ne_zero`), filtration subgroups $\mathrm{IA}(A, k)$
  (`iaFiltrationSubgroup`, `iaFiltrationSubgroup_zero_eq_top`), approximate tameness
  (`IsApproximatelyTame`, `isApproximatelyTame_iff_exists_seq`), absolute wildness
  (`IsAbsolutelyWild`), and the Chein automorphism
  $\tau = (x_1 + (x_3 x_2)x_1, x_2, \dots, x_n)$ (`tauAut`).
- `Papers/arxiv_2512_11688/Wildness.lean` (Section 7): Unconditional proof over an arbitrary field
  $K$ that $\tau$ is a non-elementary, absolutely wild automorphism of $A$ for all $n \ge 3$
  (`theorem1_tau_absolutely_wild`, `theorem1_tau_notMem_tameSubgroup`,
  `not_isElementaryAut_tauAut`, `tameSubgroup_lt_almostTameSubgroup`,
  `wildness_nonvacuous_witness`).

### Reusable Library Modules (`PaperLib/Algebra/FreeAnticommutative/`)

- `PaperLib/Algebra/FreeAnticommutative/DegLex.lean`: Degree-lexicographic order on free magmas
  and Shirshov regular non-associative words.
- `PaperLib/Algebra/FreeAnticommutative/Ideal.lean`: Two-sided ideals, power filtration $A^k$,
  free non-associative anticommutative algebras, and free metabelian anticommutative algebras.
- `PaperLib/Algebra/FreeAnticommutative/ShirshovBasis.lean`: Shirshov's regular word basis
  theorem for free anticommutative algebras over arbitrary commutative rings.
- `PaperLib/Algebra/FreeAnticommutative/UniversalDerivation.lean`: Universal multiplicative
  enveloping algebra $U(B)$, universal derivation, Fox derivatives, Jacobian chain rule, and
  cyclic divergence of derivations.
- `PaperLib/Algebra/FreeAnticommutative/Metabelian.lean`: Free metabelian anticommutative
  algebras, canonical projections from free anticommutative algebras, and degree bounds on the
  metabelian defining ideal.

## Formalization Notes

None.
