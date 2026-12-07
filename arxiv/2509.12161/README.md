# `arxiv-2509.12161`: *A branch group with unsolvable conjugacy problem*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alex Bishop and Eduard Schesler, *A branch group with unsolvable
conjugacy problem* (`arXiv:2509.12161v2`, 20 October 2025).

## Source & Attribution

- **Title**: *A branch group with unsolvable conjugacy problem*
- **Author(s)**: Alex Bishop, Eduard Schesler
- **Copyright**: Copyright © 2025 Alex Bishop, Eduard Schesler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.12161 (`arXiv:2509.12161v2`, formalized from `arXiv:2509.12161v2`); arXiv math.GR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every numbered theorem, proposition, lemma, corollary, and core definition of
  `arxiv_v2.tex` (Sections 1–6) is formalized `sorry`-free inside
  `namespace Papers.arxiv_2509_12161`, including:
  - Theorem A: `main_existence_branch_unsolvable_conjugacy`
    (existence of a finitely generated branch group with solvable word problem and unsolvable
    conjugacy problem, via Miller's theorem).
  - Theorem B: `main_embedding_theorem` (Frattini embedding
    of any finitely generated residually finite group $G$ into a finitely generated branch group
    $\Gamma$, preserving recursive presentability and $\mathrm{EFRF}^+$; formalized without an
    `[Infinite G]` assumption, matching Theorem B even for finite $G$).
  - Corollary 1.1: `boone_higman_of_branch_isEFRFPlus` (conditional
    reduction of `Group.BooneHigmanConjectureFor` from $\mathrm{EFRF}^+$ branch groups to all
    $\mathrm{EFRF}^+$ groups, explicitly parameterized by the hypothesis on $\mathrm{EFRF}^+$
    branch groups).
  - Open Question 1: asks whether every finitely generated
    residually finite group with solvable word problem embeds in a finitely generated branch group
    with solvable word problem; as an open problem, it is left open and unasserted.

## Module Map

All modules reside under `Papers.arxiv_2509_12161` and are re-exported by
`Papers/arxiv_2509_12161.lean`:

- `Papers/arxiv_2509_12161.lean`: Root export module for the paper.
- `Papers/arxiv_2509_12161/Defs.lean`: Residual chains (`ResidualChain`,
  `ResidualChain.ofResiduallyFinite`), finite quotients `Q N n`, alphabets
  `Alphabet N n := Q N n ⊕ Extra5`, level actions `lambdaAction`, `phiAction`, `psiAction`,
  sections `sectionAt`, and rigid lifts `vertexLift`.
- `Papers/arxiv_2509_12161/TildeAut.lean`: Recursive tree automorphisms `tildeAut N ℓ`, rooted
  alternating subgroups `BSubgroup N ℓ`, and branch subgroups `Gamma N ℓ`, matching Figure 1
  (`action-of-h-tilde.pdf`).
- `Papers/arxiv_2509_12161/BranchStructure.lean`: Section 4.2 — alternating closure
  (`alternating_eq_closure_conj_paper`), finite generation (`fg_Gamma`), branch structure
  (`isBranchSubgroup_Gamma`, `isBranchGroup_Gamma`), wreath decomposition (`gammaWreathEquiv`),
  and germ injectivity (`germHom_injective` via `MulAction.Germ`).
- `Papers/arxiv_2509_12161/Conjugacy.lean`: Section 5 — free product `FreeProd N ℓ`, $H$-length
  `gammaHLength`, fragmented subwords (`IsFragmentedSubword`), section length contraction
  (`length_contraction_base_case`, `length_contraction`), Frattini embedding theorem
  (`fratiniEmbedding_tildeAut`), and conjugacy unsolvability transfer
  (`not_hasSolvableConjugacyProblem_Gamma`).
- `Papers/arxiv_2509_12161/ComputableChain.lean`: Sections 2 and 4.1 — computable separation and
  word problem from $\mathrm{EFRF}^+$ (`computable_separation_of_isEFRFPlus`,
  `solvableWordProblem_of_isEFRFPlus`), word enumeration (`wordsUpTo`), computable residual chain
  (`computableChain`), and computable quotient/action tables
  (`computable_quotientHom_of_isEFRFPlus`, `exists_computable_chain_with_Y`).
- `Papers/arxiv_2509_12161/EffectiveResFin.lean`: Section 6 — stabilizer-quotient criterion
  (`effectiveness_via_stabilizer_quotients`, `gammaGenHom_eq_one_iff_levelHom_eq_one`), mixed-radix
  encoding (`decodeMixedRadix`, `encodeMixedRadix`, `levelWordEquivFin`), and preservation of
  $\mathrm{EFRF}^+$ and recursive presentability (`isEFRFPlus_Gamma_zero`,
  `isRecursivelyPresented_Gamma_zero`, `exists_computable_branch_isEFRFPlus_isRecursivelyPresented`).
- `Papers/arxiv_2509_12161/Main.lean`: Section 1 main theorems (`main_embedding_theorem`,
  `main_existence_branch_unsolvable_conjugacy`, `boone_higman_of_branch_isEFRFPlus`),
  intended-domain witnesses on `Multiplicative ℤ` (`dyadicChain`) and
  `Group.MillerGroup 0 0 Fin.elim0`, and proof-step counterexample witnesses.

## Formalization Notes

- **Proof-step off-by-one discrepancy in `\label{lem:effectiveness-via-stabilizer-quotients}`**
  (`arxiv_v2.tex`, `arXiv:2509.12161v2`, Section 6, lines 997–1022):
  The lemma statement itself (lines 972–975) — that a word $w \in \Sigma_0^*$ of length $\ell \in \mathbb{N}_0$
  represents the trivial element in $\Gamma_0$ iff it lies in $\mathrm{St}_{\Gamma_0}(2\ell)$ — is **true** for all
  $\ell \in \mathbb{N}_0$ and is proved unconditionally in `Papers/arxiv_2509_12161/EffectiveResFin.lean`
  (`effectiveness_via_stabilizer_quotients` and `gammaGenHom_eq_one_iff_levelHom_eq_one`). In the paper's proof,
  contracting $\ell$ times via `\label{lem:length-contraction}` yields
  $\widetilde{(g,\sigma)}^{[\ell]} \in \mathrm{St}_{\Gamma_\ell}(\ell)$ and lines 1017–1021 then claim that
  $\varphi_k(g) = \mathrm{id}$ and $\psi_k(\sigma) = \mathrm{id}$ for all $\ell < k \le 2\ell$. However,
  $\widetilde{(g,\sigma)}^{[\ell]}$ acts trivially on level $1$ ($X_{\ell+1}$) and acts via $\widehat{\varphi_{\ell+2}(g)}$
  and $\widehat{\psi_{\ell+2}(\sigma)}$ starting only at level $2$ ($X_{\ell+2}$), so $k = \ell + 1$ is
  unconstrained (and when $\ell = 1$, $\widetilde{(g,\sigma)}^{[1]} \in \mathrm{St}_{\Gamma_1}(1)$ holds for every
  $(g,\sigma)$). Lean 4 counterexamples in `Papers/arxiv_2509_12161/Main.lean`:
  - `Papers.arxiv_2509_12161.tildeAut_mem_levelStabilizer_one_and_psiAction_ne_one` (for arbitrary `G`, `N`, `ℓ`, `g` with `cycleXYZ`);
  - `Papers.arxiv_2509_12161.tildeAut_mem_levelStabilizer_one_and_actions_ne_one` (on `dyadicChain` over `Multiplicative ℤ` at `ℓ = 1`, witnessing both `phiAction dyadicChain 1 g ≠ 1` and `psiAction dyadicChain 1 cycleXYZ ≠ 1`).
  **Repair**: For $\ell \ge 1$, contracting only $\ell - 1$ times reaches depth $2\ell - (\ell - 1) = \ell + 1 \ge 2$,
  giving $\widetilde{(g,\sigma)}^{[\ell-1]} \in \mathrm{St}_{\Gamma_{\ell-1}}(2)$ (as in `evalAltRight_eq_one_of_mem_levelStabilizer`
  in `Papers/arxiv_2509_12161/EffectiveResFin.lean`), which genuinely enforces $\varphi_{\ell+1}(g) = \mathrm{id}$ and
  $\psi_{\ell+1}(\sigma) = \mathrm{id}$.
- **Normalized notation slips in `arxiv_v2.tex`**:
  - Line 381 (Section 4 prose) introduces $G$ as infinite, whereas Theorem B (`\label{thm:main-embedding-intro}`, line 204) makes no infiniteness assumption; the formalization omits `[Infinite G]` throughout.
  - Minor index/symbol slips normalized silently: $\mathrm{Sym}(Q_k)$ and $(p_k\ q_k)$ for $\mathrm{Sym}(Q_n)$ and $(p_n\ q_n)$ (lines 401, 404–405); $a \in X^{\ell+1}$ for $a \in X_{\ell+1}$ (line 547); $\partial\mathcal{T}_Y^{[\ell]}$ for $\partial\mathcal{T}_X^{[\ell]}$ (line 622); $d \in X_\ell$ for $d \in X_{\ell+1}$ (line 681); $(\widetilde{g}^{[\ell]})_d \in B_\ell$ for $B_{\ell+1}$ (line 900); maximal $k$ with $a_{i_k} = x_k$ for $a_{i_1}\cdots a_{i_k} = x_1\cdots x_k$ (line 1061).

## Verification

Verified under `lake build`,
`lake exe runLinter --no-build`,
and `lake env .lake/build/bin/module-system 'Papers.arxiv_2509_12161'` (using only standard Lean axioms
`[Quot.sound, Classical.choice, propext]`).
