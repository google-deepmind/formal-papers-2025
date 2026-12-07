# Formalization of `arXiv:2511.18156v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Edward E. Allen, Kyle Celano, and Sarah K. Mason, *A new proof of an
Eğecioğlu--Remmel inverse Kostka matrix problem via a Garsia--Milne involution involving Sym and
NSym*, `arXiv:2511.18156v1` (`math.CO`, 2025).

## Source & Attribution

- **Title**: *A new proof of an Eğecioğlu--Remmel inverse Kostka matrix problem via a Garsia--Milne involution involving Sym and NSym*
- **Author(s)**: Edward E. Allen, Kyle Celano, Sarah K. Mason
- **Copyright**: Copyright © 2025 Edward E. Allen, Kyle Celano, Sarah K. Mason (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.18156 (`arXiv:2511.18156v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, algorithms, lemmas, propositions, theorems, and corollaries compiled in
`article.tex` (Sections 1--6 and Appendix A), together with
representative concrete figure and worked examples from each section (excluding only the informal
Loehr--Mendes / Sagan--Lee comparison diagrams and prose conjecture in Section 6.3), are formalized
and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`
and no external axioms. All cited background results (including the immaculate tableau formula for
$\tilde{K}$, the tunnel hook covering formula for $\tilde{K}^{-1}$, the permutation bijection for
tunnel hook coverings, the Lehmer code lemma, and the classical Eğecioğlu--Remmel Jacobi--Trudi
corollary) are proved internally.

Two minor local sentinel off-by-one errata in Algorithms `alg:KKinverse-row-labeling` and
`alg:KKinverseSym-row-labeling` were identified, proved with explicit counterexamples, and repaired
so that all downstream results hold as stated; see [Formalization Notes](#formalization-notes).

## Module Map

### Supporting Library Module

- `PaperLib/Combinatorics/Enumerative/GarsiaMilne.lean`: reusable sign-reversing involution
  cancellation calculus and the finite Garsia--Milne involution principle
  (`Combinatorics.sum_sign_eq_zero_of_involutive`, `Combinatorics.garsiaMilneFinsetInvolution`,
  plus finite path-cycle and sharpness witnesses).

### Paper Modules (`Papers.arxiv_2511_18156`)

- `Papers/arxiv_2511_18156.lean`: top-level module exporting all twelve paper modules.
- `Papers/arxiv_2511_18156/Tableaux.lean`: compositions, 0-based Ferrers diagrams, bridges to
  `Composition` and `YoungDiagram.ofPartition`, dominance/lexicographic orders, immaculate
  tableaux, bad cells and SSYT equivalence, weak-composition standardization, and `dom_lem_IT`
  (`lem:dom-lem-IT`).
- `Papers/arxiv_2511_18156/TunnelHook.lean`: GBPR diagrams, Procedure `A:THC` (`TunnelHookCovering`),
  permutation bijection `thcEquivPerm` (`Th:THC_and_Perms`), $\Delta$-formula
  (`TunnelHookCovering.delta_eq`), Lehmer code lemma (`lehmerCode_injective`,
  `TunnelHookCovering.termRow_sub_eq_lehmerCode`), and `content_eq_shape_iff_perm_eq_one`
  (`lem: perm-id-iff-shape-is-content`).
- `Papers/arxiv_2511_18156/KKInv.lean`: `dom_lem_thc` (`lem:dom-lem-thc`), pair set $A_{\alpha,\beta}$
  (`pairSetKKInv`), diagonal uniqueness (`pairSetKKInv_self_eq_singleton`), sign-reversing
  involution `phi` (`alg:KKinverse-row-labeling`, `thm:changehooklengths`), combinatorial proof of
  $\tilde{K}\tilde{K}^{-1} = I$ (`sum_compsOfWeight_itCard_mul_thcSignedCard`, `Th:One`),
  `phiLiteral_erratum_example`, and `figKKInvExample_spec`.
- `Papers/arxiv_2511_18156/KostkaNSym.lean`: algebraic NSym/Sym bridges proving
  `thcSignedCard_eq_coeffH_immaculateComp` (`thm:thcinvkostka`),
  `HBasis_eq_sum_itCard_smul_immaculateComp` (`thm:itnsmykostka`), two-sided matrix inverse
  identities for $\tilde{K}$ and $K$, and `eq_kostka_inv_in_terms_thc` (`eq:kostka-in-terms-thc`).
- `Papers/arxiv_2511_18156/KKInvSym.lean`: symmetric pair set $B_{\lambda,\mu}$ (`pairSetKKInvSym`),
  Bender--Knuth sign-reversing involution `chi` (`alg:KKinverseSym-row-labeling`), combinatorial
  proof of $KK^{-1} = I$ (`combinatorial_kostka_mul_thcSymInv`, `ERthm`),
  `chiLiteral_erratum_example`, and `figKKInvSymExample_spec`.
- `Papers/arxiv_2511_18156/KInvK.lean`: common-shape pair carrier `WeightedTHCITPair`, pair set
  $C_{\alpha,\beta}$ (`pairSetKInvK`), diagonal uniqueness (`pairSetKInvK_self_eq_singleton`),
  tail-fixed prefix split `tailSplitK`, and the row-insertion (`step4*`), cell-shift (`step5a*`),
  and row-deletion (`step5b*`) transitions of Algorithm `alg: involution`.
- `Papers/arxiv_2511_18156/KInvKPsi.lean`: sign-reversing involution `psiPair` / `psi`
  (`alg: involution`, `lem:welldefinedsec4`), combinatorial proof of $\tilde{K}^{-1}\tilde{K} = I$
  (`combinatorial_th_two`, `Th:Two`), and worked examples `exKInvK_spec` and `exKInvK2_spec`.
- `Papers/arxiv_2511_18156/SymBadInvolution.lean`: symmetric pair sets $E_{\lambda,\mu}$
  (`pairSetSymBig`) and $D_{\lambda,\mu}$ (`pairSetSym`), setup equation (`eq_KinvK_sym_setup`),
  diagonal uniqueness (`pairSetSym_self_eq_singleton`), and bad-cell sign-reversing involution
  `theta` on $E_{\lambda,\mu} \setminus D_{\lambda,\mu}$ (`alg:Bad-Involution`).
- `Papers/arxiv_2511_18156/SymReduction.lean`: full Garsia--Milne involution `rho`
  (`alg: sym involution FULL`, `thm:sym-involution`), main combinatorial theorem
  $K^{-1}K = I$ (`combinatorial_thm_KinvK`, `thm:KinvK-involution`), and concrete witnesses
  `ex53_witness` (`Ex:ex53`) and `rho_three_step_witness`.
- `Papers/arxiv_2511_18156/SpecialRimHook.lean`: special rim hook tableaux `SpecialRimHookTableau`,
  `SpecialRimHookTableau.unique_initCell_on_diag` (`lem:uniqueDiagonals`), associated permutation
  `permSRT` (`def:findperm`), `permSRT_injective` (`thm:SRT-and-Permutations`), content identity
  `gamma_eq` (`lem:SRT-sizes-perm`), weight-preserving bijection `srtEquivPermNonneg`
  (`cor:SRT-Perm-wt-preserving-bijection`), and the Jacobi--Trudi corollary
  (`det_hsymmInt_eq_sum_srt`, `schurPoly_eq_sum_srt`).
- `Papers/arxiv_2511_18156/PermDecomp.lean`: cycle decompositions for SRT and THC
  (`permSRT_eq_prod_cycleIcc_inv`, `TunnelHookCovering.perm_eq_prod_cycleIcc_inv`) and row-by-row
  permutation computation (`TunnelHookCovering.perm_eq_prod_rowTermDiags`, Section 6.1 and
  Appendix A).
- `Papers/arxiv_2511_18156/SRTBijection.lean`: weight-preserving bijection `xi` / `xiEquiv`
  between $\mathrm{SRT}_\lambda$ and $\mathrm{THC}_\lambda^{\ge 0}$ (`thm:wt-preserving-bij-SRT-THC`),
  intersection characterization `mem_srt_inter_thcNonneg_iff` (`lem: intersection-of-srt-and-thc`),
  and intersection permutation equality `perm_eq_permSRT_of_inter` / `xi_eq_self_of_inter`.

## Key Theorem Correspondence

| Paper Reference (`article.tex`) | Lean Declaration (`Papers.arxiv_2511_18156.*`) |
|---|---|
| `thm:itnsmykostka` (L423) | `HBasis_eq_sum_itCard_smul_immaculateComp`, `itCard_eq_inv_immaculateTransitionMatrix` |
| `thm:thcinvkostka` (L495) | `thcSignedCard_eq_coeffH_immaculateComp`, `immaculateComp_eq_sum_thcSignedCard` |
| `Th:THC_and_Perms` (L512) | `thcEquivPerm`, `TunnelHookCovering.delta_eq`, `TunnelHookCovering.sgn_eq` |
| `lem:dom-lem-IT` (L525) | `dom_lem_IT` |
| `lem:dom-lem-thc` (L528) | `dom_lem_thc` |
| `lem: perm-id-iff-shape-is-content` (L545) | `content_eq_shape_iff_perm_eq_one` |
| `Th:One`, `thm:changehooklengths` (L323, L767) | `phi`, `phi_involutive`, `phi_sgn`, `sum_compsOfWeight_itCard_mul_thcSignedCard` |
| `ERthm`, Thm L974 (L311, L974) | `chi`, `chi_involutive`, `chi_sgn`, `combinatorial_kostka_mul_thcSymInv` |
| `Th:Two`, Thm L1085 (L332, L1085) | `psi`, `psi_involutive`, `psi_sgn`, `combinatorial_th_two` |
| `alg:Bad-Involution`, Lem L1448 (L1332, L1448) | `theta`, `theta_mem_sdiff`, `theta_involutive`, `theta_sgn` |
| `thm:sym-involution`, `thm:KinvK-involution` (L339, L1492) | `rho`, `rho_mem`, `rho_involutive`, `rho_sgn`, `combinatorial_thm_KinvK` |
| `thm:SRT-and-Permutations` (L2465) | `permSRT_injective`, `sgn_permSRT` |
| `prop:permutation-SRHT-cycle-decomp` (L2493) | `permSRT_eq_prod_cycleIcc_inv` |
| `prop:permutation-THC-cycle-decomp` (L2648, L3614) | `TunnelHookCovering.perm_eq_prod_cycleIcc_inv` |
| `prop:THC-perm-comp-row-by-row` (L2798, L3641) | `TunnelHookCovering.perm_eq_prod_rowTermDiags` |
| `lem:SRT-sizes-perm`, `cor:SRT-Perm-wt-preserving-bijection` (L3034, L3060) | `gamma_eq`, `srtEquivPermNonneg` |
| Corollary `[EgeRem90, Theorem 1]` (L3070) | `det_hsymmInt_eq_sum_srt`, `schurPoly_eq_sum_srt` |
| `thm:wt-preserving-bij-SRT-THC` (L3098) | `xiEquiv`, `sgn_xi`, `decComp_content_xi` |
| `lem: intersection-of-srt-and-thc`, Prop L3118 (L3110, L3118) | `mem_srt_inter_thcNonneg_iff`, `perm_eq_permSRT_of_inter`, `xi_eq_self_of_inter` |

## Formalization Notes

This file records minor local discrepancies identified during the formalization of Edward E.
Allen, Kyle Celano, and Sarah K. Mason, *A new proof of an Eğecioğlu--Remmel inverse Kostka matrix
problem via a Garsia--Milne involution involving Sym and NSym* (`arXiv:2511.18156v1`,
`article.tex`). Both discrepancies are local sentinel off-by-one
issues that admit immediate sharp repairs without affecting any downstream theorems.

### 1. Sentinel collision in Algorithm `alg:KKinverse-row-labeling` (`article.tex:648-649`)

- **Source statement**: In `alg:KKinverse-row-labeling` Step (1) (`article.tex:648`), for
  $(S, T) \in A_{\alpha,\beta}$ with $\ell = \ell(\alpha)$ and $\sigma = \mathrm{perm}(T)$, the
  text defines $m$ to be the smallest positive integer such that $\sigma(q_m) \neq m$, "or set
  $m = \ell$ if there is none." Step (2) (`article.tex:649`) then branches: "If $m = \ell$, then
  $\alpha = \beta$ (see Lemma~\ref{lem: qis-give-alpha-and-beta}), so we set
  $\phi_{\alpha,\alpha}(S,T) = (S,T)$."
- **Counterexample**: Whenever $\ell(\alpha) < \ell(\beta)$ and rows $1, \dots, \ell - 1$ satisfy
  $\sigma(q_i) = i$ while the last row $\ell$ satisfies $\sigma(q_\ell) \neq \ell$, Step (1) sets
  $m = \ell$ even though a violating row exists and $\alpha \neq \beta$, so literal Step (2)
  falsely fixes $(S, T)$ instead of reversing its sign. Explicitly, at $n = 2$, $\alpha = (2)$,
  $\beta = (1, 1)$ ($\ell = 1$), $S = [[1, 1]]$ (0-based `[[0, 0]]`), and $\sigma = [2, 1]$, we
  have $(S, T) \in A_{\alpha,\beta}$, $\alpha \neq \beta$, $\sigma(q_1) = 2 \neq 1$, $m = 1 = \ell$,
  $\mathrm{sgn}(T) = -1$, and the literal algorithm fixes $(S, T)$. This is formally proved under
  standard Lean axioms in `Papers.arxiv_2511_18156.phiLiteral_erratum_example`
  (`Papers/arxiv_2511_18156/KKInv.lean`).
- **Repair**: Branch directly on whether there exists a row $i \in \{1, \dots, \ell\}$ with
  $\sigma(q_i) \neq i$ (equivalently, use the sentinel $m = \ell + 1$ when no such $i$ exists).
  With this repair, all claims of Lemma `lem: qis-give-alpha-and-beta`, Theorem
  `thm:changehooklengths`, and Theorem `Th:One` hold as stated (`Papers.arxiv_2511_18156.phi`,
  `phi_involutive`, `phi_sgn`, `sum_compsOfWeight_itCard_mul_thcSignedCard`).

### 2. Sentinel collision in Algorithm `alg:KKinverseSym-row-labeling` (`article.tex:849-850`)

- **Source statement**: In `alg:KKinverseSym-row-labeling` Step (1) (`article.tex:849`), for
  $(S, T) \in B_{\lambda,\mu}$, the text defines $m$ to be the smallest value such that
  $q_m \neq m$, "or set $m = \ell(\lambda)$ if there is none." Step (2) (`article.tex:850`) then
  branches: "If $m = \ell(\lambda)$, then $\lambda = \mu$ (see \Cref{lem: qis-give-alpha-and-beta-Sym}),
  so we set $\chi_{\lambda,\lambda}(S,T) = (S,T)$."
- **Counterexample**: As in Item 1, whenever $\ell(\lambda) < \ell(\mu)$ and rows
  $1, \dots, \ell(\lambda) - 1$ satisfy $q_i = i$ while row $\ell(\lambda)$ satisfies
  $q_{\ell(\lambda)} \neq \ell(\lambda)$, Step (1) sets $m = \ell(\lambda)$ and literal Step (2)
  falsely fixes $(S, T)$ despite $\lambda \neq \mu$. Explicitly, at $n = 2$, $\lambda = (2)$,
  $\mu = (1, 1)$ ($\ell(\lambda) = 1$), $\sigma = [2, 1]$, $\Delta_{\sigma^{-1}}(T) = (0, 2)$, and
  $S = [[2, 2]]$ (0-based `[[1, 1]]`), we have $(S, T) \in B_{\lambda,\mu}$, $\lambda \neq \mu$,
  $q_1 = 2 \neq 1$, $m = 1 = \ell(\lambda)$, $\mathrm{sgn}(T) = -1$, and the literal algorithm
  fixes $(S, T)$. This is formally proved under standard Lean axioms in
  `Papers.arxiv_2511_18156.chiLiteral_erratum_example` (`Papers/arxiv_2511_18156/KKInvSym.lean`).
- **Repair**: Branch directly on whether there exists a row $i \in \{1, \dots, \ell(\lambda)\}$
  with $q_i \neq i$ (equivalently, use the sentinel $m = \ell(\lambda) + 1$ when no such $i$
  exists). With this repair, all claims of Lemma `lem: qis-give-alpha-and-beta-Sym`, the
  well-definedness lemma (`article.tex:944`), the involution theorem (`article.tex:974`), and
  Theorem `ERthm` hold as stated (`Papers.arxiv_2511_18156.chi`, `chi_involutive`, `chi_sgn`,
  `combinatorial_kostka_mul_thcSymInv`).
