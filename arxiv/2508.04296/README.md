# The Decohered ZX-Calculus (`arXiv:2508.04296`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Titouan Carette, Daniela Cojocaru, and Renaud Vilmart, *"The decohered ZX-calculus"* (`arXiv:2508.04296`), proving all original results of Sections 2–5 unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *The decohered ZX-calculus*
- **Author(s)**: Titouan Carette, Daniela Cojocaru, Renaud Vilmart
- **Copyright**: Copyright © 2025 Titouan Carette, Daniela Cojocaru, Renaud Vilmart (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.04296 (`arXiv:2508.04296v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This package formalizes the full mathematical development of Sections 2, 3, 4, and 5 of `arXiv:2508.04296` (`main.tex`), including:

- **Section 2 (Mixed-state quantum mechanics & decohered maps)**: Density matrices (reusing `Cslib.Quantum.IsDensityMatrix`), CP/CPTP maps, pure maps, discard and partial trace, purification uniqueness up to isometry (Proposition 1), decoherence $\delta_n$, decohered CP maps, the nonnegative matrix embedding $\uwave{A}$ (Propositions 2–3), and the bijection between decohered CP maps and $\mathcal{M}_{2^m \times 2^n}(\mathbb{R}_{\ge 0})$.
- **Section 3 (Discard ZX-calculus)**: Syntax, CP-map semantics, soundness of the compact closed prop and core discard ZX rules, universality for all CP maps (Proposition 4), and picturing decoherence via grey wires.
  - *Scope note on background Proposition 5 (`prop:compcpm`, `main.tex:251-253`)*: Proposition 5 recalls without proof the external completeness theorem of the discard ZX-calculus from Carette–Jeandel–Perdrix–Vilmart (2021), whose axiom figure (`disczxaxioms.tikz`) is absent from the staged TeX source and is not used anywhere in Sections 4–5. Proposition 5 is accordingly omitted rather than axiomatized.
- **Section 4 (Decohered ZX-calculus)**: Explicit evaluation of decohered discard-ZX generators, syntax and $\mathcal{M}_{2^m \times 2^n}(\mathbb{R}_{\ge 0})$ semantics of `DecZX`, embedding `toDiscardZX` matching `waveMap`, and full soundness of all rewrite rules (including the scalable rule `L`).
- **Section 5 (Universality and completeness)**: Scalable spiders and matrix arrows (Proposition 6), diagrammatic Walsh–Fourier normal forms (Propositions 7–9, reusing `Cslib.BitString.sum_chi`), affine diagrams and state/block affine normal forms (Propositions 10–12), map/state duality (Proposition 13), canonical state normal form reduction (Proposition 14), unique parametrization of affinely supported vectors over $\mathbb{F}_2$ via column-reduced echelon form (reusing `TauCeti.rowReduceMatrix`) and the canonical non-pivot coordinate complement (Proposition 15), uniqueness of normal forms (Proposition 16), **Theorem 1** (soundness, universality, and completeness for affinely supported nonnegative matrices), non-representability of the classical AND gate, and a concrete non-degenerate joint witness on $\mathbb{F}_2^2$.

## Upstream Declarations Reused

- **`Cslib` / `CslibFrontier`**:
  - `Cslib.Quantum.IsDensityMatrix` (`CslibFrontier.Foundations.Quantum.DensityMatrix.Linear`) — re-exported as `Papers.arxiv_2508_04296.IsDensityMatrix` in `MixedStates.lean`.
  - `Cslib.BitString.chi`, `Cslib.BitString.chi_eq_prod_univ`, `Cslib.BitString.sum_chi` (`CslibFrontier.Foundations.BooleanAnalysis.Fourier`) — used for Walsh–Hadamard orthogonality in `WalshFourier.lean`.
- **`TauCeti`**:
  - `TauCeti.rowReduce`, `TauCeti.rowReduceMatrix`, `TauCeti.length_rowReduce_ofFn`, `TauCeti.isReducedRowEchelon_rowReduceMatrix`, `TauCeti.range_row_rowReduceMatrix`, `TauCeti.span_rowReduce` (`TauCeti.LinearAlgebra.Matrix.Echelon.RowReduce`) — used for column-reduced echelon reduction over $\mathbb{F}_2$ in `DecZX/EchelonParam.lean`.
- **`Mathlib`**:
  - `Matrix.PosSemidef`, `Matrix.IsReducedRowEchelon`, `Matrix.IsLeadingEntry`, `Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec`, `AffineSubspace`, `ZMod 2`, `NNReal`.

## Module Structure & Main Results Mapping

All declarations live in `namespace Papers.arxiv_2508_04296` and are exported by `Papers/arxiv_2508_04296.lean`.

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Def. 1 (`main.tex:80-82`) | `IsDensityMatrix`, `isDensityMatrix_iff_hermitian_factor_trace` | `MixedStates.lean` |
| Def. 2–4 (`main.tex:86-100`) | `CPMap`, `IsCPTP`, `pureMap`, `discardMap`, `partialTraceCP` | `MixedStates.lean` |
| Prop. 1 (`prop:cpmstruct`, `main.tex:104-109`) | `cpMap_exists_purification`, `purification_eq_iff_exists_isometry`, `cpMap_isCPTP_iff_purification_isometry` | `Purification.lean` |
| Def. 5–7 (`main.tex:115-129`) | `decoherenceMap`, `decohere`, `IsDecohered`, `waveMap` | `DecoheredMaps.lean` |
| Prop. 2 (`prop:decpure`, `main.tex:133-135`) | `decohere_pureMap` | `DecoheredMaps.lean` |
| Prop. 3 (`prop:wavecomp`, `main.tex:140-142`) | `waveMap_one`, `waveMap_tensor`, `waveMap_comp`, `existsUnique_waveMap_of_isDecohered` | `DecoheredMaps.lean` |
| Sec. 3 syntax & semantics (`main.tex:174-243`, `255-285`) | `DiscardZX`, `DiscardZX.interp`, `DiscardZX.DiagramEq.sound`, `DiscardZX.interp_decDiag`, `DiscardZX.decohere_interp_*` | `DiscardZX.lean` |
| Prop. 4 (`prop:univcpm`, `main.tex:245-247`) | `DiscardZX.discardZX_universal` | `DiscardZXUniv.lean` |
| Prop. 5 (`prop:compcpm`, `main.tex:251-253`) | *Omitted background recall (see Scope & Formalization Notes)* | — |
| Sec. 4 syntax, embedding & soundness (`main.tex:301-338`) | `DecZX`, `DecZX.interp`, `DecZX.interp_toDiscardZX`, `DecZX.DiagramEq`, `DecZX.DiagramEq.sound` | `DecZX/Defs.lean`, `DecZX/Combinators.lean`, `DecZX/Soundness.lean` |
| Def. 8 (`main.tex:344-346`) | `DecZX.matSupport`, `DecZX.HasFullSupport`, `DecZX.HasAffineSupport`, `DecZX.vecSupport` | `DecZX/Scalable.lean` |
| Prop. 6 (`prop:matrules`, `main.tex:366-371`) | `DecZX.DiagramEq.matArrow_{mul,gCopy,gDiscard,rZeroState,rShift,rXor,add,one,perm,gUniform_of_isUnit,rZeroEffect_of_isUnit,inv_left,inv_right}` | `DecZX/MatrixArrows.lean`, `DecZX/BlockArrows.lean`, `DecZX/PermArrows.lean`, `DecZX/GLRules.lean` |
| Def. 9 & Prop. 7 (`prop:uniquefnf`, `main.tex:384-392`) | `DecZX.fnf`, `DecZX.interp_fnf`, `DecZX.prop_uniquefnf` | `WalshFourier.lean`, `DecZX/Fourier.lean` |
| Prop. 8 (`prop:lfnf`, `main.tex:396-398`) | `DecZX.DiagramEq.prop_lfnf`, `fnf_discard_gDiscard`, `fnf_postselect_rZeroEffect`, `fnf_rShift` | `DecZX/Fourier.lean`, `DecZX/FourierDiscard.lean` |
| Prop. 9 (`prop:perm`, `main.tex:402-404`) | `DecZX.DiagramEq.prop_perm` | `DecZX/Fourier.lean` |
| Def. 10 & Prop. 10–11 (`prop:sanf`, `prop:interpgaa`, `main.tex:410-424`) | `DecZX.IsAffine`, `DecZX.sanf`, `DecZX.DiagramEq.prop_sanf`, `DecZX.DiagramEq.prop_interpgaa` | `DecZX/AffineDefs.lean`, `DecZX/Affine.lean` |
| Prop. 12 (`prop:banf`, `main.tex:428-430`) | `DecZX.banf`, `DecZX.DiagramEq.prop_banf` | `DecZX/CapBend.lean`, `DecZX/RankNormal.lean`, `DecZX/BlockAffine.lean` |
| Prop. 13 (`prop:mapstate`, `main.tex:436-441`) | `DecZX.nameDiag`, `DecZX.unnameDiag`, `DecZX.DiagramEq.prop_mapstate` | `DecZX/MapState.lean` |
| Def. 11 & Prop. 14 (`prop:diagtonf`, `main.tex:445-453`) | `DecZX.NormalForm`, `DecZX.DiagramEq.prop_diagtonf` | `DecZX/NormalForm.lean` |
| Prop. 15 (`prop:paramaff`, `main.tex:459-461`) | `DecZX.IsColumnReducedEchelon`, `DecZX.IsCanonicalComplement`, `DecZX.prop_paramaff` | `DecZX/EchelonParam.lean` |
| Prop. 16 (`prop:uniquenf`, `main.tex:465-467`) | `DecZX.prop_uniquenf` | `DecZX/NormalForm.lean` |
| **Theorem 1** (`thm`, `main.tex:471-473`) | `DecZX.thm_decohered_zx`, `DecZX.decZX_interp_hasAffineSupport`, `DecZX.decZX_universal`, `DecZX.decZX_complete` | `DecZX/NormalForm.lean` |
| AND gate non-representability (`main.tex:455-457`) | `DecZX.andGateMat`, `DecZX.not_hasAffineSupport_andGate`, `DecZX.andGate_not_representable` | `DecZX/NormalForm.lean` |
| Non-degenerate witness | `DecZX.normalForm_nondegenerate_witness` | `DecZX/NormalForm.lean` |

## Formalization Notes

During formalization of `arXiv:2508.04296` (`main.tex`), several minor mathematical edge cases and notational slips in the source preprint required standard refinements to make the statements hold in full generality over $\mathbb{F}_2$ and $\mathbb{R}_{\ge 0}$. Each substantive refinement is accompanied by a compiling witness proved under standard Lean axioms:

1. **Legless green spiders under decoherence (`main.tex:270-273`, `arXiv:2508.04296`)**: The source states without an arity side condition that decohered green spiders lose their phase $\alpha$. When $n + m > 0$ this holds verbatim (`DiscardZX.decohere_interp_gSpider`), because $|0\rangle^{\otimes m}\langle 0|^{\otimes n}$ and $|1\rangle^{\otimes m}\langle 1|^{\otimes n}$ occupy disjoint matrix entries. For the legless scalar spider $n = m = 0$, the two terms add coherently prior to taking the squared modulus, giving $\llbracket\mathrm{gSpider}\;0\;0\;\alpha\rrbracket^\circ = (1 + \cos\alpha)\cdot\mathrm{id}_0$, which depends on $\alpha$ (`DiscardZX.decohere_interp_gSpider_zero_zero`).
2. **Orthogonal complement over $\mathbb{F}_2$ (`main.tex:446, 460, 631, 641`, `arXiv:2508.04296`)**: In Definition 11 and Proposition 15 (`prop:paramaff`), the canonical coset representative of an affine subspace $x + \operatorname{Im}(A)$ is requested to lie in $\operatorname{Im}(A)^\perp$, using the claim $\operatorname{Im}(A) \cap \operatorname{Im}(A)^\perp = \{0\}$ in `main.tex:641`. Over $\mathbb{F}_2$, the standard dot product is isotropic: for $E = \operatorname{span}\{(1, 1)\} \le \mathbb{F}_2^2$, we have $E = E^\perp$, so $E \cap E^\perp \neq \{0\}$ and the coset $(1, 0) + E$ contains no element of $E^\perp$ (`DecZX.orthComplement_not_directSum_zmod2`). We replace $\operatorname{Im}(A)^\perp$ with the canonical non-pivot coordinate complement `DecZX.IsCanonicalComplement A x` (requiring $x_i = 0$ at every pivot coordinate $i$ of $A^\top$), which yields a unique direct-sum decomposition for every injective matrix $A$ in column-reduced echelon form (`DecZX.exists_unique_canonicalComplement_decomp`).
3. **Row-reduced vs. column-reduced echelon form (`main.tex:446, 460, 631, 641`, `arXiv:2508.04296`)**: Definition 11 and Proposition 15 ask for an injective matrix $A \in \mathcal{M}_{n \times k}(\mathbb{F}_2)$ in *row*-reduced echelon form. However, right multiplication by $\mathrm{GL}_k(\mathbb{F}_2)$ performs column operations rather than row operations: over $\mathbb{F}_2^2$, no injective $2 \times 1$ matrix in row-reduced echelon form has column space $\operatorname{span}\{(1, 1)\}$, whereas $A = \binom{1}{1}$ is injective and in *column*-reduced echelon form (`DecZX.rref_injective_cannot_span_diag`). We accordingly use `DecZX.IsColumnReducedEchelon A` ($A^\top$ in RREF), establishing both existence under right $\mathrm{GL}_k(\mathbb{F}_2)$-action (`DecZX.exists_isUnit_mul_cref`) and uniqueness given $\operatorname{Im}(A)$ (`DecZX.cref_unique_of_range_eq`).
4. **Zero state and empty affine support (`main.tex:345, 446, 452, 460, 466, 472`, `arXiv:2508.04296`)**: Because scalar $0 \in \mathbb{R}_{\ge 0}$ is a generator of the decohered ZX-calculus, the zero state `scaleDiag 0 (rZeroState n)` is representable and has empty support $\emptyset$ (`DecZX.zero_state_representable_empty_support`). Including the empty subspace $\bot \le \mathbb{F}_2^n$ in `HasAffineSupport` and adding a dedicated `.zero` branch to `DecZX.NormalForm n` makes Propositions 14–16 (`prop_diagtonf`, `prop_uniquenf`) and Theorem 1 (`thm_decohered_zx`) hold uniformly for all matrices including $0$, while Proposition 15 (`prop_paramaff`) carries the explicit nonzero hypothesis `v ≠ 0`.
5. **Background Proposition 5 (`prop:compcpm`, `main.tex:251-253`, `arXiv:2508.04296`)**: Proposition 5 recalls without proof the external completeness theorem of the discard ZX-calculus from Carette, Jeandel, Perdrix, and Vilmart (2021), referencing Figure 2 (`disczxaxioms.tikz`), which is not included in `main.tex` and is never invoked in Sections 4–5. This formalization proves soundness (`DiscardZX.DiagramEq.sound`) and universality (`DiscardZX.discardZX_universal`, Proposition 4) of the discard ZX-calculus and omits Proposition 5 rather than introducing an axiom.
6. **Minor typographical slips in `main.tex`**: In `main.tex:385, 446`, the Fourier parameter vector dimension written $2^{n-1}$ / $2^{k-1}$ is $2^n - 1$ / $2^k - 1$ (as in `main.tex:391, 654`); in `main.tex:460, 651`, $u \in \mathbb{F}_2^k$ denotes $u \in \mathbb{R}_+^{2^k}$; in `main.tex:378`, the inner exponent in Rule L swaps $x$ and $y$ relative to `main.tex:391`; in `main.tex:403, 578`, the subset-matrix action is $\mathfrak{s}_n^\top A^{-1} = \sigma_A \mathfrak{s}_n^\top$ (`DecZX.subsetMat_transpose_mul_inv`); and in `main.tex:565`, combining subsets over $\mathbb{F}_2$ uses symmetric difference $\bigoplus_{\ell \in s} \ell$ rather than set union $\bigcup_{\ell \in s} \ell$.
