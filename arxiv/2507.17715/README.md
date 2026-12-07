# Canonical Completion and Duality for Cylindric Ortholattices and Cylindric Boolean Algebras (`arXiv:2507.17715v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Joseph McDonald**, *"Canonical completion and duality for cylindric ortholattices and cylindric Boolean algebras"* (`arXiv:2507.17715v1`, 2025), formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems and zero unproven hypotheses.

All declarations of this formalization reside in `namespace Papers.arxiv_2507_17715` and are exported via `Papers/arxiv_2507_17715.lean`.

## Formalization Notes

Source: Joseph McDonald, *"Canonical completion and duality for cylindric ortholattices and cylindric Boolean algebras"*, `arXiv:2507.17715v1` (`main.tex`, 2025-07-23).

### 1. Quantifier Subscripts in Off-Diagonal Complement Disjointness (`main.tex`, lines 150 and 597)

- **Source statement (`arXiv:2507.17715v1`, Section 2 line 150 and Section 7 Definition 7.1, item 5, line 597)**:
  In both passages, the off-diagonal complement disjointness axiom for an $I$-dimensional cylindric Boolean algebra is written with distinct quantifier subscripts $\exists_i$ and $\exists_k$:
  $$i \neq k \Longrightarrow \exists_i(d_{i,k} \wedge a) \wedge \exists_k(d_{i,k} \wedge a^\perp) = 0.$$
- **Intended formulation and internal usage in Section 7**:
  In the standard axiomatization of cylindric algebras (Henkin, Monk, and Tarski, *Cylindric Algebras, Part I*, North-Holland, 1985, Definition 1.1.1, axiom $(C_7)$), both cylindrifications carry the same subscript $\exists_i$:
  $$i \neq k \Longrightarrow \exists_i(\delta_{i,k} \wedge a) \wedge \exists_i(\delta_{i,k} \wedge a^\perp) = 0.$$
  This repeated-subscript form is the one used in the dual topological axiom (Definition 7.3, condition 6, line 633: $S_i[\Delta_{i,k} \cap U] \cap S_i[\Delta_{i,k} \cap U^*] = \emptyset$) and in the proof of Lemma 7.5 (line 674: $\exists_i(\delta_{i,k} \wedge a) \wedge \exists_i(\delta_{i,k} \wedge a^\perp) = 0$).
- **Formalized counterexamples and resolution**:
  - `Papers.arxiv_2507_17715.not_setCylOp_zero_inf_setCylOp_one_diag_compl` (`Papers/arxiv_2507_17715/CylindricOrtholattice.lean`): in the concrete $2$-dimensional cylindric Boolean set algebra $\wp(\{0,1\}^{\{0,1\}})$ (`Set (Fin 2 → Bool)`), taking $i = 0$, $k = 1$, and $S = \{f \mid f(0) = \mathsf{true}\}$ gives $(0 \mapsto \mathsf{false},\, 1 \mapsto \mathsf{true}) \in \exists_0(\delta_{0,1} \cap S) \cap \exists_1(\delta_{0,1} \cap S^c)$, so $\exists_0(\delta_{0,1} \cap S) \cap \exists_1(\delta_{0,1} \cap S^c) \neq \emptyset$.
  - `Papers.arxiv_2507_17715.coReg_boolProperFilter_fin2_mixed_cylOp_ne_bot` (`Papers/arxiv_2507_17715/CylindricBooleanDuality.lean`): in the dual compact specialization-regular open algebra $\mathcal{G}_0(\mathcal{F}_0(\wp(\{0,1\}^{\{0,1\}}))) = \mathcal{COREG}(\mathfrak{F}(\wp(\{0,1\}^{\{0,1\}})))$ of Lemma 7.5(2), there exists $U \in \mathcal{COREG}(X)$ with $0 \neq 1$ and $\exists_{S_0}(\Delta_{0,1} \cap U) \cap \exists_{S_1}(\Delta_{0,1} \cap U^*) \neq \emptyset$.
  - Accordingly, `CylindricBooleanAlgebra` (`PaperLib.Topology.Spectral.QuantifierAlgebra`) and `Papers.arxiv_2507_17715.ofOrtholatticeQuantifiers` / `exists_cylindricBooleanAlgebra_iff_ortholatticeQuantifiers` (`Papers/arxiv_2507_17715/CylindricBooleanDuality.lean`) use the repeated-subscript axiom $i \neq k \Rightarrow \exists_i(\delta_{i,k} \wedge a) \wedge \exists_i(\delta_{i,k} \wedge a^\perp) = 0$, matching Definition 7.3(6) and line 674.

## Source & Attribution

- **Title**: *Canonical completion and duality for cylindric ortholattices and cylindric Boolean algebras*
- **Author(s)**: Joseph McDonald
- **Copyright**: Copyright © 2025 Joseph McDonald (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.17715 (`arXiv:2507.17715v1`); arXiv math.LO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Shared Carriers

Every definition, construction, intermediate lemma, proposition, theorem, corollary, diagram example, and remark in `main.tex` (`arXiv:2507.17715v1`) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Shared upstream mathematical structures reused directly include:
- `Ortholattice`, `ComplOrthomodularLattice`, `BooleanAlgebra.toOrtholattice`, and `BenzeneO6` (`PaperLib.Logic.NonClassical.OrthomodularLattice`).
- `IsMonadicQuantifier`, `MonadicBooleanAlgebra`, `DiagFreeCylindricBooleanAlgebra`, `CylindricBooleanAlgebra`, `CylindricBooleanHom`, `CylindricBooleanEquiv`, `CylindricBoolAlgCat`, and concrete set-algebra models `setCylindricBooleanAlgebra` (`PaperLib.Topology.Spectral.QuantifierAlgebra`).
- `TopologicalSpace.specInt`, `TopologicalSpace.specCl`, `TopologicalSpace.specCompl`, `TopologicalSpace.IsSpecRegularOpen`, `TopologicalSpace.IsCoReg`, `TopologicalSpace.CoReg`, `UVSpace`, `IsCoherentSpace`, `IsUVMap`, `UVMap`, and `UVSpaceCat` (`PaperLib.Topology.Spectral.UpperVietoris`).
- `BoolProperFilter`, `DiagFreeCylindricUVSpace`, `CylindricUVSpace`, `CylindricRelHomeomorph`, `IsCylindricUVMap`, `CylindricUVMap`, `CylindricUVSpaceCat`, and `cylindricBoolAlgOpEquivCylindricUVSpace` (`PaperLib.Topology.Spectral.ProperFilterSpectrum`, `PaperLib.Topology.Spectral.CylindricSpace`, `PaperLib.Topology.Spectral.CylindricDuality`).
- `SpectralSpace`, `PrespectralSpace`, `QuasiSeparatedSpace`, `QuasiSober`, `IsSpectralMap`, and `TopologicalSpace.CompactOpens` (`Mathlib.Topology.Spectral.Basic`, `Mathlib.Topology.Spectral.Hom`).

## Module Architecture

| Module | Paper Sections | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2507_17715/MonadicOrtholattice.lean` | Section 2 | Distributive ortholattices as Boolean algebras (`toBooleanAlgebraOfDistrib`, `exists_booleanAlgebra_iff_distrib`), monadic ortholattices (`IsOrtholatticeQuantifier`, `MonadicOrtholattice`), modular `MO2`, and the 12-element non-distributive monadic ortholattice `MOL12` with all 22 covering edges of its Hasse diagram (`MOL12.covBy_iff_hasseEdge`, `MOL12.not_distrib`, `MOL12.qExists_eq_self_iff_isBullet`). |
| `Papers/arxiv_2507_17715/CylindricOrtholattice.lean` | Sections 2, 6 | Diagonal-free and `I`-dimensional cylindric ortholattices (`DiagFreeCylindricOrtholattice`, `CylindricOrtholattice`), product models (`mol12ProdSetFin2_witness`), homomorphisms and equivalences (`CylindricOrtholatticeHom`, `CylindricOrtholatticeEquiv`), and the category `CylindricOrtholatticeCat I` ($\mathcal{COL}$). |
| `Papers/arxiv_2507_17715/Orthoframe.lean` | Section 2 | Orthoframes, monadic orthoframes, and `I`-dimensional cylindric orthoframes (`Orthoframe`, `MonadicOrthoframe`, `DiagFreeCylindricOrthoframe`, `CylindricOrthoframe`), together with the complete cylindric ortholattice $\mathcal{B}(X)$ of biorthogonally closed sets (`BiorthoClosed`, Lemma 2.8). |
| `Papers/arxiv_2507_17715/SubbaseCompactness.lean` | Sections 3, 5 | Canonical completions and uniqueness (`IsCanonicalCompletion`, `IsCanonicalCompletion.uniqueOrderIso`), proper filters (`OrthoProperFilter`), the Boolean Prime Ideal Theorem (`exists_isPrime_ideal_ge`), Alexander's Subbase Theorem (`compactSpace_iff_subbasis_open_cover`), Goldblatt's Stone space (`GoldblattStoneSpace`), and the set-theoretic equivalence `booleanPrimeIdealPrinciple_iff_compactSpace_goldblattStoneSpace` (Proposition 5.5). |
| `Papers/arxiv_2507_17715/CanonicalCompletion.lean` | Section 3 | Goldblatt proper-filter cylindric orthoframe $X_A$ (`OrthoProperFilter.instCylindricOrthoframe`, Lemma 3.3, Lemma 3.4), canonical completion of `I`-dimensional cylindric ortholattices (`OrthoProperFilter.isCanonicalCompletion_canonicalCompletionCylOrthoHom`, Lemma 3.5, Theorem 3.6), closure of the variety under canonical completions (`CylindricOrtholattice.ofIsCanonicalCompletion`), and canonical extension formulas (`upperCanonicalCompl_eq_compl`, `lowerCanonicalExists_eq_cylExists`). |
| `Papers/arxiv_2507_17715/CylindricUVOSpace.lean` | Sections 4, 5 | Compact open biorthogonally closed sets $\mathcal{COB}(X)$ (`CoBiortho`), UVO-spaces and monadic UVO-spaces (`UVOSpace`, `MonadicUVOSpace`, Definition 4.1), spectrality, coherence, and compact-open filter sobriety (`UVOSpace.instSpectralSpace`, `UVOSpace.isCoherentSpace`, Proposition 4.3), specialization and relational filter lemmas (Lemma 4.4), `I`-dimensional cylindric UVO-spaces (`CylindricUVOSpace`, Definition 4.5), and the dual cylindric ortholattice $\mathcal{A}_0(X) = \mathcal{COB}(X)$ (Lemma 5.7). |
| `Papers/arxiv_2507_17715/TopologicalRepresentation.lean` | Section 5 | Spectral topology on $\mathfrak{F}(A)$ (`OrthoProperFilter.instCylindricUVOSpace`, Lemma 5.6), topological representation $A \cong \mathcal{A}_0(\mathcal{S}_0(A))$ (`OrthoProperFilter.basicSetCylindricEquiv`, Theorem 5.8), and algebraic realization $X \cong \mathcal{S}_0(\mathcal{A}_0(X))$ (`pointSpectrumCylindricUVORelHomeomorph`, Theorem 5.9). |
| `Papers/arxiv_2507_17715/CylindricUVODuality.lean` | Section 6 | UVO-maps and `I`-dimensional cylindric UVO-maps (`IsUVOMap`, `IsCylindricUVOMap`, `CylindricUVOMap`, `CylindricUVOSpaceCat`, Definition 6.2), Bimbó preimage preservation (`IsUVOMap.isCoBiortho_preimage`, Proposition 6.3), contravariant functors $\mathcal{A}_F$ and $\mathcal{S}_F$ (Lemma 6.4, Lemma 6.5), and categorical dual equivalence `(CylindricOrtholatticeCat I)ᵒᵖ ≌ CylindricUVOSpaceCat I` (`cylindricOrtholatticeOpEquivCylindricUVOSpace`, Theorem 6.6). |
| `Papers/arxiv_2507_17715/CylindricBooleanDuality.lean` | Sections 3, 7 | Equivalence of ortholattice and Boolean quantifier axioms (`isOrtholatticeQuantifier_iff_isMonadicQuantifier`), ultrafilter powerset completion (`BoolUltrafilter.isCanonicalCompletion_canonicalCompletionHom`), canonical completion of cylindric Boolean algebras via $\mathcal{REG}(X)$ (`SpecRegOpen`, `isCanonicalCompletion_canonicalCompletionCylindricHom`, Theorem 7.8), and duality `(CylindricBoolAlgCat I)ᵒᵖ ≌ CylindricUVSpaceCat I` (Lemma 7.5, Lemma 7.6, Theorem 7.7, Proposition 7.10, Theorem 7.11, Theorem 7.12). |
| `Papers/arxiv_2507_17715/BiorthogonalRegularBridge.lean` | Section 7 | Coincidence $\mathcal{B}(\mathfrak{F}(A)) = \mathcal{REG}(\mathfrak{F}(A))$ and $\mathcal{COB}(\mathfrak{F}(A)) = \mathcal{COREG}(\mathfrak{F}(A))$ for distributive ortholattices and Boolean algebras (`OrthoProperFilter.isBiorthoClosed_iff_isSpecRegularOpen`, `OrthoProperFilter.isBiorthoClosed_iff_isSpecRegularOpen_of_distrib`, Proposition 7.13), induced cylindric equivalences (`biorthoClosedCylindricEquivSpecRegOpen`, `coBiorthoCylindricEquivCoReg`), and sharpness on non-distributive `MO2` (`mo2_exists_isCoReg_not_isBiorthoClosed`). |
