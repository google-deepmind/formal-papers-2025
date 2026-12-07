# Hodge Laplacians on Weighted Simplicial Complexes (`arXiv:2510.15546`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`namespace Papers.arxiv_2510_15546`) of Marwa Ennaceur and Amel Jadlaoui, *"Hodge Laplacians on Weighted Simplicial Complexes: Forms, Closures, and Bounded Realizations"*, based on `0712_v26.tex` (`arXiv:2510.15546`).

## Formalization Notes

Source paper: Marwa Ennaceur and Amel Jadlaoui, *"Hodge Laplacians on Weighted Simplicial Complexes: Forms, Closures, and Bounded Realizations"*, `0712_v26.tex` (`arXiv:2510.15546`).

### 1. Operator-Sum Identity on `D((\mathbf{L}_k^-)^{\mathrm{F}}) \cap D((\mathbf{L}_k^+)^{\mathrm{F}})` (`rem:4-7-forms`)

- **Location**: Section 4.3 (`sec:hodge`), Remark `rem:4-7-forms`, `0712_v26.tex`, lines 669–693 (specifically lines 688–691).
- **Statement in source**: After noting that $\Delta_k^{\mathrm{F}}$ should not be equated globally with $(\mathbf{L}_k^-)^{\mathrm{F}} + (\mathbf{L}_k^+)^{\mathrm{F}}$, Remark `rem:4-7-forms` asserts unconditionally under the standing assumption (`eq:pointwise-updeg`):
  > "What does hold unconditionally is the operator identity on that intersection,
  > $$\Delta_k^{\mathrm{F}} u = (\mathbf{L}_k^-)^{\mathrm{F}} u + (\mathbf{L}_k^+)^{\mathrm{F}} u, \qquad u \in D\bigl((\mathbf{L}_k^-)^{\mathrm{F}}\bigr) \cap D\bigl((\mathbf{L}_k^+)^{\mathrm{F}}\bigr).$$"
- **Mathematical issue**: For an unbounded complex satisfying only `eq:pointwise-updeg` (and even on a locally finite complex), one knows in general only $D[\mathfrak{q}_k] \subseteq D[\mathfrak{q}_k^-] \cap D[\mathfrak{q}_k^+]$ and $D(\Delta_k^{\mathrm{F}}) \subseteq D[\mathfrak{q}_k]$, whereas the intersection $D\bigl((\mathbf{L}_k^-)^{\mathrm{F}}\bigr) \cap D\bigl((\mathbf{L}_k^+)^{\mathrm{F}}\bigr)$ need not be contained in $D[\mathfrak{q}_k]$. Consequently, an element $u \in D\bigl((\mathbf{L}_k^-)^{\mathrm{F}}\bigr) \cap D\bigl((\mathbf{L}_k^+)^{\mathrm{F}}\bigr)$ can fail to lie in $D[\mathfrak{q}_k]$, and hence fail to lie in $D(\Delta_k^{\mathrm{F}})$.
- **Formalized counterexample**:
  - [`StripComplex.lean`](Papers/arxiv_2510_15546/StripComplex.lean) defines a locally finite `2`-dimensional weighted flag complex `stripComplex : WeightedFlagComplex ℕ 2` (`isLocallyFinite_stripComplex`) on vertex set $\mathbb{N}$ with edges $\{i, j\}$ for $|i - j| \in \{1, 2\}$, vertex weights $m_0(j) = 8^{-j}$, and a `1`-cochain `stripU : WeightedL2Cochain stripComplex 1 stripComplex.hn`.
  - [`OperatorSumCounterexample.lean`](Papers/arxiv_2510_15546/OperatorSumCounterexample.lean) (`stripComplex_domain_inter_counterexample`) proves:
    1. `stripU ∈ (downBlockFriedrichs stripComplex 1 stripComplex.hn _).domain`;
    2. `stripU ∈ (upBlockFriedrichs stripComplex 1 stripComplex.hn _).domain`;
    3. `stripU ∉ Set.range (hodgeBlockFormEmbed stripComplex 1 stripComplex.hn _)` (so `stripU ∉ D[\mathfrak{q}_1]`); and
    4. `stripU ∉ (hodgeBlockFriedrichs stripComplex 1 stripComplex.hn _).domain` (so `stripU ∉ D(\Delta_1^{\mathrm{F}})`).
- **Formalization**:
  - [`HodgeIdentities.lean`](Papers/arxiv_2510_15546/HodgeIdentities.lean) (`hodgeBlockFriedrichs_eq_add_on_inter`): Under the standing assumption (`S.HasFiniteUpDegrees`), for every $u \in D[\mathfrak{q}_k] \cap D\bigl((\mathbf{L}_k^-)^{\mathrm{F}}\bigr) \cap D\bigl((\mathbf{L}_k^+)^{\mathrm{F}}\bigr)$, one has $u \in D(\Delta_k^{\mathrm{F}})$ and $\Delta_k^{\mathrm{F}} u = (\mathbf{L}_k^-)^{\mathrm{F}} u + (\mathbf{L}_k^+)^{\mathrm{F}} u$.
  - [`HodgeIdentities.lean`](Papers/arxiv_2510_15546/HodgeIdentities.lean) (`hodgeBlockFriedrichs_eq_add_on_inter_of_form_domain_le`, `hodgeBlockFriedrichs_zero_eq_add`, `hodgeBlockFriedrichs_top_eq_add`): The unqualified identity on $D\bigl((\mathbf{L}_k^-)^{\mathrm{F}}\bigr) \cap D\bigl((\mathbf{L}_k^+)^{\mathrm{F}}\bigr)$ holds whenever $D[\mathfrak{q}_k^-] \cap D[\mathfrak{q}_k^+] \subseteq D[\mathfrak{q}_k]$ (e.g., when $\mathcal{C}_c^k(\mathcal{V})$ is a form core for $\mathfrak{q}_k^- + \mathfrak{q}_k^+$), and unconditionally at the extreme degrees $k = 0$ and $k = n$ (as well as globally in the bounded and uniformly elliptic regimes of [`FormBounds.lean`](Papers/arxiv_2510_15546/FormBounds.lean), `weightedHodgeBlockOpF_eq_add_of_bounded`, and [`EllipticSimilarity.lean`](Papers/arxiv_2510_15546/EllipticSimilarity.lean)).

## Source & Attribution

- **Title**: *Hodge Laplacians on Weighted Simplicial Complexes: Forms, Closures, and Bounded Realizations*
- **Author(s)**: Marwa Ennaceur, Amel Jadlaoui
- **Copyright**: Copyright © 2026 Marwa Ennaceur, Amel Jadlaoui (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.15546 (`arXiv:2510.15546v3`); arXiv math.SP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

### Entrypoint & Formalization notes

- [`Papers/arxiv_2510_15546.lean`](Papers/arxiv_2510_15546/): Public entrypoint re-exporting all 31 modules.
- `## Formalization Notes`: Counterexample and adjusted formulation for Remark `rem:4-7-forms`.

### Section 3 — Combinatorics, Cochain Hilbert Spaces, and Differentials

- [`Complex.lean`](Papers/arxiv_2510_15546/Complex.lean): `WeightedGraph`, `OrderedClique`, `OrientedSimplex`, `UnorientedSimplex`, `WeightedFlagComplex`, `HasFiniteUpDegrees` (`eq:pointwise-updeg`), `cliqueExtensionEquiv` (`lem:bijection-Fk`), `lineComplex`, and `lineComplexOneIsoLineGraph` (`def:line-complex`).
- [`HilbertCochains.lean`](Papers/arxiv_2510_15546/HilbertCochains.lean): `IsSkewCochain`, `IsSymCochain`, `WeightedL2Cochain`, `unweightedToWeightedEquiv` (`eq:2-2-1`), `compactSkewCore`, and `dense_compactSkewCore` (`lem:density-Cc`).
- [`Coboundary.lean`](Papers/arxiv_2510_15546/Coboundary.lean): `coboundary`, `symCoboundary`, `coboundary_comp_coboundary` and `symCoboundary_comp_symCoboundary_ne_zero_witness` (`rem:dsq-zero`), `codifferential`, `codifferential_unique`, `codifferential_comp_codifferential` (`lem:2-3-1`), and `triangleFlagComplex` witness.

### Section 4 — Gauss–Bonnet Operator, Friedrichs Realizations, Normalizations, and Bounds

- [`ClosableForms.lean`](Papers/arxiv_2510_15546/ClosableForms.lean): Abstract closable nonnegative Hermitian sesquilinear form completion, Kato representation (`closableFormOp`), square-root domain characterization, Friedrichs extension identification (`friedrichsExtension_eq_closableFormOp`), unitary conjugation, and subordinate closable maps.
- [`Forms.lean`](Papers/arxiv_2510_15546/Forms.lean): `TotalWeightedCochain`, `gaussBonnetTotal`, `hodgeTotalOp`, `hodgeTotalOp_eq_gaussBonnet_sq` (`eq:2-4-1`), local coordinate formulas (`rmk:2-4-1`), Green's identity and closability of `hodgeTotalForm` (`prop:2-5-1`) and block forms (`cor:3-1`).
- [`FriedrichsBlocks.lean`](Papers/arxiv_2510_15546/FriedrichsBlocks.lean): Total and block Friedrichs realizations `hodgeTotalFriedrichs`, `hodgeBlockFriedrichs`, `downBlockFriedrichs`, `upBlockFriedrichs`, and orthogonal direct-sum decomposition (`prop:friedrichs`, `cor:3-1-friedrichs`).
- [`HodgeIdentities.lean`](Papers/arxiv_2510_15546/HodgeIdentities.lean): Core energy identities and Friedrichs kernel characterizations (`lem:2-6-1`), form-domain inclusions, and sharp operator-sum results (`hodgeBlockFriedrichs_eq_add_on_inter`, `hodgeBlockFriedrichs_zero_eq_add`, `hodgeBlockFriedrichs_top_eq_add` for `rem:4-7-forms`).
- [`StripComplex.lean`](Papers/arxiv_2510_15546/StripComplex.lean) & [`OperatorSumCounterexample.lean`](Papers/arxiv_2510_15546/OperatorSumCounterexample.lean): Locally finite `2`-dimensional weighted flag complex `stripComplex` and counterexample `stripComplex_domain_inter_counterexample` showing `stripU ∈ D((L_1^-)^F) ∩ D((L_1^+)^F) \ D[q_1]` against the unqualified domain-intersection identity in `rem:4-7-forms`.
- [`Normalization.lean`](Papers/arxiv_2510_15546/Normalization.lean): Symmetric degree-normalized operators and forms (`eq:norm-blocks`), raw Horak–Jost and multiplicity-scaled down/up degrees `rawDownDeg`, `rawUpDeg`, `downDeg`, `upDeg` (`eq:deg-du`, `eq:raw-degrees`, `eq:Dk-conv`), and degree coincidence `downDeg_succ_eq_upDeg` (`rem:degrees-coincide`).
- [`FormBounds.lean`](Papers/arxiv_2510_15546/FormBounds.lean): Schur-type form bounds (`lem:form-bounds`, `eq:form-bounds`), bounded realizations `normHodgeBoundedOp` and `weightedHodgeBoundedOp` without local finiteness, global operator-sum decomposition `weightedHodgeBlockOpF_eq_add_of_bounded`, Horak–Jost normalized up-Laplacian bound `k + 2`, and degree-`0` normalized graph Laplacian bounds.
- [`EllipticSimilarity.lean`](Papers/arxiv_2510_15546/EllipticSimilarity.lean): Uniformly elliptic weight similarity (`lem:elliptic-similarity`: `elliptic_similarity_unweighted`, `elliptic_similarity_bounded`) and concrete `triangleFlagComplex` witness.

### Section 5 — Unitary Equivalence on Colorable Complexes

- [`Coloring.lean`](Papers/arxiv_2510_15546/Coloring.lean): `IsOrderedColorable` (`def:coloring`), greedy `ℕ`-coloring of countable graphs (`exists_nat_coloring_of_countable`), color-sorting permutations `sortPerm` and `colorSign` (`eq:color-sign`), face color-parity formula (`lem:color-parity`), and counterexample `sign_sortPerm_face_three_one_two_ne` (`rem:color-parity-correction`).
- [`UnitaryColor.lean`](Papers/arxiv_2510_15546/UnitaryColor.lean): Canonical-basis Hilbert space `CanonicalL2Cochain`, unitary `colorUnitary` (`def:canonical-basis`), coboundary nilpotency and Hodge intertwining (`thm:unitary-color`), obstruction `no_unitary_intertwining_symCoboundary` (`rem:unitary-correction`), and Examples 1–3 (`fig:color-triangle`: `triangleColoring`, bipartite canonical orientation, `(Fin p)`-colorable top vanishing).
- [`CanonicalTransfer.lean`](Papers/arxiv_2510_15546/CanonicalTransfer.lean): Canonical-basis Friedrichs realizations `canonicalHodgeBlockFriedrichs`, spectral/PVM/resolvent/semigroup/kernel equivalence (`cor:unitary-conseq`), norm/spectral transfer (`cor:transfer`), and `triangleFlagComplex` witness.

### Section 6 — Boundedness and Essential Self-Adjointness at Top Degree

- [`Schur.lean`](Papers/arxiv_2510_15546/Schur.lean): Core boundedness extension (`rem:HT`: `extendBoundedSymmetric`, `isEssentiallySelfAdjoint_of_bounded_on_dense`), bounded nonnegative form operators, discrete Schur operator `schurOp` (`prop:schur`), and diagonal potential `diagMulOp`.
- [`TopDegreeKernel.lean`](Papers/arxiv_2510_15546/TopDegreeKernel.lean): Line-complex intersection face, symmetric adjacency kernel `topWeightedKernel`, diagonal potential `topDiagPotential`, unitary renormalization `lineComplexUnitary`, incidence and orientation signs `η(σ, σ')`, and closed-form canonical color-rank formula (`thm:kn-esa`, Steps 1–2).
- [`TopDegree.lean`](Papers/arxiv_2510_15546/TopDegree.lean): Local top-degree coordinate formulas (`eq:Delta-n-local-skew`, `eq:Delta-n-local-sym`), line-complex Schrödinger reduction `U Δ_n U⁻¹ = A_η + Q(V_n)`, operator norm bound, essential self-adjointness of `topHodgeOp` without local finiteness (`thm:kn-esa`), locally finite specialization, and uniform line-degree / weight-ratio corollary (`cor:kn-line-degree`).
- [`TopDegreeExamples.lean`](Papers/arxiv_2510_15546/TopDegreeExamples.lean): Bipartite canonical signs, switching invariance, cycle parity, and balancedness equivalence (`rem:signs-bipartite`); tetrahedral `n = 3` formulas (`eq:tetra-top`, `eq:tetra-top-sym`) and `8`-vertex interior witness; unweighted comparison between the line-complex bound and `D_n^↓` (`eq:deg-du`); and the two-glued-triangles example (`ex:two-routes`, threshold `M < 9ε`, exact norm `4` at `M = ε = 1`).

### Section 7 — Sharp Edge-Laplacian Bounds, Lattices, and Applications

- [`GraphAmenability.lean`](Papers/arxiv_2510_15546/GraphAmenability.lean) & [`GraphCheeger.lean`](Papers/arxiv_2510_15546/GraphCheeger.lean): Regularity `IsRegularOfDeg`, Følner amenability `IsGraphAmenable`, bounded `ℓ²` operators (`graphAdjacencyOp`, `graphVertexLaplacian`, `graphSignlessLaplacian`), Rayleigh characterizations, and the discrete Cheeger equivalence `isGraphAmenable_iff_zero_mem_spectrum_vertexLaplacian`.
- [`PeriodicLattices.lean`](Papers/arxiv_2510_15546/PeriodicLattices.lean): Explicit `SimpleGraph` definitions, regularity degrees, bipartiteness/non-bipartiteness, and amenability for all eight periodic lattices in Table `tab:lattices-combined` (square `ℤ²`, triangular, cubic `ℤ³`, BCC, FCC, Kagome, diamond, hypercubic `ℤ⁴`).
- [`LatticeBloch.lean`](Papers/arxiv_2510_15546/LatticeBloch.lean): Closed-form Floquet–Bloch symbols (`app:bloch`), algebraic upper bounds, and attained extrema (`8, 9, 12, 16, 16, 6, 8, 16`) across all eight lattices.
- [`LatticeRayleigh.lean`](Papers/arxiv_2510_15546/LatticeRayleigh.lean) & [`KagomeEnergy.lean`](Papers/arxiv_2510_15546/KagomeEnergy.lean): Direct `ℓ²(V, ℂ)` Dirichlet energy bounds and Følner Weyl/Rayleigh sequences (triangular `9`, FCC `16`) and compactly supported hexagon eigenfunction (Kagome `6`).
- [`RewiredLattice.lean`](Papers/arxiv_2510_15546/RewiredLattice.lean): Non-bipartite `4`-regular rewired `ℤ²` graph (`not_bipartite_rewiredSquareLatticeGraph`, `rewiredSquareLatticeGraph_signless_inf_zero`).
- [`RegularTree.lean`](Papers/arxiv_2510_15546/RegularTree.lean): Infinite `d`-regular tree `regularTreeGraph d` (`d ≥ 3`), non-amenability `not_isGraphAmenable_regularTreeGraph`, and Kesten adjacency norm `2√(d-1)` yielding `‖Δ₀(T_d)‖ = d + 2√(d-1) < 2d` (`rem:tree-counterexample`).
- [`EdgeIsospectrality.lean`](Papers/arxiv_2510_15546/EdgeIsospectrality.lean): Edge/vertex isospectrality `Δ₁ = T T^*`, `Δ₀ = T^* T`, `spec(Δ₁) \ {0} = spec(Δ₀) \ {0}`, and norm equality (`lem:iso-01`), unitary identification with `graphVertexLaplacian` on regular unweighted graphs, and `‖normHodgeBoundedOp‖ = d + 2√(d-1) < 2d` on `T_d` (`rem:tree-counterexample`, `rem:form-bounds-sharpness`).
- [`EdgeSharpness.lean`](Papers/arxiv_2510_15546/EdgeSharpness.lean): Sharpness characterization `sharpness_bipartite_tfae` and `deg_mem_spectrum_adjacency_and_amenable_of_zero_mem_signless` (`prop:sharpness-bipartite`), exact `‖normHodgeBoundedOp‖` values across all eight periodic lattices (`table_lattices_combined` for `tab:lattices-combined`), non-bipartite amenable witness `rewiredSquareLatticeGraph_sharpness_witness` (`8`), and unweighted `1`-complex `cor:transfer` theorems (`canonicalHodgeBlockFriedrichs_one_unit_norm_le`, `canonicalHodgeBlockFriedrichs_one_unit_exact_transfer`).
- [`EdgeLineBounds.lean`](Papers/arxiv_2510_15546/EdgeLineBounds.lean): Exact line-graph degree formula `lineGraph_degree_mk` (`eq:line-degree`), line-graph degrees across all eight lattices, and unweighted top-degree boundedness and essential self-adjointness (`prop_top_bounded_ESA`, `prop_top_bounded_ESA_of_degree_le` for `prop:top-bounded-ESA`).
- [`EdgeApplications.lean`](Papers/arxiv_2510_15546/EdgeApplications.lean): Rojo–Soto–Rojo / Das common-neighbor refinement (`laplacian_eigenvalue_le_sup_edge_neighbor_union`, `opNorm_normHodgeBoundedOp_one_le_edge_neighbor_union`) and triangular/FCC/Kagome common-neighbor witnesses (`rem:anderson-morley`), plus weighted extension under uniform weight comparability (`prop_weighted_extension`, `eq:nat-bound`).

## Formalization Scope & Notes

1. **Source correspondence**: Formalized from `0712_v26.tex` (the sole TeX source file in the source archive, whose `SOURCE_LICENSE.txt` records `arXiv:2510.15546` without a separate `vN` version tag).
2. **Floquet–Bloch symbols vs. direct `ℓ²` operator norms (Section 7, `app:bloch` and `tab:lattices-combined`)**: `LatticeBloch.lean` formalizes the closed-form Floquet–Bloch symbols and certifies their algebraic maxima (`8, 9, 12, 16, 16, 6, 8, 16`) over the Brillouin parameters without constructing the Floquet–Bloch direct-integral Fourier transform `ℓ²(E) ≃ ∫^⊕ ℂ^{N_1} dθ`. In `EdgeSharpness.lean`, `table_lattices_combined` proves the exact `ℓ²`-operator norms directly on `normHodgeBoundedOp` via `prop_sharpness_bipartite` (for the five bipartite amenable lattices: square, cubic, BCC, diamond, hypercubic `ℤ⁴`) and via the direct `ℓ²` Dirichlet energy bounds and Rayleigh/eigenfunction witnesses in `LatticeRayleigh.lean` and `KagomeEnergy.lean` (for triangular, FCC, and Kagome).
3. **Remark `rem:4-7-forms`**: See `## Formalization Notes` for the formalized counterexample (`stripComplex_domain_inter_counterexample`) and adjusted formulation (`hodgeBlockFriedrichs_eq_add_on_inter`).
