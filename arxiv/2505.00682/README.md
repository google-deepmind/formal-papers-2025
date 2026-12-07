# Comma 2-comonad I: Eilenberg-Moore 2-category of colax coalgebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Igor Baković, *"Comma 2-comonad I: Eilenberg-Moore 2-category of colax coalgebras"* (`arXiv:2505.00682v1`).

## Formalization Notes

Source: Igor Baković, *"Comma 2-comonad I: Eilenberg-Moore 2-category of colax coalgebras"*, `arXiv:2505.00682v1` (`arXiv:2505.00682v1`, dated 2025-05-01, compiled source `TACCO2.tex`).

The notes below record four statement discrepancies found in the compiled source text under the paper's standing assumptions, together with compiling counterexamples and sharp amended statements in Lean 4.

### 1. Co-Kleisli lifting square for $K$ (`Proposition \ref{KKleisliliftingprop}`)

- **Compiled location**: Section 2, `TACCO2.tex`, lines 1730–1737.
- **Note**: In Theorem `\ref{Kleisliadjunction}` (lines 1463–1477), $F_C : \mathscr{X} \to \mathscr{X}_C$ is the identity-on-objects functor (`Cokleisli.Adjunction.toCokleisli`), whereas $U_C : \mathscr{X}_C \to \mathscr{X}$ acts as $C$ on objects (`Cokleisli.Adjunction.fromCokleisli`). Diagram `\label{KKleislilifting}` displays the commuting square $U_Q \circ \widetilde{K} = K \circ U_C$ for the co-Kleisli functor $\widetilde{K} : \mathscr{X}_C \to \mathscr{A}_Q$ defined in `\label{KKlifting}` (which acts as $K$ on objects; line 1738 also prints superscripts $\mathscr{X}^C \to \mathscr{A}^Q$ while the diagram and proof work on $\mathscr{X}_C \to \mathscr{A}_Q$). On an object $X$, $(U_Q \circ \widetilde{K})(X) = Q(K(X))$ whereas $(K \circ U_C)(X) = K(C(X))$, which need not even be isomorphic.
- **Counterexample**: In `Papers/arxiv_2505_00682/SplitCoalgebrasAndEMLift.lean`, `exists_colaxCoalgebra_not_kleisliLiftK_fromCokleisli` and `exists_colaxCoalgebra_kleisliLiftK_fromCokleisli_ne` realize the finite-set adjunction $K = (-)+(-) \dashv (-)\times(-) = G$ on finite sets (`SmallFin`) as a split colax $\mathscr{D}$-coalgebra (`colaxCoalgebraOfAdjunction`). At $X = 1$, $Q(K(1))$ has cardinality $2 \cdot (2 \cdot 2) = 8$ while $K(C(1))$ has cardinality $2$, giving a counterexample to $U_Q \circ \widetilde{K} \cong K \circ U_C$ (and hence strict equality).
- **Formalization**: The functor $\widetilde{K}$ commutes strictly with the identity-on-objects co-Kleisli functors $F_C$ and $F_Q$: `ColaxCoalgebra.kleisliLiftK_toCokleisli` proves $F_C \ggg \widetilde{K} = K \ggg F_Q$ in `Papers/arxiv_2505_00682/CommaCubesAndKleisli.lean`.

### 2. Co-Kleisli lifting square for $H$ (`Proposition \ref{HKleisliliftingprop}`)

- **Compiled location**: Section 2, `TACCO2.tex`, lines 1773–1780.
- **Note**: Symmetrically, diagram `\label{Hlifting}` displays $U_C \circ \widetilde{H} = H \circ U_Q$ for the co-Kleisli functor $\widetilde{H} : \mathscr{A}_Q \to \mathscr{X}_C$ defined in `\label{Hliftingdef}` (which acts as $H$ on objects). On an object $A$, $(U_C \circ \widetilde{H})(A) = C(H(A))$ whereas $(H \circ U_Q)(A) = H(Q(A))$, which need not be isomorphic.
- **Counterexample**: In `Papers/arxiv_2505_00682/SplitCoalgebrasAndEMLift.lean`, `exists_colaxCoalgebra_not_kleisliLiftH_fromCokleisli` and `exists_colaxCoalgebra_kleisliLiftH_fromCokleisli_ne` use the same split colax $\mathscr{D}$-coalgebra from `SmallFin`. At $A = 1$, $C(H(1))$ has cardinality $1$ while $H(Q(1))$ has cardinality $4$, giving a counterexample to $U_C \circ \widetilde{H} \cong H \circ U_Q$.
- **Formalization**: `ColaxCoalgebra.kleisliLiftH_toCokleisli` in `Papers/arxiv_2505_00682/CommaCubesAndKleisli.lean` proves strict commutation with $F_Q$ and $F_C$: $F_Q \ggg \widetilde{H} = H \ggg F_C$.

### 3. Strictly normal colax $\mathscr{D}$-coalgebras and Frobenius / ambidextrous adjunctions (`Examples \ref{Morita}` and `\ref{Morita2}`)

- **Compiled location**: Section 3, `TACCO2.tex`, lines 2258–2267.
- **Note**: In a strictly normal colax $\mathscr{D}$-coalgebra, the derived equations (`\label{normalcoh}`–`\label{normalthetaA010}`) yield an adjunction $K \dashv G$ (`StrictNormalData.leftAdj`), an isomorphism $\omega : G \cong H$ with inverse $\chi$ (`StrictNormalData.funIso`), and invertibility of the counit $\varepsilon : KG \cong I_{\mathscr{A}}$ (`StrictNormalData.counit_isIso`, with inverse $K(\chi) \circ \theta^{010}$). Thus a functor $G : \mathscr{A} \to \mathscr{X}$ admits a strictly normal colax $\mathscr{D}$-coalgebra structure if and only if $G$ is a fully faithful right adjoint (`strictnormalcolaxcoalgebra_iff_fullyFaithfulRightAdj`). Taking $G = H$ and $\omega = \chi = 1_G$ (or mutually inverse $\omega, \chi$) does not make $G \dashv K$ (or $H \dashv K$), and conversely a Frobenius functor $G \dashv K \dashv G$ need not be faithful and therefore need not admit a strictly normal colax $\mathscr{D}$-coalgebra structure.
- **Counterexamples**: In `Papers/arxiv_2505_00682/StrictNormalCoalgebras.lean`:
  - `moritaCounterexample_not_leftAdj`: the terminal-object inclusion $G : \mathbf{1} \to \mathbf{2}$ ($\star \mapsto \mathrm{true}$) carries a strictly normal colax $\mathscr{D}$-coalgebra structure with $H = G$ and $\omega = \chi = 1_G$, yet `IsEmpty (G ⊣ K)` because $\mathrm{Hom}_{\mathbf{2}}(\mathrm{true}, \mathrm{false})$ is empty.
  - `frobeniusCounterexample_no_strictlyNormal`: for the two-object category `ZeroTwo` with a zero object and $\mathrm{End}(\mathrm{one}) = \mathrm{Bool}$ under conjunction, the terminal functor $G : \mathrm{ZeroTwo} \to \mathbf{1}$ is a genuine Frobenius functor ($K \dashv G$ and $G \dashv K$), yet admits no strictly normal colax $\mathscr{D}$-coalgebra structure because $G$ is not faithful.
- **Formalization**: Assuming in addition that the unit $\varrho : I_{\mathscr{X}} \Rightarrow GK$ is invertible (`IsIso d.ϱ`), $K \dashv G$ upgrades to an equivalence and hence yields both an ambidextrous adjunction $H \dashv K \dashv G$ (`StrictNormalData.ambiadjunction_of_isIso_unit`) and a Frobenius functor $G \dashv K \dashv G$ (`StrictNormalData.frobenius_of_isIso_unit`).

### 4. Adjoint string, modification $\Phi$, and Frobenius 2-monad structure for $\mathrm{Ar}$ (`\label{adjointstring}`, `Theorem \ref{Frobenius2monad}`)

- **Compiled location**: Section 3, `TACCO2.tex`, lines 2290–2323.
- **Note**: The fibered 2-functor $\mathrm{Ar}(\mathscr{X}, \mathscr{Y}) = (\mathscr{X}, \mathscr{X} + \mathscr{Y})$ on $\mathscr{Cat} \times \mathscr{Cat}$, where $+$ is the coproduct (disjoint union) in $\mathscr{Cat}$, with unit $N_{(\mathscr{X}, \mathscr{Y})} = (I_{\mathscr{X}}, \iota_{\mathscr{Y}})$ and multiplication $M_{(\mathscr{X}, \mathscr{Y})} = (I_{\mathscr{X}}, \nabla_{\mathscr{X}} + I_{\mathscr{Y}})$, does form a strict fibered 2-monad over $\mathrm{Pr}_1$ whose strict algebras correspond bijectively to functors (`arTwoMonad`, `arAlgebraEquivCatColaxSq`). However, in $\mathrm{Ar}^2(\mathscr{X}, \mathscr{Y}) = (\mathscr{X}, \mathscr{X} + (\mathscr{X} + \mathscr{Y}))$, the two inclusions $\mathrm{Ar}(N_{(\mathscr{X}, \mathscr{Y})})$ and $N_{\mathrm{Ar}(\mathscr{X}, \mathscr{Y})}$ send the $\mathscr{X}$-summand into two distinct disjoint copies of $\mathscr{X}$ with no morphisms between them. Consequently, whenever $\mathscr{X}$ is nonempty:
  1. no 2-cell (natural transformation) $\Phi_{(\mathscr{X}, \mathscr{Y})} : \mathrm{Ar}(N_{(\mathscr{X}, \mathscr{Y})}) \Rightarrow N_{\mathrm{Ar}(\mathscr{X}, \mathscr{Y})}$ exists (nor in the reverse direction),
  2. no adjunction $\mathrm{Ar}(N_{(\mathscr{X}, \mathscr{Y})}) \dashv M_{(\mathscr{X}, \mathscr{Y})}$ exists on the second factor, and
  3. no adjunction $M_{(\mathscr{X}, \mathscr{Y})} \dashv N_{\mathrm{Ar}(\mathscr{X}, \mathscr{Y})}$ exists on the second factor.
  (The map swapping the two copies of $\mathscr{X}$ is a 1-cell automorphism of $\mathrm{Ar}^2$, not a 2-cell between $\mathrm{Ar}(N)$ and $N_{\mathrm{Ar}}$.)
- **Counterexample and sharp characterizations**: In `Papers/arxiv_2505_00682/FiberedArrowTwoMonad.lean`, `frobenius2monad_counterexample` refutes all three claims simultaneously at $(\mathbf{1}, \mathbf{1}) \in \mathscr{Cat} \times \mathscr{Cat}$, and `arMapUnit_hom_unitAr_iff`, `unitAr_hom_arMapUnit_iff`, `arMapUnit_leftAdj_iff`, and `arMul_leftAdj_unitAr_iff` prove that each of the four structures exists at $(\mathscr{X}, \mathscr{Y})$ if and only if `IsEmpty X`.
- **Sharp positive structure**: Globally on $\mathscr{Cat} \times \mathscr{Cat}$, `arSwap` constructs the involutive 2-natural automorphism $\sigma : \mathrm{Ar}^2 \Rightarrow \mathrm{Ar}^2$ exchanging the two copies of $\mathscr{X}$, satisfying `arSwap_involutive` ($\sigma \circ \sigma = 1$), `arMapUnit_comp_arSwap` ($\mathrm{Ar}(N) \ggg \sigma = N_{\mathrm{Ar}}$), `unitAr_comp_arSwap` ($N_{\mathrm{Ar}} \ggg \sigma = \mathrm{Ar}(N)$), and `arSwap_comp_arMul` ($\sigma \ggg M = M$).

## Source & Attribution

- **Title**: *Comma 2-comonad I: Eilenberg-Moore 2-category of colax coalgebras*
- **Author(s)**: Igor Baković
- **Copyright**: Copyright © 2025 Igor Baković (`\copyrightyear{2025}` in `TACCO2.tex`)
- **Source**: https://arxiv.org/abs/2505.00682 (`arXiv:2505.00682v1`, `arXiv:2505.00682v1`, dated 2025-05-01); arXiv math.CT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

All compiled mathematical definitions, constructions, propositions, theorems, remarks, and examples in Sections 2–3 of `TACCO2.tex` are formalized in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms. Four statements in the source preprint do not hold verbatim as printed; each is documented in `## Formalization Notes` together with a compiling counterexample and a sharp amended theorem. Section 1 (Introduction) and Section 4 (Conclusion and future directions) contain historical context and forward-looking remarks rather than formal theorems.

All declarations live in `namespace Papers.arxiv_2505_00682` and are built on Mathlib's canonical category-theoretic carriers (`Cat`, `Comma`, `Bicategory`, `Bicategory.Strict`, `StrictPseudofunctor`, `Comonad`, `Comonad.Coalgebra`, `Cokleisli`, `Adjunction`, `Bicategory.Prod`, `CategoryTheory.Sum`, and `Monad`).

## Module Map

Entry point: `Papers/arxiv_2505_00682.lean` (`Papers.arxiv_2505_00682`).

| Module | Source Scope (`TACCO2.tex`) | Main Content |
|:--- |:--- |:--- |
| `CatColaxSq.lean` | Sec. 2 (lines 229–416) | Strict 2-category $\mathscr{Cat}^2_c$ of functors and colax squares, strict 2-adjunction $I \dashv D$ (`Rightcomma`), and strict comma 2-comonad $(\mathscr{D}, \bm{\delta}, \bm{\xi})$ (`comma2comonad`). |
| `ColaxCoalgebra.lean` | Sec. 2 (lines 419–567) | Eilenberg-Moore strict 2-category of colax $\mathscr{D}$-coalgebras (`colaxDcoalgebra`), colax morphisms (`colaxDcoalgebramor`), and transformations (`colaxDcoalgebratrans`), plus cofree colax coalgebras and their universal property. |
| `CoalgebraComponents.lean` | Sec. 2 (lines 570–1598) | Eilenberg-Moore and co-Kleisli adjunctions of a comonad (`EM`, `EMadjunction`, `Kleisli`, `Kleisliadjunction`), extraction of $(C, K, H, Q)$, $(\eta, \chi, \omega, \varepsilon, \zeta^1, \zeta^0)$, and $\theta^{ijk}$, all 36 coherence/unit/coassociativity equations, and the eight induced comonad/coalgebra/morphism structures. |
| `CommaCubesAndKleisli.lean` | Sec. 2 (lines 1601–1808) | 3×3 comma-category cube grids and outer commutativity (`Xprop`, `Aprop`), and co-Kleisli liftings $\widetilde{K} : \mathscr{X}_C \to \mathscr{A}_Q$ and $\widetilde{H} : \mathscr{A}_Q \to \mathscr{X}_C$ commuting with `toCokleisli` (`KKleisliliftingprop`, `HKleisliliftingprop`). |
| `SplitCoalgebrasAndEMLift.lean` | Sec. 2 (lines 1811–1992) | Split colax coalgebras (`splitcolagebra`), vertical edge and three-layer factorizations (`splitrhofactor`, `3x3`), generalized distributive laws and Street's bijection (`gendist`), induced distributive law (`kappadist`), explicit Eilenberg-Moore lifting (`EMKlifing`), adjunction realizations (`colaxCoalgebraOfAdjunction`), and finite-set counterexamples for `KKleisliliftingprop` and `HKleisliliftingprop`. |
| `AdjointSquares.lean` | Sec. 2 (lines 1993–2065) | Gray's adjoint squares and mate equivalences, the fully faithful co-Kleisli to Eilenberg-Moore comparison functor $J_C$, and the two adjoint squares over $I_{\mathscr{X}}$ (`EMKadjointsquare`) and $C$ (`EMKadjointsquareC`). |
| `StrictNormalCoalgebras.lean` | Sec. 3 (lines 2066–2267) | Strictly normal colax $\mathscr{D}$-coalgebras, reduced prism data and equivalence with fully faithful right adjoints (`strictnormalcolaxcoalgebra`), and counterexamples plus adjusted formulations for Examples `Morita` and `Morita2`. |
| `FiberedArrowTwoMonad.lean` | Sec. 3 (lines 2269–2323) | Strict fibered 2-monad $(\mathrm{Ar}, M, N)$ on $\mathscr{Cat} \times \mathscr{Cat}$ over $\mathrm{Pr}_1$ (`Arr2fibered`, `MN`), bijection between strict $\mathrm{Ar}$-algebras and functors, involutive 2-natural swap automorphism on $\mathrm{Ar}^2$, and disjoint-sum obstructions plus sharp `IsEmpty` characterizations for `adjointstring`, `Phi`, and `Frobenius2monad`. |
