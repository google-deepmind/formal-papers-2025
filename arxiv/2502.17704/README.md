# Apex Representatives (`arXiv:2502.17704v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tamal K. Dey, Tao Hou, and Dmitriy Morozov, *Apex Representatives*
(`arXiv:2502.17704v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero custom axioms.

## Source & Attribution

- **Title**: *Apex Representatives*
- **Author(s)**: Tamal K. Dey, Tao Hou, Dmitriy Morozov
- **Copyright**: Copyright © 2025 Tamal Dey, Tao Hou, Dmitriy Morozov
- **Source**: https://arxiv.org/abs/2502.17704 (`arXiv:2502.17704v1`); arXiv cs.CG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all formal mathematical constructions, lemmas, algorithms, and theorems
from Sections 2–7 and Appendix A of `arXiv:2502.17704v1` over arbitrary field coefficients `F`
(with chain-complex and lifting constructions formulated over arbitrary unital rings `R` where
applicable), together with the prerequisite Nigmetov–Morozov lazy-reduction lemma and semi-simplicial
relative homology infrastructure, all proved under standard Lean axioms:

1. **Lazy Matrix Reduction (`LazyReduction.lean`)**: paired left-to-right column reduction
   `(R, V) = reduceMatrixPair D`, algebraic invariants `D * V = R` and upper unitriangularity of
   `V`, and the Nigmetov–Morozov lazy-reduction lemma and nested-pair corollary (`Lemma 1` of
   Nigmetov–Morozov 2024).
2. **Semi-Simplicial Homology & Triple Exactness (`SemiSimplicialHomology.lean`)**:
   semi-simplicial `Δ`-complexes, chain complexes, graded chain subcomplexes `ChainSubcomplex`,
   relative homology `H_p(A, B)`, and the connecting homomorphism / long exact sequence of a triple
   (`Hatcher 2002, p. 118`).
3. **Zigzag Δ-Complexes & Prism Setup (`Setup.lean`)**: `ZigzagDeltaComplex` with non-degenerate
   presence intervals `min(σ) < max(σ)` (`rmk:generic-time-intervals`) and strict face nesting
   (`eq:face-nests`), sublevel/superlevel pairs (`eq:bdry-sub`, `eq:sup-sub`), the cellular prism
   complex `K̄` (`PrismCell`, `eq:prism`), interlevel subcomplexes `K̄_i^j`, horizontal/vertical
   lifting maps, slice chain isomorphism `C_•(K_t; R) ≅ C_•(K̄[t, t]; R)`, and deformation
   retractions for `K̄[2i, 2i+1]` and `K̄[2i-1, 2i]`.
4. **Cone Complex & Filtration Reduction (`ConeFiltration.lean`)**: reduced cone complex `(K̂, {ω})`,
   contracting-homotopy isomorphism `H_p(coneSubcomplex K R L) ≅ H_p(K, L; R)` (`eq:cone-filtration`),
   cone filtration orders `ConeFiltrationOrder`, boundary matrix `coneBoundaryMatrix`, and paired
   lazy reduction `(coneR, coneV)`.
5. **Lifting Algorithms (`Lifting.lean`)**: `liftCycleEasy` (`alg:lift-cycle`), face-centric
   `liftCycle` (`alg:lift-cycle-reinterpreted`), their exact equivalence `liftCycleEasy_eq_liftCycle`,
   prism cell-membership proofs, the general boundary formula `clm:lifted-boundary` (both signed over
   general rings and unsigned over characteristic `2`), and relative-cycle lifting for all four
   quadrants.
6. **Apex Characterization (`ApexCharacterization.lean`)**: incoming inclusion maps and apex
   predicates (`IsApexClass*`, `IsApexRep*`), closed- and open-endpoint obstructions
   (`clm:closed-endpoint`, `clm:open-endpoint`), and `thm:apex-representatives`.
7. **Four Intervals (`FourIntervals.lean`)**: structure (for arbitrary full-rank upper-triangular
   decompositions `R = DV`), lazy-reduction simplifications, and apex representative correctness for
   ordinary (`sec:ordinary`), relative (`sec:relative`), extended open-open (`sec:extended-oo`),
   and extended closed-closed (`sec:extended-cc`) pairs, along with
   `extended_oo_zero_pair_impossible` (proving that in reduced cone persistence `(K̂, {ω})`, no
   degree-`0` extended `(d, b)` pair `(σ, τ̂)` with `maxTime τ < minTime σ` exists, so
   `clm:extended-oo-correct` is non-vacuously realized exclusively in degrees `p = q + 1 ≥ 1`).
8. **Zigzag Extraction (`ZigzagExtraction.lean`)**: subdivided prism `SplitPrismCell` at
   `x = i + ε ∈ (i, i + 1)`, three-map homology extraction composite `H_{q+1}(K̄ I) → H_q(K_i)`,
   explicit horizontal slice representatives `zigzagSliceRight`/`zigzagSliceLeft`, and odd/even
   compatibility across the input zigzag (`Section 7`).
9. **Concrete Instantiations & Discrepancy Witnesses (`FiniteComplexes.lean`, `Examples.lean`,
   `ErrataExamples.lean`)**: explicit `ℚ` realizations of `fig:prism`, `fig:lifted-cycle`, and the
   single-vertex remark, plus `ℚ`-counterexamples for the four minor statement discrepancies
   documented in [Formalization Notes](#formalization-notes).

**Scope notes**: Asymptotic complexity statements in `arXiv:2502.17704v1` ($O(m^\omega)$ persistence
computation, $O(p \cdot m \log m)$ lifting, and $O(\log m + C)$ interval-tree querying), the
informal real-valued Morse-like Mayer–Vietoris pyramid diamond decomposition cited in Section 2
(`CdSM09`, `BEMP13`), and the persistence-diagram / barcode bijection for coned zigzag complexes
cited in Section 3 (`DH22`, `main.tex:554–555`) are descriptive remarks or external background;
all cellular, homological, and algorithmic correctness theorems of the paper (Sections 2–7 and
Appendix A) are formalized here, with four minor sign/direction discrepancies repaired as recorded
in [Formalization Notes](#formalization-notes).

## Module Inventory

### Supporting Shared Modules (`PaperLib/`)

- `PaperLib/AlgebraicTopology/PersistentHomology/LazyReduction.lean`: paired matrix reduction
  `(R, V) = reduceMatrixPair D` and the Nigmetov–Morozov lazy reduction lemma.
- `PaperLib/AlgebraicTopology/SimplicialSet/SemiSimplicialHomology.lean`: semi-simplicial
  chain complexes, `ChainSubcomplex`, relative homology, and triple exactness.

### Paper Modules (`Papers/arxiv_2502_17704/`)

- `Papers/arxiv_2502_17704/Setup.lean`: `ZigzagDeltaComplex`, prism complex, and slice/retraction
  homology isomorphisms.
- `Papers/arxiv_2502_17704/ConeFiltration.lean`: cone complex `(K̂, {ω})`, contracting-homotopy
  isomorphism, filtration ordering, and reduction bridge.
- `Papers/arxiv_2502_17704/Lifting.lean`: `liftCycleEasy`, `liftCycle`, equivalence, boundary
  formula, prism membership, and quadrant lifting.
- `Papers/arxiv_2502_17704/ApexCharacterization.lean`: apex predicates, endpoint obstructions, and
  `thm:apex-representatives`.
- `Papers/arxiv_2502_17704/FourIntervals.lean`: four persistence quadrants (`Section 6`) and
  `extended_oo_zero_pair_impossible`.
- `Papers/arxiv_2502_17704/ZigzagExtraction.lean`: subdivided prism, three-map extraction, explicit
  slice formulas, and zigzag compatibility (`Section 7`).
- `Papers/arxiv_2502_17704/FiniteComplexes.lean`: finite `1`- and `2`-dimensional zigzag builders and
  computable rational reduction certificate.
- `Papers/arxiv_2502_17704/Examples.lean`: concrete `ℚ` witnesses (`fig:prism`, `fig:lifted-cycle`,
  single-vertex remark).
- `Papers/arxiv_2502_17704/ErrataExamples.lean`: concrete `ℚ` counterexamples for source statement
  discrepancies.

## Formalization Notes

The formalization of Tamal K. Dey, Tao Hou, and Dmitriy Morozov, *Apex Representatives*
(`arXiv:2502.17704v1`), identified four minor sign/direction discrepancies in the compiled preprint
relative to its own arbitrary-field definitions and proofs. Each discrepancy is reconciled in the
Lean statements and witnessed over `ℚ` by a compiling counterexample in
[`Papers/arxiv_2502_17704/ErrataExamples.lean`](Papers/arxiv_2502_17704/ErrataExamples.lean) (or
directly in
[`Papers/arxiv_2502_17704/ApexCharacterization.lean`](Papers/arxiv_2502_17704/ApexCharacterization.lean)).

1. **Boundary sign in `clm:lifted-boundary` (`main.tex:646, 1444`, Section 4 & Appendix A)**
   - **Preprint statement**: Given input $p$-cycle $z$, direction $(s, f)$, and initial
     $(p-1)$-chain $w_{\mathrm{init}}$, the preprint states
     $\partial \overline{z} = w_{\mathrm{init}} \times s + w_{\mathrm{final}} \times f$ with
     $w_{\mathrm{final}} = w_{\mathrm{init}} + \partial z_b^d$ (matching characteristic $2$,
     whereas Section 2 explicitly works over arbitrary field coefficients).
   - **Discrepancy & repair**: With the standard oriented cellular boundary
     $\partial(\sigma \times [i, j]) = \sigma \times j - \sigma \times i - (\partial \sigma) \times [i, j]$,
     telescoping along the lift direction yields
     $\partial \overline{z} = w_{\mathrm{final}} \times f - w_{\mathrm{init}} \times s$
     (proved over any ring `R` in `prismBoundary_liftCycleEasy_of_le`,
     `prismBoundary_liftCycleEasy_of_lt`, and
     `prismBoundary_liftCycle_eq_prismBoundary_liftCycleEasy`, and specialized back to `+` over
     `[CharP R 2]` in `prismBoundary_liftCycleEasy_charTwo`).
   - **Counterexample (`ErrataExamples.lean`)**: `lifted_boundary_sign_counterexample` constructs
     `pz = liftCycle K ℚ 0 0 1 3 (fun _ ↦ 1) v` on the single-vertex complex `v : [1, 3]` over `ℚ`
     and proves `prismBoundary K ℚ 0 pz (v × 1) = -1`, whereas the `+`-signed expression evaluates to
     `+1`.

2. **Initial boundary sign in Appendix A `alg:lift-cycle` (`main.tex:1360` vs. Section 4 `main.tex:603`)**
   - **Preprint statement**: Section 4 (`alg:lift-cycle-reinterpreted`, line 603) specifies
     $w_{\mathrm{init}} = -\partial z \cap K[s, s]$, while Appendix A (`alg:lift-cycle`, line 1360)
     writes $w_{\mathrm{init}} = \partial z \cap K[s, s]$.
   - **Discrepancy & repair**: Since $w_{\mathrm{final}} = w_{\mathrm{init}} + \partial z_s^f$,
     cancelling the boundary $\partial z$ across $[s, f]$ over a field of characteristic $\neq 2$
     requires $w_{\mathrm{init}} = -\partial z \cap K[s, s]$. Using $+\partial z \cap K[s, s]$ gives
     $w_{\mathrm{final}} = 2\,\partial z$, leaving a nonzero boundary at time $f$ outside the relative
     subcomplex.
   - **Counterexample (`ErrataExamples.lean`)**: `alg_lift_cycle_wInit_sign_counterexample` constructs
     a 1-edge complex `liftSignComplex` (`u:[1,9] → v:[3,9]`, `e:[5,7]`) over `ℚ` with relative
     1-cycle `z = e` in `K(3, 5]` and `(s, f) = (3, 5)`, proving that `wInit = +∂z` fails
     `IsRelCycle` in `K̄(3, 5]` while `wInit = -∂z` succeeds.

3. **Inclusion sign in Section 6.4 lazy-reduction claim (`main.tex:1223`)**
   - **Preprint statement**: In the extended closed-closed quadrant (`sec:extended-cc`), `main.tex:1169`
     (`clm:extended-cc-structure`) and `main.tex:1266` (proof of `clm:extended-cc-correct`) give
     $\tau \in (w_{\mathrm{init}} + \partial z)$ with $w_{\mathrm{init}} = -R[\hat{\tau}]$ and
     $z = V[\hat{\tau}] \cap K$, whereas the lazy-reduction claim at `main.tex:1223` writes
     $\tau \in (w_{\mathrm{init}} - \partial z)$.
   - **Discrepancy & repair**: Subtracting $\partial z$ is a sign typo; over characteristic $\neq 2$,
     $w_{\mathrm{init}} - \partial z$ can vanish on $\tau$ when $w_{\mathrm{init}}$ and $\partial z$
     share the same coefficient on $\tau$. The formalization uses the true `+` sign
     `(wLazy + ∂zLazy) τ ≠ 0` in `extended_cc_lazy_structure` (`FourIntervals.lean`).
   - **Counterexample (`ErrataExamples.lean`)**: `extended_cc_lazy_sign_counterexample` exhibits an
     8-cell 2-dimensional zigzag `Δ`-complex `extCCErratumComplex` over `ℚ` in which
     `wLazy τ = -1/2` and `(∂zLazy) τ = -1/2`, so `(wLazy - ∂zLazy) τ = 0` while
     `(wLazy + ∂zLazy) τ = -1`.

4. **Section 2 open-open summary table inclusion direction (`main.tex:411–415`) and `clm:open-endpoint` part 3 notation (`main.tex:776–778`)**
   - **Preprint statement**: The fourth row of the Section 2 summary table (`main.tex:411–415`)
     writes $[z] \notin \mathrm{im}(\mathrm{H}(\mathbb{X}(b + \varepsilon, d)) \to \mathrm{H}(\mathbb{X}(b, d)))$
     and $[z] \notin \mathrm{im}(\mathrm{H}(\mathbb{X}(b, d - \varepsilon)) \to \mathrm{H}(\mathbb{X}(b, d)))$.
     In Section 5, `clm:open-endpoint` part 3 (`main.tex:776–778`) writes the true direction
     $\overline{K}(b - 1, d) \to \overline{K}(b, d)$ and $\overline{K}(b, d + 1) \to \overline{K}(b, d)$,
     though omitting class brackets around $\overline{z}$.
   - **Discrepancy & repair**: Because shrinking an open endpoint enlarges the relative boundary
     subcomplex in $(\overline{K}, \overline{K}_{-1}^b \cup \overline{K}_d^{n+1})$, only the
     inclusions $\overline{K}(b - 1, d) \to \overline{K}(b, d)$ and
     $\overline{K}(b, d + 1) \to \overline{K}(b, d)$ exist as pair inclusions. The formalization
     uses these incoming maps on the homology class `[pz]` in `IsApexClassOO`, `IsApexRepOO`,
     `open_endpoint_OO`, and `apex_representatives_OO` (`ApexCharacterization.lean`), together with
     `b < d` so `H_*(K̄(b, d))` does not collapse trivially.
   - **Counterexample (`ErrataExamples.lean`)**: `open_open_table_direction_counterexample` proves
     on `singleVertexComplex` (`v : [1, 3]`, `(b, d) = (1, 3)`) that the relative subcomplexes of
     `K̄(b + 1, d)` and `K̄(b, d - 1)` do not lie inside that of `K̄(b, d)`, while `pz = v × [1, 3]`
     is a genuine apex representative in `H₁(K̄(1, 3))`.
