# Analyzing Value Functions of States in Parametric Markov Chains (`arXiv:2504.17020`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Kasper Engelen, Guillermo A. Pérez, and Shrisha Rao,
*Analyzing Value Functions of States in Parametric Markov Chains* (`arXiv:2504.17020v2`,
DOI `10.1007/978-3-031-75775-4_7`).

All definitions, proofs, counterexamples, and repairs live in `namespace Papers.arxiv_2504_17020`,
are exported by [Papers/arxiv_2504_17020.lean](Papers/arxiv_2504_17020/), and are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s. Three source-level edge cases (the literal cyclic unweighted form of Theorem 10,
graph-preserving domain widening in Remark 1 for non-simple pMCs, and the `{-1, 0, 1}` constant
alphabet in Theorem 2) are accompanied by compiling counterexamples and sharp repairs in
[## Formalization Notes](#formalization-notes), with all downstream results proved in full.

## Source & Attribution

- **Title**: *Analyzing Value Functions of States in Parametric Markov Chains*
- **Author(s)**: Kasper Engelen, Guillermo A. Pérez, Shrisha Rao
- **Copyright**: Copyright © 2025 Kasper Engelen, Guillermo A. Pérez, Shrisha Rao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.17020 (`arXiv:2504.17020v2`); DOI: https://doi.org/10.1007/978-3-031-75775-4_7
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

- **Mathlib**: multivariate polynomials (`MvPolynomial`, `MvPolynomial.pderiv`,
  `MvPolynomial.homogeneousComponent`), fraction fields (`FractionRing`), linear algebra
  (`Matrix.det`, `Matrix.adjugate`, `Matrix.mulVec`), real analysis (`HasDerivAt`, mean value
  theorem), and finitary combinatorics.
- **TauCeti**: `TauCeti.RingTheory.Derivation.Localization` (`Derivation.extendOfIsLocalization`)
  extending polynomial partial derivatives to `RatFun m = FractionRing (MvPolynomial (Fin m) ℚ)`.
- **CslibFrontier**:
  - `CslibFrontier.Computability.Circuit.Arithmetic.VP` (`Cslib.Circuits.Circuit`, `Program`,
    `arithSignature`, `Circuit.polynomial`)
  - `CslibFrontier.Computability.Circuit.Depth` (`Cslib.Circuits.Circuit.depth`,
    `Program.wireDepths`)
  - `CslibFrontier.Computability.Circuit.Bird` (`Cslib.Circuits.Bird.spec_eq_det`)
  - `CslibFrontier.Computability.Complexity.Reduction` (`Cslib.Complexity.PolyTimeReducible`)
  - `CslibFrontier.Computability.Machines.Turing.MultiTape.{Complexity.PolyTime,Encodings}`
    (`Turing.MultiTapeTM.ComputableInPolyTime`, `encPair`, `encList`, `encNat`, `encRat`,
    `encBool`)
  - `CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel`
  - `CslibFrontier.Probability.MarkovChain.Basic` (`Cslib.Probability.MarkovChain`)

## Modules

| Module | Summary |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2504_17020/Defs.lean) | `ParametricMC`, `IsGraphPreserving`, `IsSimple`, `IsWellFormed`, `toMarkovChain`, reachability linear system (`reachMatrix`, `valueFunction`, `valuePartialDeriv`, `HasDerivAt`), `IsMonotoneInc`, `NeverWorse`, `NWREquiv`, polynomial/pMC representation sizes. |
| [CircuitBuilder.lean](Papers/arxiv_2504_17020/CircuitBuilder.lean) | Depth-tracking circuit builders (`DepthProg`, `SignProg`), homogenization DAGs, and shared arithmetic circuit infrastructure. |
| [DepthReduction.lean](Papers/arxiv_2504_17020/DepthReduction.lean) | Valiant–Skyum–Berkowitz–Rackoff homogenization and depth reduction (`thm_depth_redux`, `vsbr_depth_reduction_with_consts`). |
| [RationalCircuits.lean](Papers/arxiv_2504_17020/RationalCircuits.lean) | Rational circuits over `ℚ(x₁, …, xₘ)`, Strassen division elimination (`thm_no_div`), and `{-1, 0, 1}` constant-alphabet impossibility (`signCirc_cannot_compute_half`). |
| [SignCircuits.lean](Papers/arxiv_2504_17020/SignCircuits.lean) | Row-denominator clearing (`intReachMatrix`, `rowDenProd`), Bird determinant compilation (`Cslib.Circuits.Bird.spec_eq_det`), balanced binary constant expansion, and shallow `SignConst` determinant circuits. |
| [PartialDerivatives.lean](Papers/arxiv_2504_17020/PartialDerivatives.lean) | Formal rational partial derivatives (`ratPDeriv`), Huffman depth-optimal reverse-mode differentiation, and Baur–Strassen / Morgenstern gradient circuits (`thm_part_der_rat`, `thm_part_der_poly`, `thm_part_der_sign`). |
| [ABP.lean](Papers/arxiv_2504_17020/ABP.lean) | Layered algebraic branching programs (`ABP`) and Ben-Or–Cleve circuit-to-ABP conversion (`thm_ben_or_cleve`, `thm_ben_or_cleve_sign`). |
| [ValueCircuits.lean](Papers/arxiv_2504_17020/ValueCircuits.lean) | Polynomial-size shallow `SignConst` circuits for value functions (`thm_circuit_val`), value functions with gradients (`thm_part_der_val`), and quasi-polynomial width-4 ABPs for partial derivatives (`thm_pmc2pds`). |
| [Reductions.lean](Papers/arxiv_2504_17020/Reductions.lean) | Multi-tape Turing-machine polynomial-time many-one reductions (`PolyTimeReducible`): NWR to monotonicity (`thm_nwr2mon`, `thm_nwr2mon_wellFormed`, `thm_nwr2mon_pmc`) and conditional monotonicity to NWR (`thm_conditional`, `thm_conditional_pmc`, `thm_conditional_posDen_pmc`, `CondMonInput`). |
| [Chonev.lean](Papers/arxiv_2504_17020/Chonev.lean) | Chonev's trick rewriting polynomials as scaled convex combinations of products of `x_i` and `1 - x_i` with bitsize bounds (`chonev_trick`). |
| [AcyclicBuilder.lean](Papers/arxiv_2504_17020/AcyclicBuilder.lean) | Incremental acyclic simple pMC builder (`AcyclicPMC`) maintaining `IsSimple`, `IsWellFormed`, `valueDen = 1`, exact polynomial values, and representation-size bounds. |
| [ABPToPMC.lean](Papers/arxiv_2504_17020/ABPToPMC.lean) | Layer-by-layer inductive ABP-to-acyclic-pMC construction (`lem_ind_constr`) with explicit state-count and polynomial bitsize bounds. |
| [QuasiPolyPMC.lean](Papers/arxiv_2504_17020/QuasiPolyPMC.lean) | Theorem 10 counterexample (`thm_quasi_literal_false`, `thm_quasi_cex_witness`), sharp positive-denominator repair (`thm_quasi_repaired`), literal acyclic theorem (`thm_quasi_acyclic`), and quasi-polynomial monotonicity-to-NWR reduction (`quasi_poly_mon_to_nwr`). |
| [EquivalenceClasses.lean](Papers/arxiv_2504_17020/EquivalenceClasses.lean) | Trivially parametric MCs (`IsTriviallyParametric`, `toTriviallyParametric`, `triv_nwr_imp_nwr`), extremal contraction (`IsContracted`), computable Algorithm 1 (`algoEqExits`, `domClass`), soundness (`domClass_nwrEquiv`), and partition (`algoEqExits_partition`). |
| [Collapse.lean](Papers/arxiv_2504_17020/Collapse.lean) | Unique-exit theorem (`triv_unique_exit`), Algorithm 1 completeness on trivially parametric MCs (`algoEq_complete_triviallyParametric`), quotient pMC (`collapsePMC`, `collapsePMC_valueFunction`), and Remark 1 (`remark1_monotone_imp`, `remark1_monotone_of_gp_eq`, `remark1_gp_widening_counterexample`). |
| [Examples.lean](Papers/arxiv_2504_17020/Examples.lean) | Example 1 (`figJustMonoPMC`, `example1_just_mono`, `figNWRUsingMonoPMC`, `example1_nwr_using_mono`) and joint non-vacuity witnesses (`trivChainWitnessPMC_nonvacuity`, `figJustMonoPMC_quasi_witness`). |

## Claim-by-Claim Fidelity Table

Section 6 (`main.tex:650–924`) reports empirical Storm benchmarks with no formal mathematical
claims; the `\iffalse ... \fi` block (`main.tex:597–643`) is uncompiled. Every compiled
theorem, lemma, example, algorithm property, and remark in `main.tex` (`arXiv:2504.17020v2`)
is accounted for below.

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Theorem 1 (`thm:depth-redux`, `main.tex:197–203`) | `Papers.arxiv_2504_17020.thm_depth_redux` | Source takes an arithmetic circuit `C` over `ℚ[x]` with `d = deg(⟦C⟧)`. Lean takes `{m : ℕ}` and `(c : Circuit (arithSignature ℚ) m 1)` with no extra binders. | Source claims an equivalent circuit `C'` of size `O((\lvert C\rvert d²)³)` and depth `O(log(\lvert C\rvert d) log(d))`. Lean proves `c'.polynomial 0 = c.polynomial 0`, `c'.size ≤ 15 * ((s + 1) * (9 * (d + 1)²))³ + 10`, and `c'.depth ≤ 16 * (Nat.clog 2 ((s + 1) * (d + 1) + 2) + 4) * (Nat.clog 2 (d + 2) + 1)`. | Canonical `Cslib.Circuits.Circuit`, `arithSignature ℚ`, `Circuit.polynomial`, `Circuit.depth`, and `MvPolynomial.totalDegree`. | Allows full `ℚ` constants (generalizing `{-1, 0, 1}`), guards `s = 0` and `d = 0` via `+ 1` / `+ 2` offsets in `Nat.clog 2`, non-vacuous on all circuits, proved unconditionally. | GENERALIZES |
| Theorem 2 (`thm:no-div`, `main.tex:220–224`) | `Papers.arxiv_2504_17020.thm_no_div`, `Papers.arxiv_2504_17020.signCirc_cannot_compute_half` | Source takes a rational circuit `C` over `ℚ(x)` computing a polynomial of degree `d`. Lean takes `{m : ℕ}`, `(c : Circuit (ratSignature ℚ) m 1)`, `(hwd : RatCircuitWellDefined c)` (no division by zero), `(f : MvPolynomial (Fin m) ℚ)`, and `ratCircuitVal c 0 = polyToRatFun m f`. | Source claims a polynomial circuit `C'` of size `(\lvert C\rvert d)^{O(1)}`. Lean proves `∃ c' : Circuit (arithSignature ℚ) m 1` with `c'.polynomial 0 = f` and `c'.size ≤ 900 * (c.size + d + 2) * (d + 1)²`; `signCirc_cannot_compute_half` proves no `{-1, 0, 1}`-constant circuit computes `1/2`. | Canonical `Cslib.Circuits.Circuit`, `FractionRing (MvPolynomial (Fin m) ℚ)`, `SchwartzZippel`, and `ratSignature ℚ` extending `arithSignature ℚ` with division. | Explicitly guards division by zero via `RatCircuitWellDefined`; documents why `ℚ` constants are necessary when eliminating divisions (Note 3). | SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes) |
| Theorem 3 (`thm:nwr2mon`, `main.tex:295–300`) | `Papers.arxiv_2504_17020.thm_nwr2mon`, `Papers.arxiv_2504_17020.thm_nwr2mon_wellFormed`, `Papers.arxiv_2504_17020.thm_nwr2mon_pmc` | Source states a poly-time many-one reduction from NWR to monotonicity on pMCs. `thm_nwr2mon` and `thm_nwr2mon_wellFormed` take zero extra hypotheses; `thm_nwr2mon_pmc` takes `(M : ParametricMC m n) (i j : Fin n)`. | Both `thm_nwr2mon` and `thm_nwr2mon_wellFormed` prove `Cslib.Complexity.PolyTimeReducible` via multi-tape Turing machines (`ComputableInPolyTime`); `thm_nwr2mon_pmc` proves the exact construction `M' = nwrToMonPMC M i j` with `M'.IsMonotoneInc 0 0 ↔ M.NeverWorse i j`, `g'_0 = x₀ g_j + (1 - x₀) g_i`, determinant preservation, and simplicity/well-formedness preservation. | Canonical `Cslib.Complexity.PolyTimeReducible`, `Turing.MultiTapeTM.ComputableInPolyTime`, `ParametricMC`, `NeverWorse`, `IsMonotoneInc`. | Exact 1:1 fidelity to the paper's `n+1`-state, `m+1`-parameter construction; tested on `figNWRUsingMonoPMC` in `Examples.lean`. | FAITHFUL |
| Example 1 (`fig:just_mono`, `fig:NWR_using_mono`, `main.tex:304–351`) | `Papers.arxiv_2504_17020.figJustMonoPMC_values`, `Papers.arxiv_2504_17020.example1_just_mono`, `Papers.arxiv_2504_17020.figNWRUsingMonoPMC_values`, `Papers.arxiv_2504_17020.example1_nwr_using_mono` | No hypotheses on `example1_just_mono` and `example1_nwr_using_mono`; value formulas assume `IsGraphPreserving v`. | Proves exact formulas `g_s = p² + r - rp`, `g_t = rp + r - r²` (`fig:just_mono`) with monotonicity in `r`/`p` and non-monotonicity in `p`/`r`, and `g_v = p - p² < 1 - p = g_u`, `v ⊴ u`, and `g_s = r(1-p)² + p(1-p)` increasing in `r` (`fig:NWR_using_mono`). | `ParametricMC`, `IsSimple`, `IsWellFormed`, `valueFunction`, `IsMonotoneInc`, `NeverWorse`. | Directly instantiates concrete 6-state and 5-state simple well-formed pMCs matching the TikZ figures edge-for-edge, serving also as non-vacuity witnesses. | FAITHFUL |
| Theorem 4 (`thm:conditional`, `main.tex:355–363`) | `Papers.arxiv_2504_17020.thm_conditional`, `Papers.arxiv_2504_17020.computableInPolyTime_condMap`, `Papers.arxiv_2504_17020.thm_conditional_pmc`, `Papers.arxiv_2504_17020.thm_conditional_posDen_pmc` | Source assumes simple pMCs `M, M'`, state `i`, variable `k`, `N > 0`, `β ∈ ℚ` with `∂g_i/∂x_k = β + N g'_1`. Lean packages the valid inputs in `@[ext] structure CondMonInput` (requiring well-formedness for unique value functions); `thm_conditional_posDen_pmc` generalizes to `D(v) * ∂g_i/∂x_k = β + N g'_0` with `D(v) > 0`. | `thm_conditional` proves `PolyTimeReducible encCondMonInput encNWR CondMonProblem NWRProblem` via `computableInPolyTime_condMap` (polynomial time in `(M', N, β)` alone); `thm_conditional_pmc` and `thm_conditional_posDen_pmc` prove the 4-branch structural reduction preserving `IsSimple` and `IsWellFormed`. | Canonical `Cslib.Complexity.PolyTimeReducible`, `Turing.MultiTapeTM.ComputableInPolyTime`, `@[ext] structure CondMonInput`, `ParametricMC`, `valuePartialDeriv`. | Handles all boundary cases (`β/N ≥ 0`, `β/N < -1`, `β/N = -1` checking `g'_0 = 1`, and `-1 < β/N < 0`); strictly guards `M` and `M'` well-formedness. | GENERALIZES |
| Theorem 5 (`thm:circuit-val`, `main.tex:396–398`) | `Papers.arxiv_2504_17020.thm_circuit_val` | Source takes any pMC `M` with `n` states and `d = max deg p_{ij}`. Lean takes `{m n : ℕ}` and `(M : ParametricMC m n)` with zero extra binders. | Proves `SignConst`-constant (`{-1, 0, 1}`) circuits `N i, D i` of size `≤ 10⁸ * \lvert M\rvert^{26}` and depth `≤ 50 * (⌈log₂ \lvert M\rvert⌉ + 1) * (⌈log₂(nd + 2)⌉ + 1)` computing `g_i = ⟦N i⟧ / ⟦D i⟧` both pointwise on all nonsingular valuations and formally in `ℚ(x)`. | Canonical `Cslib.Circuits.Circuit`, `Cslib.Circuits.Bird.spec_eq_det`, `arithSignature SignConst`, `ParametricMC.valueFunction`, `ParametricMC.rationalValueFunction`. | Recovers the strict `{-1, 0, 1}` alphabet of `main.tex:180`; guards nonsingularity `(M.evalReachMatrix v).det ≠ 0` and proves `evalReal (signCircPoly (D i) 0) v ≠ 0`. | FAITHFUL |
| Theorem 6 (`thm:part-der`, `main.tex:407–409`) | `Papers.arxiv_2504_17020.thm_part_der_rat`, `Papers.arxiv_2504_17020.thm_part_der_poly`, `Papers.arxiv_2504_17020.thm_part_der_sign` | Source takes a rational circuit `C` over `ℚ(x)` computing scalar `f`. Lean takes `{m : ℕ}`, `(c : Circuit (ratSignature ℚ) m 1)`, and `(hwd : RatCircuitWellDefined c)`; polynomial variants `thm_part_der_poly` and `thm_part_der_sign` require no side hypothesis. | `thm_part_der_rat` produces a well-defined `(m + 1)`-output rational circuit `c'` of size `≤ 11 * c.size + 3` and depth `≤ 6 * c.depth + 3` computing `(f, ∂₁f, …, ∂ₘf)` in `ℚ(x)`. | Canonical `Cslib.Circuits.Circuit`, `TauCeti.RingTheory.Derivation.Localization`, `ratPDeriv`, `MvPolynomial.pderiv`. | Formalizes both Baur–Strassen size preservation and Morgenstern's Huffman-tree depth preservation unconditionally. | FAITHFUL |
| Theorem 7 (`thm:part-der-val`, `main.tex:412–414`) | `Papers.arxiv_2504_17020.thm_part_der_val` | Source takes any pMC `M` with `n` states and `d = max deg p_{ij}`. Lean takes `{m n : ℕ}` and `(M : ParametricMC m n)` with zero extra binders. | Produces `(m + 1)`-output `SignConst` circuits `N i, D i` of size `≤ 2·10⁹ \lvert M\rvert^{26}` and depth `≤ 220 (⌈log₂ \lvert M\rvert⌉ + 1)(⌈log₂(nd + 2)⌉ + 1)` representing `(g_i, ∂g_i/∂x₁, …, ∂g_i/∂xₘ)` formally in `ℚ(x)`, analytically via `HasDerivAt`, and with strictly positive squared denominators at every nonsingular valuation. | Canonical `Cslib.Circuits.Circuit`, `arithSignature SignConst`, `HasDerivAt`, `ratPDeriv`, `ParametricMC.valuePartialDeriv`. | Connects formal algebraic derivatives (`ratPDeriv`) to real calculus derivatives (`HasDerivAt`) and uses `SignConst` constants throughout. | FAITHFUL |
| Theorem 8 (`thm:ben-or-cleve`, `main.tex:424–426`) | `Papers.arxiv_2504_17020.thm_ben_or_cleve`, `Papers.arxiv_2504_17020.thm_ben_or_cleve_sign` | Source takes an arithmetic circuit `C` over `ℚ[x]`. Lean takes `{m : ℕ}` and `(c : Circuit (arithSignature ℚ) m 1)` (or `SignConst` in `thm_ben_or_cleve_sign`) with zero extra binders. | Produces a single-source single-sink layered ABP `A : ABP m` with `A.eval = c.polynomial 0`, `A.width ≤ 4`, and `A.size ≤ 3 * 4^{c.depth} + 2` (plus unit-linear edge-label bounds in `thm_ben_or_cleve_sign`). | Canonical `Cslib.Circuits.Circuit`, `Circuit.depth`, and layered DAG `ABP` with affine edge weights (`deg ≤ 1`). | Proves Ben-Or–Cleve's `SL₃` commutator recursion verbatim with explicit constants `width ≤ 4` and `size ≤ 3 · 4^depth + 2`. | FAITHFUL |
| Theorem 9 (`thm:pmc2pds`, `main.tex:429–431`) | `Papers.arxiv_2504_17020.thm_pmc2pds` | Source takes any pMC `M` with `n` states and `d = max deg p_{ij}`. Lean takes `{m n : ℕ}` and `(M : ParametricMC m n)` with zero extra binders. | Produces width-4 ABPs `N i k, D i k : ABP m` of size `≤ \lvert M\rvert^{884 (⌈log₂(nd + 2)⌉ + 1)}` with unit-linear edge labels computing `∂g_i/∂x_k` formally, pointwise, and via `HasDerivAt`, with `0 < evalReal (D i k).eval v` at every nonsingular valuation. | `ParametricMC`, `ABP`, `HasDerivAt`, `ratPDeriv`, `ParametricMC.valuePartialDeriv`. | Explicit quasi-polynomial exponent and unit-linear edge-size bounds verified without hidden parameters. | FAITHFUL |
| Lemma 1 (`lem:chonev`, `main.tex:434–477`) | `Papers.arxiv_2504_17020.chonev_trick` | Source takes any polynomial `f ∈ ℚ[x]`. Lean takes `{m : ℕ}` and `(f : MvPolynomial (Fin m) ℚ)` with zero extra binders. | Produces `T, c, d, N, a, b, Q` with `d > 0`, `N > 0`, `a_i, b_i > 0`, `\lvert c\rvert/d + ∑ a_i/b_i ≤ 1`, `f = N(c/d + ∑ (a_i/b_i) Q_i)` where each `Q_i` is a product of `≤ deg(f)` factors from `{x_j, 1 - x_j}`, `T ≤ \lvert\mathrm{supp}(f)\rvert deg(f)`, and `Nat.log 2` of `N, \lvert c\rvert, d, a_i, b_i` bounded by `4 * polyRepSize f`. | `MvPolynomial`, `chonevProd`, `polyRepSize`, `maxCoeff`. | Matches every inequality and bitsize bound in Lemma 1 (`main.tex:435–442`), including `f = 0` and constant polynomials. | FAITHFUL |
| Lemma 2 (`lem:ind-constr`, `main.tex:480–564`) | `Papers.arxiv_2504_17020.lem_ind_constr` | Source takes an ABP `A` of width `w` with `s = max_e \lvert\mathrm{supp}(\ell(e))\rvert`. Lean takes `{m : ℕ}` and `(A : ABP m)` with zero extra binders. | Produces `N > 0`, `β ∈ ℚ`, and a simple well-formed acyclic pMC `M` (`valueDen = 1`) with `A.eval = β + N · g_0` (both formally and pointwise), `n ≤ (4sw + 2)\lvert V\rvert + m + 2`, and `bitLen N`, `bitLen \lvert\beta_{\mathrm{num}}\rvert`, `bitLen \beta_{\mathrm{den}}`, `polyRepSize (M.P i j)` all bounded by `20 (L + 1)((w + 1)²(s + 1)(R + 2) + 2)`. | `ABP`, `ParametricMC`, `AcyclicPMC`, `IsSimple`, `IsWellFormed`, `bitLen`, `polyRepSize`. | Handles arbitrary ABP dimensions including degenerate zero-layer and zero-edge ABPs; guarantees `IsSimple` via explicit variable-guard states. | FAITHFUL |
| Theorem 10 (`thm:quasi`, `main.tex:485–487`) & quasi-poly reduction (`main.tex:365`) | `Papers.arxiv_2504_17020.thm_quasi_literal_false`, `Papers.arxiv_2504_17020.thm_quasi_cex_witness`, `Papers.arxiv_2504_17020.thm_quasi_repaired`, `Papers.arxiv_2504_17020.thm_quasi_acyclic`, `Papers.arxiv_2504_17020.quasi_poly_mon_to_nwr` | Source takes any pMC `M`, state `i`, parameter `k`. `thm_quasi_repaired` takes `(M : ParametricMC m n) (i : Fin n) (k : Fin m)`; `thm_quasi_acyclic` adds `(hden1 : M.valueDen = 1)`; `quasi_poly_mon_to_nwr` takes `(hMs : M.IsSimple) (hMwf : M.IsWellFormed)`. | `thm_quasi_literal_false` disproves the literal unweighted cyclic claim on 4-state `quasiCexPMC` (`thm_quasi_cex_witness`); `thm_quasi_repaired` constructs a quasi-poly simple acyclic pMC `M'` and width-4 positive denominator ABP `D` with `D(v) · ∂g_i/∂x_k(v) = β + N g'_0(v)`; `thm_quasi_acyclic` proves the exact `D = 1` equation when `valueDen = 1` (witness `figJustMonoPMC_quasi_witness`); `quasi_poly_mon_to_nwr` proves the downstream quasi-poly monotonicity-to-NWR reduction for all simple well-formed pMCs. | `ParametricMC`, `ABP`, `IsSimple`, `IsWellFormed`, `valuePartialDeriv`, `IsMonotoneInc`, `NeverWorse`. | Counterexample to the literal unweighted cyclic statement, sharp positive-denominator repair, exact acyclic case, and full downstream reduction, all proved under standard Lean axioms (Note 1). | SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes) |
| Section 5 & Algorithm 1 (`algo:eq`, `main.tex:568–595`) | `Papers.arxiv_2504_17020.triv_nwr_imp_nwr`, `Papers.arxiv_2504_17020.domClass_nwrEquiv`, `Papers.arxiv_2504_17020.algoEqExits_partition`, `Papers.arxiv_2504_17020.triv_unique_exit`, `Papers.arxiv_2504_17020.algoEq_complete_triviallyParametric`, `Papers.arxiv_2504_17020.collapsePMC_valueFunction` | Source fixes a pMC after contracting extremal-value states (and specializes completeness to trivially parametric MCs). Lean encodes extremal contraction via `IsContracted M` and trivial parameterization via `IsTriviallyParametric M`. | Proves trivialization soundness (`triv_nwr_imp_nwr`), Algorithm 1 soundness (`domClass_nwrEquiv`), disjoint partition (`algoEqExits_partition`), unique closest exit (`triv_unique_exit`), exact NWR-equivalence completeness on contracted trivially parametric MCs (`algoEq_complete_triviallyParametric`), and exact value preservation under `collapsePMC` (`collapsePMC_valueFunction`). | `IsTriviallyParametric`, `toTriviallyParametric`, `IsContracted`, computable `algoEqExits` / `domClass`, `collapsePMC`, `NWREquiv`. | Non-vacuity witnessed on 4-state `trivChainWitnessPMC` (`trivChainWitnessPMC_nonvacuity`); `collapsePMC_isWellFormed` explicitly guards existence of a graph-preserving valuation. | FAITHFUL |
| Remark 1 (`main.tex:646–648`) | `Papers.arxiv_2504_17020.remark1_monotone_imp`, `Papers.arxiv_2504_17020.remark1_monotone_of_gp_eq`, `Papers.arxiv_2504_17020.remark1_gp_widening_counterexample` | Source asserts collapsing NWR equivalence classes preserves monotonicity. `remark1_monotone_imp` assumes `IsContracted M`; `remark1_monotone_of_gp_eq` additionally assumes `GP(collapsePMC M hc) = GP(M)`. | `remark1_monotone_imp` proves monotonicity in the collapsed pMC implies monotonicity in `M`; `remark1_gp_widening_counterexample` proves the converse fails on 6-state contracted well-formed `remark1CexPMC` when collapsing drops a transition constraint; `remark1_monotone_of_gp_eq` proves exact equivalence whenever `GP` is preserved. | `collapsePMC`, `IsContracted`, `IsGraphPreserving`, `IsMonotoneInc`, `remark1CexPMC`. | Concrete 6-state → 4-state counterexample satisfies all standing hypotheses (`IsContracted`, nonempty `GP`); sharp repair restores exact equivalence on all `GP`-preserving collapses including simple pMCs (Note 2). | SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes) |

## Formalization Notes

The following three notes record mathematical subtleties identified while formalizing
`arXiv:2504.17020v2` (`main.tex`), each accompanied by a public
compiling witness and sharp repair proved unconditionally under standard Lean axioms.

### 1. Positive Denominator Factor in Theorem 10 (`thm:quasi`, `main.tex:485–487`)

Theorem 10 (`main.tex:485–487`, `arXiv:2504.17020v2`) states that for any pMC $\mathcal{M}$, state
$i$, and variable $x_k$, there exist $N \in \mathbb{N}_{>0}$, $\beta \in \mathbb{Q}$, and a simple
pMC $\mathcal{M}'$ of quasi-polynomial size such that
$\frac{\partial g_i}{\partial x_k} = \beta + N g'_1$.

When $\mathcal{M}$ contains cycles, however, the rational partial derivative
$\frac{\partial g_i}{\partial x_k} = \frac{\llbracket\mathcal{N}\rrbracket}{\llbracket\mathcal{D}\rrbracket}$
produced by Theorem 9 (`thm:pmc2pds`) can have a non-constant denominator $\llbracket\mathcal{D}\rrbracket$
that vanishes on the boundary of $(0, 1)^m$, causing $\frac{\partial g_i}{\partial x_k}$ to be
unbounded on $(0, 1)^m$, whereas $\beta + N g'_1$ is bounded by $\lvert\beta\rvert + N$ for every
pMC $\mathcal{M}'$ (since $g'_1(\mathbf{v}) \in [0, 1]$).

- **Counterexample (`Papers.arxiv_2504_17020.thm_quasi_literal_false`,
  `Papers.arxiv_2504_17020.thm_quasi_cex_witness`)**: On the 4-state linear simple well-formed
  cyclic pMC `Papers.arxiv_2504_17020.quasiCexPMC` ($0 \xrightarrow{x} 3$, $0 \xrightarrow{1-x} 1$,
  $1 \xrightarrow{y} 2$, $1 \xrightarrow{1-y} 0$), we have $g_0(x, y) = \frac{x}{x + y - xy}$ and
  $\frac{\partial g_0}{\partial x}(t, t) = \frac{1}{t(2 - t)^2} \to +\infty$ as $t \to 0^+$. Thus
  no choice of $N, \beta$ and simple well-formed pMC $\mathcal{M}'$ can satisfy the unweighted
  equation on $(0, 1)^2$.
- **Sharp repair (`Papers.arxiv_2504_17020.thm_quasi_repaired`,
  `Papers.arxiv_2504_17020.thm_quasi_acyclic`,
  `Papers.arxiv_2504_17020.quasi_poly_mon_to_nwr`)**: Applying Lemma 2 (`lem_ind_constr`) to the
  numerator ABP $\mathcal{N}$ of Theorem 9 while keeping the strictly positive squared denominator
  ABP $\mathcal{D}$ gives
  $\llbracket\mathcal{D}\rrbracket(\mathbf{v}) \cdot \frac{\partial g_i}{\partial x_k}(\mathbf{v}) = \beta + N g'_0(\mathbf{v})$
  with $\llbracket\mathcal{D}\rrbracket(\mathbf{v}) > 0$ at every nonsingular valuation
  (`thm_quasi_repaired`). Because multiplying by a strictly positive function preserves the sign of
  $\frac{\partial g_i}{\partial x_k}$, combining `thm_quasi_repaired` with
  `thm_conditional_posDen_pmc` recovers the paper's full downstream quasi-polynomial reduction from
  monotonicity to NWR (`quasi_poly_mon_to_nwr`, `main.tex:365`) for all simple well-formed pMCs.
  Furthermore, whenever $\mathcal{M}$ has unit reachability denominator (`M.valueDen = 1`, which
  holds for every acyclic pMC), the exact unweighted equation holds literally
  (`thm_quasi_acyclic`, witnessed on `figJustMonoPMC` by `figJustMonoPMC_quasi_witness`).

### 2. Graph-Preserving Domain Preservation in Remark 1 (`main.tex:646–648`)

Remark 1 (`main.tex:646–648`, `arXiv:2504.17020v2`) states that collapsing NWR equivalence classes
preserves monotonicity. For any contracted pMC $\mathcal{M}$, collapsing via Algorithm 1
(`collapsePMC`) preserves all reachability value functions on $\mathrm{GP}(\mathcal{M})$
(`Papers.arxiv_2504_17020.collapsePMC_valueFunction`) and satisfies
$\mathrm{GP}(\mathcal{M}) \subseteq \mathrm{GP}(\mathcal{M}')$
(`Papers.arxiv_2504_17020.collapsePMC_isGraphPreserving_of`), so monotonicity in $\mathcal{M}'$
always implies monotonicity in $\mathcal{M}$ (`Papers.arxiv_2504_17020.remark1_monotone_imp`).

For general (non-simple) pMCs, however, removing non-exit states inside a collapsed class can drop
the transition polynomials leaving those states and thereby strictly widen the set of
graph-preserving valuations ($\mathrm{GP}(\mathcal{M}) \subsetneq \mathrm{GP}(\mathcal{M}')$).

- **Counterexample (`Papers.arxiv_2504_17020.remark1_gp_widening_counterexample`)**: On the
  6-state contracted well-formed pMC `Papers.arxiv_2504_17020.remark1CexPMC`, states `{1, 2, 3}`
  form an Algorithm-1 equivalence class with exit `1`, where state `2` has outgoing transitions
  $2x$ and $1 - 2x$ enforcing $\mathrm{GP}(\mathcal{M}) = (0, 1/2)$. On $(0, 1/2)$,
  $g_0(x) = x(1 - x)$ is strictly increasing, so state `0` is monotonically increasing in $x$.
  Collapsing `{1, 2, 3}` into `1` drops state `2` and widens $\mathrm{GP}(\mathcal{M}')$ to
  $(0, 1)$, where $g'_0(1/2) = 1/4 > 3/16 = g'_0(3/4)$, breaking monotonicity.
- **Sharp repair (`Papers.arxiv_2504_17020.remark1_monotone_of_gp_eq`)**: Whenever collapsing
  preserves the graph-preserving parameter set
  (`∀ v, (collapsePMC M hc).IsGraphPreserving v ↔ M.IsGraphPreserving v`, as holds automatically
  when $\mathcal{M}$ and $\mathcal{M}'$ are simple), monotonicity is preserved in both directions.

### 3. Constant Alphabet in Arithmetic Circuits (`main.tex:180, 197–224`)

Section 2.2 (`main.tex:180`, `arXiv:2504.17020v2`) introduces arithmetic circuits with input
constants restricted to $\{-1, 0, 1\}$, whereas Theorems 1 and 2 (`thm:depth-redux`, `thm:no-div`,
`main.tex:197–224`) are stated for circuits over $\mathbb{Q}[\vec{x}]$ and $\mathbb{Q}(\vec{x})$.

- **Witness (`Papers.arxiv_2504_17020.signCirc_cannot_compute_half`)**: Because every
  division-free circuit with constants in $\{-1, 0, 1\}$ evaluates to an integer-coefficient
  polynomial, no such circuit can compute the constant polynomial $1/2 = 1 / (1 + 1)$, which is
  computable by a 3-gate division circuit over $\{-1, 0, 1\}$.
- **Resolution**: Theorems 1, 2, 6, and 8 (`thm_depth_redux`, `thm_no_div`, `thm_part_der_rat`,
  `thm_ben_or_cleve`) are formalized over $\mathbb{Q}$-constant circuits (`arithSignature ℚ` /
  `ratSignature ℚ`), while Theorems 5, 7, and 9 (`thm_circuit_val`, `thm_part_der_val`,
  `thm_pmc2pds`) clear row denominators via `rowDenProd` and expand integer constants in balanced
  binary to obtain genuine $\{-1, 0, 1\}$-constant circuits (`arithSignature SignConst`) and
  unit-linear ABPs.
