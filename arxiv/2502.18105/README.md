# Emergence of Lorentz Symmetry from an Almost-Commutative Twisted Spectral Triple

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below cite the compiled version of `arXiv:2502.18105v3`. Each entry is backed by
a compiling counterexample on genuine intended-domain carriers and a verified repair in
[`ErrataWitnesses.lean`](Papers/arxiv_2502_18105/ErrataWitnesses.lean).

### 1. Omitted `∂ r` terms for position-dependent reflections (§4.2, Proposition 4.4 / Eq. (4.28), Remark 4.5, Proposition 4.6)

- **Source statement**: Proposition 4.4 (Eq. (4.28)) writes
  $$\Gamma^{r\lambda}{}_{\mu\, r\nu} = \Gamma^\lambda_{R\,\mu\nu} + \tfrac{1}{2} g_R^{\lambda\kappa} \bigl(\partial_{r\nu} g_{\mu\kappa} - \partial_\nu g^R_{\mu\kappa}\bigr),$$
  by substituting $\partial_\mu g_{r\nu\,\kappa} = \partial_\mu g^R_{\nu\kappa}$ as if the
  reflection matrix $r(x)$ were coordinate-independent. Remark 4.5 similarly omits $\partial r$
  terms in the reflected metric-compatibility identity, and Proposition 4.6 carries the same
  omission into $K^b{}_{\mu a}$ (note that $\partial_\mu g_a = 0$ does hold automatically for any
  differentiable $\{\pm 1\}$-valued sign function via `partialDeriv_causalSign_eq_zero`).
- **Counterexample** (`erratum1_relatChristos_and_eqDefDir_counterexample` in
  [`ErrataWitnesses.lean`](Papers/arxiv_2502_18105/ErrataWitnesses.lean)): On 2D Minkowski space with constant metric
  $g(y) = \mathrm{diag}(1, -1)$ and position-dependent $g$-isometric reflection
  $r(y) = \begin{pmatrix} \cosh y_0 & \sinh y_0 \\ -\sinh y_0 & -\cosh y_0 \end{pmatrix}$
  (satisfying $r^2 = 1$, $r^\top g r = g$, and global smooth $g$-orthonormal vielbeins
  `eVec2E1`, `eInv2E1`), evaluating at $x = 0$ gives:
  - `reflectedChristoffel g r 0 0 0 1 = 1` whereas the displayed RHS of Proposition 4.4
    (Eq. (4.28)) evaluates to `0`,
  - the LHS of Remark 4.5 at $(\mu, \kappa, \nu) = (0, 0, 1)$ evaluates to `-2 ≠ 0`, and
  - `repairedKTerm g r eVec eInv 0 0 0 1 = 1 ≠ 0 = paperKTerm g r eVec eInv sig 0 0 0 1`.
- **Amended formalization**: `repaired_relatChristos`, `relatChristos_of_deriv_r_eq_zero`, and
  `metricCompat_reflected_bridge` in [`ReflectedChristoffel.lean`](Papers/arxiv_2502_18105/ReflectedChristoffel.lean);
  `repairedKTerm`, `mixedChristoffel_reflected_eq_repaired_EqDefDir`, and
  `repairedKTerm_eq_paperKTerm_of_deriv_r_eq_zero` in
  [`TwistedSpinConnection.lean`](Papers/arxiv_2502_18105/TwistedSpinConnection.lean). The missing terms in
  Proposition 4.4 (Eq. (4.28)) are
  $$\tfrac{1}{2} g_R^{\lambda\kappa}\bigl((\partial_\mu r^\alpha{}_\nu) g_{\kappa\alpha} + (\partial_\kappa r^\alpha{}_\nu) g_{\mu\alpha}\bigr).$$

### 2. Sign in $D = K D_K$ (§4.2, Proposition 4.6, §5.1, §5.3)

- **Source statement**: Starting from the pseudo-Riemannian Dirac operator
  $D_K = i \gamma^\mu \nabla_\mu^S$ (§3.4) and $\tilde{\gamma}^\mu = K \gamma^\mu$, §4.2
  (including Proposition 4.6), §5.1, and §5.3 write
  $D = -i \tilde{\gamma}^\mu \tilde{\nabla}_\mu^{R,S}$. Because $K$ is $\mathbb{C}$-linear
  ($K i = i K$), left-multiplying $D_K = i \gamma^\mu \nabla_\mu^S$ by $K$ preserves $+i$:
  $D = K D_K = +i \tilde{\gamma}^\mu \tilde{\nabla}_\mu^{R,S}$.
- **Counterexample** (`erratum2_dirac_twist_sign_counterexample` in
  [`ErrataWitnesses.lean`](Papers/arxiv_2502_18105/ErrataWitnesses.lean)): For the 4D flat Minkowski Dirac matrices
  `diracGamma4D`, twist `diracK4 = diracGamma4D 0`, and smooth spinor field
  $\psi(y) = y_0 e_0$, evaluating at $x = 0$ gives `diracK4 (diracOpFlat4D diracGamma4D ψ 0) = Complex.I • e₀`, whereas `-Complex.I • ∑ a, (K γ^a) ∂_a ψ(0) = -Complex.I • e₀ ≠ Complex.I • e₀`.
- **Amended formalization**: `dirac_twist_sign_repair`, `dirac_twist_apply_sign_repair`, and
  `neg_dirac_twist_eq_iff_zero` in [`TwistedSpinConnection.lean`](Papers/arxiv_2502_18105/TwistedSpinConnection.lean).

### 3. Missing phase factor in Eq. (3.55) and Proposition 3.17 (§3.4)

- **Source statement**: For even $n$, Eq. (3.55) omits the scalar factor before
  $\prod_{i=n+1}^{2m} \gamma^{(i)}$, and Proposition 3.17 asserts $K J = J K$ for all even $n$.
  Moreover, the proof of Proposition 3.17 swaps the "even" and "odd" case labels. When
  $(2m - n) \bmod 4 = 2$ (for example $2m = 4, n = 2$), the unphased product
  $P = \prod_{i=n+1}^{2m} \gamma^{(i)}$ satisfies $P^2 = -1$ and $P^\dagger = -P$; restoring the
  factor $i$ makes $K = i P$ satisfy $K^2 = 1$ and $K^\dagger = K$, which reverses the
  antiunitary commutation sign to $K J = -J K$.
- **Counterexample** (`erratum3_signature_22_counterexample` in
  [`ErrataWitnesses.lean`](Papers/arxiv_2502_18105/ErrataWitnesses.lean)): In 4D signature $(2, 2)$ (`PseudoEuclidean.e42Sign`)
  with chiral gamma matrices `gamma22` and `J₂₂ = (γ⁰ γ³) ∘ cc`, the unphased product
  `P = gamma22 2 * gamma22 3` satisfies `P * P = -1 ≠ 1` and `P† = -P ≠ P`, whereas the phased
  operator `K = explicitTwistMatrix gamma22 PseudoEuclidean.e42Sign = i (gamma22 2 * gamma22 3)`
  satisfies `K * K = 1`, `K† = K`, `K Γ = Γ K`, and `K (J₂₂ e₀) = -J₂₂ (K e₀) ≠ J₂₂ (K e₀)`.
- **Amended formalization**: `explicitTwistMatrix`, `explicitTwistMatrix_props`, and
  `repaired_propRelKJG` in [`ExplicitTwistRealization.lean`](Papers/arxiv_2502_18105/ExplicitTwistRealization.lean)
  include the phase `if (2 * m - n) % 4 = 2 then i else 1` and establish
  `K J = (if (2 * m - n) % 4 = 2 then -1 else 1) J K` in the even-$n$ case.

## Source & Attribution

- **Title**: *Emergence of Lorentz symmetry from an almost-commutative twisted spectral triple*
- **Author**: Gaston Nieuviarts
- **Copyright**: Copyright © 2025 Gaston Nieuviarts (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2502.18105 (`arXiv:2502.18105v3`, `math-ph`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided without
  warranties (Section 5 of CC BY 4.0; see
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules, and `README.md` are
  an AI-generated formalization adapted from `arXiv:2502.18105v3`, translating and formalizing the
  mathematical statements and proofs in Lean 4 (with three source discrepancies repaired and
  witnessed in `## Formalization Notes`). No endorsement by or affiliation with the original author
  or copyright holders is implied.
- **Axiom Scope**: Formalized unconditionally under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Scope Summary

All compiled definitions, propositions, lemmas, and corollaries in Sections 2–5 of
`arXiv:2502.18105v3` are formalized inside `namespace Papers.arxiv_2502_18105` on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers (`TauCeti.SpectralTriple`,
`TauCeti.EvenSpectralTriple`, `TauCeti.SpectralTriple.RealStructure`, `HilbertTensor`,
`CliffordAlgebra`, `TauCeti.skolemNoether`, `TauCeti.diracGamma` / `diracChirality` /
`diracWeyl`, `Matrix.kreinSesqForm`, `TauCeti.Manifold.ContMDiffNondegenerateMetric`,
`PseudoEuclidean.signedBilinForm`).

- Algebraic, Hilbert-space (`LinearPMap`, `HilbertTensor`), Clifford/Pin/Spin, `K`-morphism
  (`Φ^K`), trace-metric, and 4D Lorentz-signature emergence results are proved in full generality.
- Curved-manifold geometry in §3.4 and §4.2 is modeled via `ContMDiffNondegenerateMetric`,
  pointwise real and complexified Clifford bundles, smooth reflected Riemannian metrics
  (`SpacelikeReflection.reflectedMetric`), and local coordinate/vielbein Levi-Civita Christoffel
  symbols and spin connections matching the source's local-frame calculations.
- Three mathematical discrepancies in `arXiv:2502.18105v3` are corrected in the corresponding
  theorems and accompanied by compiling counterexamples on genuine intended-domain objects in
  `## Formalization Notes` and [`ErrataWitnesses.lean`](Papers/arxiv_2502_18105/ErrataWitnesses.lean).

## Section-to-Module Mapping

| Paper Section | Module | Main Topics |
| --- | --- | --- |
| §2.1 | [`TwistedSpectralTriple.lean`](Papers/arxiv_2502_18105/TwistedSpectralTriple.lean) | Twisted operator-Lipschitz pairs, `TwistedSpectralTriple`, `Ω¹_D(A, ρ)`, twisted first-order condition, fluctuations |
| §2.1–2.2 | [`ChiralTwistAndKrein.lean`](Papers/arxiv_2502_18105/ChiralTwistAndKrein.lean) | Chiral projections `p±`, `chiralRep`, `twistByGrading`, `IsBRegular`, Krein inner product, `IsFundamentalTwist`, `IsKUnitary` |
| §2.2–2.4 | [`TwistedRealAndClifford.lean`](Papers/arxiv_2502_18105/TwistedRealAndClifford.lean) | `J = K Ĵ`, Type 1/2 fluctuations, `TwistedCliffordRelation`, `IsReflection`, untwisted Clifford metric |
| §3.1 | [`PseudoRiemannianTriple.lean`](Papers/arxiv_2502_18105/PseudoRiemannianTriple.lean) | Converse `K`-unitarity via polarization, `kreinPMapAdjoint`, `IsKSelfAdjoint`, `PseudoRiemannianSpectralTriple`, KO-dim sign table |
| §3.2 | [`EvenCliffordAlgebra.lean`](Papers/arxiv_2502_18105/EvenCliffordAlgebra.lean) | Complexified Clifford algebra `Cl(V, g)`, commutant `V' = ℂ·1`, irreducible unitary signed-Hermitian representations, `matConj`/`coordConj` |
| §3.2 | [`StructuralAutomorphisms.lean`](Papers/arxiv_2502_18105/StructuralAutomorphisms.lean) | Automorphisms `ρ`, `χ`, `κ` (`cliffordTwistAlg`, `cliffordGradingAlg`, `cliffordChargeAlg`), eigenspace decompositions, `B(H)`-regularity |
| §3.2 | [`SkolemNoetherAndWick.lean`](Papers/arxiv_2502_18105/SkolemNoetherAndWick.lean) | Skolem–Noether unitary implementers `K, Γ, C`, antiunitary `J = C ∘ cc`, Riemannian `ρ = id`, Wick rotation `κ = κ̂ ∘ ρ` |
| §3.3 | [`CliffordPinGroups.lean`](Papers/arxiv_2502_18105/CliffordPinGroups.lean) | `GL(V)`-invariance, `cliffordPGroup`, `negNormCount`, `twistedAdjointAct`, `cliffordPinGroup`, bridges to `pinGroup`/`spinGroup` |
| §3.3 | [`PinRealization.lean`](Papers/arxiv_2502_18105/PinRealization.lean) | `orderedBasisProd`, `matrixBasisProd`, `Pin` realization of `ρ, χ, κ`, explicit grading `explicitGradingMatrix` |
| §3.3 | [`OrthochronousSpin.lean`](Papers/arxiv_2502_18105/OrthochronousSpin.lean) | `orthochronousSpinGroup` (`Spin⁺`), `x⁻¹ = ρ(x†)`, `K`-unitarity, Dirac adjoint `ψ̄`, conjugation symmetries of `K` |
| §3.4 | [`ExplicitTwistRealization.lean`](Papers/arxiv_2502_18105/ExplicitTwistRealization.lean) | Matrix Clifford equivalence `cliffordEquivMatrixOfAnticomm`, matrix basis, repaired `explicitTwistMatrix` & `repaired_propRelKJG`, grading exchange |
| §3.4, §4.2 | [`PseudoRiemannianManifold.lean`](Papers/arxiv_2502_18105/PseudoRiemannianManifold.lean) | Pointwise Clifford bundles, vielbeins, fiberwise Krein structure, `SpacelikeReflection.reflectedMetric`, 2D Minkowski witness |
| §3.4 | [`LorentzianDirac4D.lean`](Papers/arxiv_2502_18105/LorentzianDirac4D.lean) | 4D chiral Dirac matrices `diracGamma4D`, `TauCeti.diracGamma`/`diracChirality`/`diracWeyl` bridge, Lorentz covariance of `diracOpFlat4D` and `diracLagrangian4D` |
| §4.1–4.2 | [`KreinMorphism.lean`](Papers/arxiv_2502_18105/KreinMorphism.lean) | `K`-morphism `Φ^K` (`kreinMorphismEquiv`), transport of `J, Γ`, fluctuations, `reflectedBilinForm`, `tildeCliffordMap`, normalized trace formulas |
| §4.2 | [`ReflectedChristoffel.lean`](Papers/arxiv_2502_18105/ReflectedChristoffel.lean) | Coordinate `partialDeriv`, reflected bases, chart Levi-Civita bridge, `reflectedChristoffel`, repaired `repaired_relatChristos` & `metricCompat_reflected_bridge` |
| §4.2 | [`TwistedSpinConnection.lean`](Papers/arxiv_2502_18105/TwistedSpinConnection.lean) | Twist-Dirac `+i` sign repair, `spinCovDeriv`, `twistedSpinCovDeriv`, `mixedChristoffel`, repaired `repairedKTerm` decomposition |
| §5.1–5.2 | [`AlmostCommutativeProduct.lean`](Papers/arxiv_2502_18105/AlmostCommutativeProduct.lean) | KO-dim 6 tuples, `tensorAntiunitary`, `productDiracCLM`/`PMap`, decoupling/coupling constraints, independent fluctuations, Krein evaluations |
| §5.3 | [`AlmostCommutativeLorentz.lean`](Papers/arxiv_2502_18105/AlmostCommutativeLorentz.lean) | `gammaK`, `traceMetric`, `propChgMets`, KO-dim 6 parity, basis trace orthogonality, 4D Lorentz emergence `almostCommutative_lorentz_signature_4d` & Dirac witness |
| Formalization Notes | [`ErrataWitnesses.lean`](Papers/arxiv_2502_18105/ErrataWitnesses.lean) | Concrete counterexamples and amended identities for all 3 formalization notes |
| Umbrella | [`../arxiv_2502_18105.lean`](Papers/arxiv_2502_18105/) | Public re-export of all paper modules |
