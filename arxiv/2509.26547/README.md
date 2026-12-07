# Riesz Transforms and the BAUPP and BWGL Criteria for Uniform Rectifiability

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xavier Tolsa, *Riesz transforms and the BAUPP and BWGL criteria for uniform rectifiability* (`arXiv:2509.26547v1`, 2025-09-30), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Riesz transforms and the BAUPP and BWGL criteria for uniform rectifiability*
- **Author(s)**: Xavier Tolsa
- **Copyright**: Copyright © 2025 Xavier Tolsa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.26547v1 (`arXiv:2509.26547v1`); arXiv math.CA (2025), submitted 2025-09-30
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, and theorems in this formalization are proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), building on `PaperLib.Analysis.QuantitativeRectifiability.ParallelPlanes`, `PaperLib.Analysis.QuantitativeRectifiability.DyadicWavelets`, and `PaperLib.Analysis.QuantitativeRectifiability.RieszKernelCalculus`.

The formalization covers every mathematical definition, hierarchy relation, intermediate lemma, and main theorem in `BAUP-BWGL.tex` (`arXiv:2509.26547`):

1. **Bilateral Approximation Hierarchy (Section 1, (1.2))**:
   - `bwgl_implies_baupp` and `baupp_implies_baup` (`Defs.lean`): unconditional implications $\mathrm{BWGL} \Rightarrow \mathrm{BAUPP} \Rightarrow \mathrm{BAUP}$ for arbitrary sets and Radon measures on $\mathbb{R}^{n+1}$.
2. **Continuous and Dyadic Carleson Equivalences (Section 2, (2.1)–(2.2))**:
   - `hasBAUPP_implies_dyadicCarleson`, `isCarlesonFamilyOn_ancestorBad`, `hasBAUPP_implies_ancestorBad_carleson`, and `dyadicBWGLCarleson_implies_hasBWGL` (`Carleson.lean`): equivalence between the continuous integral Carleson conditions for `HasBAUPP` / `HasBWGL` and Carleson packing on a David–Semmes dyadic lattice $\mathcal{D}_\mu$, including $m$-step ancestor-bad lifting for $0 \le j \le m$.
3. **Parallel-Plane Counting & Two-Cylinder Geometry (Section 2, (2.3))**:
   - `bauppPlaneCountBound`, `exists_baupp_separated_card_le`, and `exists_dyadic_baupp_plateau` (`PlaneCounting.lean`): Ahlfors–David volume bound $C_1(n, C)$ independent of $\varepsilon$, top-down monotone plane-family nesting, and pigeonhole plateau extraction $I_{Q^{(j)}} = \dots = I_{Q^{(j+N)}}$.
   - `CylinderPair` and `exists_cylinderPair` (`PlaneGeometry.lean`): orthogonal rotation alignment, pigeonhole-separated inner faces $L_t', L_b'$, thin-boundary cylinder radius selection, and two-sided Ahlfors–David measure bounds on the top and bottom cylinders $P_t, P_b$.
4. **Lemma 2.1 — Uniform Riesz Mean Separation ((2.5)–(2.8))**:
   - `norm_setMean_sub_truncatedRieszTransform_sdiff_le`, `setMean_truncatedRieszCoord_self_eq_zero`, and `lemma1LowerConst_le_opposite_setMeans` (`MainLemmaOneBounds.lean`), together with `lemma1` and `lemma1_unrotated` (`MainLemmaOne.lean`): uniform lower bound $\|m_{P_t}(T_{\mu,\varepsilon_{\mathrm{tr}}}^n \mathbf{1}_{B(x_R, 4\ell(R))}) - m_{P_b}(T_{\mu,\varepsilon_{\mathrm{tr}}}^n \mathbf{1}_{B(x_R, 4\ell(R))})\| \ge \tau(n, C) > 0$ for all sufficiently small $\varepsilon_{\mathrm{tr}} > 0$.
5. **Lemma 2.2 — Dyadic Square-Sum Carleson Estimate ((2.9)–(2.11), (2.4))**:
   - `cylinderCutoff` and `setIntegral_norm_truncatedRieszTransform_sub_setMean_sq_le` (`RieszOscillation.lean`), `cylinderWavelet` and `integral_sq_cylinderStepDiff_sub_wavelet_le` (`WaveletPullback.lean`), and the unconditional deep-cube and Carleson bounds `lemmaAux_l2_oscillation`, `lemmaAux`, and `lemmaAux_carleson` (`MainLemmaTwo.lean`): Lipschitz wavelet approximation, local $L^\infty \to \mathrm{BMO}$ $L^2$-oscillation absorption, and uniform Carleson packing $\sum_{Q \in \mathcal{D}(R) \cap \mathcal{B}_m^*(\delta)} \mu(Q) \le C_{\mathrm{aux}} \mu(R)$.
6. **Main Theorem 1.1, Non-Vacuity & Formalization Notes**:
   - `theorem1_dim_zero`, `theorem1_dim_succ`, `theorem1_with`, `theorem1`, `theorem1_set`, and `bwgl_iff_baupp_of_riesz` (`Theorem1.lean`): full codimension-one equivalence $\mathrm{BAUPP} \iff \mathrm{BWGL}$ for $n$-Ahlfors–David regular measures on $\mathbb{R}^{n+1}$ with $L^2(\mu)$-bounded $n$-dimensional Riesz transform.
   - **Unconditional non-vacuity**: `hasBWGL_dirac_zero` (`Theorem1.lean`), positive-diameter ($\mathrm{diam} = 100$) three-point witness `hasBWGL_three_point_zero` with nonzero truncated $0$-Riesz transform (`ErrataWitnesses.lean`), and positive-dimension $n = 1$ infinite-diameter witness `hasBWGL_hyperplane_one` on `EuclideanSpace.hyperplane 1 0` (`HyperplaneWitness.lean`, deriving $L^2$-boundedness unconditionally from `PaperLib.Analysis.Fourier.TruncatedHilbert`), alongside the conditional `parallelHyperplanePair` instantiation `hasBWGL_parallelHyperplanePair` (assuming `hRiesz`, `Theorem1.lean`) and unconditional `hasBAUPP_parallelHyperplanePair`.
   - **Source discrepancy counterexamples**: `erratum_constant_one_bwgl_counterexample` and `erratum_parallelHyperplanePair_baup_not_bwgl` (`ErrataWitnesses.lean`; see [Formalization Notes](#formalization-notes)).

## Module Map

- [`Papers/arxiv-2509.26547.lean`](Papers/arxiv_2509_26547/): Root umbrella importing all twelve modules.
- [`Defs.lean`](Papers/arxiv_2509_26547/Defs.lean): Ahlfors–David measure bridges, set means, dyadic Carleson families, cylinders, and `BWGL ⇒ BAUPP ⇒ BAUP`.
- [`Carleson.lean`](Papers/arxiv_2509_26547/Carleson.lean): Continuous and dyadic Carleson packing equivalences.
- [`PlaneCounting.lean`](Papers/arxiv_2509_26547/PlaneCounting.lean): $\varepsilon$-independent parallel-plane count bound and monotone plateau extraction.
- [`PlaneGeometry.lean`](Papers/arxiv_2509_26547/PlaneGeometry.lean): Horizontal alignment, thin-boundary cylinder construction, and cylinder measure bounds.
- [`RieszOscillation.lean`](Papers/arxiv_2509_26547/RieszOscillation.lean): Smooth cylinder cutoffs and local $L^\infty \to \mathrm{BMO}$ Riesz oscillation bound.
- [`MainLemmaOneBounds.lean`](Papers/arxiv_2509_26547/MainLemmaOneBounds.lean): Exterior $2^{-N}$ bound, Fubini antisymmetry, and opposite-cylinder lower bound for Lemma 2.1.
- [`MainLemmaOne.lean`](Papers/arxiv_2509_26547/MainLemmaOne.lean): Thin-boundary dyadic-annuli collar bounds and proof of Lemma 2.1.
- [`WaveletPullback.lean`](Papers/arxiv_2509_26547/WaveletPullback.lean): Orthogonal Riesz equivariance, scale-unrestricted BMO oscillation, and zero-mean Lipschitz cylinder wavelets.
- [`MainLemmaTwo.lean`](Papers/arxiv_2509_26547/MainLemmaTwo.lean): Unconditional proofs of Lemma 2.2 square-sum and Carleson estimates.
- [`Theorem1.lean`](Papers/arxiv_2509_26547/Theorem1.lean): Proof of Main Theorem 1.1 for all $n \ge 0$ and baseline non-vacuity checks.
- [`ErrataWitnesses.lean`](Papers/arxiv_2509_26547/ErrataWitnesses.lean): Unconditional positive-diameter $n = 0$ witness and formal counterexamples for source discrepancies.
- [`HyperplaneWitness.lean`](Papers/arxiv_2509_26547/HyperplaneWitness.lean): Unconditional positive-dimension $n = 1$ hyperplane witness.
- [Formalization Notes](#formalization-notes): Documented source discrepancies, formal counterexamples, and repairs.

## Formalization Notes

Compiled source checked: `BAUP-BWGL.tex` (`arXiv:2509.26547v1`,
2025-09-30, lines `1–676` up to `\end{document}`; post-`\end{document}` lines `677–764` are
excluded). The following mathematical discrepancies in the compiled source are documented and
repaired in the Lean 4 formalization:

1. **Omitted $C(\varepsilon)$ factor in continuous `BAUP`, `BWGL`, and `BAUPP`
   (`BAUP-BWGL.tex`, Section 1, lines `311`, `315`, `329` vs. Theorem 1.1 at lines `341–344`
   and (2.1) at lines `365–369`)**:
   - *Source text*: Lines `311`, `315`, and `329` write
     $$\int_B \int_0^{r(B)} \chi_{(x, t) \notin \mathrm{BAUP}(\varepsilon)} \, \frac{dt}{t} \, d\mu(x) \le \mu(B)$$
     (and analogously for $\mathrm{BWGL}$ and $\mathrm{BAUPP}$) with constant $1$ on the right-hand
     side rather than $C(\varepsilon)\,\mu(B)$.
   - *Why the literal statement fails*: Under literal constant $1$, Theorem 1.1 (`341–344`)
     fails even in dimension $n = 0$ on the positive-diameter $0$-Ahlfors–David regular measure
     $\mu = \delta_0 + \delta_{e_0} + \delta_{100 e_0}$ on $\mathbb{R}^1$ ($C = 3$,
     $L^2(\mu)$-bounded $0$-Riesz transform with $C_R = 3$): literal constant-$1$ $\mathrm{BAUPP}$
     holds identically (`0 ≤ μ(B)` on every ball), whereas literal constant-$1$ $\mathrm{BWGL}$
     fails on $B(0, 100)$ at $\varepsilon = 1/1000$ because the Carleson integral is at least
     $2 \log 50 > 2 = \mu(B(0, 100))$. This contradicts the continuous-to-dyadic Carleson
     equivalence stated at lines `365–369` ((2.1)), which carries $C(\varepsilon)$.
   - *Counterexample & repair*: Verified in Lean by
     `Papers.arxiv_2509_26547.erratum_constant_one_bwgl_counterexample` (`ErrataWitnesses.lean`).
     The formalization uses the intended standard $C(\varepsilon)$-Carleson predicates `HasBAUP`,
     `HasBAUPP`, and `HasBWGL` from `PaperLib.Analysis.QuantitativeRectifiability.ParallelPlanes`.

2. **Plane-family infimum in $b\beta_\infty(Q)$ (`BAUP-BWGL.tex`, Section 2, lines `375–377` vs.
   lines `315`, `377`, `404`)**:
   - *Source text*: Lines `375–376` define
     $$b\beta_\infty(Q) = \inf_L \left( \sup_{x \in \mathrm{supp}\,\mu \cap B_Q} \frac{\mathrm{dist}(x, L)}{\ell(Q)} + \sup_{x \in L \cap B_Q} \frac{\mathrm{dist}(x, \mathrm{supp}\,\mu)}{\ell(Q)} \right)$$
     `"with the infimum taken over all families of n-planes L"`.
   - *Why the literal statement fails*: An infimum over arbitrary *families* of $n$-planes defines
     the $\mathrm{BAUP}$ error rather than the single-plane $\mathrm{BWGL}$ error `IsBWGLAt`
     (cf. lines `315` and `404`), under which $\mathcal{B}(\delta)$ would no longer match
     $\mathrm{BWGL}$ at line `377` and the separation step `dist(L_t, L_b) ≥ (δ/4) ℓ(Q)` at lines
     `403–405` would fail for parallel hyperplane pairs. For example, on `parallelHyperplanePair 1`
     at $(x, r, \varepsilon) = (0, 3, 1/20)$, `IsBAUPAt` holds with error $0$ while single-plane
     `IsBWGLAt` fails.
   - *Counterexample & repair*: Verified in Lean by
     `Papers.arxiv_2509_26547.erratum_parallelHyperplanePair_baup_not_bwgl`
     (`ErrataWitnesses.lean`). `isDyadicBWGL` (`Defs.lean`) uses the intended single-$n$-plane
     predicate `IsBWGLAt`.

3. **Missing $j = 0$ index in $\mathcal{B}_m^*(\delta)$ (`BAUP-BWGL.tex`, Section 2, line `382` vs.
   lines `380`, `394`)**:
   - *Source text*: Line `382` defines
     $\mathcal{B}_m^*(\delta) = \mathcal{B}(\delta) \cap \{Q \in \mathcal{D}_\mu : Q^{(j)} \in \mathrm{BAUPP}(\varepsilon) \text{ for } 1 \le j \le m\}$.
   - *Why the literal index fails*: Since $\mathcal{A}^m(\varepsilon)$ at line `380` quantifies over
     $0 \le j \le m$, cubes with $Q^{(0)} = Q \notin \mathrm{BAUPP}(\varepsilon)$ and
     $Q^{(j)} \in \mathrm{BAUPP}(\varepsilon)$ for $1 \le j \le m$ would fall outside
     $\mathcal{B}_m^*(\delta)$, and line `394` requires $I_Q \subset I_{Q^{(1)}} \subset \dots$
     starting at $j = 0$.
   - *Repair*: `dyadicFilteredBad` (`Defs.lean`) quantifies over `∀ j ≤ m` ($0 \le j \le m$),
     yielding the exact partition `dyadicBadBWGL_subset_ancestorBad_union_filteredBad`.

4. **Scale-$j$ vs. scale-$(j+N)$ translation bound for $L_t, L_b$ (`BAUP-BWGL.tex`, Section 2, line
   `406` vs. lines `425`, `429`)**:
   - *Source text*: Line `406` translates $L_t, L_b$ by at most $\varepsilon \ell(Q^{(j)})$ so that
     $\mathrm{supp}\,\mu \cap B_{Q^{(j+N)}}$ lies between $L_t$ and $L_b$.
   - *Why the literal translation distance fails*: The plateau approximation on $B_{Q^{(j+N)}}$ gives
     $\mathrm{dist}(y, H_{Q^{(j+N)}}) \le \varepsilon \ell(Q^{(j+N)}) = 2^N \varepsilon \ell(Q^{(j)})$,
     which can exceed $\varepsilon \ell(Q^{(j)})$ by a factor of $2^N$ and also leaves the inner
     planes $L_t', L_b'$ at distance $[3\varepsilon \ell(Q^{(j+N)}), 6\varepsilon \ell(Q^{(j+N)})]$
     from $L_t, L_b$ without guaranteeing `supp μ ∩ B_{Q^{(j+N)}}` stays outside the boundary
     collar.
   - *Repair*: `exists_cylinderPair` (`PlaneGeometry.lean`) translates $L_t, L_b$ by
     $2 \varepsilon_1 \ell(Q^{(j+N)})$ (`2 * h_step` with `h_step = ε₁ * (Q.ancestor (j + N)).sideLength`),
     ensuring both `supp μ ∩ B_{Q^{(j+N)}} ⊆ [z_b, z_t]` and full interior face clearance.

**Minor source typographical slips handled without mathematical impact**:
- Lines `309`, `327`: `/ \ell(Q)` and shadowed bound variable `x` inside continuous `BAUP`/`BAUPP`
  suprema (normalized by `/ r`, matching `bilateralApproxError` in `ParallelPlanes.lean`).
- Lines `315–316`: `BGWL` for `BWGL`; line `329`: `\BAUPÇP` for `\BAUPP`.
- Line `451`: missing `(R)` on the right-hand side of (2.4), and implicit split at
  level `R.level + m` (`Q^{(m)} ⊂ R`), made explicit via `sum_measure_descendants_level_lt_le` and
  `lemmaAux_carleson` (`MainLemmaTwo.lean`).
- Line `521`: `S_b` and stray `)` inside `S_t \setminus P_t`; line `607`: second `P_b` for `P_t`.
