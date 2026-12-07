# Formalization of arXiv:2511.06543v1 — *Simultaneous Approximation by Finite Blaschke Products and Bounded Universal Functions*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Konstantinos Maronikolakis, *Simultaneous Approximation by Finite Blaschke Products and Bounded Universal Functions* ([arXiv:2511.06543v1](https://arxiv.org/abs/2511.06543))
- **Source**: `Blaschke.tex`
- **Root umbrella**: `Papers/arxiv_2511_06543.lean` (`Papers.arxiv_2511_06543`)
- **Upstream foundations**:
  - `PaperLib.Analysis.Complex.DiskAlgebra`, `PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeApprox`, `PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanBlaschke.Defs`
  - `TauCeti.Analysis.Complex.Herglotz`, `TauCeti.Analysis.Complex.Conformal.Montel.Precompact`, `TauCeti.Analysis.Complex.Conformal.Jordan.Complement`, `TauCeti.Analysis.Complex.BranchLogRoot`, `TauCeti.Topology.ClusterSet`, `TauCeti.MeasureTheory.Function.AreaFormula.Circle`
- **Verification**: `0` errors, `0` warnings, `0` `sorry`s; standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Two statement discrepancies (1: omitted boundary range condition $\varphi(K) \subseteq T$ in the Rudin–Carleson Theorem in Section 2.1; 2: omitted unimodular phase factor $u \in \mathbb{T}$ in the singular inner function formula on line 351 preceding Theorem 2.8) are documented below with compiling Lean 4 counterexamples and sharp amended theorems.

1. **Rudin–Carleson Theorem (Section 2.1, `Blaschke.tex`, lines 149–151, `arXiv:2511.06543v1`)**
   - **Source statement**: For every compact subset $K \subseteq \mathbb{T}$ of arclength measure $0$, every continuous function $\varphi \in C(K)$, and every subset $T \subseteq \mathbb{C}$ homeomorphic to $\overline{\mathbb{D}}$, there exists $f \in A(\mathbb{D})$ such that $f \equiv \varphi$ on $K$ and $f(\overline{\mathbb{D}}) \subseteq T$.
   - **Statement discrepancy & counterexample**: Because $K \subseteq \mathbb{T} \subseteq \overline{\mathbb{D}}$, any extension $f \in A(\mathbb{D})$ satisfying $f \equiv \varphi$ on $K$ and $f(\overline{\mathbb{D}}) \subseteq T$ necessarily obeys $\varphi(z) = f(z) \in T$ for every $z \in K$. Taking $K = \{1\}$, $T = \overline{\mathbb{D}}$, and the constant function $\varphi \equiv 2$ satisfies all stated hypotheses while violating $\varphi(1) \in T$, so no such $f \in A(\mathbb{D})$ can exist.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2511_06543.not_rudin_carleson_without_mapsTo` (`Papers/arxiv_2511_06543/RudinCarleson.lean`).
   - **Formalized statement**: `Papers.arxiv_2511_06543.exists_diskAlgebra_extension_of_homeomorph_closedBall` (`Papers/arxiv_2511_06543/RudinCarleson.lean`), adding the necessary and sufficient boundary range hypothesis `∀ z : K, φ z ∈ T` (alongside the unit-ball specialization `Papers.arxiv_2511_06543.exists_diskAlgebra_extension_closedBall` for $\varphi \in BC(K)$).

2. **Unphased Singular Inner Function Formula in Section 2.4 (Theorem 2.8, `Blaschke.tex`, lines 350–360, `arXiv:2511.06543v1`)**
   - **Source statement**: Line 351 recalls singular inner functions as elements $S \in \mathcal{S}$ of the unphased form $S(z) = \exp\bigl(-\int_{\mathbb{T}} \frac{w + z}{w - z}\, d\mu(w)\bigr)$ for a singular positive Borel measure $\mu$ on $\mathbb{T}$, omitting the standard unimodular constant factor $u \in \mathbb{T}$, and Theorem 2.8 asserts simultaneous approximation on $K \subseteq \mathbb{T}$ and compact $L \subseteq \mathbb{D}$ of arbitrary $f \in \mathcal{S}$ by such functions.
   - **Statement discrepancy & counterexample**: Every unphased function $S(z) = \exp\bigl(-\int_{\mathbb{T}} \frac{w + z}{w - z}\, d\mu(w)\bigr)$ evaluates at the origin to $S(0) = \exp(-\mu(\mathbb{T})) \in (0, 1]$, hence satisfies $\|S(0) - (-1)\| = \exp(-\mu(\mathbb{T})) + 1 > 1$. Taking $K = \{1\}$, $L = \{0\}$, $\varphi_1 = \varphi_2 \equiv 1$, $f \equiv -1 \in \mathcal{S}$, and $\varepsilon = 1$ refutes both parts (a) and (b) when restricted to unphased singular inner functions. Notice that the paper's own proof on line 369 defines $S := \exp\bigl(\frac{B + 1}{B - 1}\bigr)$ for a finite Blaschke product $B$, whose Herglotz representation carries the unimodular phase factor $\exp\bigl(i\,\mathrm{Im}\frac{B(0) + 1}{B(0) - 1}\bigr) \in \mathbb{T}$.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2511_06543.not_sim_approx_sing_a_without_phase` and `Papers.arxiv_2511_06543.not_sim_approx_sing_b_without_phase` (`Papers/arxiv_2511_06543/SingularInnerBase.lean`).
   - **Amended theorems**: Using the standard phased definition `Papers.arxiv_2511_06543.IsSingularInnerOnDisc` (`S(z) = u \exp(-\mu.\mathrm{herglotzTransform}(z))` with $u \in \mathbb{T}$, finite $\mu \perp m_{\mathbb{T}}$), both parts hold unconditionally as `Papers.arxiv_2511_06543.exists_singularInner_simul_approx_circle`, `Papers.arxiv_2511_06543.exists_singularInner_simul_approx_disc`, and `Papers.arxiv_2511_06543.exists_singularInner_simul_approx` (`Papers/arxiv_2511_06543/SingularInnerBase.lean` and `Papers/arxiv_2511_06543/UniversalSingular.lean`).

## Source & Attribution

- **Title**: *Simultaneous Approximation by Finite Blaschke Products and Bounded Universal Functions*
- **Author(s)**: Konstantinos Maronikolakis
- **Copyright**: Copyright © 2025 Konstantinos Maronikolakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.06543 (`arXiv:2511.06543v1`); arXiv math.CV (2025); *Proceedings of the American Mathematical Society* (2026), DOI: https://doi.org/10.1090/proc/17890
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Highlights

All declarations below are formalized in `namespace Papers.arxiv_2511_06543`:

1. **Canonical Function Spaces, Polish/Baire Topologies & Arclength-Zero Geometry (`Defs.lean`)**:
   - Models the closed unit ball $\mathcal{B}$ of $H^\infty(\mathbb{D})$ (`unitBallHInfty`) and its zero-free subset $\mathcal{S}$ (`zeroFreeUnitBallHInfty`) inside $C(B(0, 1), \mathbb{C})$ under the locally uniform topology, proving Montel compactness (`isCompact_unitBallHInfty`) and Polish/Baire instances (`polishSpace_unitBallHInfty`, `polishSpace_zeroFreeUnitBallHInfty`).
   - Formalizes finite Blaschke products (`IsFiniteBlaschkeProduct`, `isFiniteBlaschkeProduct_iff_finProd`), infinite Blaschke products (`IsInfiniteBlaschkeProduct` with infinitely many zeros in $B(0, 1)$), singular inner functions (`singularInnerFunc`, `IsSingularInnerOnDisc`), radial cluster sets (`radialClusterSet`, proved nonempty, compact, and connected in $\overline{B(0, 1)}$), universal radial classes $\mathcal{U}_K$ and $\mathcal{U}_K(\rho)$, and continuous/holomorphic logarithms on arclength-zero compact subsets $K \subseteq S^1$ ($\mu_H^1(K) = 0$) and on $B(0, 1)$.
2. **Carathéodory's Theorem, Fisher's Theorem & Unimodular Simultaneous Approximation (`HerglotzBoundary.lean`, `FisherCaratheodory.lean`)**:
   - Proves Carathéodory's theorem (`exists_finiteBlaschke_approx_on_compact_disc`), Hahn–Banach Herglotz boundary separation on compact arclength-zero sets (`exists_herglotz_im_gt_on_measure_zero`), Fisher's theorem on uniform approximation of unimodular continuous functions on $K \subseteq S^1$ (`exists_finiteBlaschke_approx_on_circle`), Proposition 2.3 (`exists_finiteBlaschke_simul_approx_one`), and Theorem 2.1 (`exists_finiteBlaschke_simul_approx_circle`).
3. **Boundary Peak Functions, Rudin–Carleson Extension & Radial Blaschke Approximation (`RudinCarleson.lean`, `DiscSimultaneousApprox.lean`)**:
   - Proves Lemma 2.5 (`exists_diskAlgebra_peak_of_hausdorffMeasure_zero`), Bishop's inductive norm-preserving Rudin–Carleson extension on $\overline{B(0, 1)}$ (`exists_diskAlgebra_extension_closedBall`), and the conformal Rudin–Carleson theorem (`exists_diskAlgebra_extension_of_homeomorph_closedBall`, along with Note #1 counterexample `not_rudin_carleson_without_mapsTo`).
   - Proves Lemma 2.6 (`exists_diskAlgebra_approx_one_off_open`), Proposition 2.7 (`exists_diskAlgebra_approx_of_norm_one_on`), and Theorem 2.2 (`exists_finiteBlaschke_simul_approx_disc`).
4. **Singular Inner Simultaneous Approximation & Universal Radial Functions (`SingularInnerBase.lean`, `UniversalBlaschke.lean`, `UniversalSingular.lean`)**:
   - Proves that every finite Blaschke product induces a singular inner function via $z \mapsto \exp((B(z) + 1)/(B(z) - 1))$ (`isSingularInnerOnDisc_exp_cayley_finiteBlaschke`), establishes countable product closure for singular inner functions (`isSingularInnerOnDisc_of_tendsto_prod`), and proves both parts of Theorem 2.8 (`exists_singularInner_simul_approx`, alongside Note #2 counterexamples `not_sim_approx_sing_a_without_phase` and `not_sim_approx_sing_b_without_phase`).
   - Proves Proposition 3.2 (`exists_infiniteBlaschkeProduct_mem_universalRadialClass_singleton_one`), all four parts of Theorem 3.3 (`universalRadialClass_main`), the prescribed-sequence generalisation for $\mathcal{U}_K(\rho)$ (`universalRadialSeqClass_main`), and the non-degenerate intended-domain joint non-vacuity witness (`intended_domain_joint_nonvacuity`).

## Source-to-Lean Correspondence

| Paper Item (`Blaschke.tex`, `arXiv:2511.06543v1`) | Lean Module(s) | Key Declarations (`Papers.arxiv_2511_06543.*`) |
|:--- |:--- |:--- |
| Sec. 1 & Sec. 3 definitions ($\mathcal{B}$, $\mathcal{S}$, $BC(K)$, finite/infinite Blaschke products, singular inner functions, Polish spaces, cluster sets, $\mathcal{U}_K$, $\mathcal{U}_K(\rho)$) | `Defs.lean` | `unitBallHInfty`, `zeroFreeUnitBallHInfty`, `unitBallContinuousOn`, `IsFiniteBlaschkeProduct`, `IsInfiniteBlaschkeProduct`, `IsSingularInnerOnDisc`, `polishSpace_unitBallHInfty`, `polishSpace_zeroFreeUnitBallHInfty`, `radialClusterSet`, `isCompact_isConnected_radialClusterSet_of_mem_unitBallHInfty`, `universalRadialClass`, `universalRadialSeqClass` |
| Fisher's Theorem (Section 2.1, lines 144–147) | `HerglotzBoundary.lean`, `FisherCaratheodory.lean` | `exists_herglotz_im_gt_on_measure_zero`, `exists_finiteBlaschke_approx_on_circle` |
| Rudin–Carleson Theorem (Section 2.1, lines 149–152) | `RudinCarleson.lean` | `exists_diskAlgebra_extension_closedBall`, `exists_diskAlgebra_extension_of_homeomorph_closedBall`, `not_rudin_carleson_without_mapsTo` |
| Carathéodory's Theorem (Section 2.1, lines 157–160) | `HerglotzBoundary.lean` | `exists_finiteBlaschke_approx_on_compact_disc` |
| Theorem 2.1 & Proposition 2.3 (lines 162–165, 174–218) | `FisherCaratheodory.lean` | `exists_finiteBlaschke_simul_approx_one`, `exists_finiteBlaschke_simul_approx_circle` |
| Lemma 2.5 (lines 221–275) | `RudinCarleson.lean` | `exists_diskAlgebra_peak_norm_le_one_of_hausdorffMeasure_zero`, `exists_diskAlgebra_peak_of_hausdorffMeasure_zero` |
| Lemma 2.6, Proposition 2.7 & Theorem 2.2 (lines 167–170, 276–348) | `DiscSimultaneousApprox.lean` | `exists_diskAlgebra_approx_one_off_open`, `exists_diskAlgebra_approx_of_norm_one_on`, `exists_finiteBlaschke_simul_approx_disc` |
| Theorem 2.8 (lines 353–370) | `SingularInnerBase.lean`, `UniversalSingular.lean` | `exists_singularInner_simul_approx_circle`, `exists_singularInner_simul_approx_disc`, `exists_singularInner_simul_approx`, `not_sim_approx_sing_a_without_phase`, `not_sim_approx_sing_b_without_phase` |
| Proposition 3.2, Theorem 3.3 & $\mathcal{U}_K(\rho)$ generalisation (lines 386–474) | `UniversalBlaschke.lean`, `UniversalSingular.lean` | `exists_infiniteBlaschkeProduct_mem_universalRadialClass_singleton_one`, `isGDelta_dense_universalRadialClass`, `exists_infiniteBlaschkeProduct_mem_universalRadialClass`, `isGDelta_dense_universalRadialClass_zeroFree`, `exists_singularInner_mem_universalRadialClass`, `universalRadialClass_main`, `universalRadialSeqClass_main` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv_2511_06543/Defs.lean` | 1,179 |
| `Papers/arxiv_2511_06543/RudinCarleson.lean` | 1,481 |
| `Papers/arxiv_2511_06543/HerglotzBoundary.lean` | 1,129 |
| `Papers/arxiv_2511_06543/FisherCaratheodory.lean` | 968 |
| `Papers/arxiv_2511_06543/SingularInnerBase.lean` | 1,093 |
| `Papers/arxiv_2511_06543/DiscSimultaneousApprox.lean` | 362 |
| `Papers/arxiv_2511_06543/UniversalBlaschke.lean` | 1,255 |
| `Papers/arxiv_2511_06543/UniversalSingular.lean` | 1,174 |
| `Papers/arxiv_2511_06543.lean` | 112 |
| **Total (`Papers/arxiv_2511_06543*`)** | **8,753** |
