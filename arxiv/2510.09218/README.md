# Partial Self-Correction in Layer Codes (`arXiv:2510.09218`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Dominic J. Williamson,
*Partial Self-Correction in Layer Codes* (`arXiv:2510.09218`), proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live in `namespace Papers.arxiv_2510_09218` and are exported via the root module
`Papers.arxiv_2510_09218` (`Papers/arxiv_2510_09218.lean`).

## Source & Attribution

- **Title**: *Partial Self-Correction in Layer Codes*
- **Author(s)**: Dominic J. Williamson
- **Copyright**: Copyright © 2025 Dominic J. Williamson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.09218 (`arXiv:2510.09218v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture & Upstream Carriers

The formalization reuses canonical upstream carriers from `PaperLib`
(`InformationTheory.Coding.CSSCode`, `InformationTheory.Coding.PauliOp`,
`QuantumCoding.CSSCode.repetitionParityCheck`, `hgpHX`, `hgpHZ`), `TauCeti`
(`InformationTheory.Coding.hammingNorm`, `Matrix.generatedBy`, `Matrix.checkedBy`), `Cslib`
(`Cslib.Quantum.IsDensityMatrix`), `CslibFrontier` (`Matrix.traceNorm`,
`Matrix.traceNorm_eq_max_re_trace`, `Matrix.re_trace_conjTranspose_mul_le_traceNorm`,
`Matrix.PosSemidef.trace_mul_nonneg`), and `Mathlib`.

| Module | Role |
| :--- | :--- |
| `Papers/arxiv_2510_09218.lean` | Root umbrella re-exporting all submodules |
| `SurfaceLayer.lean` | Hypergraph-product blue/grey/red surface-code layers, homological kernels, cut bounds |
| `LayerCode.lean` | 3D extended Layer Code (`layerCode`), green-defect cancellation, $X \leftrightarrow Z$ duality |
| `LayerCodeProps.lean` | Logical dimension `k_LC = k_in`, weight `≤ 6`, degree `≤ 4`, exact check count |
| `Decoder.lean` | 4-stage Concatenated Matching Decoder (**Algorithm 1**), **Remark 2**, decoding iff |
| `DecoderBounds.lean` | Dual $Z$-sector and full Pauli CMD, quantitative energy barrier and quadratic distance |
| `StabilizerHamiltonian.lean` | CSS stabilizer Hamiltonian `cssHamiltonian`, syndrome projectors, Chernoff tail bound |
| `DaviesBath.lean` | Weak-coupling Davies master equation, Gibbs stationarity, positivity, thermal domination |
| `ThermalMemoryBound.lean` | Complete Bravyi–Haah (2013) Section V.B thermal memory-error bound (**Appendix A**) |
| `MainResults.lean` | `GoodQuantumTannerFamily`, **Lemma 1**, **Lemma 2**, **Theorem 1**, and **Corollaries** |
| `Witnesses.lean` | Non-degenerate joint-satisfiability witnesses (`[[4,2,2]]`, `[[7,2,2]]`, Steane) and note witnesses |

## Paper-to-Lean Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Layer Code construction, parameters & locality (`main.tex:109-119`, `183`, `206`, `215`) | `layerCode`, `layerCode_numLogicalQubits`, `layerCode_xCheckWeight_le_six`, `layerCode_zCheckWeight_le_six`, `layerCode_xCheckDegree_le_four`, `layerCode_zCheckDegree_le_four`, `layerCode_card_checks_eq`, `layerCode_numLogicalQubits_linear`, `layerCode_card_checks_le_cube` | Input finite `CSSCode rowX rowZ Q` with injective bounding-box `LayerCoords rowX Q rowZ Lx Ly Lz` (all typeclasses `[Fintype]`/`[DecidableEq]` inferred directly); family versions use `GoodQuantumTannerFamily` with `L_i ≥ 1`. | Exact CSS orthogonality `hX * hZᵀ = 0`, `k_LC = k_in` with `r₀ L ≤ k_LC ≤ 2 L`, check weight `≤ 6`, qubit degree `≤ 4`, exact check count, and `N_LC ≤ 28 L^3`. | Canonical `InformationTheory.Coding.CSSCode`, `QuantumCoding.CSSCode` hypergraph products, `hammingNorm`, `toStabilizerCode.numLogicalQubits`. | Non-degenerate `[[4,2,2]]` witness `fourTwoTwo_layerCode_witness` and Steane family `steaneFamily`; exact `k_LC = k_in` avoids rank truncation; `L ≥ 1` guards `28 L^3`. | `FAITHFUL` |
| Algorithm 1 & Remark 2 (`alg:CMD`, `main.tex:252-312`, `345`) | `cmdStage1Blue`, `cmdStage2Grey`, `cmdStage3Parity`, `cmdStage3Flip`, `cmdStage4Red`, `cmdXDecoder`, `cmdZDecoder`, `cmdPauliDecoder`, `cmdXDecoder_stage3_valid_syndrome`, `cmdXDecoder_decodes_iff` | Any `CSSCode rowX rowZ Q`, `LayerCoords`, and input `CSSXDecoder C` / `CSSPauliDecoder C` (all instances inferred); Remark 2 takes any Layer Code $X$-error `e`. | 4-stage parallel MWPM + `QTCD` + grey logical-sector flip (`MWPM · MWPM⁻`) + red MWPM returns valid Layer Code correction with zero residual syndrome; Stage 3 red parities always lie in the valid input syndrome space (Remark 2); CMD decodes `e` iff `QTCD` decodes the effective input error. | Genuine minimum-weight preimage matching `mwpmBlue`, `mwpmGrey`, `mwpmGreyFlip`, `mwpmRed`, `CSSPauliDecoder` on `PauliOp`, and `layerCode_dual_*` duality for $Z$-errors. | Verified on `[[4,2,2]]` Layer Code in `fourTwoTwo_layerCode_witness`; totalized `minWeightPreimage` returns `0` on invalid syndromes and satisfies `decode 0 = 0`; valid-syndrome invariance proved via `cmdBlueClean`. | `FAITHFUL` |
| Lemma 1 & Appendix A shift (`Lem:1`, `main.tex:359-370`, `442`) | `cmdPauliDecoder_energyBarrier`, `cmd_energy_barrier_with_shift`, `cmd_energy_barrier` | `GoodQuantumTannerFamily` (uniform LDPC bounds `w, w'`, linear confinement slope `γ > 0` and range `η L`, linear-distance `QTCD` with distance `δ L`, `LayerCoords` on `L × L × L`), any locality `s₀ : ℕ` (and shift `f : ℕ`). | There exist `c > 0` and `L₀ : ℕ` such that Algorithm 1 (`cmdPauliDecoder`) achieves `s₀`-local Pauli energy barrier `⌊c L_i⌋₊` (and shifted barrier `m + f` with `m ≥ c L_i`) for all `L_i ≥ L₀`. Uses sharp worst-case syndrome inflation `K = max(1, w', ⌊w w'/2⌋)` (see Formalization Notes). | `CSSPauliDecoder.HasEnergyBarrier`, `HasLinearXConfinement`, `confinement_implies_xDecoderEnergyBarrier`, `cmdPauliDecoder`, `layerCodeBarrierConst`, `layerCodeMinSize`. | Non-vacuity of `GoodQuantumTannerFamily` witnessed by `steaneFamily`; sharp inflation factor witnessed by `syndrome_inflation_witness`; `max 1 w` guards degenerate `w = 0`. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Lemma 2 (`Lem:2`, Appendix B, `main.tex:475-495`) | `cmdXDecoder_distance`, `cmdPauliDecoder_distance`, `cmd_distance` | `GoodQuantumTannerFamily` (LDPC check-weight bound `w` and linear-distance `QTCD` with `d_QTCD ≥ δ L_i`); quantitative form holds for any `CSSCode`, `LayerCoords`, and `d_cmd` with `4 max(1, w) d_cmd ≤ min(Lx+1, Ly+1, Lz+1) d_in`. | There exists `α > 0` (`α = δ / (4 max(1, w))`) such that Algorithm 1 (`cmdPauliDecoder`) decodes every Pauli error of weight `< ⌊α L_i^2⌋₊` on the extended Layer Code `layerCode (fam.code i) (fam.coords i)`. | `CSSPauliDecoder.HasDistance`, `PauliOp.weight`, `blueLayerCode_cut_weight_bound`, `greyLayerCode_logicalX_weight_ge`, `cmdPauliDecoder`. | Concrete Steane family `steaneFamily` instantiates `cmd_distance`; `max 1 w` avoids division by zero; `X` and `Z` distances combined via exact `layerCode` duality without weakening. | `FAITHFUL` |
| Stabilizer Hamiltonian & Davies Thermal Bath (Appendix A, `main.tex:405-441`) | `cssHamiltonian`, `syndromeProj`, `highEnergyProj`, `DaviesBath`, `masterGen`, `evolveState`, `masterGen_gibbs_eq_zero`, `evolveState_gibbs`, `trace_evolveState`, `evolveState_posSemidef`, `evolveState_isDensityMatrix`, `evolveState_le_gibbs` | Finite `CSSCode rowX rowZ Q`, inverse temperature `β : ℝ`, Hermitian `s₀`-local jump operators with `\Vert A_α \Vert ≤ 1`, Pauli expansion with energy shift `≤ f`, bounded rates `0 ≤ h(α, ω) ≤ hMax` satisfying KMS detailed balance `h(α, -ω) = e^{-β ω} h(α, ω)`. | `cssHamiltonian` has zero-energy code space and unit excitation cost per violated check (corrected sign; see Formalization Notes); `masterGen` annihilates the Gibbs state, preserves trace and positive semidefiniteness, and satisfies `ρ(t) ≤ e^{-β H}` when `ρ₀` lies in the code space. | `PauliOp.toMatrix`, `NormedSpace.exp`, `Cslib.Quantum.IsDensityMatrix`, `Matrix.PosSemidef`, `Matrix.traceNorm`. | Concrete Glauber baths `fourTwoTwoGlauberBath` and `barrierTwoBath` + code-space state `codeSpaceMixedState_witness`; Hamiltonian sign discrepancy witnessed by `fourTwoTwo_hamiltonian_sign_witness`. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Bravyi–Haah Partial Self-Correction & Chernoff Bounds (`eq:prePSC`, `main.tex:144-150`, `444-468`) | `recoveryMap`, `thermal_tail_binomial_bound`, `thermal_tail_chernoff_bound`, `bravyi_haah_memory_error_bound`, `bravyi_haah_chernoff_memory_error_bound` | `DaviesBath C β s₀ f hMax α` (`hMax ≥ 0`), `CSSPauliDecoder C` with `s₀`-local energy barrier `m + f`, `β ≥ 0`, `a ≥ 0`, code-space density matrix `ρ₀`, `t ≥ 0`. | `\Vert ρ₀ - Φ_ec(ρ(t)) \Vert₁ ≤ 4 (2 f + 1) hMax \lvert α \rvert t · Re Tr(Q_m e^{-β H_C}) ≤ 4 (2 f + 1) hMax \lvert α \rvert t · 2^k e^{-a β m} (1 + e^{-(1-a) β})^N`. | `recoveryMap`, `evolveState`, `highEnergyProj`, `Matrix.traceNorm`, `Cslib.Quantum.IsDensityMatrix`, `CSSCode.toStabilizerCode.numLogicalQubits`. | Non-degenerate `m = 1, f = 1` witness `barrierTwo_chernoff_bound_witness` on duplicate-free `[[7,2,2]]` `barrierTwoCode` with `barrierTwoBath`; recovery map uses single `R(S) Π_S ρ Π_S R(S)ᴴ` (see Formalization Notes). | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Theorem 1 (`thm:1`, `main.tex:171-184`) | `partial_self_correction_layer_codes_explicit`, `partial_self_correction_layer_codes` | `GoodQuantumTannerFamily`, bath parameters `s₀, f : ℕ`, `hMax ≥ 0`, `bathDensity ≥ 0`; existentially produces universal `r, c, v, C₀ > 0` and `L₀ : ℕ` independent of `β, a, i, ρ₀, t`, then quantifies over all `β ≥ 0`, `0 < a < 1`, `L₀ ≤ L_i ≤ v^{-1/3} exp((1-a) β / 3)`, local Davies bath with `\lvert α \rvert ≤ bathDensity · N`, code-space `ρ₀`, `t ≥ 0`. | `\Vert ρ₀ - Φ_ec(ρ(t)) \Vert₁ ≤ C₀ t exp(-(a c β - r log 2) L_i + 3 log L_i)` with `r = 2`, `v = 28`, `c = layerCodeBarrierConst fam`, and `Φ_ec` using Algorithm 1 (`cmdPauliDecoder`). Upper bound `k_LC ≤ r L` proved directly (see Formalization Notes). | `GoodQuantumTannerFamily`, `layerCode`, `cmdPauliDecoder`, `DaviesBath`, `recoveryMap`, `evolveState`, `Matrix.traceNorm`. | Joint satisfiability of family + scaling regime witnessed by `steaneFamily` and `scaling_regimes_jointly_satisfiable`; upper-vs-lower entropy direction witnessed by `entropy_bound_direction_witness`. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Corollary — Layer Code memory time (`main.tex:188-194`, Eq. (191)) | `layer_code_memory_time` | Same hypotheses as `partial_self_correction_layer_codes_explicit`, target error `ε : ℝ`, and `0 ≤ t ≤ (ε / C₀) exp((a c β - r log 2) L_i - 3 log L_i)`. | `\Vert ρ₀ - Φ_ec(ρ(t)) \Vert₁ ≤ ε`. | `partial_self_correction_layer_codes_explicit`, `layerCodeErrorPrefactor`, `layerCodeBarrierConst`, `layerCodeRateUpperConst`. | `layerCodeErrorPrefactor ≥ 1` ensures `C₀ > 0` without extra positivity binder; scaling window jointly inhabited by `scaling_regimes_jointly_satisfiable`. | `FAITHFUL` |
| Corollary — Optimal-size double-exponential memory time (`main.tex:195-202`, Eq. (198)) | `layer_code_memory_time_optimal` | `GoodQuantumTannerFamily`, `hMax ≥ 0`, `bathDensity ≥ 0`, `0 < a < 1`, `0 < κ₁`; produces explicit `β₀ : ℝ` so for all `β ≥ β₀`, `ε > 0`, `κ₁ exp((1-a) β / 3) ≤ L_i ≤ v^{-1/3} exp((1-a) β / 3)`, local bath, code-space `ρ₀`. | For all `0 ≤ t ≤ (ε / C₀) exp((κ₁ / 2) a c β exp((1-a) β / 3))`, `\Vert ρ₀ - Φ_ec(ρ(t)) \Vert₁ ≤ ε`. | `partial_self_correction_layer_codes_explicit`, `layerCodeErrorPrefactor`, `layerCodeBarrierConst`, `layerCodeVolumeConst`. | Joint satisfiability of the window `κ₁ exp((1-a) β / 3) ≤ L ≤ v^{-1/3} exp((1-a) β / 3)` for `0 < κ₁ < v^{-1/3}` proved in `scaling_regimes_jointly_satisfiable`. | `FAITHFUL` |
| Improved looser-regime scaling (`main.tex:210-227`, Eqs. (213)–(226)) | `layer_code_memory_time_improved` | `GoodQuantumTannerFamily`, `hMax ≥ 0`, `bathDensity ≥ 0`, `0 < a < 1`, `0 < κ₁`, `κ₂ ≤ 1/2`; produces explicit `β₀ : ℝ` so for all `β ≥ β₀`, `ε > 0`, `κ₁ √(a c β / v) exp((1-a) β / 2) ≤ L_i ≤ κ₂ √(a c β / v) exp((1-a) β / 2)`, local bath, code-space `ρ₀`. | For all `0 ≤ t ≤ (ε / C₀) exp((κ₁ / 2) √(v⁻¹ (a c)^3) β^{3/2} exp((1-a) β / 2))`, `\Vert ρ₀ - Φ_ec(ρ(t)) \Vert₁ ≤ ε`. | `layerCode_unified_memory_error_bound`, `layerCodeErrorPrefactor`, `layerCodeBarrierConst`, `layerCodeVolumeConst`. | Joint satisfiability of the looser window for `0 < κ₁ < κ₂ ≤ 1/2` proved in `scaling_regimes_jointly_satisfiable`; `β ≥ β₀` guarantees `β > 0` for real power `β^{3/2}`. | `FAITHFUL` |

## Formalization Notes

During formalization of `main.tex` (`arXiv:2510.09218`), four minor
notational or constant discrepancies in the source text were noted and resolved while preserving
every headline theorem and scaling law. Each note is backed by a compiling witness in
`Papers/arxiv_2510_09218/Witnesses.lean` under standard Lean axioms.

1. **Stabilizer Hamiltonian sign (`main.tex:407` vs. `main.tex:410-411`)**:
   Equation (407) writes $H_{\mathcal{C}} = -\sum_i \frac{1}{2}(\mathbb{1} - c_i^X) - \sum_j \frac{1}{2}(\mathbb{1} - c_j^Z)$
   with leading minus signs, whereas lines 410–411 immediately specify that the code space has
   energy $0$ and each violated check costs $+1$ unit of energy (making $H_{\mathcal{C}}$ positive
   semidefinite, as required for thermal suppression by $e^{-\beta H_{\mathcal{C}}}$). The
   formalization uses the positive-semidefinite convention
   `cssHamiltonian C = ∑_i (1/2)(1 - c_i^X) + ∑_j (1/2)(1 - c_j^Z)`. The discrepancy on a violated
   syndrome of the `[[4, 2, 2]]` code is witnessed by
   `Papers.arxiv_2510_09218.fourTwoTwo_hamiltonian_sign_witness`.
2. **Worst-case syndrome-inflation constant in Lemma 1 (`main.tex:366`)**:
   The proof of Lemma 1 states that mapping a Layer Code error sequence of energy penalty
   $\varepsilon$ to the input code via Stage 3 of Algorithm 1 inflates the energy penalty by at
   most $\varepsilon' \le \frac{w w'}{4} \varepsilon$, where $w$ is the maximum input check weight
   and $w'$ is the maximum input qubit degree. On a single-qubit error in a grey layer creating a
   single red-layer syndrome ($\varepsilon = 1$) for an input code with $w = 2, w' = 1$, the
   effective input syndrome has weight $\varepsilon' = 1 > \frac{2 \cdot 1}{4} \cdot 1 = \frac{1}{2}$,
   as witnessed by `Papers.arxiv_2510_09218.syndrome_inflation_witness`. In general, a blue
   syndrome can contribute up to $\lfloor w w' / 2 \rfloor$ to the Stage-3 red parities and a grey
   syndrome up to $w'$, while a red syndrome contributes $1$; formalizing the exact bound
   $\varepsilon' \le \max(1, w', \lfloor w w' / 2 \rfloor) \varepsilon$
   (`layerCodePenaltyInflation`, `cmdPauliDecoder_energyBarrier`) preserves the linear energy
   barrier $m = \Omega(L)$ and all downstream scaling results of Theorem 1 and its Corollaries.
3. **Direction of the logical-qubit bound in Theorem 1 (`main.tex:183`)**:
   The proof of Theorem 1 cites $k(L) \ge r L$ when substituting into $2^k e^{-a \beta m}$ to
   obtain $e^{-(a c \beta - r \log 2) L + 3 \log L}$. Because $2^k$ appears with a positive sign in
   the upper bound, bounding $2^k \le 2^{r L}$ requires an upper bound $k(L) \le r L$ rather than a
   lower bound alone (witnessed arithmetically by
   `Papers.arxiv_2510_09218.entropy_bound_direction_witness`). For any Layer Code embedded in an
   $L \times L \times L$ bounding box with $L \ge 1$, the injectivity of grey-layer $y$-coordinates
   automatically gives $k_{\mathrm{LC}} = k_{\mathrm{in}} \le |Q| \le L + 1 \le 2 L$
   (`layerCode_numLogicalQubits_linear`, `layerCodeRateUpperConst = 2`), so both the lower bound
   $k_{\mathrm{LC}} \ge r_0 L$ (encoding-rate goodness) and the upper bound $k_{\mathrm{LC}} \le 2 L$
   (needed for Theorem 1) hold unconditionally without additional hypotheses.
4. **Recovery channel notation (`main.tex:446` vs. `main.tex:448`)**:
   Equation (446) writes $\Phi_{\mathrm{ec}}(\rho) = \sum_S R(S) P_{\mathrm{ec}}(S) \Pi_S \rho \Pi_S P_{\mathrm{ec}}(S)$
   with both $R(S)$ and $P_{\mathrm{ec}}(S)$ on the left, while line 448 clarifies that $P_{\mathrm{ec}}(S)$
   is the single Pauli correction operator returned as $R$ by Algorithm 1 (which would otherwise not
   be trace-preserving or Hermitian-preserving unless $R(S)$ is omitted or $R(S) = P_{\mathrm{ec}}(S)^\dagger$
   is moved to the right). The formalization uses the standard CPTP form
   `recoveryMap C dec ρ = ∑_s (dec.decode s).toMatrix * syndromeProj C s * ρ * syndromeProj C s * (dec.decode s).toMatrixᴴ`.
