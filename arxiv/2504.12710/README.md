# Quantum Circuit Synthesis with Qudit Phase Gadget Method (`arXiv:2504.12710`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Shuai Yang, Lihao Xu, Guojing Tian, and Xiaoming Sun,
*Quantum circuit synthesis with qudit phase gadget method* (`arXiv:2504.12710`).

Every formal definition, lemma, corollary, algorithm, and worked example in `main.tex` is
formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with
zero `sorry`s and zero megatheorems, subject to the scope boundaries and repairs explicitly
documented in `## Formalization Notes` (notably, Lemma 1's unproved `O(d^n)` classical
running-time clause at `main.tex:346`, the empirical plots of Section 3.5 at `main.tex:437-463`,
and the informal QSP/CQSP multi-regime complexity remarks at `main.tex:624-628` are outside the
formalized scope). All declarations live under `namespace Papers.arxiv_2504_12710` across the 14
modules under `Papers/arxiv_2504_12710/`.

The qudit phase-gadget parameter transform and all downstream synthesis algorithms require prime
qudit dimension `d` (`[Fact (Nat.Prime d)]`, as `ZMod d` must be a field; compiling counterexamples
at every composite `d ≥ 4` and specifically `d = 4` are provided in `## Formalization Notes`).
Corollary 1 and Lemma 5 are proved both in fixed-prime-`d` form (matching the paper's stated
asymptotic bounds) and in explicit uniform-in-`(d, n, m)` form.

## Source & Attribution

- **Title**: *Quantum circuit synthesis with qudit phase gadget method*
- **Author(s)**: Shuai Yang, Lihao Xu, Guojing Tian, Xiaoming Sun
- **Copyright**: Copyright © 2025 Shuai Yang, Lihao Xu, Guojing Tian, Xiaoming Sun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.12710 (`arXiv:2504.12710v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- `Papers/arxiv_2504_12710/Defs.lean` — `QuditState d n`, diagonal unitaries `diagUnitary`,
  permutation unitaries `permUnitary`, elementary gates (`phaseGate`, `rzGate`, `quditZ`, `quditX`,
  `quditNeg`, `quditMul`, `twoLevelHadamard`, `twoLevelPhase`, `sumGateMat`), wire placement
  `placeSingle`, and zero-padded ancilla embeddings `embedState`.
- `Papers/arxiv_2504_12710/Circuits.lean` — layered circuit model (`QuditGate`, `QuditLayer`,
  `QuditCircuit`), exact depth/size/`SUM_d`-count/adjoint semantics, clean-ancilla predicates
  (`ImplementsUnitaryOnData`, `PreparesStateOnData`), phase gadgets `phaseGadget`, projective
  representatives `projReps`, and affine-phase state tracker `Tracks`.
- `Papers/arxiv_2504_12710/PhaseGadget.lean` — phase-gadget algebra, linear `SUM_d` conjugation
  `linearSumCircuit`, exponential Pauli-product decomposition, transform matrices `transMatA` /
  `transMatB`, Lemma 1 (structural phase-gadget decomposition), algebraic `d`-ary DFT factorization
  `transMatB_mulVec_eq_dft`, and compiling counterexamples for composite `d ≥ 4` (including
  `d = 4`) and `d = 3`.
- `Papers/arxiv_2504_12710/GrayCode.lean` — `d`-ary `n`-digit Gray code `dAryGrayCode`, Lemma 3,
  verified 3-ary 2-digit cycle, cyclic-shift parallel Gray sweeps `parallelGraySweep`,
  Algorithm 1 (`diagGrayCircuit`), and Lemma 2.
- `Papers/arxiv_2504_12710/Connectivity.lean` — stair-like nearest-neighbor `SUM_d` circuits
  `stairSumCircuit`, connected prefix ordering `exists_connected_prefix_order`, and Section 3.6
  connectivity-restricted diagonal unitary synthesis `connectivity_diagUnitary_synthesis`.
- `Papers/arxiv_2504_12710/LowDepthAux.lean` — disjoint circuit zipping, logarithmic-depth
  fan-out trees `fanoutTree`, invertible linear-layer synthesis `exists_gl_circuit`, and Singer
  projective partitioning `exists_projReps_singer_partition`.
- `Papers/arxiv_2504_12710/LowDepthDiagTree.lean` — prefix-tree basis synthesis and the
  large-ancilla regime (`4 * d^(n-1) ≤ m`, Case 2) of Section 3.4.
- `Papers/arxiv_2504_12710/LowDepthDiagCase1.lean` — `n = 1` (Case 0) and small-ancilla
  (`m < 20 * n`, Case 1) regimes of Section 3.4.
- `Papers/arxiv_2504_12710/LowDepthDiagCase3Aux.lean` — parallel fan-out, stride-loop sweeps, and
  subcase A of the intermediate-ancilla regime (`20 * n ≤ m < 4 * d^(n-1)`).
- `Papers/arxiv_2504_12710/LowDepthDiag.lean` — intermediate-ancilla Case 3 and unified Section 3.4
  low-depth diagonal synthesis `lowDepth_diagUnitary_synthesis` and
  `lowDepth_diagUnitary_synthesis_real`.
- `Papers/arxiv_2504_12710/StatePrepAux.lean` — subsystem unitary/circuit lifting (`liftUnitary`,
  `liftCircuit`, `embedDataWithAncilla`) and exact single-qudit binary Givens splitting trees
  (`stageGivens_tree_prod`).
- `Papers/arxiv_2504_12710/StatePrep.lean` — `d`-ary amplitude tree `treeAmp`, Algorithms 2–3
  (`statePrepUnitary`), exact state preparation `statePrepUnitary_ket_zero`, Section 4.1 2-qutrit
  example (`example_twoQutrit_tree`), Corollary 1 (`corollary1_statePrep_unitary`,
  `corollary1_statePrep_uniform`, `corollary1_statePrep_fixed_d`), and connectivity-restricted
  state preparation (`connectivity_statePrep`).
- `Papers/arxiv_2504_12710/LowerBound.lean` — canonical spherical Haar measure
  `quditStateHaarMeasure`, Sard-to-sphere null-set bridge `toSphere_eq_zero_of_differentiable_cone`,
  backward light-cone wire reduction `exists_lightCone_slice`, and Corollary 2 in both counting and
  light-cone forms for phase-gate and arbitrary single-qudit gate sets.
- `Papers/arxiv_2504_12710/Householder.lean` — quantum Householder reflections `qhr`, conjugation
  identity `qhr_eq_conj_statePrep`, Lemma 4 (`lemma4_unitary_eq_prod_qhr`,
  `lemma4_quditUnitary_eq_prod_qhr`), Lemma 5 (`lemma5_unitary_synthesis`,
  `lemma5_unitary_synthesis_uniform`, `lemma5_unitary_synthesis_fixed_d`), connectivity-restricted
  general unitary synthesis (`connectivity_unitary_synthesis`), Cayley+Sard unitary size lower bound
  (`not_connectivity_unitary_O_d_pow_n_sub_one`), and intended-domain non-vacuity witness
  (`witness_intended_domain_nonvacuity`).

## Upstream Reuse

- **Cslib (`Cslib.Quantum`)**: `Cslib.Quantum.ket` and `Cslib.Quantum.unitaryEquiv` for
  computational basis states and unitary linear-isometry actions on `EuclideanSpace ℂ _`.
- **TauCeti (`TauCeti.Analysis.Calculus.Sard.LowDimension`)**:
  `Differentiable.addHaar_range_eq_zero_of_finrank_lt_finrank` and
  `DifferentiableOn.addHaar_image_eq_zero_of_finrank_lt_finrank` for the measure-theoretic lower
  bounds in `LowerBound.lean` and `Householder.lean`.
- **Mathlib**: `Matrix.unitaryGroup`, `EuclideanSpace`, `ZMod`, `SimpleGraph.Connected`,
  `MeasureTheory.Measure.toSphere`, `Module.finBasis`, `Nat.clog`, and `Real.logb`.

## Formalized Results

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Section 2.1–2.2 & 3.2 elementary gates, `L_s`, `P_{α,s,t}` (`main.tex:131-235, 309-343`) | `Papers.arxiv_2504_12710.phaseGadget_eq_linearSumCircuit_conj`, `phaseGadget_comm`, `phaseGadget_mul_same`, `phaseGadget_scale_unit`, `phaseGadget_reduce_nonzero`, `phaseGadget_reduce_zero` | `[NeZero d]` for `phaseGadget_comm`, `phaseGadget_mul_same`, `phaseGadget_scale_unit` (with unit `k : (ZMod d)ˣ`), and `phaseGadget_eq_linearSumCircuit_conj` (with `s tgt = 1`, implicit in `main.tex:158-160`); `[Fact (Nat.Prime d)]` for `phaseGadget_reduce_nonzero` (`t ≠ 0`) and `phaseGadget_reduce_zero` (`t = 0`); `s : Fin n → ZMod d`, `α : ℝ`. | Exact unitary conjugation `P_{α,s,t} = L_s⁻¹ · R_{d,z}(α,t) · L_s` and all commutation, merging, scaling, and `t=0` / `t≠0` reduction identities. | `QuditState`, `phaseGadget`, `linearSumCircuit`, `QuditCircuit.eval`, `Cslib.Quantum.ket`, `Cslib.Quantum.unitaryEquiv`. | Genuine `Matrix.unitaryGroup` & `EuclideanSpace` carriers; non-vacuous at `d = 3, n = 2`; zero junk values. | `FAITHFUL` |
| Section 3.2 exponential Pauli-product remark (`main.tex:311`) | `Papers.arxiv_2504_12710.exp_pauli_prod_eq_prod_phaseGadgets`, `exp_pauli_prod_literal_ne_three` | `NeZero d`, `α : ℂ`, `s : Fin n → ZMod d`. Exact match. | Proves `diag(e^{i α ω^{⟨x,s⟩}}) = ∏_j diag(e^{i (α ω^j) δ_j(⟨x,s⟩)})` and disproves the literal `α^j` formula at `d = 3, n = 1, α = 1`. | `Matrix.diagonal`, `Finset.noncommProd`, `Complex.exp`. | Concrete `d = 3` counterexample proved under standard Lean axioms; exact corrected identity proved for all `d, n`. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Lemma 1 (`main.tex:345-386`) | `Papers.arxiv_2504_12710.transMatA_mul_transMatB`, `transMatB_mul_transMatA`, `lemma1_diagUnitary_phaseGadget_decomp`, `lemma1_diagUnitary_phaseGadget_decomp_normalized`, `transMatB_mulVec_eq_dft`, `transMatA_mul_transMatB_ne_one_four`, `not_phaseGadget_S_decomp_four_one`, `not_projReps_span_four_two`, `transMatA_mul_transMatB_ne_one_of_not_prime`, `not_phaseGadget_S_decomp_of_not_prime` | Source assumes general `d`; Lean requires `[Fact (Nat.Prime d)]` because the proof divides in `ZMod d` and every composite `d ≥ 4` fails (`A * B ≠ 1`, `𝒮_1` undecomposable diagonal unitaries, and `d = 4, n = 2` non-spanning `projReps`). Structural decomposition matches once `d` is prime (`transMatB_mulVec_eq_dft` adds `1 ≤ n`); the unproved `O(d^n)` classical runtime clause (`main.tex:346`) is not formalized (see Note 5). | `A * B = 1`, `B * A = 1`, decomposition of every `n`-qudit diagonal unitary into `d^n - 1` phase gadgets over `𝒮_n` (with global phase `β₀`), and algebraic `d`-ary DFT factorization `transMatB_mulVec_eq_dft` for `B *ᵥ β` (uncosted; no classical computation model or runtime bound for `B *ᵥ β` or `A *ᵥ α`). | `transMatA`, `transMatB`, `NonzeroVec`, `phaseGadgetProd`, `diagUnitary`, `dAryDFT`, `IsDiagonalMatrix`. | Compiling counterexamples for all composite `d ≥ 4` and `d = 4` under standard Lean axioms; `d = 3, n = 2` non-vacuous witness in `Householder.lean`; `O(d^n)` runtime gap documented in `## Formalization Notes`. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Algorithm 1 & Lemma 2 (`main.tex:252-305, 391-420`) | `Papers.arxiv_2504_12710.diagGrayCircuit`, `eval_diagGrayCircuit`, `lemma2_diagUnitary_synthesis`, `lemma2_diagUnitary_synthesis_exact`, `lemma2_phaseGadgetList_synthesis` | `[Fact (Nat.Prime d)]`, `1 ≤ n`, `U : Matrix.unitaryGroup (Fin n → ZMod d) ℂ`, `IsDiagonalMatrix U` (or arbitrary list of phase gadgets). | Explicit circuit using only `SUM_d` and `R_{d,z}` gates (plus at most one global phase) with `sumCount C = (d^n - d)/(d - 1) ≤ (d^n - 1)/(d - 1)` `SUM_d` gates and `singleCount C = (d^n - 1)/(d - 1)` `R_{d,z}` gates (or `sumCount C ≤ (d^n - 1)/(d - 1)` with exact `(d^n - d)/(d - 1)` `SUM_d` in `diagGrayCircuit`, plus `(d^n - 1)/(d - 1) + 1` single-qudit gates matching `U` on the nose in `lemma2_diagUnitary_synthesis_exact`). | `diagGrayCircuit`, `QuditCircuit`, `IsRzOrSumGate`, `projReps`, `dAryGrayCode`. | Exact gate-set restriction checked via `QuditCircuit.AllGates`; global phase vs exact equality distinguished explicitly; non-vacuous on `U_diag ≠ 1`. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Lemma 3 (`main.tex:423-428`) | `Papers.arxiv_2504_12710.dAryGrayCode`, `dAryGrayCode_bijective`, `dAryGrayCode_step`, `dAryGrayCode_hammingDist`, `lemma3_dnGraycode`, `grayCode_example_three_two` | `1 < d` (no primality needed for Lemma 3), `1 ≤ n`. | Explicit bijection `Fin (d^n) → (Fin n → ZMod d)` whose cyclic consecutive differences are single standard basis vectors `e_k` (`Hamming distance = 1`), matching `(00, 01, 02, 12, 10, 11, 21, 22, 20)` for `(d, n) = (3, 2)`. | `dAryGrayCode`, `maxPowDiv`, `dAryGrayStep`. | Exact cyclic wrap-around `(b + 1) % d^n` verified; concrete 3-ary 2-digit cycle verified verbatim. | `FAITHFUL` |
| Section 3.4 low-depth diagonal unitary synthesis (`main.tex:431-436`) | `Papers.arxiv_2504_12710.lowDepth_diagUnitary_case0`, `lowDepth_diagUnitary_case1`, `lowDepth_diagUnitary_case2`, `lowDepth_diagUnitary_case3`, `lowDepth_diagUnitary_synthesis`, `lowDepth_diagUnitary_synthesis_real` | `[Fact (Nat.Prime d)]`, `1 ≤ n`, arbitrary `m : ℕ` clean ancillas, `U` diagonal unitary. | Clean-ancilla circuit `C : QuditCircuit d (n + m)` satisfying `ImplementsUnitaryOnData C U`, `depth C ≤ 148000 * (d^(n-1)/(n+m) + n * log₂ d)`, and `size C ≤ 1130 * d^(n-1)`. | `ImplementsUnitaryOnData`, `parallelGraySweep`, `fanoutTree`, `exists_gl_circuit`, `exists_projReps_singer_partition`. | Covers all 4 regimes (`n = 1`, `m < 20n`, `4 d^(n-1) ≤ m`, intermediate) with explicit constants and clean ancilla restoration; non-vacuous at `d = 3, n = 2`. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Section 3.6 connectivity-restricted diagonal synthesis (`main.tex:465-478`) | `Papers.arxiv_2504_12710.stairSumCircuit`, `tracks_stairSumCircuit`, `exists_connected_prefix_order`, `connectivity_diagUnitary_synthesis` | `[Fact (Nat.Prime d)]`, `1 ≤ n`, any connected graph `G : SimpleGraph (Fin n)` (`G.Connected`), `U` diagonal unitary. | Ancilla-free circuit `C : QuditCircuit d n` using only `G`-nearest-neighbor `SUM_d` gates and single-qudit gates with `C.eval = U`, `sumCount C ≤ 24 * d^(n-1)`, and `size C ≤ 50 * d^(n-1)`. | `QuditGate.IsNearestNeighbor`, `stairSumCircuit`, `SimpleGraph.Connected`. | Verified for every connected graph `G` (no topology restriction beyond connectedness); non-vacuous on `K₂` (`d = 3, n = 2`). | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Section 4.1 Algorithms 2–3 & Fig. 10 example (`main.tex:482-615`) | `Papers.arxiv_2504_12710.statePrepLevelUnitary_step`, `statePrepUnitary_ket_zero`, `twoQutritExampleState`, `example_twoQutrit_tree`, `twoQutrit_theta1_ne_unrooted`, `twoQutrit_theta2_ne_unrooted` | `NeZero d`, `e : Fin n ≃ Fin n`, any unit vector `ψ : QuditState d n` (`‖ψ‖ = 1`). | `statePrepUnitary e ψ` maps `|0⟩` exactly to `ψ` via `n` amplitude-tree levels of `⌈log₂ d⌉` binary Givens splitting stages each; verifies Fig. 10 2-qutrit tree norms `(√0.51, √0.46, √0.03)` and angles `θ₃..θ₈`, and witnesses the missing square roots in `θ₁` and `θ₂` at `main.tex:562`. | `treeAmp`, `stagePhaseGate`, `stageHadamardGate`, `stageDiagAngle`, `splitAngle`, `statePrepUnitary`, `twoQutritExampleState`. | Exact equality `C|0⟩ = |ψ⟩` for arbitrary complex phases; zero-norm branches handled cleanly without division-by-zero artifacts. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Section 4.1 Corollary 1 & connectivity state preparation (`main.tex:620-622, 638`) | `Papers.arxiv_2504_12710.corollary1_statePrep_unitary`, `corollary1_statePrep_uniform`, `corollary1_statePrep_fixed_d`, `connectivity_statePrep_unitary`, `connectivity_statePrep` | `[Fact (Nat.Prime d)]`, `1 ≤ n`, `m : ℕ` (or `G.Connected`), `ψ : QuditState d n`, `‖ψ‖ = 1`. | Clean-ancilla preparation in depth `O(d^(n-1) log d / (n + m) + n^2 (log d)^2)` uniformly in `(d, n, m)` (`corollary1_statePrep_uniform`) and `O_d(d^(n-1) log d / (n + m) + n^2 log d)` for each fixed prime `d` (`corollary1_statePrep_fixed_d`); ancilla-free `G`-nearest-neighbor preparation in `O(d^(n-1) log d)` gates (`connectivity_statePrep`). | `PreparesStateOnData`, `ImplementsUnitaryOnData`, `QuditGate.IsNearestNeighbor`, `Real.logb`. | Both fixed-`d` (matching stated formula) and uniform-`(d, n, m)` bounds proved; non-vacuous on `twoQutritExampleState`. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Section 4.1 Corollary 2 (`main.tex:630-634`) | `Papers.arxiv_2504_12710.corollary2_counting_phaseGates`, `corollary2_lightCone_phaseGates`, `corollary2_counting_arbitrarySingle`, `corollary2_lightCone_arbitrarySingle`, `lightCone_bound_of_logb`, `exists_lightCone_slice` | `NeZero d`, `μ.IsAddHaarMeasure`, finite fixed gate set `F` (phase-gate model) or unrestricted `U(d)` gates, depth bound `hD` (`o(d^(n-1)/(n+m))` counting or `o(n log d)` light-cone over all `m : ℕ`). | Spherical Haar measure `μ.toSphere` of preparable unit states is `0` (while `(quditStateHaarMeasure d n).toSphere Set.univ ≠ 0`), proved simultaneously over all `m : ℕ` for the light-cone bound. | `quditStateHaarMeasure`, `MeasureTheory.Measure.toSphere`, `QuditGate.IsPhaseOrFixed`, `QuditGate.SingleSatisfies`, `PreparesStateOnData`. | Genuine spherical Haar measure on `Metric.sphere 0 1`; light-cone bound quantifies over ALL `m : ℕ` inside the null set; non-vacuous at `d = 3, n = 3, D = 1`. | `FAITHFUL` |
| Section 4.2 Lemma 4 (`main.tex:646-652`, Bullock et al. §3.B) | `Papers.arxiv_2504_12710.qhr`, `qhr_eq_conj_statePrep`, `lemma4_unitary_eq_prod_qhr`, `lemma4_quditUnitary_eq_prod_qhr` | Any `N : ℕ` and `U : Matrix.unitaryGroup (Fin N) ℂ` (or `n`-qudit unitary, `NeZero d`). | Constructive decomposition `U = M(v₁; φ₁) ⋯ M(v_N; φ_N)` into `N` (resp. `d^n`) QHRs and exact conjugation identity `M(v; φ) = S_v · diag(e^{iφ δ_{x,x₀}}) · S_v⁻¹`. | `qhr`, `diagUnitary`, `Matrix.unitaryGroup`, `EuclideanSpace`. | Proved unconditionally from scratch (zero megatheorems); verified non-vacuous on non-diagonal `qhr twoQutritExampleState _ π`. | `FAITHFUL` |
| Section 4.2 Lemma 5 (`main.tex:654-656`) | `Papers.arxiv_2504_12710.lemma5_unitary_synthesis`, `lemma5_unitary_synthesis_uniform`, `lemma5_unitary_synthesis_fixed_d` | `[Fact (Nat.Prime d)]`, `1 ≤ n`, `m : ℕ`, `U : Matrix.unitaryGroup (Fin n → ZMod d) ℂ`. | Clean-ancilla implementation `ImplementsUnitaryOnData C U` in depth `O(d^(2n-1) log d / (n + m) + n^2 d^n (log d)^2)` uniformly (`lemma5_unitary_synthesis_uniform`) and `O_d(d^(2n-1) log d / (n + m) + n^2 d^n log d)` for each fixed prime `d` (`lemma5_unitary_synthesis_fixed_d`), size `O(d^(2n-1) log d)`. | `ImplementsUnitaryOnData`, `qhr`, `statePrepUnitary`, `QuditCircuit.adjoint`. | Both fixed-`d` and uniform-`(d, n, m)` forms proved; exact unitary equality on data with ancilla restoration; non-vacuous at `d = 3, n = 2`. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Section 4.2 connectivity-restricted general unitary synthesis (`main.tex:659`) | `Papers.arxiv_2504_12710.connectivity_unitary_synthesis`, `exists_unitary_not_synthesizable_of_size_lt`, `not_connectivity_unitary_O_d_pow_n_sub_one` | `[Fact (Nat.Prime d)]`, `1 ≤ n`, `G.Connected`, `U : Matrix.unitaryGroup (Fin n → ZMod d) ℂ`. | Ancilla-free `G`-nearest-neighbor synthesis of every `n`-qudit unitary in `≤ 168 * max 1 (Nat.clog 2 d) * d^(2n-1)` `SUM_d` gates and `≤ 690 * max 1 (Nat.clog 2 d) * d^(2n-1)` total gates; refutes the prose `O(d^(n-1))` bound for general unitaries via Cayley transform + Sard's theorem. | `QuditGate.IsNearestNeighbor`, `SimpleGraph.Connected`, `QuditCircuit.eval`. | Compiling disproof of `O(d^(n-1))` general-unitary size for every `2 ≤ d` under standard Lean axioms; sharp `O(d^(2n-1) log d)` construction proved. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |

## Formalization Notes

All observations below target compiled text in `main.tex`
(`arXiv:2504.12710`) and are backed by compiling Lean theorems under standard Lean axioms.

1. **Prime qudit dimension `d` in Lemma 1 and downstream algorithms (`main.tex:345-386`,
   Lemma 1, and Sections 3.2–4.2)**:
   Lemma 1 and the subsequent synthesis algorithms are stated for general `d`-level qudits while
   inverting nonzero elements in `ℤ/dℤ` (`inv(s_i(v))` at `main.tex:378` and `inv(t)` at
   `main.tex:341, 417`), which requires `ℤ/dℤ` to be a field (`Nat.Prime d`). The formalization
   proves that primality is necessary for every composite `d ≥ 4` and provides concrete `d = 4`
   counterexamples in `PhaseGadget.lean`:
   - `Papers.arxiv_2504_12710.transMatA_mul_transMatB_ne_one_of_not_prime` (and
     `transMatA_mul_transMatB_ne_one_four`): for every composite `d ≥ 4`, `transMatA d 1 * transMatB d 1 ≠ 1`
     (row `s = d / Nat.minFac d` of `A` vanishes identically in `ZMod d`).
   - `Papers.arxiv_2504_12710.not_phaseGadget_S_decomp_of_not_prime` (and
     `not_phaseGadget_S_decomp_four_one`): for every composite `d ≥ 4`, there is a 1-qudit diagonal
     unitary (`diag(1, 1, -1, 1)` at `d = 4`) that cannot be decomposed into
     `e^{iβ₀} ∏_{s ∈ 𝒮_1} P_{α_s, s, 1}`.
   - `Papers.arxiv_2504_12710.not_projReps_span_four_two`: the `(4^2 - 1)/(4 - 1) = 5` projective
     representatives in `projReps 4 2` do not span all diagonal phase functions on `(ZMod 4)^2`.
   All phase-gadget synthesis results (`transMatA_mul_transMatB`,
   `lemma1_diagUnitary_phaseGadget_decomp`, `lemma2_diagUnitary_synthesis`,
   `lowDepth_diagUnitary_synthesis`, `connectivity_diagUnitary_synthesis`, Corollary 1, Lemma 5,
   and `connectivity_unitary_synthesis`) are proved under the sharp assumption `[Fact (Nat.Prime d)]`,
   while Lemma 3 (`lemma3_dnGraycode`), Corollary 2, and Lemma 4 hold for arbitrary `d`.

2. **Exponential Pauli-product remark in Section 3.2 (`main.tex:311`)**:
   The inline remark at `main.tex:311` writes `e^{iα ∏ Z_j^{s_j}} = ∏_{j ∈ [d]} P_{α^j, s, j}`,
   whereas the eigenvalue of `∏ Z_j^{s_j}` on `|x⟩` is `ω^{⟨x,s⟩}` (`ω = e^{2πi/d}`), giving phase
   weight `α ω^j` rather than `α^j`. `PhaseGadget.lean` witnesses the discrepancy at `d = 3, n = 1,
   α = 1` (`Papers.arxiv_2504_12710.exp_pauli_prod_literal_ne_three`, where the left-hand entry
   has norm `exp(-sin(2π/3)) < 1` while the right-hand entry has norm `1`) and proves the exact
   identity with weights `α ω^j` (`Papers.arxiv_2504_12710.exp_pauli_prod_eq_prod_phaseGadgets`).

3. **2-qutrit splitting angles `θ₁` and `θ₂` in Section 4.1 (`main.tex:562`)**:
   In the worked 2-qutrit example (`main.tex:484-566`, Figure 10), the formulas for `θ₁` and `θ₂`
   at `main.tex:562` omit the square root on the probability ratios (`arccos(0.54)` instead of
   `arccos(√0.54)` for `θ₁`, and `arccos(0.51/0.54)` instead of `arccos(√(0.51/0.54))` for `θ₂`,
   whereas `θ₃..θ₈` at `main.tex:563-566` include the square root). `StatePrep.lean` verifies both
   `Papers.arxiv_2504_12710.twoQutrit_theta1_ne_unrooted` and
   `Papers.arxiv_2504_12710.twoQutrit_theta2_ne_unrooted`, and proves exact synthesis of
   `twoQutritExampleState` together with all tree norms and level-2 angles `θ₃..θ₈` in
   `Papers.arxiv_2504_12710.example_twoQutrit_tree`.

4. **Connectivity-restricted general unitary gate count in Section 4.2 (`main.tex:659`)**:
   The closing remark at `main.tex:659` writes that synthesizing any `n`-qudit unitary `U` under
   connectivity restrictions takes *"at most `O(d^{n-1})` elementary gates"*, which reflects the
   diagonal-unitary bound of Section 3.6 (`connectivity_diagUnitary_synthesis`) rather than the
   general-unitary bound obtained from `d^n` QHRs. Using the Cayley transform on skew-Hermitian
   matrices and Sard's theorem (`TauCeti.Analysis.Calculus.Sard.LowDimension`), `Householder.lean`
   proves `Papers.arxiv_2504_12710.exists_unitary_not_synthesizable_of_size_lt` (no size-`S`
   circuit covers `U(d^n)` whenever `2 d^2 S < d^{2n}`) and
   `Papers.arxiv_2504_12710.not_connectivity_unitary_O_d_pow_n_sub_one` (for every `2 ≤ d` and
   constant `K`, an `O(d^{n-1})` gate bound fails for sufficiently large `n`). The constructive
   nearest-neighbor synthesis of every `n`-qudit unitary on any connected graph `G` is proved in
   `Papers.arxiv_2504_12710.connectivity_unitary_synthesis` with `O(d^{2n-1} log d)` gates.

5. **Unproved `O(d^n)` classical running-time clause in Lemma 1 (`main.tex:346, 349-385`)**:
   The statement of Lemma 1 (`main.tex:345-348`) asserts two conclusions: (i) decomposition of
   any `n`-qudit diagonal unitary into at most `d^n - 1` phase gadgets over `𝒮`, and (ii) *"And
   the transform between `α_Λ` and `β_Λ` can be calculated in `O(d^n)` classical running time."*
   However, the source proof (`main.tex:349-385`) never establishes any classical runtime bound,
   and Algorithm 1 (`main.tex:270-282`) explicitly constructs the `(d^n - 1) × (d^n - 1)` matrix `B`
   and evaluates `B β_U`, which takes `Θ(d^{2n})` operations.
   - `PhaseGadget.lean` formalizes clause (i) (`lemma1_diagUnitary_phaseGadget_decomp`,
     `lemma1_diagUnitary_phaseGadget_decomp_normalized`) under `[Fact (Nat.Prime d)]`, and proves
     the exact algebraic `d`-ary discrete Fourier transform factorization `transMatB_mulVec_eq_dft`
     (`((B *ᵥ β) s : ℂ) = d^{-n} ∑_{k ∈ ZMod d} (ω^{-k} - 1) · dAryDFT βExt (k • s)`).
   - No classical computation model, arithmetic-operation count, or running-time bound is
     formalized for either `B *ᵥ β` or `A *ᵥ α`; `transMatB_mulVec_eq_dft` establishes only the
     algebraic DFT identity.
   - Mathematically, computing `dAryDFT` via a multidimensional radix-`d` FFT takes
     `O(n d^n log d)` (or `O(n d^{n+1})` using `n` axis sweeps of `d^{n-1}` 1D DFTs) operations
     rather than `O(d^n)`, and at `d = 2` the transform reduces to the Walsh–Hadamard transform,
     for which bounded-coefficient linear arithmetic circuits require `Ω(n 2^n)` operations by
     Morgenstern's theorem.

6. **Parameterization & scope notes (not source discrepancies)**:
   - **Fixed-`d` vs. uniform-`(d, n, m)` depth in Corollary 1 and Lemma 5 (`main.tex:620-622,
     654-656`)**: Summing `⌈log₂ d⌉` diagonal-synthesis calls of depth `O(d^ℓ/(ℓ+1+m) + (ℓ+1) log d)`
     over `ℓ = 0, ..., n - 1` yields a second term `O(n^2 (log d)^2)` uniformly in `(d, n, m)`
     (`corollary1_statePrep_uniform`, `lemma5_unitary_synthesis_uniform`), which simplifies to the
     paper's stated `O_d(d^{n-1} log d / (n + m) + n^2 log d)` and
     `O_d(d^{2n-1} log d / (n + m) + n^2 d^n log d)` for every fixed prime `d`
     (`corollary1_statePrep_fixed_d`, `lemma5_unitary_synthesis_fixed_d`).
   - **Section 3.5 numerical plots (`main.tex:437-463`)**: Figures 7 and 8 report empirical
     laptop timing/depth plots for random qutrit diagonals rather than formal theorems and are
     outside the scope of formal proof.
   - **Section 4.1 QSP/CQSP multi-regime complexity remarks (`main.tex:624-628`)**: Following
     Corollary 1, `main.tex:624-628` informally describes an alternative three-part QSP/CQSP method
     adapting Sun et al., Yuan et al., and Rosenthal modulo `d`—claiming large-ancilla QSP depth
     `O(n(n+1) - t(t+1) + (d^n - 1)/(n + m) + n)` and size `O(d^n)` with `t = ⌊log(m/(d+1))⌋`,
     `k`-controlled CQSP depth `O(n + k + d^{n+k-1}/(n + k + m))` and size `O(d^{n+k-1})`, `k = 0`
     QSP depth `Θ(n + d^{n-1}/(n + m))` and size `Θ(d^{n-1})`, and zero-ancilla QSP depth
     `O(d^{n-1}/n)` and size `O(d^{n-1})`. These informal prose remarks appear without proofs or
     theorem environments in `main.tex` and are outside the formalized scope.
