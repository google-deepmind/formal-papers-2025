# Monotonicity of the Laplace Transform for dissipative systems: Magnetic Induction Tomography (`arXiv:2505.08959v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Antonello Tamburrino, Antonio Corbo Esposito, and Gianpaolo Piscitelli,
*"Monotonicity of the Laplace Transform for dissipative systems: Magnetic Induction Tomography"*
(`arXiv:2505.08959v1`, https://arxiv.org/abs/2505.08959; subsequently published in *Inverse Problems*
as *"Monotonicity of the Laplace transform for tomography in dissipative systems"*, DOI
`https://doi.org/10.1088/1361-6420/ae4823`).

All Lean declarations reside inside `namespace Papers.arxiv_2505_08959` and are verified under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom
pillars (`megatheorem`s). Every compiled mathematical definition, space, operator, lemma,
proposition, theorem, and corollary in `Main_02.tex` is formalized, with localized source
discrepancies documented, refuted via 3D Hilbert-space / coaxial-ball counterexamples, and proved in
sharp repaired form in [Formalization Notes](#formalization-notes).

## Modules

| Module | Topic & Key Exports |
| --- | --- |
| [`Papers/arxiv_2505_08959.lean`](Papers/arxiv_2505_08959/) | Root umbrella exporting all eight submodules. |
| [`FunctionSpaces.lean`](Papers/arxiv_2505_08959/FunctionSpaces.lean) | Tangential divergence-free subspace `HL`, orthogonal projection `projHL`, isometric embedding `HL.toHdiv` into `SobolevDiv.HDiv` (`HL.toHdiv_mem_hDiv0Submodule`), smooth azimuthal coil fields `toroidalHL`, and admissible $L^\infty_+$ resistivities `IsAdmissibleResistivity`, `projResistivityOp`, `projResistivityOp_mono`, `projResistivityEquiv`. |
| [`NewtonianPotential.lean`](Papers/arxiv_2505_08959/NewtonianPotential.lean) | Bounded-domain 3D Newtonian integral operator `newtonianOp`, Schur bound, adjoint swap `adjoint_newtonianOp`, compactness `isCompactOperator_newtonianOp`, strict self-positivity `inner_newtonianOp_self_pos`, and coaxial mutual coupling `inner_newtonianOp_coaxial_toroidal_pos`. |
| [`EddyCurrentModes.lean`](Papers/arxiv_2505_08959/EddyCurrentModes.lean) | Compressed MQS spatial operators `projAcc`, `projAcs`, `projAsc`, square-root congruence `projResistivitySqrtEquiv`, compact self-adjoint `reducedEddyOp`, principal relaxation time `tau1` and pole threshold `poleThreshold`, and complete $\eta$-orthonormal generalized eddy-current eigenmodes `eddyTimeConst`, `eddyMode`, `hasSum_eddyMode_expansion`. |
| [`WeakFormulation.lean`](Papers/arxiv_2505_08959/WeakFormulation.lean) | Weak time derivatives `HasWeakTimeDerivOn`, time-domain weak MQS solution predicate `IsWeakMQSSolution`, projected form `isWeakMQSSolution_iff_proj`, modal ODE & uniqueness `weakMQSSolution_unique_ae`, solution splitting `weakMQSSolution_ae_eq_transientResponse_add_forced`, and $\mathcal{O}(e^{-t/\tau_1(\eta)})$ transient decay `transientResponse_isBigO_exp`. |
| [`TransferExistence.lean`](Papers/arxiv_2505_08959/TransferExistence.lean) | Coercivity `isCoercive_projResistivityBilinForm`, `isCoercive_forwardBilinForm_iff`, Lax-Milgram invertibility `forwardImpedanceEquiv`, `isUnit_forwardImpedanceOp`, generalized poles `not_isUnit_forwardImpedanceOp_eddyTimeConst_pole`, and transfer operator `transferOp`, `existsUnique_transferOp`. |
| [`Monotonicity.lean`](Papers/arxiv_2505_08959/Monotonicity.lean) | Resistivity quadratic-form monotonicity `inner_projResistivityOp_le_of_ae_le` and `projResistivityOp_le_iff_forall_inner_le`, Loewner algebra & coercive inversion `le_iff_symm_le_symm_of_coercive`, counterexamples `not_genProp_a_literal_HL_ball`, `not_transferOp_monotone_coaxial_balls`, sharp Loewner antitonicity `transferOp_antitone`, and strict coaxial-ball discrimination `exists_coaxial_balls_transferOp_strict_antitone`. |
| [`ImagingMethod.lean`](Papers/arxiv_2505_08959/ImagingMethod.lean) | Two-phase inclusions `inclusionResistivity`, resistive antitonicity `transferOp_inclusion_antitone`, conductive isotony `transferOp_conductive_inclusion_mono`, upper/lower enclosures `upperRecon_enclosure_chain`, `lowerRecon_enclosure_chain`, counterexamples `not_monotransinclu_literal_proper_balls`, `not_literalUpperRecon_enclosure_balls`, `not_literalLowerRecon_enclosure_slabs`, and exact 3D open-ball recovery `exists_exact_upperRecon_coaxial_balls`. |
| [`LaplaceTransfer.lean`](Papers/arxiv_2505_08959/LaplaceTransfer.lean) | Exponential waveforms `expSourceCurrent`, `forcedAmplitude`, `expForcedResponse_isWeakMQSSolution`, large-$t$ dominance `tendsto_norm_transient_div_forced_zero`, `exists_coaxial_balls_exp_dominance`; Hilbert-space complexification `HLℂ`, `L2Vec3ℂ`, Bochner Laplace transform `bochnerLaplaceReal`, weak-derivative Laplace IBP `bochnerLaplaceReal_weakTimeDeriv_eq`, complex transfer operator `complexTransferOp`, and Laplace-domain MQS equations `bochnerLaplaceReal_weakMQSSolution_proj_eq`, `projHL_bochnerLaplaceReal_reactionElectricField_eq_complexTransferOp`. |

## Source Correspondence

- **Section 1 (`Main_02.tex:99–182`, Figure 1) & Section 2.1 (`190–218`, Figure 2)**:
  Conducting domain $\Omega_C$ and disjoint source/sensor domain $\Omega_S$ carrying closed-loop
  currents in $H_L(\Omega_C)$ and $H_L(\Omega_S)$ (`FunctionSpaces.lean`, `NewtonianPotential.lean`,
  `EddyCurrentModes.lean`).
- **Sections 2.2–2.6 (`Main_02.tex:219–424`)**: MQS weak formulation (Eq. (7)),
  Newtonian operators (Eqs. (9)–(10), Proposition 1), modal uniqueness (Eqs. (16)–(17)),
  projections (Eq. (20)), sensor observables (Eqs. (21), (24), (25)), solution splitting (Eq. (28)),
  and transient decay (Proposition 3, Eq. (30)) (`EddyCurrentModes.lean`, `WeakFormulation.lean`).
  The uncompiled `\begin{comment}` draft block at `Main_02.tex:337–364` is excluded.
- **Section 3.1 (`Main_02.tex:431–502`)**: Exponential excitations (Eqs. (31)–(44))
  in `LaplaceTransfer.lean`.
- **Section 3.2 (`Main_02.tex:503–535`)**: Bochner Laplace transform, integration by parts, complex
  impedance invertibility for $\mathrm{Re}(p) > \lambda_1(\eta)$, and complex transfer operator
  $\mathcal{H}_\eta(p)$ (Eqs. (45)–(49)) in `LaplaceTransfer.lean`.
- **Section 3.3 (`Main_02.tex:536–626`)**: Coercivity, boundedness, Lax-Milgram solvability, and
  poles (Proposition 4, Lemma 5, Lemma 7, Proposition 8, Theorem 9) in `TransferExistence.lean`.
- **Section 4 (`Main_02.tex:627–721`) & Section 6 (`801–815`)**: Resistivity monotonicity
  (Lemma 10), Loewner properties (Lemma 11), and monotonicity principle
  (Theorem 12, Eqs. (64) and (77)) in `Monotonicity.lean`. The uncompiled `\begin{comment}` block
  at `Main_02.tex:694–720` is excluded.
- **Section 5 (`Main_02.tex:722–800`)**: Non-iterative monotonicity imaging for resistive and
  conductive inclusions (Theorem 13, Proposition 14, Eqs. (67)–(76)) in `ImagingMethod.lean`.

## Formalization Notes

Four localized discrepancies in `Main_02.tex` are documented below along with explicit
counterexamples and repaired theorems:

1. **Loewner inversion (Lemma 11(a))**: Counterexamples on $H_L(B(0, 1))$ refute both
   the order-preserving formulation and the uncoercive reversed formulation
   (`not_genProp_a_literal_HL_ball`, `not_genProp_a_indefinite_HL_ball`); repaired for coercive
   self-adjoint operators in `le_iff_symm_le_symm_of_coercive`.
2. **Transfer operator direction (Theorem 12)**: Inversion reverses the Loewner inequality,
   making $\eta \mapsto \mathcal{H}_\eta(\lambda)$ Loewner **antitone** (`transferOp_antitone`),
   with a 3D coaxial-ball counterexample to the stated isotone inequality
   (`not_transferOp_monotone_coaxial_balls`).
3. **Resistive-inclusion imaging (Theorem 13, Proposition 14, Eqs. (71)–(76))**:
   For resistive inclusions ($\eta_i \ge \eta_{BG} > 0$), inclusion order reverses $\mathcal{H}_{A}$
   (`transferOp_inclusion_antitone`); literal unreversed rules fail on coaxial balls and slabs
   (`not_monotransinclu_literal_proper_balls`, `not_literalUpperRecon_enclosure_balls`,
   `not_literalLowerRecon_enclosure_slabs`) and are proved in both repaired resistive form
   (`upperRecon_enclosure_chain`, `lowerRecon_enclosure_chain`) and conductive form
   ($0 < \eta_i \le \eta_{BG}$, `subset_literalUpperRecon_of_conductive`,
   `literalLowerRecon_subset_of_conductive`).
4. **Section 3 minor clarifications (`Main_02.tex:450–526, 597–612`)**: Consistent test-function
   binder in Eq. (34), explicit $\mathcal{H}_\eta(\lambda)\mathbf{j}_S \ne 0$
   nondegeneracy in Eq. (44), test space $H_L(\Omega_C)$ plus explicit
   initial-value/causal terms in Eq. (45), and minor norm/sign slips in Section 3.3.

Source paper: Antonello Tamburrino, Antonio Corbo Esposito, and Gianpaolo Piscitelli,
*Monotonicity of the Laplace Transform for dissipative systems: Magnetic Induction Tomography*
(`arXiv:2505.08959v1`, https://arxiv.org/abs/2505.08959; published in *Inverse Problems* as
*Monotonicity of the Laplace transform for tomography in dissipative systems*, DOI
`https://doi.org/10.1088/1361-6420/ae4823`).

Every item below is a localized source discrepancy verified and repaired in
`Papers.arxiv_2505_08959` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), accompanied by explicit 3D Hilbert-space / coaxial-ball counterexamples and sharp
repaired theorems proving all downstream results.

### 1. Loewner order inversion (Lemma 11(a), `Main_02.tex:662`)

- **Source statement**: For arbitrary invertible symmetric operators $\mathcal{A}_1, \mathcal{A}_2$ on
  $X$, Lemma 11(a) asserts
  $$\mathcal{A}_1 \preceq \mathcal{A}_2 \iff \mathcal{A}_2^{-1} \succeq \mathcal{A}_1^{-1}$$
  (written in Section 4 as preserving/not reversing the inequality as written relative to the
  sign convention, and invoked without a coercivity/positivity hypothesis).
- **Counterexamples**:
  1. On $H_L(B(0, 1))$, the self-adjoint coercive resistivity operators $e_1 = I$ ($\eta \equiv 1$)
     and $e_2 = 2I$ ($\eta \equiv 2$) satisfy $e_1 \le e_2$, whereas $\neg(e_1^{-1} \le e_2^{-1})$
     (`Papers.arxiv_2505_08959.not_genProp_a_literal_HL_ball` in
     [`Monotonicity.lean`](Papers/arxiv_2505_08959/Monotonicity.lean)).
  2. Dropping coercivity refutes even the reversed implication: $e_1 = -I$ and $e_2 = I$ on
     $H_L(B(0, 1))$ are self-adjoint and invertible with $e_1 \le e_2$, yet
     $\neg(e_2^{-1} \le e_1^{-1})$
     (`Papers.arxiv_2505_08959.not_genProp_a_indefinite_HL_ball` in
     [`Monotonicity.lean`](Papers/arxiv_2505_08959/Monotonicity.lean)).
- **Sharp repair**: When $\mathcal{A}_1, \mathcal{A}_2$ are self-adjoint, coercive continuous linear
  equivalences on a Hilbert space $X$, Loewner inversion reverses the order:
  $$\mathcal{A}_1 \le \mathcal{A}_2 \iff \mathcal{A}_2^{-1} \le \mathcal{A}_1^{-1}$$
  (`Papers.arxiv_2505_08959.le_iff_symm_le_symm_of_coercive` in
  [`Monotonicity.lean`](Papers/arxiv_2505_08959/Monotonicity.lean)).

### 2. Direction of the Monotonicity Principle for $\mathcal{H}_\eta(\lambda)$ (Theorem 12, Eqs. (2), (64), (66), (77))

- **Source statement**: Theorem 12 (and Eqs. (2), (64), (77)) states that for $\alpha, \beta
  \in L^\infty_+(\Omega_C)$ and $\lambda > \max\{\lambda_1(\alpha), \lambda_1(\beta)\}$,
  $$\alpha \le \beta \implies \mathcal{H}_\alpha(\lambda) \preceq \mathcal{H}_\beta(\lambda).$$
- **Proof discrepancy and counterexample**: In the paper's own proof (Eq. (66), `Main_02.tex:688`),
  inversion correctly reverses the impedance inequality to
  $$[\mathcal{P}_C (\alpha \mathcal{I} + \lambda \mathcal{A}_{cc}) \mathcal{P}_C]^{-1}
    \succeq
    [\mathcal{P}_C (\beta \mathcal{I} + \lambda \mathcal{A}_{cc}) \mathcal{P}_C]^{-1},$$
  so congruence (Lemma 11(c)) by $\mathcal{B} = -\lambda \mathcal{P}_C
  \mathcal{A}_{cs}$ yields $\mathcal{H}_\beta(\lambda) \preceq \mathcal{H}_\alpha(\lambda)$
  rather than $\mathcal{H}_\alpha(\lambda) \preceq \mathcal{H}_\beta(\lambda)$. On disjoint
  coaxial 3D balls $\Omega_C = B(0, 1)$ and $\Omega_S = B((0, 0, 3), 1)$ with $\mu_0 = 1$,
  $\alpha \equiv 1 \le 2 \equiv \beta$, and $\lambda = 1 > \max\{\lambda_1(\alpha),
  \lambda_1(\beta)\}$, a toroidal coil mode $j_S \in H_L(\Omega_S)$ satisfies
  $\langle \mathcal{H}_\beta(1) j_S, j_S \rangle < \langle \mathcal{H}_\alpha(1) j_S, j_S
  \rangle$, refuting $\mathcal{H}_\alpha(1) \le \mathcal{H}_\beta(1)$
  (`Papers.arxiv_2505_08959.not_transferOp_monotone_coaxial_balls` in
  [`Monotonicity.lean`](Papers/arxiv_2505_08959/Monotonicity.lean)).
- **Sharp repair**: Under $\alpha \le \beta$ a.e. on $\Omega_C$ and $\lambda >
  \max\{\lambda_1(\alpha), \lambda_1(\beta)\}$, the MQS transfer operator is Loewner
  **antitone**:
  $$\mathcal{H}_\beta(\lambda) \le \mathcal{H}_\alpha(\lambda)$$
  (`Papers.arxiv_2505_08959.transferOp_antitone` and
  `Papers.arxiv_2505_08959.transferOp_neg_inv_antitone`, with contrapositive
  `Papers.arxiv_2505_08959.not_ae_le_of_not_transferOp_le` and strict 3D coaxial-ball
  discrimination witness `Papers.arxiv_2505_08959.exists_coaxial_balls_transferOp_strict_antitone`
  in [`Monotonicity.lean`](Papers/arxiv_2505_08959/Monotonicity.lean)).

### 3. Inclusion Monotonicity and Imaging Rules under Resistive Contrast (Theorem 13, Proposition 14, Eqs. (68), (71)–(76))

- **Source statement**: Under resistive inclusion contrast $\eta_i > \eta_{BG} > 0$ (written at
  Eq. (68), `Main_02.tex:738`, as $\eta_i > \eta_0$, and lines 749, 756 also duplicate
  $\max\{\lambda_1(\eta_{A_1}), \lambda_1(\eta_{A_1})\}$ in place of
  $\max\{\lambda_1(\eta_{A_1}), \lambda_1(\eta_{A_2})\}$), Section 5 concludes
  $A_1 \subseteq A_2 \implies \mathcal{H}_{A_1}(\lambda) \preceq \mathcal{H}_{A_2}(\lambda)$
  (Theorem 13) and builds the upper/lower enclosure formulas Eqs. (71)–(76) from this unreversed
  inequality.
- **Counterexamples**: Because $A_1 \subseteq A_2 \implies \eta_{A_1} \le \eta_{A_2}$ when
  $\eta_i \ge \eta_{BG} > 0$, combining with Note 2 above gives $\mathcal{H}_{A_2}(\lambda) \le
  \mathcal{H}_{A_1}(\lambda)$. On $\Omega_C = B(0, 1)$, $\Omega_S = B((0, 0, 3), 1)$, $\mu_0 = 1$,
  $\eta_{BG} = 1 < 2 = \eta_i$, and $\lambda^* = 1$:
  - There exist proper compactly contained coaxial open balls $A_1 \subset A_2 \Subset \Omega_C$
    with $\neg(\mathcal{H}_{A_1}(1) \le \mathcal{H}_{A_2}(1))$
    (`Papers.arxiv_2505_08959.not_monotransinclu_literal_proper_balls` in
    [`ImagingMethod.lean`](Papers/arxiv_2505_08959/ImagingMethod.lean)).
  - The literal unreversed upper reconstruction fails on a 3-open-set cover ($A \not\subseteq
    A^U_{\mathrm{lit}}(1)$ and $A \not\subseteq A^U_{\mathrm{lit}}$,
    `Papers.arxiv_2505_08959.not_literalUpperRecon_enclosure_balls` in
    [`ImagingMethod.lean`](Papers/arxiv_2505_08959/ImagingMethod.lean)).
  - The literal unreversed lower reconstruction fails on a 2-open-slab cover
    ($A^L_{\mathrm{lit}}(1) \not\subseteq A$ and $A^L_{\mathrm{lit}} \not\subseteq A$,
    `Papers.arxiv_2505_08959.not_literalLowerRecon_enclosure_slabs` in
    [`ImagingMethod.lean`](Papers/arxiv_2505_08959/ImagingMethod.lean)).
- **Sharp repair**: Both contrast regimes are formalized in [`ImagingMethod.lean`](Papers/arxiv_2505_08959/ImagingMethod.lean):
  - **Resistive inclusions ($\eta_i \ge \eta_{BG} > 0$)**: inclusion reverses transfer operator
    order (`transferOp_inclusion_antitone`, `not_subset_of_not_transferOp_inclusion_le`), giving
    rigorous upper and lower enclosure chains (`upperRecon_enclosure_chain`,
    `lowerRecon_enclosure_chain`) and exact 3D open-ball recovery
    (`exists_exact_upperRecon_coaxial_balls`).
  - **Conductive inclusions ($0 < \eta_i \le \eta_{BG}$)**: the unreversed Loewner order holds
    (`transferOp_conductive_inclusion_mono`, `not_subset_of_not_transferOp_conductive_inclusion_le`),
    validating the literal enclosure rules (`subset_literalUpperRecon_of_conductive`,
    `literalLowerRecon_subset_of_conductive`).

### 4. Minor Typographical & Hypothesis Clarifications in Section 3 (`Main_02.tex:450–612`)

- **Eq. (34) (`Main_02.tex:450–452`)**: The universal quantifier writes $\forall
  \mathbf{w}'_c \in H_L(\Omega_C)$ while the variational equation uses $\mathbf{w}_c$. Formalized
  with a consistent test variable $\mathbf{w}_c$ in `forcedAmplitude_variational_iff`
  ([`LaplaceTransfer.lean`](Papers/arxiv_2505_08959/LaplaceTransfer.lean)).
- **Eq. (44) (`Main_02.tex:496–499`)**: Large-$t$ dominance of the forced reaction
  electric field $\mathcal{H}_\eta(\lambda)\mathbf{j}_S e^{\lambda t}$ over the
  $\mathcal{O}(e^{-t/\tau_1(\eta)})$ transient term when $\lambda > -1/\tau_1(\eta)$ requires
  $\mathcal{H}_\eta(\lambda)\mathbf{j}_S \ne 0$ (which also excludes $\lambda = 0$, where
  $\mathcal{H}_\eta(0) = 0$). Explicitly assumed and instantiated on 3D coaxial balls in
  `tendsto_norm_transient_div_forced_zero` ([`LaplaceTransfer.lean`](Papers/arxiv_2505_08959/LaplaceTransfer.lean)).
- **Eq. (45) (`Main_02.tex:507–510`)**: The test space is written $H_L(\Omega)$ in
  place of $H_L(\Omega_C)$ with $\mathbf{w}'_c$ vs $\mathbf{w}'_C$, and the boundaryless Laplace
  integration-by-parts identity $\mathcal{L}[\partial_t \mathbf{J}](p) = p\,\mathcal{L}[\mathbf{J}](p)$
  uses the causal zero-initial-value convention $\mathbf{J}(0^+) = 0$ and $\mathbf{J}_S(0^+) = 0$.
  Formalized both in full initial-value form (`bochnerLaplaceReal_weakMQSSolution_proj_eq`) and
  causal form (`bochnerLaplaceReal_weakMQSSolution_causal_eq`) in
  [`LaplaceTransfer.lean`](Papers/arxiv_2505_08959/LaplaceTransfer.lean).
- **Section 3.3 norm & sign slips (`Main_02.tex:597, 602, 608–609, 612`)**: Line 597 writes
  $\|\mathcal{A}_{cc}\| = \|\eta\|_\infty \tau_1(\|\eta\|_\infty)$ (formalized cleanly on the
  projected operator $\mathcal{P}_C \mathcal{A}_{cc} \mathcal{P}_C$ in
  `norm_projAcc_eq_mul_tau1_const` in [`EddyCurrentModes.lean`](Papers/arxiv_2505_08959/EddyCurrentModes.lean) and used to
  bound the bilinear form in `abs_forwardBilinForm_le_tau1_const` in
  [`TransferExistence.lean`](Papers/arxiv_2505_08959/TransferExistence.lean)), and Proposition 8 / Eq. (59) write
  $-\tau^{-1}$ alongside $+\lambda$ with $-\lambda$ on the RHS (covered in both $+\lambda$ and
  $-\tau^{-1}$ forms in `existsUnique_laxMilgram_forwardImpedanceOp` and
  `isUnit_forwardImpedanceOp_neg_inv` in [`TransferExistence.lean`](Papers/arxiv_2505_08959/TransferExistence.lean)).

## Shared Dependencies

- Uses `Mathlib`, `TauCeti`, and two shared `PaperLib` leaves:
  - `PaperLib.Analysis.Sobolev.HDiv`: `SobolevDiv.HDiv`, `SobolevDiv.hDiv0Submodule`, and
    `SobolevDiv.HDiv.mkOfTest` for the divergence graph space $H_{\mathrm{div}}(\Omega)$ and
    embedding `HL.toHdiv` in `FunctionSpaces.lean`.
  - `PaperLib.Analysis.OperatorDilation.MonotoneLimit`: `ContinuousLinearMap.posSqrt` (and its
    positive square-root API) for the square-root congruence of `projResistivityOp` in
    `EddyCurrentModes.lean`.

## Verification

```bash
lake build
```

## Source & Attribution

- **Title**: *Monotonicity of the Laplace Transform for dissipative systems: Magnetic Induction Tomography*
- **Author(s)**: Antonello Tamburrino, Antonio Corbo Esposito, Gianpaolo Piscitelli
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2505.08959 (`arXiv:2505.08959v1`); published in *Inverse Problems* as *Monotonicity of the Laplace transform for tomography in dissipative systems* (DOI: https://doi.org/10.1088/1361-6420/ae4823)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
