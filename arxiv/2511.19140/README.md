# Families of Lorentzian Problems on the Heisenberg Group (`arXiv:2511.19140`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Yu. Sachkov's paper *Families of Lorentzian problems on the Heisenberg group* (`lor_heis2.tex`, `arXiv:2511.19140v1`, 2025-11-24).

## Source & Attribution

- **Title**: *Families of Lorentzian problems on the Heisenberg group*
- **Author(s)**: Yu. Sachkov
- **Copyright**: Copyright © 2025 Yu. Sachkov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.19140 (`arXiv:2511.19140v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, lemma, proposition, theorem, and corollary in `lor_heis2.tex` is formalized and proved inside `namespace Papers.arxiv_2511_19140` with zero `sorry`s.
- Where `lor_heis2.tex` relies on external existence theorems in intermediate proofs (such as Theorem 6, citing Sachkov's sub-Lorentzian existence theorem, in Section 2.7, and Podobryaev's corollary in Remark 1 and Theorem 14(1) of Section 3.7), the formalization proves `exists_firstOptimal` and `generalLorentz_exists_maximizer_of_disjoint_commutant` directly and unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Four statement discrepancies in `lor_heis2.tex` (Theorem 3, Theorem 8 part (2), Theorem 9 part (2), and Eqs. (31)–(32) / Proposition 6) are explicitly refuted by compiling counterexample theorems and formalized in sharpened form; see [Formalization Notes](#formalization-notes).
- The illustrative figures referenced in `lor_heis2.tex` (`S`, `Se0`, `Se01`, `S2.pdf`, `period.pdf`) are not included in the source archive and serve purely visual purposes.

## Module Map

- [Papers/arxiv_2511_19140.lean](Papers/arxiv_2511_19140/): public root module re-exporting all 14 leaves.
- [Heisenberg.lean](Papers/arxiv_2511_19140/Heisenberg.lean): 3D Heisenberg group law in exponential coordinates (`HeisVec`), canonical equivalence and diffeomorphism to `TauCeti.Nil` (`expCoordEquivNil`, `expCoordDiffeo`), left-invariant frame/coframe, and the first Lorentzian optimal control problem.
- [FirstInvariantProfile.lean](Papers/arxiv_2511_19140/FirstInvariantProfile.lean): boundary profile `firstBoundaryProfile`, boundary surface `firstBoundarySurface` (`S`), invariant domain `firstInvariantDomain` (`D`), non-global controllability (Lemma 1), and forward invariance (Proposition 2).
- [FirstBoundaryPMP.lean](Papers/arxiv_2511_19140/FirstBoundaryPMP.lean): time-rescaling invariance `𝒜(t₁) = 𝒜`, Pontryagin maximum principle on `∂𝒜(t₁)` (`first_pontryagin_boundary_necessary`, Theorem 1 / Eqs. (4)–(6)), and boundary profile identity `first_boundary_trajectory_eq` (Proposition 1, Eq. (11)).
- [FirstExtremals.lean](Papers/arxiv_2511_19140/FirstExtremals.lean): flat and curved normal extremals, polar exponential maps `firstExp` / `firstExpTau`, exact `3 × 3` Jacobian `firstExpJacobian` (Proposition 3), and local real-analytic diffeomorphism property.
- [FirstExpDiffeo.lean](Papers/arxiv_2511_19140/FirstExpDiffeo.lean): forward inclusion `Exp(N) ⊆ D₊`, properness `isProperMap_firstExpTau`, and global real-analytic diffeomorphism `N → D₊` (Proposition 4).
- [FirstAttainable.lean](Papers/arxiv_2511_19140/FirstAttainable.lean): boundary attainability `∂D ⊆ 𝒜`, interior decomposition, future/past attainable sets (Theorem 2, repaired Theorem 3, and Theorem 4).
- [ZeroEpsilonLimit.lean](Papers/arxiv_2511_19140/ZeroEpsilonLimit.lean): zero-epsilon convergence `ε → 0⁺` to the sub-Lorentzian limit problem `P₀` (cones in Proposition 5, attainable-set monotonicity in Lemma 2 and indicator limit in Theorem 10 / Eq. (20), exponential convergence in Theorem 11, and Kuratowski lower semicontinuity in Theorem 12).
- [SecondFamily.lean](Papers/arxiv_2511_19140/SecondFamily.lean): second Lorentzian family `g_ε = ω₁² + ω₂² - ω₃²/ε²`, periodic timelike trajectory and global controllability (Theorem 13), non-existence of optimal trajectories (Corollary 2), normal/abnormal extremals, and conjugate point analysis (Proposition 6).
- [GeneralLeftInvariant.lean](Papers/arxiv_2511_19140/GeneralLeftInvariant.lean): general left-invariant Lorentzian structures on `M`, Heisenberg automorphism normal-form reduction (`exists_heisenberg_automorphism_to_firstForm`), and global controllability / non-existence of maximizers when `ℝ X₃(q₀) ⊂ int(C̃ ∪ C̃⁻)` (Theorem 14(2), Section 3.7).
- [FirstAnalyticExp.lean](Papers/arxiv_2511_19140/FirstAnalyticExp.lean): global real-analytic continuation `contDiff_firstExp` across `{h₃ = 0}` and reflection symmetry.
- [FirstCartExp.lean](Papers/arxiv_2511_19140/FirstCartExp.lean): interior/frontier characterizations of `D = 𝒜` and singularity-free Cartesian exponential map `firstCartExp` (global bijectivity `firstCartExp_bijOn` and nonvanishing Jacobian `firstCartExp_jacobian_ne_zero` on `interior D`).
- [FirstInteriorDiffeo.lean](Papers/arxiv_2511_19140/FirstInteriorDiffeo.lean): global real-analytic inverse `firstInteriorParam` / arrival time `firstInteriorTime`, exact differential (Gauss Lemma), and length bound `firstLength_le_firstInteriorTime`.
- [FirstOptimality.lean](Papers/arxiv_2511_19140/FirstOptimality.lean): zero length on `∂𝒜`, local optimality (Corollary 1), existence of optimal trajectories (Theorem 5 and unconditional generalization of Theorem 6), global optimality of all extremals (Theorem 7, Section 2.8), and general left-invariant maximizer existence when `C̃ ∩ ℝ X₃(q₀) = {0}` (Theorem 14(1), Section 3.7).
- [FirstDistanceSpheres.lean](Papers/arxiv_2511_19140/FirstDistanceSpheres.lean): Lorentzian distance `firstDistance` (Theorem 8), spheres `firstSphere` (Theorem 9, including 2D noncompact real-analytic embedded submanifold structure and metric-sphere Kuratowski semicontinuity), and `sorry`-free counterexample theorems for the four statement discrepancies in `lor_heis2.tex`.

## Paper-to-Lean Correspondence

In `lor_heis2.tex`, the nested citation of Sachkov's sub-Lorentzian existence theorem (compiled as Theorem 6) inside the proof of Theorem 5 (Section 2.7, line 523) increments LaTeX's `theorem` counter by one, so the subsequent theorems compile as Theorems 7–14. Items below are keyed by their exact compiled numbers and line ranges in `lor_heis2.tex`.

| Source item (`lor_heis2.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Sec. 2.1, Eqs. (1)–(3) (L131–168) | `HeisVec`, `heisMul`, `expCoordDiffeo`, `firstLorentzForm`, `IsAdmissibleTrajectory`, `firstLength` | `Heisenberg` |
| Lemma 1 (Sec. 2.2, L173–186) | `firstAttainableSet_subset_cone`, `not_globallyControllable_first`, `firstAttainableSet_ne_univ` | `FirstInvariantProfile` |
| Theorem 1, Eqs. (4)–(6) (Sec. 2.2, L192–200) | `first_pontryagin_boundary_necessary` | `FirstBoundaryPMP` |
| Proposition 1, Eq. (11) (Sec. 2.2, L235–241) | `first_boundary_trajectory_eq` | `FirstBoundaryPMP` |
| Proposition 2 (Sec. 2.2, L253–288) | `isInvariant_firstInvariantDomain`, `firstAttainableSet_subset_domain` | `FirstInvariantProfile` |
| Sec. 2.3, Eqs. (12)–(13) (L294–325) | `firstFlatExtremal`, `firstCurvedExtremal`, `firstExp`, `firstExpTau` | `FirstExtremals` |
| Proposition 3 (Sec. 2.4, L329–341) | `firstExpJacobian`, `firstExpJacobian_ne_zero`, `firstExpTauJacobian_ne_zero`, `hasStrictFDerivAt_firstExp_and_det`, `firstExp_localDiffeo_of_h3_ne_zero` | `FirstExtremals` |
| Corollary 1 (Sec. 2.4, L343–345) | `firstExp_localDiffeo_of_h3_ne_zero`, `isFirstOptimal_local_of_h3_ne_zero` | `FirstExtremals`, `FirstOptimality` |
| Proposition 4 (Sec. 2.5, L359–460) | `firstExpTau_mapsTo_posTarget`, `firstExpHomeomorph`, `firstExpTau_bijective_posTarget`, `contDiffOn_firstExpTau_domain`, `contDiffOn_firstExpHomeomorph_symm` | `FirstExpDiffeo` |
| Theorem 2 (Sec. 2.6, L464–477) | `firstAttainableSet_eq_domain`, `firstAttainableSetAt_eq_domain` | `FirstAttainable` |
| Theorem 3 (Sec. 2.6, L481–490) | `firstPastAttainableSet_eq` (repaired), `firstPastAttainableSet_eq'`, `erratum_th_attain_past_counterexample` | `FirstAttainable`, `FirstDistanceSpheres` |
| Theorem 4 (Sec. 2.6, L494–513) | `firstAttainableSetFrom_eq_image_heisMul`, `firstPastAttainableSetFrom_eq_image_heisMul`, `firstAttainableSetFrom_eq`, `firstPastAttainableSetFrom_eq` | `FirstAttainable` |
| Theorem 5 (Sec. 2.7, L517–553) | `exists_firstOptimal`, `exists_firstOptimal_iff` | `FirstOptimality` |
| Theorem 6 (Sec. 2.7, L523–534; cited existence criterion, generalized unconditionally) | `exists_firstOptimal`, `exists_firstOptimal_iff` | `FirstOptimality` |
| Theorem 7 (Sec. 2.8, L561–575) | `isFirstOptimal_firstCartExp`, `isFirstOptimal_firstExp`, `isFirstOptimal_firstFlatExtremal`, `isFirstOptimal_of_mem_boundarySurface` | `FirstOptimality` |
| Theorem 8 (Sec. 2.9, L587–610) | `firstDistance_eq_zero_of_mem_frontier`, `firstDistance_pos_of_mem_interior`, `firstDistance_eq_sqrt_of_snd_snd_eq_zero` (repaired), `contDiffOn_firstDistance`, `erratum_th_d_part2_counterexample` | `FirstDistanceSpheres` |
| Theorem 9 (Sec. 2.9, L612–629) | `firstSphere_zero_eq_frontier`, `firstSphere_subset_interior`, `firstSphere_inter_z_zero_eq` (repaired), `isEmbeddedSubmanifold_firstSphere`, `exists_inducedManifold_smoothEmbedding_firstSphere`, `not_isCompact_firstSphere`, `erratum_th_S_part2_counterexample` | `FirstDistanceSpheres` |
| Proposition 5 (Sec. 2.10.1, L659–677) | `firstFutureCone_mono`, `subLorentzFutureCone_subset_firstFutureCone`, `tendsto_indicator_firstFutureCone` | `ZeroEpsilonLimit` |
| Lemma 2 (Sec. 2.10.2, L681–706) | `subLorentzAttainableSet_subset_firstInvariantDomain`, `firstInvariantDomain_mono`, `firstAttainableSet_mono` | `ZeroEpsilonLimit` |
| Theorem 10, Eq. (20) (Sec. 2.10.2, L714–726) | `tendsto_indicator_firstInvariantDomain`, `tendsto_indicator_firstAttainableSet` | `ZeroEpsilonLimit` |
| Theorem 11 (Sec. 2.10.3, L757–765) | `tendsto_firstExp_transfer` | `ZeroEpsilonLimit` |
| Theorem 12 (Sec. 2.10.4, L787–803) | `tendsto_firstExp_sphere`, `kuratowskiLowerSemicontinuous_firstExpSphere`, `kuratowskiLowerSemicontinuous_firstSphere` | `ZeroEpsilonLimit`, `FirstDistanceSpheres` |
| Theorem 13 (Sec. 3.3, L845–879) | `exists_periodic_secondTrajectory`, `isGloballyControllable_second` | `SecondFamily` |
| Corollary 2 (Sec. 3.4, L887–892) | `not_exists_secondOptimal` | `SecondFamily` |
| Proposition 6, Eqs. (31)–(32) (Sec. 3.6, L941–953) | `secondExpJacobian_eq`, `secondJacFactor_eq_zero_iff`, `second_vertical_conjugate_times_iff`, `erratum_second_conj_preim_counterexample` | `SecondFamily`, `FirstDistanceSpheres` |
| Theorem 14 (1)–(2) (Sec. 3.7, L972–984) | `generalLorentz_exists_maximizer_of_disjoint_commutant`, `generalLorentz_periodic_controllable_no_maximizer` | `FirstOptimality`, `GeneralLeftInvariant` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2511_19140
lake exe axioms --module Papers.arxiv_2511_19140
```

## Formalization Notes

All line numbers and compiled theorem/equation numbers below refer to the LaTeX source `lor_heis2.tex` (`arXiv:2511.19140v1`, dated 2025-11-24).

### Statement Discrepancies (with Formal Counterexamples and Repairs)

1. **Theorem 3 (Section 2.6, line 484 — sign/absolute-value error in `𝒜⁻`)**
   - **Printed statement**:
     $$\mathcal{A}^- = \left\{ q = (x, y, z) \in M \;\middle|\; x \leq y,\; |z| \leq \frac{\varepsilon^2}{2}(\sinh \tau + \tau),\; \tau = \operatorname{arcosh}\!\left(\frac{x^2 - y^2}{2\varepsilon^2} + 1\right) \right\}.$$
   - **Discrepancy**: Applying the symmetry $(x, y, z, t, u_3) \mapsto (-x, -y, -z, -t, -u_3)$ (equivalently, group inversion `heisInv q = (-x, -y, -z)` on `𝒜 = D`) transforms the cone condition $x \geq |y|$ into $-x \geq |-y| = |y|$, i.e., $x \leq -|y|$, not $x \leq y$. (Compare Theorem 4 at line 506, which writes $x - x_1 \leq -|y - y_1|$.)
   - **Formal counterexample**: `erratum_th_attain_past_counterexample` in `Papers/arxiv_2511_19140/FirstDistanceSpheres.lean` proves that for $\varepsilon = 1$ at $q = (2, 2, 0)$, the printed inequalities $x \leq y$ ($2 \leq 2$) and $|z| \leq \varphi_1(2, 2) = 0$ hold with $2^2 - 2^2 = 0$ in the natural domain $[1, \infty)$ of $\operatorname{arcosh}$, yet $(2, 2, 0) \notin \text{firstPastAttainableSet } 1$.
   - **Formalized repair**: `firstPastAttainableSet_eq` in `Papers/arxiv_2511_19140/FirstAttainable.lean` proves $\mathcal{A}^- = \{q = (x, y, z) \in M \mid |y| \leq -x \land |z| \leq \varphi_\varepsilon(-x, -y)\}$.

2. **Theorem 8 part (2) (Section 2.9, line 592 — missing reachability assumption)**
   - **Printed statement**: *"If $q = (x, y, 0) \in M$, then $d(q) = \sqrt{x^2 - y^2}$."*
   - **Discrepancy**: The condition $q \in \mathcal{A}$ (equivalently $|y| \leq x$ when $z = 0$) is omitted. Whenever $x < -|y|$, one still has $x^2 - y^2 > 0$, so $\sqrt{x^2 - y^2} > 0$, whereas $q \notin \mathcal{A}$ has no admissible trajectory from $q_0 = (0, 0, 0)$ (so $d(q) = \sup \emptyset = -\infty$ mathematically, and `firstDistance ε q = Real.sSup ∅ = 0` in Lean).
   - **Formal counterexample**: `erratum_th_d_part2_counterexample` in `Papers/arxiv_2511_19140/FirstDistanceSpheres.lean` exhibits $q = (-2, 0, 0)$ with $\varepsilon = 1$, where $z = 0$, $0 < x^2 - y^2 = 4$ (so $\sqrt{x^2 - y^2} = 2$ without square-root totalization), $q \notin \text{firstAttainableSet } 1$, and `firstDistance 1 q ≠ 2`.
   - **Formalized repair**: `firstDistance_eq_sqrt_of_snd_snd_eq_zero` in `Papers/arxiv_2511_19140/FirstDistanceSpheres.lean` proves $d(q) = \sqrt{x^2 - y^2}$ for $q = (x, y, 0)$ under the causal-cone hypothesis $|y| \leq x$.

3. **Theorem 9 part (2) (Section 2.9, line 618 — `z²` printed instead of `r²`)**
   - **Printed statement**: *"For any $r \geq 0$ we have $S(r) \cap \{z = 0\} = \{(x, y, z) \in M \mid z = 0,\; x = \sqrt{y^2 + z^2}\}$."*
   - **Discrepancy**: Along $\{z = 0\}$, $\sqrt{y^2 + z^2} = |y|$, which describes the zero-radius boundary slice $S(0) \cap \{z = 0\}$ rather than $S(r) \cap \{z = 0\}$. By Theorem 8(2), the equation on $\{z = 0\}$ is $r = \sqrt{x^2 - y^2}$ with $x \geq |y|$, i.e., $x = \sqrt{y^2 + r^2}$.
   - **Formal counterexample**: `erratum_th_S_part2_counterexample` in `Papers/arxiv_2511_19140/FirstDistanceSpheres.lean` exhibits $q = (1, 0, 0)$ for $\varepsilon = 1$, $r = 1$, proving $q \in \text{firstSphere } 1\ 1 \cap \{z = 0\}$ while $q_x = 1 \neq \sqrt{0^2 + 0^2} = 0$.
   - **Formalized repair**: `firstSphere_inter_z_zero_eq` in `Papers/arxiv_2511_19140/FirstDistanceSpheres.lean` proves $S(r) \cap \{z = 0\} = \{(x, y, z) \mid z = 0 \land x = \sqrt{y^2 + r^2}\}$ for all $\varepsilon > 0$ and $r \geq 0$ (where `firstSphere ε r` restricts to `q ∈ firstAttainableSet ε` so that unattained points outside $\mathcal{A}$ do not enter $S(0)$ under `Real.sSup ∅ = 0`).

4. **Section 3.6, Eqs. (31)–(32) and Proposition 6 (lines 941–953 — missing non-vertical conjugate locus and sign/coordinate degeneracy in second family)**
   - **Printed statement**:
     - Line 942 (Eq. (31)): $J = 0 \iff \theta = 0,\; \tau = 2\pi n,\; n \in \mathbb{N}$.
     - Line 946 (Eq. (32)): $x = y = 0,\; z = 2\pi n \varepsilon^2,\; n \in \mathbb{N}$.
     - Line 952 (Proposition 6): *"Conjugate points in problem (21)–(24) have the form (32). The first conjugate time for an extremal trajectory $\operatorname{Exp}(\theta, \varphi, t)$ is $t = \frac{2\pi}{|h_3|}$."*
   - **Discrepancies**:
     1. In $J = -\varepsilon^4 \frac{\sinh \theta}{\cosh^3 \theta} f(\theta, \tau)$ with $f(\theta, \tau) = \frac{2(1 - \cos \tau)}{\cosh^2 \theta} + \tau \sin \tau \tanh^2 \theta$, setting $\theta = 0$ makes $\sinh \theta = 0$ and $\partial(x, y, z)/\partial \varphi = 0$ identically, so $J = 0$ and the $3 \times 3$ Jacobian matrix $\partial(x, y, z)/\partial(\theta, \varphi, \tau)$ is singular for **every** $\tau \in \mathbb{R}$, not only $\tau = 2\pi n$.
     2. For $\theta \neq 0$, the equation $f(\theta, \tau) = 0$ produces additional conjugate parameters with $\theta \neq 0$ strictly before $|\tau| = 2\pi$ (in fact for $\theta = 1$, $f(1, \pi) > 0$ while $f(1, 3\pi/2) < 0$, yielding a root $\tau \in (-3\pi/2, -\pi)$ at forward time $0 < t = -\tau / |h_3| < 2\pi / |h_3|$). At these parameters, both `secondExpJacobian` and the full Jacobian determinant vanish, while $x^2 + y^2 > 0$ so the conjugate points do not lie on $\{x = y = 0\}$.
     3. Because $\varepsilon h_3 = -\cosh \theta < 0$ (line 928) and $\tau = h_3 t$, forward times $t > 0$ correspond to $\tau < 0$; hence vertical conjugate points at positive times occur at $\tau = -2\pi n$ ($n \geq 1$), where $z = 2\pi n \varepsilon^2$ (so $t = 2\pi n / |h_3|$).
   - **Formal counterexample**: `erratum_second_conj_preim_counterexample` in `Papers/arxiv_2511_19140/FirstDistanceSpheres.lean` proves both that at $\varepsilon = 1, \theta = 0, \tau = -1$, the Jacobian and $3 \times 3$ Jacobian matrix determinant vanish even though $-1 \neq 2\pi n$ for any $n \in \mathbb{Z}$, and that at $\varepsilon = 1, \theta = 1$ there exists $\tau < 0$ with $h_3 t = \tau$, $0 < t < 2\pi / |h_3|$, `secondExpJacobian 1 1 τ = 0`, $\det(\partial(x,y,z)/\partial(\theta,\varphi,\tau)) = 0$, and $x^2 + y^2 \neq 0$ for every $\varphi$.
   - **Formalized repair**: `secondExpJacobian_eq` and `second_vertical_conjugate_times_iff` in `Papers/arxiv_2511_19140/SecondFamily.lean` formalize the exact Jacobian identity $J = -\varepsilon^4 (\sinh \theta / \cosh^3 \theta)\, f(\theta, \tau)$ and verify that along the vertical factor ($f(\theta, \tau) = 0$ on $\theta \neq 0$ reduced to $1 - \cos \tau = 0$ in the $\theta \to 0$ limit, $t > 0$), the vertical conjugate times are precisely $t = 2\pi n / |h_3|$ ($n \in \mathbb{N}_{\ge 1}$, mapping to $(0, 0, 2\pi n \varepsilon^2)$).

### Proof-Step and Typographical Notes

- **Line 183 (Lemma 1 proof)**: $\dot x = y_1$ is a typographical slip for $\dot x = u_1$.
- **Line 213 (Section 2.2, Hamiltonian system)**: $\dot z = h_1 \frac{y}{2} + h_2 \frac{x}{2} + h_3^2 \varepsilon$ prints $h_3^2 \varepsilon$ in place of $\varepsilon^2 h_3$ (matching $u_3 = \varepsilon h_3$ in Eq. (7) at line 204 and line 302).
- **Lines 265, 470, 569 (reflection symmetry in Proposition 2, Theorem 2, and Theorem 7)**: the reflection $z \mapsto -z$ alone does not preserve $\dot z = -\frac{y}{2} u_1 + \frac{x}{2} u_2 + \varepsilon u_3$; the formalization uses the true control-system symmetry $(x, y, z) \mapsto (x, -y, -z)$ paired with $(u_1, u_2, u_3) \mapsto (u_1, -u_2, -u_3)$ (`IsAdmissibleTrajectory.reflect_yz` in `FirstInvariantProfile.lean`).
- **Lines 281–283 (Proposition 2 proof)**: line 281 prints $v_1 = \sqrt{v_1^2 + v_2^2}$ in place of $v_1 = \sqrt{v_2^2 + v_3^2}$ (`firstNormalVec_fst_eq_sqrt` in `FirstInvariantProfile.lean`), and line 283 prints $(u_1, u_2, u_3) \cdot (v_1, v_2, v_3) \leq 0$ missing the minus sign on $u_1$ from line 274.
- **Lines 337–338 (Proposition 3 proof)**: the displayed Jacobian determinant prints $\frac{\varepsilon^4}{\sin^3 \varphi \sinh^2 \theta} \bigl(\tau \sin \tau + \frac{2 - \cosh \tau + \tau \sinh \tau}{\sin^2 \varphi \sinh^2 \theta}\bigr)$ in place of the exact expression $\frac{\varepsilon^3}{\sin^2 \varphi \sinh \theta} \bigl(\tau \sinh \tau + \frac{2 - 2\cosh \tau + \tau \sinh \tau}{\sin^2 \varphi \sinh^2 \theta}\bigr)$ (`firstExpJacobian` in `FirstExtremals.lean`); positivity of $2 - 2\cosh \tau + \tau \sinh \tau$ for $\tau \neq 0$ still gives $J \neq 0$ on $\{h_3 \neq 0\}$.
- **Line 355 (definition of $D_+$)**: prints $x > y$ in place of $x > |y|$ (`firstPositiveDomain` in `FirstInvariantProfile.lean` and `firstExpPosTarget` in `FirstExpDiffeo.lean`).
- **Line 370 (Proposition 4 proof)**: writes $\operatorname{Exp}(N) \cap \partial D \neq 0$ for $\operatorname{Exp}(N) \cap \partial D \neq \emptyset$.
- **Line 743 (Section 2.10.3, $\operatorname{Exp}_0$)**: prints $z = (\sinh ct = ct)/(2 c^2)$ instead of $z = (\sinh ct - ct)/(2 c^2)$ (`subLorentzExp` in `ZeroEpsilonLimit.lean`).
- **Line 773 (Section 2.10.4, $S_0(r)$)**: prints $S_\varepsilon(0) = \{\operatorname{Exp}_\varepsilon(\psi, c, r) \mid \psi, c \in \mathbb{R}\}$ instead of $S_0(r) = \{\operatorname{Exp}_0(\psi, c, r) \mid \psi, c \in \mathbb{R}\}$ (`subLorentzSphere` in `ZeroEpsilonLimit.lean`).
- **Line 820 (Section 3.1, Eq. (24))**: prints the integrand as $\sqrt{u_3^2 - u_1^2 - u_3^2}$ instead of $\sqrt{u_3^2 - u_1^2 - u_2^2}$ (`secondLength` in `SecondFamily.lean`).
- **Line 834 (Section 3.2, PMP boundary surface for second family)**: prints $h_2 + h_2^2 - \varepsilon^2 h_3^2 = -1$ instead of $h_1^2 + h_2^2 - \varepsilon^2 h_3^2 = -1$.
- **Lines 873, 875 (Theorem 13 proof)**: line 873 prints $z(t_2) = \varepsilon t_2 + (\varepsilon - \frac{t_1}{2})(t_2 - t_1)$ instead of $\varepsilon t_1 + (\varepsilon - \frac{t_1}{2})(t_2 - t_1) = \varepsilon t_2 - \frac{t_1}{2}(t_2 - t_1)$; line 875 writes $t_1 > 2\varepsilon$ whereas achieving $z(t_2) \leq -\varepsilon \sqrt{x(t_2)^2 + y(t_2)^2}$ as $t_2 \to \infty$ (i.e., $dz/dy = t_1/2 - \varepsilon > \varepsilon$) requires $t_1 > 4\varepsilon$ (the formalization in `exists_periodic_secondTrajectory` uses $t_1 = 8\varepsilon > 4\varepsilon$).
- **Line 920 (Section 3.5.2)**: writes *"optimal trajectories"* in place of *"abnormal trajectories"*.
