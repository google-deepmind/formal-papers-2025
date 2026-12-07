# (Quasi) Hamiltonian Systems and Non-Decomposable Poisson Geometry

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **C. Sardón and X. Zhao**, *(Quasi) Hamiltonian Systems and Non-Decomposable Poisson Geometry* (`arXiv:2510.08307v1`). Every theorem, construction, example, and counterexample is formally proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statements that do not hold as stated and sign/index discrepancies identified while formalizing **C. Sardón and X. Zhao**, *(Quasi) Hamiltonian Systems and Non-Decomposable Poisson Geometry* (`arXiv:2510.08307v1`, `main.tex`). Each entry includes a compiling counterexample built on canonical manifold and exterior-power carriers alongside the amended statement proved under standard Lean axioms.

---

### 1. Theorem 3.1 (`main.tex:370, 480`): global smooth rescaling $\mathcal{J} = \tilde{h}^{-1}\mathcal{N}$ when $2s > n + 4$

- **Compiled claim (`arXiv:2510.08307v1`, `main.tex:370, 480`)**: Under Conditions 1–3 of Theorem 3.1—where Condition 3 (`main.tex:362`) requires only that the multiplier $\tilde{h}$ is non-vanishing on an *open dense* subset of $M$—and the dimension bound $2s > n + 4$, `main.tex:370` states that there exists a global generalized $(s - 1)$-Poisson tensor $\mathcal{J}$ on $M$, proportional to $\mathcal{N}$, under which $\Gamma$ is generalized Hamiltonian with respect to $(h_1, \dots, h_{s-2})$. In the proof (`main.tex:480`), $\mathcal{J}$ is defined as $\frac{1}{\tilde{h}}\mathcal{N}$.
- **Obstruction**: Open-dense nonvanishing of $\tilde{h}$ does not rule out zeros of $\tilde{h}$ on $M$, even when $2s > n + 4$ and $dh_1, \dots, dh_{s-2}$ are everywhere linearly independent. Along any point $x_0 \in M$ where $\tilde{h}(x_0) = 0$ and $\Gamma(x_0) \ne 0$, any tensor $\mathcal{J}$ satisfying $\mathcal{J}(x_0) = c \cdot \mathcal{N}(x_0)$ produces Hamiltonian contraction
  $$\mathcal{J}(dh_1, \dots, dh_{s-2}, df)(x_0) = c (-1)^{s-2} \tilde{h}(x_0) \Gamma(f)(x_0) = 0,$$
  so $\mathcal{J}^{\#}(dh_1, \dots, dh_{s-2})$ vanishes at $x_0$ and cannot equal $\Gamma$.
- **Formal counterexample**: `Papers.arxiv_2510_08307.theorem31_global_rescaling_counterexample` (`Papers/arxiv_2510_08307/SymmetryCounterexamples.lean`), taking $M = \mathbb{R}^7$ ($n = 7$, $s = 6$, $2s = 12 > 11 = n + 4$), $\Gamma = \partial_7$, $X_i = \partial_i$ ($1 \le i \le 6$), and $h = (x_1, x_2, x_3 + x_5, x_4 + x_1 x_6)$. Here $\Gamma \wedge X_1 \wedge \cdots \wedge X_6$ never vanishes, $dh_1, \dots, dh_4$ are everywhere linearly independent, and $\tilde{h}(x) = 1 + x_1$ is nonvanishing on an open dense set, yet no multivector field $\mathcal{J}$ pointwise proportional to $\mathcal{N}$ can satisfy $\Gamma = \mathcal{J}^{\#}(h_1, \dots, h_4)$.
- **Formalized statement**:
  1. Under open-dense nonvanishing of $\tilde{h}$, pointwise rescaling recovers $\Gamma(x)$ at every point of the open dense locus $\{\tilde{h} \ne 0\}$ (`hamiltonianVectorFieldOf_rescaledOnOpenDense` in `Papers/arxiv_2510_08307/SymmetryHamiltonian.lean`).
  2. Globally on $M$ (valid in all dimensions, without needing $2s > n + 4$), assuming $\tilde{h}(x) \ne 0$ for all $x \in M$, `rescaledSymmetryMultivector Γ X h hne` defines a smooth non-decomposable generalized $(s - 1)$-Poisson tensor making $\Gamma$ generalized Hamiltonian (`isGeneralizedPoisson_rescaledSymmetryMultivector`, `isGeneralizedHamiltonian_rescaledSymmetryMultivector`).

---

### 2. Theorem 3.3 (`main.tex:639–644`): lower bound $s = 5$ vs. $s \ge 6$

- **Compiled claim (`arXiv:2510.08307v1`, `main.tex:639–644`)**: Theorem 3.3 assumes the hypotheses of Theorem 3.1 (`main.tex:354`, which includes $s = 5$) and asserts that removing a shared symmetry $X_i$ ($1 \le i \le s - 4$) defines generalized $(s - 2)$-Poisson tensors $\mathcal{N}_i$ on $M$.
- **Obstruction**: When $s = 5$, we have $s - 4 = 1$ and $s - 2 = 3$, so removing $X_1$ leaves the trivector field
  $$\mathcal{N}_1 = \Gamma \wedge X_2 \wedge X_3 + \Gamma \wedge X_4 \wedge X_5.$$
  By the Plücker condition in Proposition 2.1 (`IsGeneralizedPoisson.isPointwiseDecomposableAt_three`), every generalized $3$-Poisson trivector field is pointwise decomposable, whereas $\mathcal{N}_1$ is non-decomposable whenever $\Gamma, X_2, X_3, X_4, X_5$ are linearly independent.
- **Formal counterexample**: `Papers.arxiv_2510_08307.theorem33_s_eq_five_counterexample` (`Papers/arxiv_2510_08307/SymmetryCounterexamples.lean`), taking $M = \mathbb{R}^6$ ($s = 5$), $\Gamma = \partial_6$, $X_j = \partial_j$ ($1 \le j \le 5$), and $h = (x_1, x_2, x_3)$ (with $\tilde{h} = 1$ identically), where $\mathcal{N}_1$ fails both `SatisfiesPluckerCondition` and `IsGeneralizedPoisson`.
- **Formalized statement**: Restrict Theorem 3.3 to $s = k + 6 \ge 6$ (`removedSymmetryMultivector`, `isGeneralizedPoisson_removedSymmetryMultivector`, and `not_isDecomposable_and_not_isNambuPoisson_removedSymmetryMultivector` in `Papers/arxiv_2510_08307/SymmetryMultiConstruction.lean`).

---

### 3. Theorem 3.3 (`main.tex:649`): index range $1 \le i \le s - 2$ and unconditional rescaled $\mathcal{J}_i$

- **Compiled claim (`arXiv:2510.08307v1`, `main.tex:649`)**: After stating $i = 1, \dots, s - 4$ in `main.tex:641, 644`, the closing sentence at `main.tex:649` writes $i = 1, \dots, s - 2$ and claims without an additional nonvanishing hypothesis on the reduced multiplier that each $\mathcal{N}_i$ rescales to a generalized Poisson structure $\mathcal{J}_i$ realizing $\Gamma$ as Hamiltonian vector field for $(h_1, \dots, \hat{h}_i, \dots, h_{s-2})$.
- **Obstruction**: First, only the prefix symmetries $X_1, \dots, X_{s-4}$ are common to both summands of $\mathcal{N}$ (`main.tex:644`), so the symmetric deletion formula applies only to $1 \le i \le s - 4$. Second, even for $s \ge 6$, $2s > n + 4$, $1 \le i \le s - 4$, and a nowhere-vanishing ambient multiplier $\tilde{h}$, the reduced $(s - 3)$-ary multiplier $\tilde{h}_i$ obtained by deleting row $i$ and column $i$ can vanish identically on $M$.
- **Formal counterexample**: `Papers.arxiv_2510_08307.theorem33_index_range_counterexample` (`Papers/arxiv_2510_08307/SymmetryCounterexamples.lean`), taking $M = \mathbb{R}^7$ ($n = 7$, $s = 6$, $2s = 12 > 11$), $\Gamma = \partial_7$, $X_j = \partial_j$, and $h = (x_2, x_1, x_3, x_4)$. Here $\tilde{h} = -1$ everywhere, yet for $i = 1$ (`Fin` index `0 : Fin 2`) the reduced multiplier `removedSymmetryMultiplier X h 0` is identically $0$, so no multivector field proportional to `removedSymmetryMultivector Γ X 0` can make $\Gamma$ Hamiltonian for $(h_2, h_3, h_4)$ (and $(h_2, h_3, h_4)$ does not yield a non-trivial quasi-generalized Hamiltonian multiplier).
- **Formalized statement**: Keep the index range $1 \le i \le s - 4$ (`i : Fin (k + 2)`), require open-dense nonvanishing of `removedSymmetryMultiplier X h i` for `isQuasiGeneralizedHamiltonian_removedSymmetryMultivector` (while keeping `hamiltonianVectorFieldOf_and_isConstantOfMotion_removedSymmetryMultivector` unconditional), and assume nowhere vanishing of `removedSymmetryMultiplier X h i` for the global rescaling `rescaledRemovedSymmetryMultivector` (`isGeneralizedPoisson_and_hamiltonian_rescaledRemovedSymmetryMultivector` in `Papers/arxiv_2510_08307/SymmetryMultiConstruction.lean`).

---

### 4. Example 4.1 (`main.tex:751`): nonvanishing locus of $\det(\mathcal{M})$

- **Compiled claim (`arXiv:2510.08307v1`, `main.tex:751`)**: For $\det(\mathcal{M}) = (x_1^2 + x_2^2)^2 (x_5^2 + x_6^2)$ on $\mathbb{R}^{12}$, `main.tex:751` states that $\det(\mathcal{M})$ is non-zero on $\{(x_1, \dots, x_{12}) \ne (0, \dots, 0)\}$.
- **Obstruction**: $\det(\mathcal{M})$ vanishes on the larger union $\{x_1 = x_2 = 0\} \cup \{x_5 = x_6 = 0\}$, which contains nonzero points such as $(0, 0, 1, 0, \dots, 0)$.
- **Formal counterexample**: `Papers.arxiv_2510_08307.example41Det_zero_at_nonzero` (`Papers/arxiv_2510_08307/Applications.lean`), proving `Pi.single 2 1 ≠ 0 ∧ example41Det (Pi.single 2 1) = 0`.
- **Formalized statement**: The true nonvanishing locus $\{x \in \mathbb{R}^{12} \mid \det(\mathcal{M})(x) \ne 0\}$ is open and dense in $\mathbb{R}^{12}$ (`isOpen_example41Det_ne_zero` and `dense_example41Det_ne_zero` in `Papers/arxiv_2510_08307/Applications.lean`).

---

### 5. Example 4.1 (`main.tex:779`): sign in the quasi-Hamiltonian contraction formula

- **Compiled claim (`arXiv:2510.08307v1`, `main.tex:779`)**: With $\mathcal{N} = \Gamma \wedge Y_1 \wedge Y_2 \wedge Y_3 + \Gamma \wedge Y_1 \wedge Y_4 \wedge Y_5$, `main.tex:779` writes $\det(\mathcal{M})\,\Gamma(f) = \mathcal{N}(dh_1, dh_2, dh_3, df)$.
- **Obstruction**: Because $\mathcal{N}$ has order $4$ with $\Gamma$ in the first tensor slot and `df` is placed in the last (4th) argument rather than the first, moving `df` across $dh_1, dh_2, dh_3$ multiplies by $(-1)^3 = -1$, so $\mathcal{N}(dh_1, dh_2, dh_3, df) = -\det(\mathcal{M})\,\Gamma(f)$.
- **Formal counterexample**: `Papers.arxiv_2510_08307.bracket_example41Tensor_snoc_ne_pos` (`Papers/arxiv_2510_08307/Applications.lean`), exhibiting a coordinate function and point where `example41Tensor.bracket ![example41H 0, example41H 1, example41H 2, f] x ≠ (example41DetFun * vectorFieldDerivation example41Gamma f) x`.
- **Formalized statement**: Both orderings are verified in `Papers/arxiv_2510_08307/Applications.lean`: `bracket_example41Tensor_cons` proves $\mathcal{N}(df, dh_1, dh_2, dh_3) = +\det(\mathcal{M})\,\Gamma(f)$, while `bracket_example41Tensor_snoc` proves $\mathcal{N}(dh_1, dh_2, dh_3, df) = -\det(\mathcal{M})\,\Gamma(f)$, yielding `isQuasiGeneralizedHamiltonian_example41Tensor` with multiplier $-\det(\mathcal{M})$.

---

### 6. Example 4.2 (`main.tex:864–865`) and Subsection 4.1 (`main.tex:917, 943`): repeated coordinate derivatives in reduced and frequency-dependent tensors

- **Compiled claims (`arXiv:2510.08307v1`, `main.tex:864–865, 917, 943`)**:
  - In Example 4.2 on $\mathbb{R}^7$ (where $\Gamma = \partial_{x_7}$), `main.tex:864–865` prints $\partial_{x_6}$ at the front of both summands of $\mathcal{N}_1$ and $\mathcal{N}_2$, producing $\partial_{x_6} \wedge \partial_{x_2} \wedge \partial_{x_5} \wedge \partial_{x_6}$ and $\partial_{x_6} \wedge \partial_{x_1} \wedge \partial_{x_5} \wedge \partial_{x_6}$, before asserting $\mathcal{N}_i(df, dx_j, dx_3, dx_4) = \partial f / \partial x_7$ (`main.tex:874–875`).
  - In Remarks 4.1 and 4.2 of Subsection 4.1 on $\mathbb{R}^6$ (where $\Gamma = \omega\,\partial_{x_6}$), `main.tex:917, 943` print
    $$\mathcal{N}_\rho = \rho(x_1,\dots,x_5)\,\partial_{x_5} \wedge \partial_{x_1} \wedge \partial_{x_2} \wedge \partial_{x_3} + \rho(x_1,\dots,x_5)\,\partial_{x_5} \wedge \partial_{x_1} \wedge \partial_{x_4} \wedge \partial_{x_5}$$
    followed by $\Gamma = \mathcal{N}_\rho(\cdot, dh_1, dh_2, dh_3) = \omega\,\partial_{x_5}$ (`main.tex:921, 949`).
- **Obstruction**: Repeating $\partial_{x_6}$ on $\mathbb{R}^7$ or $\partial_{x_5}$ on $\mathbb{R}^6$ makes the second wedge summand identically zero by skew-symmetry, collapsing $\mathcal{N}_1, \mathcal{N}_2, \mathcal{N}_\rho$ to decomposable tensors and annihilating the $\partial_{x_7}$ drift in Example 4.2.
- **Formal verification**: `wedgeVectorFields_example42_repeated_coordVec_eq_zero` and `wedgeVectorFields_integrable_repeated_coordVec_eq_zero` (`Papers/arxiv_2510_08307/Applications.lean`) prove that both repeated-index wedge products vanish identically.
- **Formalized statement**: Replacing the leading factors with $\partial_{x_7}$ (`coordVec 7 6`) in `example42Reduced₁`, `example42Reduced₂` and with $\partial_{x_6}$ (`coordVec 6 5`) in `integrableFreqTensor` restores non-decomposability and the exact contraction identities (`bracket_example42Reduced₁`, `bracket_example42Reduced₂`, `bracket_integrableFreqTensor_cons`, and `isGeneralizedHamiltonian_integrableFreqTensor` in `Papers/arxiv_2510_08307/Applications.lean`).

---

### 7. Subsection 4.2 (`main.tex:991`): Lie bracket $[X_s, \Gamma] = 0$ for the 4D cyclic Lotka–Volterra system

- **Compiled claim (`arXiv:2510.08307v1`, `main.tex:991`)**: For the quadratic 4D cyclic Lotka–Volterra vector field $\Gamma$ and the Euler scaling symmetry $X_s = \sum_{i=1}^4 x_i \partial_{x_i}$, `main.tex:991` states $[X_s, \Gamma] = 0$.
- **Obstruction**: Because each component $\Gamma_i$ is homogeneous of degree $2$ in $(x_1, x_2, x_3, x_4)$, Euler's homogeneous function identity gives $[X_s, \Gamma] = (2 - 1)\Gamma = \Gamma \ne 0$.
- **Formal counterexample**: `Papers.arxiv_2510_08307.mlieBracket_lotkaVolterraEuler_gamma` together with `lotkaVolterraGamma_ne_zero` (`Papers/arxiv_2510_08307/ApplicationsLotkaVolterra.lean`).
- **Amended conclusion**: Every non-vanishing bracket term in the expansion of $[\mathcal{N}, \mathcal{N}]_S$ for $\mathcal{N} = \Gamma \wedge Y_1 + \Gamma \wedge X_s + Y_1 \wedge Y_2$ carries the wedge factor $[X_s, \Gamma] \wedge \Gamma = \Gamma \wedge \Gamma = 0$, so `schoutenBracket_lotkaVolterraBivector_self` still vanishes identically and `isGeneralizedPoisson_lotkaVolterraBivector`, `not_isDecomposable_lotkaVolterraBivector`, and `isQuasiGeneralizedHamiltonian_lotkaVolterraBivector` remain true (`Papers/arxiv_2510_08307/ApplicationsLotkaVolterra.lean`).

---

### 8. Theorem 3.2 (`main.tex:575`): condition $X_3(h) = 0$ vs. open-dense nonvanishing $X_3(h)$

- **Compiled claim (`arXiv:2510.08307v1`, `main.tex:575, 582, 626`)**: Condition 2 of Theorem 3.2 (`main.tex:575`) states $\Gamma(h) = X_1(h) = X_2(h) = 0$ together with $X_3(h) = 0$, while the proof (`main.tex:626`) computes $\mathcal{N}(\cdot, dh) = X_3(h)\,\Gamma$ and concludes that $\Gamma$ is quasi-generalized Hamiltonian with respect to $\mathcal{N}$ with multiplier $X_3(h)$.
- **Obstruction**: If $X_3(h) = 0$ in addition to $\Gamma(h) = X_1(h) = X_2(h) = 0$, then the Hamiltonian vector field $X_h = \mathcal{N}(\cdot, dh) = -X_3(h)\,\Gamma$ vanishes identically (`hamiltonianVectorFieldOf_theorem32Bivector_eq_zero_of_isConstantOfMotion`), so $h$ produces only the zero multiplier and cannot satisfy $g\Gamma = X_h$ for any nonzero $g$.
- **Formal counterexample**: `Papers.arxiv_2510_08307.theorem32_zero_X3_counterexample` (`Papers/arxiv_2510_08307/NambuStructures.lean`), taking $M = \mathbb{R}^5$, $\Gamma = \partial_1$, $X_1 = \partial_2$, $X_2 = \partial_3$, $X_3 = \partial_4$, and $h = x_5$ (with $\partial h / \partial x_5 = 1 \ne 0$). All printed hypotheses at `main.tex:569–576` hold, yet $X_h = 0$ and every smooth multiplier $g$ with $g\Gamma = X_h$ must satisfy $g = 0$.
- **Formalized statement**: Replace $X_3(h) = 0$ with open-dense nonvanishing `Dense {x : M | vectorFieldDerivation X₃ h x ≠ 0}` (as used in Subsection 4.2, where $X_s(h_\Sigma) = h_\Sigma$), yielding `isQuasiGeneralizedHamiltonian_theorem32Bivector` and `theorem32` (`Papers/arxiv_2510_08307/NambuStructures.lean`).

## Source & Attribution

- **Title**: *(Quasi) Hamiltonian Systems and Non-Decomposable Poisson Geometry*
- **Author(s)**: C. Sardón, X. Zhao
- **Copyright**: Copyright © 2025 C. Sardón, X. Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.08307 (`arXiv:2510.08307v1`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

The formalization covers all mathematical definitions, propositions, theorems, remarks, and Section 4 dynamical examples in the compiled source `main.tex` (`arXiv:2510.08307v1`, lines 1–1138), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using shared differential-geometric and exterior-power carriers from `Mathlib`, `TauCeti`, and `PaperLib`:

- **Reusable linear-algebraic foundation** (`PaperLib.LinearAlgebra.ExteriorPower.WeitzenbockDecomposability`): defines the dual interior contraction `exteriorPower.interiorDual` via Clifford contraction, proves the Weitzenböck reconstruction theorem and Weitzenböck–Gautheron decomposability equivalence in degree $r + 1 \ge 3$ (together with sharpness at $r = 1$), establishes the characteristic-free trivector Plücker decomposability equivalence on $\bigwedge^3 V$, and proves general non-decomposability criteria for three-term bivector sums and two-term $(k + 2)$-vector sums sharing a $k$-vector prefix.
- **Smooth manifold carriers**: `SmoothMultivector I M m` represents smooth sections of the exterior power bundle $\bigwedge^m T M$ paired against exact differentials `df_i` on arbitrary smooth boundaryless $T_2$ finite-dimensional real manifolds `(I, M)`, connecting directly in degree $2$ with `LinearMap.IsPoissonBracket` (`PaperLib.Geometry.Manifold.PoissonManifold.Basic`) and `derivationEquivSmoothVectorField` (`PaperLib.Geometry.Manifold.Bivector`).

## Module Map

| Module | Paper Coverage (`main.tex`) | Key Formalized Declarations |
| --- | --- | --- |
| `PaperLib/LinearAlgebra/ExteriorPower/WeitzenbockDecomposability.lean` | Weitzenböck–Gautheron & Plücker decomposability | `exteriorPower.interiorDual`, `exteriorPower.mem_range_ιMulti_iff_contract_wedge_interiorDual_add_eq_zero`, `exteriorPower.mem_range_ιMulti_three_iff_forall_wedge_interiorDual_eq_zero`, `exteriorPower.bivector_three_term_not_mem_range_ιMulti`, `exteriorPower.common_prefix_two_plane_sum_not_mem_range_ιMulti` |
| `Papers/arxiv_2510_08307/Defs.lean` | Sec. 2 (defs, Nambu–Poisson, generalized $m$-Poisson, decomposability, Hamiltonian/quasi-Hamiltonian) | `SmoothMultivector`, `SmoothMultivector.wedge`, `SmoothMultivector.bracket`, `SmoothMultivector.IsNambuPoisson`, `SmoothMultivector.IsGeneralizedPoisson`, `SmoothMultivector.IsDecomposable`, `SmoothMultivector.hamiltonianVectorFieldOf`, `SmoothMultivector.IsGeneralizedHamiltonian`, `SmoothMultivector.IsQuasiGeneralizedHamiltonian` |
| `Papers/arxiv_2510_08307/LieDerivative.lean` | Sec. 2 (`i(df) 𝒩`, multiderivation reconstruction, `L_X 𝒩`) | `SmoothMultivector.interiorFunction`, `SmoothMultivector.ofAlternatingMultiderivation`, `SmoothMultivector.lieDeriv`, `SmoothMultivector.lieDeriv_ofVectorField` |
| `Papers/arxiv_2510_08307/SchoutenBracketHalf.lean`, `SchoutenBracket.lean`, `SchoutenBilinearity.lean` | Sec. 2 (Schouten–Nijenhuis bracket, skew-symmetry, bilinearity) | `SmoothMultivector.schoutenBracket`, `SmoothMultivector.schoutenBracket_skew`, `SmoothMultivector.schoutenBracket_self_eq_zero_of_odd_order`, `SmoothMultivector.schoutenBracket_ofVectorField` |
| `Papers/arxiv_2510_08307/SchoutenDecomposable.lean` | Sec. 2 (decomposable Schouten bracket & even-order vanishing) | `SmoothMultivector.schoutenBracket_wedgeVectorFields`, `SmoothMultivector.schoutenBracket_self_eq_zero_of_wedgeVectorFields`, `SmoothMultivector.schoutenBracket_wedgeVectorFields_eq_zero` |
| `Papers/arxiv_2510_08307/GeneralizedPoissonCriteria.lean` | Sec. 2 (generalized Jacobi identity, Prop. 2.1 even order, Rem. 2.3) | `SmoothMultivector.isGeneralizedPoisson_iff_schoutenBracket_eq_zero`, `SmoothMultivector.SatisfiesPluckerCondition`, `SmoothMultivector.SatisfiesCoordLieDerivCondition` |
| `Papers/arxiv_2510_08307/OddOrderCriteria.lean` | Sec. 2 (Prop. 2.1 odd & unified, Rem. 2.3, rescaling) | `SmoothMultivector.isGeneralizedPoisson_iff_plucker_and_coordLieDeriv`, `SmoothMultivector.isGeneralizedPoisson_iff`, `SmoothMultivector.IsGeneralizedPoisson.of_isDecomposable` |
| `Papers/arxiv_2510_08307/SchoutenGradedIdentities.lean` | Sec. 2 (graded Leibniz/Jacobi, Nambu invariance & closure) | `SmoothMultivector.schoutenBracket_wedge`, `SmoothMultivector.schoutenBracket_jacobi`, `SmoothMultivector.isNambuPoisson_iff_forall_lieDeriv_hamiltonianVectorFieldOf_eq_zero`, `SmoothMultivector.isConstantOfMotion_bracket_of_isNambuPoisson` |
| `Papers/arxiv_2510_08307/CoordinateSpace.lean` | Coordinate model spaces `ℝ^d` | `smoothLieBracket`, `coordFun`, `coordVec`, `linearIndependent_coordVec`, `wedgeVectorFields_coordVec_ne_zero` |
| `Papers/arxiv_2510_08307/NambuStructures.lean` | Sec. 2 (Rem. 2.4, Prop. 2.2, non-invariance/non-closure witness) & Sec. 3 (Rem. 3.2, Rem. 3.3, Thm. 3.2) | `IsNambuPoisson.isPointwiseDecomposableAt`, `IsNambuPoisson.isGeneralizedPoisson`, `exists_even_isGeneralizedPoisson_not_isNambuPoisson`, `exists_odd_isGeneralizedPoisson_not_isNambuPoisson`, `exists_isGeneralizedPoisson_not_isConstantOfMotion_bracket`, `satisfiesPluckerCondition_three_iff_forall_isPointwiseDecomposableAt`, `remark32Trivector`, `theorem32`, `theorem32_zero_X3_counterexample` |
| `Papers/arxiv_2510_08307/SymmetryConstruction.lean` | Sec. 3 (Thm. 3.1 tensor, Rem. 3.1, Rem. 3.4) | `symmetryMultivector`, `symmetryMultiplier`, `IsRelaxedSymmetryFamily`, `not_isDecomposable_symmetryMultivector`, `not_isNambuPoisson_symmetryMultivector`, `isGeneralizedPoisson_symmetryMultivector` |
| `Papers/arxiv_2510_08307/SymmetryHamiltonian.lean` | Sec. 3 (Thm. 3.1 contractions, open-dense & global rescaling) | `bracket_symmetryMultivector_cons`, `isQuasiGeneralizedHamiltonian_symmetryMultivector`, `isConstantOfMotion_symmetryMultiplier`, `hamiltonianVectorFieldOf_rescaledOnOpenDense`, `isGeneralizedHamiltonian_rescaledSymmetryMultivector` |
| `Papers/arxiv_2510_08307/SymmetryMultiConstruction.lean` | Sec. 3 (Thm. 3.3 multi-quasi-Hamiltonian family) | `removedSymmetryMultivector`, `removedSymmetryMultiplier`, `rescaledRemovedSymmetryMultivector`, `isGeneralizedPoisson_removedSymmetryMultivector`, `isQuasiGeneralizedHamiltonian_removedSymmetryMultivector`, `isGeneralizedPoisson_and_hamiltonian_rescaledRemovedSymmetryMultivector` |
| `Papers/arxiv_2510_08307/SymmetryCounterexamples.lean` | Sec. 3 boundary counterexamples | `theorem31_global_rescaling_counterexample`, `theorem33_s_eq_five_counterexample`, `theorem33_index_range_counterexample` |
| `Papers/arxiv_2510_08307/Applications.lean` | Sec. 4 (Ex. 4.1, Ex. 4.2, Subsec. 4.1) | `example41Tensor`, `isQuasiGeneralizedHamiltonian_example41Tensor`, `example42Tensor`, `isGeneralizedHamiltonian_example42Tensor`, `example42Reduced₁`, `example42Reduced₂`, `integrableConstTensor_properties`, `integrableFreqTensor` |
| `Papers/arxiv_2510_08307/ApplicationsLotkaVolterra.lean` | Sec. 4 (Subsec. 4.2 4D cyclic Lotka–Volterra) | `lotkaVolterraGamma`, `lotkaVolterraSumIntegral`, `lotkaVolterraProdIntegral`, `lotkaVolterraBivector`, `mlieBracket_lotkaVolterraEuler_gamma`, `lotkaVolterraBivector_eq_coord_sum`, `schoutenBracket_lotkaVolterraBivector_self`, `isQuasiGeneralizedHamiltonian_lotkaVolterraBivector` |

## Formalization Context

Eight mathematical discrepancies identified in `arXiv:2510.08307v1` are documented with compiling counterexamples and amended theorems in `## Formalization Notes` (global smooth rescaling vs. open-dense nonvanishing in Theorem 3.1; $s = 5$ vs. $s \ge 6$ and $i \le s - 4$ with nonvanishing reduced multiplier in Theorem 3.3; the zero locus of $\det(\mathcal{M})$ and argument-ordering sign in Example 4.1; repeated coordinate derivatives in Example 4.2 and Subsection 4.1; $[X_s, \Gamma] = \Gamma \ne 0$ in Subsection 4.2; and $X_3(h) = 0$ vs. open-dense nonvanishing $X_3(h)$ in Theorem 3.2).

Three clarifying conventions are recorded directly in the formalization:
1. **Quasi-generalized Hamiltonian multipliers (`main.tex:322–327, 362`)**: While `main.tex:322–326` omits an explicit nondegeneracy condition on the smooth multiplier $g$, `SmoothMultivector.IsQuasiGeneralizedHamiltonian` requires `g ≠ 0` and `Dense {x : M | g x ≠ 0}` (nonvanishing on an open dense subset of $M$, matching Theorem 3.1 Condition 3 at `main.tex:362` and ensuring by skew-symmetry and continuity that the functions $f_i$ are constants of motion of $\Gamma$ as stated at `main.tex:326`), ruling out the trivial witness $g = 0, f = 0$ and bump-supported degeneracies.
2. **Degree $m = 2$ and Remark 3.4 (`main.tex:633–635`)**: In degree $m = 2$, Takhtajan's binary Fundamental Identity coincides with the Jacobi identity (`isNambuPoisson_two_iff_isGeneralizedPoisson`), so non-decomposable generalized $2$-Poisson bivectors (`isNambuPoisson_theorem32Bivector`, `isNambuPoisson_lotkaVolterraBivector`) are still binary Nambu–Poisson; Gautheron's decomposability obstruction begins at order $m \ge 3$ (`not_isNambuPoisson_symmetryMultivector`, `not_isNambuPoisson_example42Tensor`).
3. **Subsection 4.1 ambient space (`main.tex:885, 891, 919, 945`)**: Prose at `main.tex:885` refers to $\mathbb{R}^4 \times \mathbb{S}^1$, whereas the equations (`main.tex:891, 919, 945`) use six coordinates $(x_1, \dots, x_6) = (I_1, \dots, I_5, \theta)$ on $\mathbb{R}^6$; `Applications.lean` formalizes Subsection 4.1 on `Fin 6 → ℝ`.
