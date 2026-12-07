# Noncommutative Heisenberg–Robertson–Schrödinger Uncertainty Principles (`arXiv:2502.05154v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title**: *Noncommutative Heisenberg-Robertson-Schrodinger Uncertainty Principles*
- **Author**: K. Mahesh Krishna
- **Source**: [`arXiv:2502.05154v1`](https://arxiv.org/abs/2502.05154) (`NON_HEISENBERG.tex`)
- **Axioms**: Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All line numbers below refer to `NON_HEISENBERG.tex` in `arXiv:2502.05154v1`.

### 1. Noncommutativity obstruction in the second inequality of Theorem 2.1(i)–(iv)

- **Location**: `NON_HEISENBERG.tex`, Theorem 2.1(i)–(iv) (lines 170, 176, 181, 187) and proof of Theorem 2.1(i) (line 230).
- **Note**: In the proof of Theorem 2.1(i) (line 230), setting $c = \langle Ax - \langle Ax, x \rangle_{\mathcal{A}} x, Bx - \langle Bx, x \rangle_{\mathcal{A}} x \rangle_{\mathcal{A}}$, the paper claims
  $$c c^* = \left(\frac{c + c^*}{2}\right)^2 - \left(\frac{c - c^*}{2}\right)^2 \ge -\frac{(c - c^*)^2}{4}$$
  and similarly $c^* c \ge -\frac{(c - c^*)^2}{4}$ in (iii) and the square-root versions in (ii) and (iv). In a noncommutative $C^*$-algebra, however,
  $$\left(\frac{c + c^*}{2}\right)^2 - \left(\frac{c - c^*}{2}\right)^2 = \frac{c c^* + c^* c}{2},$$
  which equals $c c^*$ only when $c$ is normal ($c c^* = c^* c$, equivalently $\operatorname{Re}(c) = \frac{c + c^*}{2}$ and $\operatorname{Im}(c) = \frac{c - c^*}{2i}$ commute). When $\mathcal{A} = M_2(\mathbb{C})$ and $c = \begin{pmatrix} 1 & -i \\ -i & 0 \end{pmatrix}$, we have
  $$c c^* + \frac{(c - c^*)^2}{4} = \begin{pmatrix} 2 & i \\ -i & 1 \end{pmatrix} - \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix} = \begin{pmatrix} 1 & i \\ -i & 0 \end{pmatrix},$$
  which is not positive semidefinite (evaluated against $v = (1, 2i)^T$, $\langle v, (c c^* + \frac{1}{4}(c - c^*)^2) v \rangle = -3 < 0$). Notice that Theorem 2.1(v)–(ix) and Corollary 2.2 do **not** use this step, because Theorem 2.1(vi) averages $c c^*$ and $c^* c$ so the commutator $[c, c^*]$ cancels unconditionally.
- **Counterexample**: Formalized in `Papers.arxiv_2502_05154.erratum_1_theorem_2_1_i_second_counterexample` (`Papers/arxiv_2502_05154/Counterexamples.lean`) on `TwoGenLeftModule (CStarMatrix (Fin 2) (Fin 2) ℂ)` at the unit vector $e_1 = (1, 0)$ with self-adjoint operators $T = \operatorname{matrixPMap}(0, 0, c_1)$ and $S = \operatorname{matrixPMap}(0, 0, 1)$.
- **Amended statements**: `Papers.arxiv_2502_05154.theorem_2_1_i_second_of_commute` (requiring `Commute (c + star c) (c - star c)`) and `theorem_2_1_i_second_comm`, `theorem_2_1_ii_second_comm`, `theorem_2_1_iii_second_comm`, `theorem_2_1_iv_second_comm` (for commutative $C^*$-algebras).

### 2. Sign of $[\langle Ax, x \rangle_{\mathcal{A}}, \langle Bx, x \rangle_{\mathcal{A}}]$ in the rewritten commutator product

- **Location**: `NON_HEISENBERG.tex`, Theorem 2.1(i)–(vii) (lines 171, 176, 182, 187, 192, 198, 203), proof of Theorem 2.1(i) (line 236), and Corollary 2.2(i) (line 278).
- **Note**: Because $\langle Ax, x \rangle_{\mathcal{A}}$ and $\langle Bx, x \rangle_{\mathcal{A}}$ are self-adjoint when $A$ and $B$ are symmetric/self-adjoint, their commutator is skew-adjoint:
  $$[\langle Ax, x \rangle_{\mathcal{A}}, \langle Bx, x \rangle_{\mathcal{A}}]^* = -[\langle Ax, x \rangle_{\mathcal{A}}, \langle Bx, x \rangle_{\mathcal{A}}].$$
  Consequently,
  $$-\bigl(\langle [A, B]x, x \rangle_{\mathcal{A}} + [\langle Ax, x \rangle_{\mathcal{A}}, \langle Bx, x \rangle_{\mathcal{A}}]\bigr)^2 = \bigl(\langle [A, B]x, x \rangle_{\mathcal{A}} + [\langle Ax, x \rangle_{\mathcal{A}}, \langle Bx, x \rangle_{\mathcal{A}}]\bigr)\bigl(\langle x, [A, B]x \rangle_{\mathcal{A}} - [\langle Ax, x \rangle_{\mathcal{A}}, \langle Bx, x \rangle_{\mathcal{A}}]\bigr),$$
  with a **minus** sign before $[\langle Ax, x \rangle_{\mathcal{A}}, \langle Bx, x \rangle_{\mathcal{A}}]$ in the second factor rather than a plus sign.
- **Counterexample**: Formalized in `Papers.arxiv_2502_05154.erratum_2_and_joint_nonvacuity_witness` (`Papers/arxiv_2502_05154/Counterexamples.lean`) on `TwoGenLeftModule (CStarMatrix (Fin 2) (Fin 2) ℂ)` at the unit vector $x = (\frac{3}{5} I_2, \frac{4}{5} I_2)$ with self-adjoint operators $T = \operatorname{matrixPMap}(0, 0, a_0)$ and $S = \operatorname{matrixPMap}(0, 0, d_0)$ where $a_0 = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$ and $d_0 = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$: the squared left-hand side equals $\frac{112^2}{625^2} I_2$, whereas the product with $+[\langle Ax, x \rangle_{\mathcal{A}}, \langle Bx, x \rangle_{\mathcal{A}}]$ equals $\frac{112 \cdot 688}{625^2} I_2$.
- **Amended statements**: `Papers.arxiv_2502_05154.commutator_sq_eq_mul_adj` and `Papers.arxiv_2502_05154.corollary_2_2_i` (`Papers/arxiv_2502_05154/NoncommutativeUncertainty.lean`).

## Source & Attribution

- **Title**: *Noncommutative Heisenberg-Robertson-Schrodinger Uncertainty Principles*
- **Creator**: K. Mahesh Krishna
- **Identifier**: `arXiv:2502.05154` (`arXiv:2502.05154v1`), https://arxiv.org/abs/2502.05154
- **Copyright**: Copyright © 2025 the author(s).
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
- **Adaptation Notice**: This Lean 4 formalization is an adapted work translating and formalizing the mathematical definitions, theorem statements, and proofs from `NON_HEISENBERG.tex` (`arXiv:2502.05154v1`) into Lean 4. No endorsement by the original author is implied.

## Scope and Formalized Results

This formalization covers the mathematical content of `arXiv:2502.05154v1` (Sections 1 and 2: Theorems 1.1, 1.2, 1.4, 2.1(i)–(ix), and Corollary 2.2(i)–(iv)), with two source discrepancies in Theorem 2.1(i)–(iv) and the rewritten commutator signs resolved and witnessed by explicit counterexamples in `## Formalization Notes`:

1. **Left Hilbert C\*-modules and Paschke–Rieffel Cauchy–Schwarz (`Papers/arxiv_2502_05154/HilbertCStarModule.lean`)**:
   - `LeftCStarModule` (Definition 1.3): left Hilbert C\*-modules over a C\*-algebra `A` with left `A`-linear, `A`-valued inner product `⟪x, y⟫_A` and C\*-norm `‖x‖ = √‖⟪x, x⟫_A‖`.
   - `LeftCStarModule.toOppositeCStarModule`: equivalence with Mathlib's right `CStarModule Aᵐᵒᵖ` on the conjugate complex vector space `ConjComplexSpace E`.
   - `LeftCStarModule.inner_mul_inner_swap_le` and `LeftCStarModule.norm_inner_le` (Theorem 1.4): Paschke–Rieffel noncommutative Cauchy–Schwarz inequalities `⟪x, y⟫_A ⟪y, x⟫_A ≤ ‖⟪y, y⟫_A‖ • ⟪x, x⟫_A` and `‖⟪x, y⟫_A‖ ≤ ‖x‖ ‖y‖`.
   - `LeftCStarModule.instSelf` and `LeftCStarModule.ofInnerProductSpace`: canonical instances on any C\*-algebra `A` (`⟪x, y⟫_A = x y^*`) and any complex Hilbert space `H` (`⟪x, y⟫_ℂ = ⟪y, x⟫_ℂ`).

2. **Unbounded Self-Adjoint Morphisms and Uncertainty Quantities (`Papers/arxiv_2502_05154/UnboundedMorphisms.lean`)**:
   - `IsModuleSymmetric` and `IsModuleSelfAdjoint`: symmetry and self-adjointness for partially defined `A`-linear operators `T : E →ₗ.[A] E`, together with `isModuleSelfAdjoint_complex_iff_isSelfAdjoint` (equivalence with Mathlib's `IsSelfAdjoint` when `A = ℂ`).
   - `opMul`, `opComm`, and `opAntiComm`: operator product `T S`, commutator `[T, S] = T S - S T`, and anti-commutator `{T, S} = T S + S T` on `𝒟(T S) ∩ 𝒟(S T)`.
   - `normUncertainty` (`Δ_x(T)`) and `modularUncertainty` (`d_x(T)`), together with `inner_centeredVec_self`, `modularUncertainty_sq`, `normUncertainty_eq_norm_modularUncertainty`, `inner_centeredVec_cross`, `inner_centeredVec_add_swap`, and `inner_centeredVec_sub_swap`.

3. **Noncommutative Uncertainty Principles (`Papers/arxiv_2502_05154/NoncommutativeUncertainty.lean`)**:
   - `theorem_2_1_i_first`, `theorem_2_1_ii_first`, `theorem_2_1_iii_first`, `theorem_2_1_iv_first`: first inequalities of Theorem 2.1(i)–(iv) for arbitrary noncommutative unital C\*-algebras.
   - `theorem_2_1_i_second_of_commute`, `theorem_2_1_i_second_comm`, `theorem_2_1_ii_second_comm`, `theorem_2_1_iii_second_comm`, `theorem_2_1_iv_second_comm`: second inequalities of Theorem 2.1(i)–(iv) under the exact commutativity condition needed for their validity (see `## Formalization Notes`).
   - `theorem_2_1_v_first` and `theorem_2_1_v_second`: Theorem 2.1(v) in norm form for arbitrary noncommutative unital C\*-algebras.
   - `theorem_2_1_vi` and `theorem_2_1_vii`: Theorem 2.1(vi) and (vii) (Abstract Inequalities (1) and (2)), proved unconditionally for arbitrary noncommutative unital C\*-algebras.
   - `theorem_2_1_viii` and `theorem_2_1_ix`: commutative C\*-algebra specializations of Theorem 2.1(vi) and (vii).
   - `corollary_2_2_i`, `corollary_2_2_ii`, `corollary_2_2_iii`, and `corollary_2_2_iv`: Noncommutative Heisenberg–Robertson Uncertainty Principles (Corollary 2.2(i)–(iv)), with the corrected commutator sign in `corollary_2_2_i`.

4. **Classical Hilbert Space Specialization (`Papers/arxiv_2502_05154/ClassicalSpecialization.lean`)**:
   - `hilbertUncertainty`, `hilbertUncertainty_eq_normUncertainty`, and `hilbertUncertainty_eq_sqrt_norm_sq_sub`.
   - `theorem_1_1_heisenberg_robertson` (Theorem 1.1) and `theorem_1_2_schrodinger` (Theorem 1.2) derived from the `A = ℂ` specialization.

5. **Noncommutative Matrix Models and Counterexamples (`Papers/arxiv_2502_05154/Counterexamples.lean`)**:
   - `TwoGenLeftModule` and `TwoGenLeftModule.matrixPMap`: concrete rank-2 free left Hilbert C\*-module over `M_2(ℂ) = CStarMatrix (Fin 2) (Fin 2) ℂ` and self-adjoint module morphisms.
   - `erratum_1_theorem_2_1_i_second_counterexample` and `erratum_2_and_joint_nonvacuity_witness`: concrete non-vacuity witness and compiling `M_2(ℂ)` counterexamples for the two formalization notes in `## Formalization Notes`.

## Source-to-Module Mapping

| Source (`NON_HEISENBERG.tex`, `arXiv:2502.05154v1`) | Lean File | Main Declarations |
|---|---|---|
| Section 1, Theorem 1.1 (Eq. (1), lines 111–116) | `ClassicalSpecialization.lean` | `theorem_1_1_heisenberg_robertson` |
| Section 1, Theorem 1.2 (lines 118–126) | `ClassicalSpecialization.lean` | `theorem_1_2_schrodinger` |
| Section 1, Definition 1.3 (lines 128–137) | `HilbertCStarModule.lean` | `LeftCStarModule`, `LeftCStarModule.toOppositeCStarModule` |
| Section 1, Theorem 1.4 (lines 139–144) | `HilbertCStarModule.lean` | `LeftCStarModule.inner_mul_inner_swap_le`, `LeftCStarModule.norm_inner_le` |
| Section 2, Definitions (lines 151–163) | `UnboundedMorphisms.lean` | `IsModuleSymmetric`, `IsModuleSelfAdjoint`, `normUncertainty`, `modularUncertainty`, `opComm`, `opAntiComm` |
| Section 2, Theorem 2.1(i)–(iv) (lines 166–189) | `NoncommutativeUncertainty.lean` | `theorem_2_1_i_first`, `theorem_2_1_i_second_of_commute`, `theorem_2_1_i_second_comm`, `theorem_2_1_ii_first`, `theorem_2_1_ii_second_comm`, `theorem_2_1_iii_first`, `theorem_2_1_iii_second_comm`, `theorem_2_1_iv_first`, `theorem_2_1_iv_second_comm` |
| Section 2, Theorem 2.1(v) (lines 190–194) | `NoncommutativeUncertainty.lean` | `theorem_2_1_v_first`, `theorem_2_1_v_second` |
| Abstract (1)–(2) & Section 2, Theorem 2.1(vi)–(ix) (lines 83–87, 195–216) | `NoncommutativeUncertainty.lean` | `theorem_2_1_vi`, `theorem_2_1_vii`, `theorem_2_1_viii`, `theorem_2_1_ix` |
| Section 2, Corollary 2.2(i)–(iv) (lines 272–293) | `NoncommutativeUncertainty.lean` | `corollary_2_2_i`, `corollary_2_2_ii`, `corollary_2_2_iii`, `corollary_2_2_iv` |
