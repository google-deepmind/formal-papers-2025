module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengkai Zhu, Renfeng Peng, Bin Gao, Xin
   Wang, "Riemannian Optimization for Holevo Capacity", arXiv:2501.11576 (v1),
   https://arxiv.org/abs/2501.11576. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11576.HolevoCalculus
public import Papers.arxiv_2501_11576.PureStateReduction
public import PaperLib.InformationTheory.QuantumChannel.Tensor

import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.Analysis.Matrix.Kronecker

/-!
# Closed-Form Riemannian Gradients for General, Classical-Quantum, and Tensor Channels

Closed-form Riemannian gradient formulas for the Holevo cost function $f_{\mathcal{N}}$ on
$\mathcal{M}_N = \Delta_+^{N-1} \times (\mathrm{S}^{d_A-1})^N$, its specialization to
classical-quantum channels on the open simplex, and its product-state decomposition for tensor
product channels $\mathcal{N} \otimes \mathcal{N}'$:

1. **Riemannian gradient of $f_{\mathcal{N}}$ (`prop:qq_de`, repaired)**:
   - `holevoCostRGrad`: Riemannian gradient $\mathrm{grad}\,f_{\mathcal{N}}(m)$ on
     `HolevoManifold n N`, verified via `hasDerivAt_holevoCost_retract` to satisfy
     $\left.\frac{d}{dt}\right|_{t=0} f_{\mathcal{N}}(\mathrm{R}_m(t\xi)) =
     \langle \xi, \mathrm{grad}\,f_{\mathcal{N}}(m) \rangle_m$.
   - `holevoCostRGrad_fst_apply` and `holevoCostRGrad_fst_sum_eq_zero`: closed-form simplex
     component $[\mathrm{grad}\,f_{\mathcal{N}}(m)]_0(j) = -D(\sigma_j \Vert \sigma) +
     \frac{1}{N}\sum_{r=0}^{N-1} D(\sigma_r \Vert \sigma)$ summing to `0`.
   - `holevoCostRGrad_snd_apply`: closed-form pure-state sphere component
     $[\mathrm{grad}\,f_{\mathcal{N}}(m)]_i = 2p_i[\mathcal{N}^\dagger(\log_2\sigma -
     \log_2\sigma_i) + D(\sigma_i \Vert \sigma)\mathbb{I}]|\psi_i\rangle$.
2. **Classical-quantum (cq) channel simplex gradient (Corollary 2, repaired)**:
   - `cqQuantumChannel`: measure-and-prepare quantum channel $A \mapsto \sum_x A_{xx} \Phi(x)$
     associated to a cq channel $\Phi : \mathcal{X} \to \mathcal{D}(B)$.
   - `cqHolevoCost`, `cqHolevoRGrad`, `cqHolevoRGrad_apply`,
     `cqHolevoRGrad_eq_holevoCostRGrad_fst`, and `hasDerivAt_cqHolevoCost_retract`.
3. **Product-state Riemannian gradient for tensor channels (`prop:2copy_qq_de`, repaired)**:
   - `kronVec`, `kronPureState`, `kronOpenSimplex`, and `kronHolevoManifold`: Kronecker product
     pure-state ensemble $\{p_i q_j, |\psi_i\rangle \otimes |\phi_j\rangle\}$ on
     `HolevoManifold (n₁ × n₂) (N₁ * N₂)`.
   - `holevoCostRGrad_kronecker_snd_apply`: exact sphere gradient decomposition
     $[\mathrm{grad}\,f_{\mathcal{N} \otimes \mathcal{N}'}(m_1 \otimes m_2)]_{(i,j)} =
     q_j\bigl([\mathrm{grad}\,f_{\mathcal{N}}(m_1)]_i \otimes |\phi_j\rangle\bigr) +
     p_i\bigl(|\psi_i\rangle \otimes [\mathrm{grad}\,f_{\mathcal{N}'}(m_2)]_j\bigr)$.
   - `norm_holevoCostRGrad_kronecker_snd_le` and
     `norm_holevoCostRGrad_kronecker_snd_le_two_mul`: $\varepsilon$-stationarity bound
     $\|[\mathrm{grad}\,f_{\mathcal{N} \otimes \mathcal{N}'}(m_1 \otimes m_2)]_{(i,j)}\| \le
     (q_j + p_i)\varepsilon \le 2\varepsilon$.

## Main declarations

- `holevoCost_eq_holevoCostAmbient`, `holevoCostRGrad`, `hasDerivAt_holevoCost_retract`,
  `holevoCostRGrad_fst_apply`, `holevoCostRGrad_fst_sum_eq_zero`,
  `re_inner_applyHeisenbergDual_log2Diff`, `holevoCostRGrad_snd_apply`.
- `cqQuantumChannel`, `cqQuantumChannel_apply`, `cqQuantumChannel_basis_toDensityMatrix`,
  `cqHolevoCost`, `cqHolevoRGrad`, `cqHolevoRGrad_apply`,
  `cqHolevoRGrad_eq_holevoCostRGrad_fst`, `hasDerivAt_cqHolevoCost_retract`.
- `kronVec`, `norm_kronVec`, `kronPureState`, `kronOpenSimplex`, `kronHolevoManifold`,
  `holevoCostRGrad_kronecker_snd_apply`, `norm_holevoCostRGrad_kronecker_snd_le`,
  `norm_holevoCostRGrad_kronecker_snd_le_two_mul`.

## Source correspondence

- `arxiv_v1.tex` (`arXiv:2501.11576v1`), Section III:
  - Proposition 1 (`prop:qq_de`, lines 143–152): `holevoCostRGrad`,
    `hasDerivAt_holevoCost_retract`, `holevoCostRGrad_fst_apply`,
    `holevoCostRGrad_fst_sum_eq_zero`, `holevoCostRGrad_snd_apply`.
  - Corollary 2 (lines 238–243): `cqQuantumChannel`, `cqHolevoCost`, `cqHolevoRGrad`,
    `cqHolevoRGrad_apply`, `cqHolevoRGrad_eq_holevoCostRGrad_fst`,
    `hasDerivAt_cqHolevoCost_retract`.
  - Proposition 3 (`prop:2copy_qq_de`, lines 266–274) and stationarity remark (line 275):
    `kronHolevoManifold`, `holevoCostRGrad_kronecker_snd_apply`,
    `norm_holevoCostRGrad_kronecker_snd_le`, `norm_holevoCostRGrad_kronecker_snd_le_two_mul`.

## Formalization notes

- **Proposition 1 (`prop:qq_de`, lines 146–151)**: In `arXiv:2501.11576v1`, the simplex component
  of the Riemannian gradient is printed as
  $q_j = 1 - D(\sigma_j \Vert \sigma) + p_j(\sum_k p_k D(\sigma_k \Vert \sigma) - 1)$
  (in natural-logarithm units, subtracting $p_j \sum_k p_k \partial_{p_k}\bar{f}_{\mathcal{N}}$
  instead of the mean $\frac{1}{N}\sum_k \partial_{p_k}\bar{f}_{\mathcal{N}}$ under the Euclidean
  simplex metric and projection
  $[\mathrm{Proj}_p(x)]_i = x_i - \frac{1}{N}\sum_j x_j$ defined in lines 124 and 133), which
  does not sum to $0$ in general. Under the Euclidean simplex metric and projection of Eq. `(4)`,
  the exact simplex component is
  $[\mathrm{grad}\,f_{\mathcal{N}}(m)]_0(j) = -D(\sigma_j \Vert \sigma) +
  \frac{1}{N}\sum_{r=0}^{N-1} D(\sigma_r \Vert \sigma)$ (`holevoCostRGrad_fst_apply`).
- **Corollary 2 (lines 238–243)**: Inherits the same non-tangent simplex formula (plus a typo
  $D(\rho_x \Vert \rho)$ inside the inner sum $\sum_j p_j D(\rho_x \Vert \rho)$); under the
  Euclidean simplex metric of Section III, the gradient is
  $-D(\rho_x \Vert \rho) + \frac{1}{|\mathcal{X}|}\sum_{y \in \mathcal{X}} D(\rho_y \Vert \rho)$
  (`cqHolevoRGrad_apply`).
- **Proposition 3 (`prop:2copy_qq_de`, lines 267–273)**: In `arXiv:2501.11576v1`, the sphere
  gradient on product states $|\psi_i\rangle \otimes |\phi_j\rangle$ is printed with weights
  $(1 - q_j)$ and $(1 - p_i)$ (and $|\psi_j\rangle$ for $|\phi_j\rangle$). Expanding the joint
  prefactor $2 p_i q_j$, $\log_2(\sigma \otimes \sigma') - \log_2(\sigma_i \otimes \sigma'_j)$,
  and $D(\sigma_i \otimes \sigma'_j \Vert \sigma \otimes \sigma')$ yields the exact weights $q_j$
  and $p_i$ (`holevoCostRGrad_kronecker_snd_apply`), preserving the $\le 2\varepsilon$ bound on
  line 275 (`norm_holevoCostRGrad_kronecker_snd_le_two_mul`).
-/

public section

namespace Papers.arxiv_2501_11576

noncomputable section

open Filter Matrix QuantumInformation Topology
open scoped CStarAlgebra ComplexOrder InnerProductSpace Kronecker MatrixOrder

private lemma re_inner_real_smul_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) (c : ℝ) : RCLike.re ⟪x, c • y⟫_ℂ = c * RCLike.re ⟪x, y⟫_ℂ := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right]
  exact RCLike.smul_re c ⟪x, y⟫_ℂ

private lemma isHermitian_sum_real_smul {k ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (M : ι → Matrix k k ℂ) (hM : ∀ j ∈ s, (M j).IsHermitian) :
    (∑ j ∈ s, w j • M j).IsHermitian := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isHermitian_zero]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hM a (Finset.mem_insert_self a s)).smul (isSelfAdjoint_iff.mpr rfl) |>.add
        (ih fun j hj ↦ hM j (Finset.mem_insert_of_mem hj))

private lemma posDef_sum_simplex {k : Type*} [Finite k] {N : ℕ}
    (p : OpenSimplex N) (M : Fin N → Matrix k k ℂ) (hM : ∀ j, (M j).PosDef) :
    (∑ j, p.1 j • M j).PosDef := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  refine ⟨isHermitian_sum_real_smul Finset.univ p.1 M fun j _ ↦ (hM j).1, fun x hx ↦ ?_⟩
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp p.pos_dim)
  have hx_fintype (A : Matrix k k ℂ) :
      (x.sum fun i xi ↦ x.sum fun a xa ↦ star xi * A i a * xa) =
        ∑ i : k, ∑ a : k, star (x i) * A i a * x a := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    exact Finset.sum_congr rfl fun i _ ↦ Finsupp.sum_fintype _ _ (fun _ ↦ by simp)
  rw [hx_fintype]
  let w : Fin N → ℂ := fun j ↦ (p.1 j : ℂ)
  have hfactor :
      (∑ i : k, ∑ a : k, star (x i) * (∑ j, p.1 j • M j) i a * x a) =
        ∑ j, w j * (∑ i : k, ∑ a : k, star (x i) * M j i a * x a) := by
    have hsmul (j : Fin N) (i a : k) : (p.1 j • M j) i a = w j * M j i a := rfl
    simp only [Matrix.sum_apply, hsmul, Finset.mul_sum, Finset.sum_mul]
    conv_lhs =>
      enter [2, i]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  rw [hfactor]
  refine Finset.sum_pos (fun j _ ↦ ?_) hne
  have hj : 0 < ∑ i : k, ∑ a : k, star (x i) * M j i a * x a := by
    rw [← hx_fintype]; exact (hM j).2 hx
  exact mul_pos (RCLike.ofReal_pos.mpr (p.pos j)) hj

private lemma cstar_symm_sum_real_smul {k ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (X : ι → CStarMatrix k k ℂ) :
    CStarMatrix.ofMatrix.symm (∑ j ∈ s, w j • X j) =
      ∑ j ∈ s, w j • CStarMatrix.ofMatrix.symm (X j) := by
  ext a b
  simp [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.sum_apply, CStarMatrix.smul_apply,
    Complex.real_smul, Matrix.sum_apply, Matrix.smul_apply]

private lemma applyHeisenbergDual_one {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] (Φ : QuantumChannel n k) (ψ : EuclideanSpace ℂ n) :
    applyHeisenbergDual Φ (1 : Matrix k k ℂ) ψ = ψ := by
  classical
  have hone : CStarMatrix.ofMatrix (1 : Matrix k k ℂ) = (1 : CStarMatrix k k ℂ) := rfl
  ext a
  simp only [applyHeisenbergDual_def, hone, Φ.dual_one, applyMatrix_apply,
    CStarMatrix.ofMatrix_symm_apply, CStarMatrix.one_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-! ### 1. Riemannian gradient of the Holevo cost function (`prop:qq_de`, repaired) -/

section HolevoRiemannianGradient

/-- On any pure-state ensemble `m : HolevoManifold n N`, `holevoCost Φ m` coincides with the
smooth ambient extension `holevoCostAmbient`. -/
theorem holevoCost_eq_holevoCostAmbient {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {N : ℕ} (Φ : QuantumChannel n k) (m : HolevoManifold n N) :
    holevoCost Φ m = holevoCostAmbient Φ m.1.1 (fun i ↦ (m.2 i).1) := by
  rw [holevoCost_def, holevoCostAmbient_def]
  simp only [PureStateSphere.toDensityMatrix_def, map_sum,
    RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]

/-- Riemannian gradient $\mathrm{grad}\,f_{\Phi}(m)$ of the Holevo cost function at
`m : HolevoManifold n N`, obtained by orthogonally projecting the Euclidean partial gradients
`holevoEucGradP` and `holevoEucGradPsi` onto `HolevoTangent m`. -/
def holevoCostRGrad {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] {N : ℕ}
    (Φ : QuantumChannel n k) (m : HolevoManifold n N) : HolevoTangent m :=
  holevoRGrad m (holevoEucGradP Φ m.1.1 (fun j ↦ (m.2 j).1))
    (holevoEucGradPsi Φ m.1.1 (fun j ↦ (m.2 j).1))

/-- First-order directional derivative of `holevoCost Φ` along the product-manifold retraction
`t ↦ holevoRetract m (t • ξ)` equals the Riemannian metric pairing
`holevoInner ξ (holevoCostRGrad Φ m)`. -/
theorem hasDerivAt_holevoCost_retract {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {N : ℕ} (Φ : QuantumChannel n k) (m : HolevoManifold n N)
    (hpos : ∀ i, (CStarMatrix.ofMatrix.symm (Φ (m.2 i).toDensityMatrix)).PosDef)
    (ξ : HolevoTangent m) :
    HasDerivAt (fun t : ℝ ↦ holevoCost Φ (holevoRetract m (t • ξ)))
      (holevoInner ξ (holevoCostRGrad Φ m)) 0 := by
  have hfn :
      (fun t : ℝ ↦ holevoCost Φ (holevoRetract m (t • ξ))) =
        fun t : ℝ ↦
          holevoCostAmbient Φ (holevoRetract m (t • ξ)).1.1
            (fun i ↦ (holevoRetract m (t • ξ)).2 i |>.1) := by
    funext t
    exact holevoCost_eq_holevoCostAmbient Φ (holevoRetract m (t • ξ))
  rw [hfn]
  exact hasDerivAt_holevoCostAmbient_retract Φ m hpos ξ

/-- **Proposition 1 (`prop:qq_de`, repaired, simplex part)**: for `[NeZero N]`, the `j`-th
coordinate of the simplex component `(holevoCostRGrad Φ m).1` is
$$[\mathrm{grad}\,f_{\Phi}(m)]_0(j) =
-D(\sigma_j \Vert \sigma) + \frac{1}{N} \sum_{r=0}^{N-1} D(\sigma_r \Vert \sigma),$$
where $\sigma_j = \Phi(|\psi_j\rangle\langle\psi_j|)$ and $\sigma = \sum_i p_i \sigma_i$. -/
theorem holevoCostRGrad_fst_apply {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {N : ℕ} [NeZero N] (Φ : QuantumChannel n k) (m : HolevoManifold n N) (j : Fin N) :
    ((holevoCostRGrad Φ m).1.1 j) =
      -relEntropy2Real (Φ (m.2 j).toDensityMatrix)
          (∑ i, m.1.1 i • Φ (m.2 i).toDensityMatrix) +
        (∑ r, relEntropy2Real (Φ (m.2 r).toDensityMatrix)
          (∑ i, m.1.1 i • Φ (m.2 i).toDensityMatrix)) / (N : ℝ) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [holevoCostRGrad, holevoRGrad_def, simplexProj_apply, holevoEucGradP_def,
    PureStateSphere.toDensityMatrix_def, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN]
  ring

/-- The coordinates of the simplex Riemannian gradient `(holevoCostRGrad Φ m).1` sum to `0`. -/
theorem holevoCostRGrad_fst_sum_eq_zero {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {N : ℕ} (Φ : QuantumChannel n k) (m : HolevoManifold n N) :
    ∑ j, (holevoCostRGrad Φ m).1.1 j = 0 :=
  (holevoCostRGrad Φ m).1.2

/-- Expectation value of the Heisenberg-dual logarithm difference:
$\mathrm{Re}\,\langle \psi, \Phi^\dagger(\log_2 \sigma - \log_2 \sigma_\psi)\psi\rangle =
-D(\Phi(|\psi\rangle\langle\psi|) \Vert \rho)$, where $\sigma = \mathrm{mat}(\rho)$ and
$\sigma_\psi = \mathrm{mat}(\Phi(|\psi\rangle\langle\psi|))$. -/
theorem re_inner_applyHeisenbergDual_log2Diff {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] (Φ : QuantumChannel n k) (ρ : CStarMatrix k k ℂ)
    (ψ : PureStateSphere n) :
    let σ : Matrix k k ℂ := CStarMatrix.ofMatrix.symm ρ
    let σ_ψ : Matrix k k ℂ := CStarMatrix.ofMatrix.symm (Φ ψ.toDensityMatrix)
    RCLike.re ⟪ψ.1, applyHeisenbergDual Φ (log2Diff σ σ_ψ) ψ.1⟫_ℂ =
      -relEntropy2Real (Φ ψ.toDensityMatrix) ρ := by
  intro σ σ_ψ
  let X : Matrix k k ℂ := log2Diff σ σ_ψ
  have hinner :
      ⟪ψ.1, applyHeisenbergDual Φ X ψ.1⟫_ℂ =
        CStarMatrix.trace (ψ.toDensityMatrix * Φ.toCP.dual (CStarMatrix.ofMatrix X)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [CStarMatrix.trace_def, CStarMatrix.ofMatrix_symm_mul, Equiv.symm_apply_apply,
      PureStateSphere.toDensityMatrix_def, CStarMatrix.pureState_def, Matrix.trace,
      Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, dotProduct, applyHeisenbergDual_def,
      applyMatrix_apply, Pi.star_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have htr :
      CStarMatrix.trace (ψ.toDensityMatrix * Φ.toCP.dual (CStarMatrix.ofMatrix X)) =
        (X * σ_ψ).trace := by
    rw [CompletelyPositiveMap.trace_mul_dual]
    change CStarMatrix.trace (Φ ψ.toDensityMatrix * CStarMatrix.ofMatrix X) = _
    rw [CStarMatrix.trace_mul_comm]
    rfl
  rw [hinner, htr, Matrix.trace_mul_comm]
  have hmul :
      σ_ψ * X = ((Real.log 2)⁻¹ : ℝ) • (σ_ψ * (cfc Real.log σ - cfc Real.log σ_ψ)) := by
    simp only [X, log2Diff_def, Matrix.mul_smul]
  rw [hmul, Matrix.trace_smul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul,
    relEntropy2Real_def]
  change (Real.log 2)⁻¹ * RCLike.re ((σ_ψ * (cfc Real.log σ - cfc Real.log σ_ψ)).trace) =
    -(RCLike.re ((σ_ψ * (cfc Real.log σ_ψ - cfc Real.log σ)).trace) / Real.log 2)
  have hsub :
      σ_ψ * (cfc Real.log σ - cfc Real.log σ_ψ) =
        -(σ_ψ * (cfc Real.log σ_ψ - cfc Real.log σ)) := by
    rw [Matrix.mul_sub, Matrix.mul_sub, neg_sub]
  rw [hsub, Matrix.trace_neg, map_neg, div_eq_mul_inv]
  ring

/-- **Proposition 1 (`prop:qq_de`, repaired, sphere part)**: the `i`-th pure-state sphere
component of `holevoCostRGrad Φ m` is
$$[\mathrm{grad}\,f_{\Phi}(m)]_i =
2p_i \Bigl[\Phi^\dagger(\log_2 \sigma - \log_2 \sigma_i) + D(\sigma_i \Vert \sigma)\mathbb{I}\Bigr]
|\psi_i\rangle.$$ -/
theorem holevoCostRGrad_snd_apply {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {N : ℕ} (Φ : QuantumChannel n k) (m : HolevoManifold n N) (i : Fin N) :
    let σ : Matrix k k ℂ :=
      CStarMatrix.ofMatrix.symm (∑ r, m.1.1 r • Φ (m.2 r).toDensityMatrix)
    let σ_i : Matrix k k ℂ := CStarMatrix.ofMatrix.symm (Φ (m.2 i).toDensityMatrix)
    ((holevoCostRGrad Φ m).2 i).1 =
      (2 * m.1.1 i) •
        (applyHeisenbergDual Φ (log2Diff σ σ_i) (m.2 i).1 +
          (relEntropy2Real (Φ (m.2 i).toDensityMatrix)
            (∑ r, m.1.1 r • Φ (m.2 r).toDensityMatrix) : ℂ) • (m.2 i).1) := by
  intro σ σ_i
  let c : ℝ := m.1.1 i
  let w : EuclideanSpace ℂ n := applyHeisenbergDual Φ (log2Diff σ σ_i) (m.2 i).1
  let d : ℝ :=
    relEntropy2Real (Φ (m.2 i).toDensityMatrix) (∑ r, m.1.1 r • Φ (m.2 r).toDensityMatrix)
  have hre : RCLike.re ⟪(m.2 i).1, w⟫_ℂ = -d :=
    re_inner_applyHeisenbergDual_log2Diff Φ (∑ r, m.1.1 r • Φ (m.2 r).toDensityMatrix) (m.2 i)
  have heuc : holevoEucGradPsi Φ m.1.1 (fun j ↦ (m.2 j).1) i = (2 * c) • w := by
    rw [holevoEucGradPsi_def]
    dsimp only [c, w, σ, σ_i]
    simp only [PureStateSphere.toDensityMatrix_def]
  change ((holevoCostRGrad Φ m).2 i).1 = (2 * c) • (w + (d : ℂ) • (m.2 i).1)
  simp only [holevoCostRGrad, holevoRGrad_def, sphereProjReal_apply, heuc,
    re_inner_real_smul_right, hre]
  ext a
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, RCLike.real_smul_eq_coe_mul,
    smul_eq_mul]
  push_cast
  ring_nf
  rfl

end HolevoRiemannianGradient

/-! ### 2. Classical-quantum (cq) channel simplex gradient (Corollary 2, repaired) -/

section ClassicalQuantumGradient

/-- Rank-one row projector `⟨x|` used to extract diagonal entries `A x x` via Kraus action. -/
def cqProjKraus {X : Type*} [DecidableEq X] (x : X) : CStarMatrix Unit X ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun _ y ↦ if y = x then (1 : ℂ) else 0)

private lemma cqProjKraus_trace {X : Type*} [Fintype X] [DecidableEq X]
    (x : X) (A : CStarMatrix X X ℂ) :
    CStarMatrix.trace
      (CStarMatrix.schrodingerKrausMap (fun _ : Unit ↦ cqProjKraus x) A) = A x x := by
  simp only [CStarMatrix.trace_def, Matrix.trace, Matrix.diag_apply, Fintype.sum_unique,
    CStarMatrix.ofMatrix_symm_apply, CStarMatrix.schrodingerKrausMap_apply]
  rw [CStarMatrix.mul_apply, Finset.sum_eq_single x]
  · rw [CStarMatrix.mul_apply, Finset.sum_eq_single x]
    · simp [cqProjKraus]
    · intro y _ hy; simp [cqProjKraus, hy]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  · intro z _ hz; simp [cqProjKraus, hz]
  · intro hx; exact absurd (Finset.mem_univ x) hx

private lemma cqSumCP_apply {X k : Type*} [Fintype X] [DecidableEq X] [Fintype k]
    (Φ : X → CStarMatrix k k ℂ) (hΦ : ∀ x, CStarMatrix.IsDensityMatrix (Φ x))
    (A : CStarMatrix X X ℂ) :
    (CompletelyPositiveMap.sumCP Finset.univ fun x : X ↦
        (QuantumChannel.replace (Φ x) (hΦ x)).toCP.comp
          (CStarMatrix.schrodingerKrausMap (fun _ : Unit ↦ cqProjKraus x))) A =
      ∑ x : X, A x x • Φ x := by
  simp only [CompletelyPositiveMap.sumCP_apply, CompletelyPositiveMap.comp_apply,
    QuantumChannel.toCP_apply, QuantumChannel.replace_apply]
  congr 1
  ext x
  rw [cqProjKraus_trace]

/-- Measure-and-prepare quantum channel $A \mapsto \sum_{x \in X} A_{xx} \Phi(x)$ associated to
a classical-quantum channel $\Phi : X \to \mathcal{D}(k)$. -/
def cqQuantumChannel {X k : Type*} [Fintype X] [DecidableEq X] [Fintype k]
    (Φ : X → CStarMatrix k k ℂ) (hΦ : ∀ x, CStarMatrix.IsDensityMatrix (Φ x)) :
    QuantumChannel X k :=
  ⟨CompletelyPositiveMap.sumCP Finset.univ fun x : X ↦
      (QuantumChannel.replace (Φ x) (hΦ x)).toCP.comp
        (CStarMatrix.schrodingerKrausMap (fun _ : Unit ↦ cqProjKraus x)),
   fun A ↦ by
     change CStarMatrix.trace
       ((CompletelyPositiveMap.sumCP Finset.univ fun x : X ↦
           (QuantumChannel.replace (Φ x) (hΦ x)).toCP.comp
             (CStarMatrix.schrodingerKrausMap (fun _ : Unit ↦ cqProjKraus x))) A) =
       CStarMatrix.trace A
     rw [cqSumCP_apply, CStarMatrix.trace_sum]
     simp only [CStarMatrix.trace_smul, fun x ↦ (hΦ x).trace_eq_one, smul_eq_mul, mul_one]
     rfl⟩

/-- Pointwise action `(cqQuantumChannel Φ hΦ) A = ∑ x, A x x • Φ x`. -/
@[simp] theorem cqQuantumChannel_apply {X k : Type*} [Fintype X] [DecidableEq X] [Fintype k]
    (Φ : X → CStarMatrix k k ℂ) (hΦ : ∀ x, CStarMatrix.IsDensityMatrix (Φ x))
    (A : CStarMatrix X X ℂ) :
    cqQuantumChannel Φ hΦ A = ∑ x : X, A x x • Φ x :=
  cqSumCP_apply Φ hΦ A

/-- On computational basis pure states `PureStateSphere.basis X x`, `cqQuantumChannel Φ hΦ`
recovers the output state `Φ x`. -/
theorem cqQuantumChannel_basis_toDensityMatrix {X k : Type*} [Fintype X] [DecidableEq X]
    [Fintype k] (Φ : X → CStarMatrix k k ℂ) (hΦ : ∀ x, CStarMatrix.IsDensityMatrix (Φ x))
    (x : X) :
    cqQuantumChannel Φ hΦ (PureStateSphere.basis X x).toDensityMatrix = Φ x := by
  rw [cqQuantumChannel_apply, Finset.sum_eq_single x]
  · rw [PureStateSphere.toDensityMatrix_def]
    simp [CStarMatrix.pureState_apply]
  · intro y _ hy
    rw [PureStateSphere.toDensityMatrix_def]
    simp [CStarMatrix.pureState_apply, hy]
  · intro hx; exact absurd (Finset.mem_univ x) hx

/-- Holevo cost function $f_{\Phi}(p) = \sum_x p_x H(\Phi(x)) - H(\sum_x p_x \Phi(x))$ of a
classical-quantum channel $\Phi : X \to \mathcal{D}(k)$ on `OpenSimplex (Fintype.card X)`. -/
def cqHolevoCost {X k : Type*} [Fintype X] [Fintype k] [DecidableEq k]
    (Φ : X → CStarMatrix k k ℂ) (p : OpenSimplex (Fintype.card X)) : ℝ :=
  let e : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
  (∑ idx : Fin (Fintype.card X), p.1 idx * entropy2 (Φ (e idx))) -
    entropy2 (∑ idx : Fin (Fintype.card X), p.1 idx • Φ (e idx))

/-- Simplex Riemannian gradient $\mathrm{grad}\,f_{\Phi}(p) \in \mathrm{T}_p \Delta_+^{|X|-1}$
of the Holevo cost function of a classical-quantum channel $\Phi : X \to \mathcal{D}(k)$. -/
def cqHolevoRGrad {X k : Type*} [Fintype X] [Fintype k] [DecidableEq k]
    (Φ : X → CStarMatrix k k ℂ) (p : OpenSimplex (Fintype.card X)) :
    SimplexTangent (Fintype.card X) :=
  let e : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
  simplexProj fun idx ↦
    (Real.log 2)⁻¹ - relEntropy2Real (Φ (e idx)) (∑ r, p.1 r • Φ (e r))

/-- **Corollary 2 (repaired)**: closed-form simplex Riemannian gradient of a classical-quantum
channel $\Phi : X \to \mathcal{D}(k)$ at `p : OpenSimplex (Fintype.card X)`:
$$[\mathrm{grad}\,f_{\Phi}(p)]_x =
-D(\Phi(e(x)) \Vert \rho) + \frac{1}{|X|} \sum_{y} D(\Phi(e(y)) \Vert \rho),$$
where $\rho = \sum_y p_y \Phi(e(y))$ and $e = (\mathrm{equivFin}\,X)^{-1}$. -/
theorem cqHolevoRGrad_apply {X k : Type*} [Fintype X]
    [Fintype k] [DecidableEq k] [Nonempty X]
    (Φ : X → CStarMatrix k k ℂ) (p : OpenSimplex (Fintype.card X))
    (x : Fin (Fintype.card X)) :
    let e : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
    let ρ : CStarMatrix k k ℂ := ∑ r, p.1 r • Φ (e r)
    (cqHolevoRGrad Φ p).1 x =
      -relEntropy2Real (Φ (e x)) ρ +
        (∑ y, relEntropy2Real (Φ (e y)) ρ) / (Fintype.card X : ℝ) := by
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [cqHolevoRGrad, simplexProj_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hcard]
  ring

/-- Equality between `cqHolevoRGrad Φ p` and the simplex component `(holevoCostRGrad Φ_ch m).1`
of the general channel gradient when `Φ_ch = cqQuantumChannel Φ hΦ_dm` and `m` uses the
computational basis states `PureStateSphere.basis X (e idx)`. -/
theorem cqHolevoRGrad_eq_holevoCostRGrad_fst {X k : Type*} [Fintype X] [DecidableEq X]
    [Fintype k] [DecidableEq k]
    (Φ : X → CStarMatrix k k ℂ) (hΦ_dm : ∀ x, CStarMatrix.IsDensityMatrix (Φ x))
    (p : OpenSimplex (Fintype.card X)) (m : HolevoManifold X (Fintype.card X))
    (hp : m.1 = p)
    (hbasis : ∀ idx, m.2 idx = PureStateSphere.basis X ((Fintype.equivFin X).symm idx)) :
    cqHolevoRGrad Φ p = (holevoCostRGrad (cqQuantumChannel Φ hΦ_dm) m).1 := by
  have hb (idx : Fin (Fintype.card X)) :
      (cqQuantumChannel Φ hΦ_dm)
          (CStarMatrix.pureState
            (WithLp.ofLp (PureStateSphere.basis X ((Fintype.equivFin X).symm idx)).1)) =
        Φ ((Fintype.equivFin X).symm idx) :=
    cqQuantumChannel_basis_toDensityMatrix Φ hΦ_dm _ |> fun h ↦ by
      simpa [PureStateSphere.toDensityMatrix_def] using h
  ext idx
  simp only [cqHolevoRGrad, holevoCostRGrad, holevoRGrad_def, simplexProj_apply,
    holevoEucGradP_def, hbasis, hp, hb]

/-- First-order directional derivative of `cqHolevoCost Φ` along the simplex retraction
`t ↦ simplexRetract p (t • dp)` equals `simplexInner dp (cqHolevoRGrad Φ p)`. -/
theorem hasDerivAt_cqHolevoCost_retract {X k : Type*} [Fintype X]
    [Fintype k] [DecidableEq k]
    (Φ : X → CStarMatrix k k ℂ) (hΦ_dm : ∀ x, CStarMatrix.IsDensityMatrix (Φ x))
    (hΦ_pos : ∀ x, (CStarMatrix.ofMatrix.symm (Φ x)).PosDef)
    (p : OpenSimplex (Fintype.card X)) (dp : SimplexTangent (Fintype.card X)) :
    HasDerivAt (fun t : ℝ ↦ cqHolevoCost Φ (simplexRetract p (t • dp)))
      (simplexInner dp (cqHolevoRGrad Φ p)) 0 := by
  classical
  let e : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
  let Φch : QuantumChannel X k := cqQuantumChannel Φ hΦ_dm
  let m : HolevoManifold X (Fintype.card X) := ⟨p, fun idx ↦ PureStateSphere.basis X (e idx)⟩
  let ξ : HolevoTangent m := ⟨dp, fun _ ↦ 0⟩
  have hpos :
      ∀ idx, (CStarMatrix.ofMatrix.symm (Φch (m.2 idx).toDensityMatrix)).PosDef := by
    intro idx
    have hidx : Φch (m.2 idx).toDensityMatrix = Φ (e idx) :=
      cqQuantumChannel_basis_toDensityMatrix Φ hΦ_dm (e idx)
    rw [hidx]
    exact hΦ_pos (e idx)
  have hd := hasDerivAt_holevoCost_retract Φch m hpos ξ
  have hfn :
      (fun t : ℝ ↦ holevoCost Φch (holevoRetract m (t • ξ))) =
        fun t : ℝ ↦ cqHolevoCost Φ (simplexRetract p (t • dp)) := by
    funext t
    rw [holevoCost_def]
    dsimp only [cqHolevoCost]
    rw [map_sum]
    have hfst (idx : Fin (Fintype.card X)) :
        (holevoRetract m (t • ξ)).1.1 idx = (simplexRetract p (t • dp)).1 idx := by
      rw [holevoRetract_fst]
      rfl
    have hsnd (idx : Fin (Fintype.card X)) :
        (holevoRetract m (t • ξ)).2 idx = PureStateSphere.basis X (e idx) := by
      rw [holevoRetract_snd]
      change sphereRetract (m.2 idx) (t • (0 : SphereTangent (m.2 idx))) = m.2 idx
      rw [smul_zero]
      exact sphereRetract_zero (m.2 idx)
    have hch (idx : Fin (Fintype.card X)) :
        Φch (PureStateSphere.basis X (e idx)).toDensityMatrix = Φ (e idx) :=
      cqQuantumChannel_basis_toDensityMatrix Φ hΦ_dm (e idx)
    simp_rw [hfst, hsnd, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, hch]
    rfl
  have hgrad : simplexInner dp (cqHolevoRGrad Φ p) =
      holevoInner ξ (holevoCostRGrad Φch m) := by
    have hfst : cqHolevoRGrad Φ p = (holevoCostRGrad Φch m).1 :=
      cqHolevoRGrad_eq_holevoCostRGrad_fst Φ hΦ_dm p m rfl (fun _ ↦ rfl)
    have hsnd :
        ∑ idx, sphereInner (ξ.2 idx) ((holevoCostRGrad Φch m).2 idx) = 0 := by
      refine Finset.sum_eq_zero fun idx _ ↦ ?_
      rw [sphereInner_def]
      change RCLike.re ⟪(0 : EuclideanSpace ℂ X), _⟫_ℂ = 0
      simp
    rw [holevoInner_def]
    change simplexInner dp (cqHolevoRGrad Φ p) =
      simplexInner dp (holevoCostRGrad Φch m).1 +
        ∑ idx, sphereInner (ξ.2 idx) ((holevoCostRGrad Φch m).2 idx)
    rw [hfst, hsnd, add_zero]
  rw [hfn, ← hgrad] at hd
  exact hd

end ClassicalQuantumGradient

/-! ### 3. Product-state Riemannian gradient for tensor channels (`prop:2copy_qq_de`, repaired) -/

section TensorProductGradient

/-- Kronecker tensor product `u ⊗ v` of two complex vectors in `EuclideanSpace ℂ (n₁ × n₂)`. -/
def kronVec {n₁ n₂ : Type*} (u : EuclideanSpace ℂ n₁) (v : EuclideanSpace ℂ n₂) :
    EuclideanSpace ℂ (n₁ × n₂) :=
  WithLp.toLp 2 fun ab : n₁ × n₂ ↦ u.ofLp ab.1 * v.ofLp ab.2

/-- Coordinate evaluation of `kronVec u v`. -/
@[simp] theorem kronVec_apply {n₁ n₂ : Type*} (u : EuclideanSpace ℂ n₁)
    (v : EuclideanSpace ℂ n₂) (a : n₁) (b : n₂) :
    (kronVec u v).ofLp (a, b) = u.ofLp a * v.ofLp b := by rfl

/-- Left additivity of `kronVec`. -/
theorem kronVec_add_left {n₁ n₂ : Type*} (u₁ u₂ : EuclideanSpace ℂ n₁)
    (v : EuclideanSpace ℂ n₂) :
    kronVec (u₁ + u₂) v = kronVec u₁ v + kronVec u₂ v := by
  ext ⟨a, b⟩; simp [add_mul]

/-- Right additivity of `kronVec`. -/
theorem kronVec_add_right {n₁ n₂ : Type*} (u : EuclideanSpace ℂ n₁)
    (v₁ v₂ : EuclideanSpace ℂ n₂) :
    kronVec u (v₁ + v₂) = kronVec u v₁ + kronVec u v₂ := by
  ext ⟨a, b⟩; simp [mul_add]

/-- Left complex scalar multiplication of `kronVec`. -/
theorem kronVec_smul_left {n₁ n₂ : Type*} (c : ℂ) (u : EuclideanSpace ℂ n₁)
    (v : EuclideanSpace ℂ n₂) :
    kronVec (c • u) v = c • kronVec u v := by
  ext ⟨a, b⟩; simp [mul_assoc]

/-- Right complex scalar multiplication of `kronVec`. -/
theorem kronVec_smul_right {n₁ n₂ : Type*} (u : EuclideanSpace ℂ n₁) (c : ℂ)
    (v : EuclideanSpace ℂ n₂) :
    kronVec u (c • v) = c • kronVec u v := by
  ext ⟨a, b⟩; simp [mul_left_comm]

/-- Left real scalar multiplication of `kronVec`. -/
theorem kronVec_real_smul_left {n₁ n₂ : Type*} (r : ℝ) (u : EuclideanSpace ℂ n₁)
    (v : EuclideanSpace ℂ n₂) :
    kronVec (r • u) v = r • kronVec u v := by
  ext ⟨a, b⟩; simp [RCLike.real_smul_eq_coe_mul, mul_assoc]

/-- Right real scalar multiplication of `kronVec`. -/
theorem kronVec_real_smul_right {n₁ n₂ : Type*} (u : EuclideanSpace ℂ n₁) (r : ℝ)
    (v : EuclideanSpace ℂ n₂) :
    kronVec u (r • v) = r • kronVec u v := by
  ext ⟨a, b⟩; simp [RCLike.real_smul_eq_coe_mul, mul_left_comm]

/-- Euclidean norm of `kronVec u v` equals `‖u‖ * ‖v‖`. -/
theorem norm_kronVec {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (u : EuclideanSpace ℂ n₁) (v : EuclideanSpace ℂ n₂) :
    ‖kronVec u v‖ = ‖u‖ * ‖v‖ := by
  have hsq : ‖kronVec u v‖ ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, kronVec_apply, norm_mul,
      mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  nlinarith [norm_nonneg (kronVec u v), mul_nonneg (norm_nonneg u) (norm_nonneg v)]

/-- Kronecker tensor product `ψ₁ ⊗ ψ₂` of two normalized pure states in `PureStateSphere`. -/
def kronPureState {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (ψ₁ : PureStateSphere n₁) (ψ₂ : PureStateSphere n₂) :
    PureStateSphere (n₁ × n₂) :=
  ⟨kronVec ψ₁.1 ψ₂.1, by rw [norm_kronVec, ψ₁.norm_eq_one, ψ₂.norm_eq_one, mul_one]⟩

/-- Underlying vector of `kronPureState ψ₁ ψ₂`. -/
@[simp] theorem kronPureState_val {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (ψ₁ : PureStateSphere n₁) (ψ₂ : PureStateSphere n₂) :
    (kronPureState ψ₁ ψ₂).1 = kronVec ψ₁.1 ψ₂.1 := by rfl

private lemma kronPureState_toDensityMatrix {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (ψ₁ : PureStateSphere n₁) (ψ₂ : PureStateSphere n₂) :
    (kronPureState ψ₁ ψ₂).toDensityMatrix =
      CStarMatrix.ofMatrix
        (CStarMatrix.ofMatrix.symm ψ₁.toDensityMatrix ⊗ₖ
          CStarMatrix.ofMatrix.symm ψ₂.toDensityMatrix) := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [PureStateSphere.toDensityMatrix_def, kronPureState_val, CStarMatrix.pureState_apply,
    kronVec_apply, star_mul', CStarMatrix.ofMatrix_apply, Matrix.kronecker_apply,
    CStarMatrix.ofMatrix_symm_apply]
  ring

/-- Kronecker product `p₁ ⊗ p₂` of two open-simplex distributions on `Fin (N₁ * N₂)`. -/
def kronOpenSimplex {N₁ N₂ : ℕ} (p₁ : OpenSimplex N₁) (p₂ : OpenSimplex N₂) :
    OpenSimplex (N₁ * N₂) :=
  ⟨fun idx ↦ p₁.1 (finProdFinEquiv.symm idx).1 * p₂.1 (finProdFinEquiv.symm idx).2,
   fun idx ↦ mul_pos (p₁.pos _) (p₂.pos _),
   by
     rw [Equiv.sum_comp finProdFinEquiv.symm
       (fun ij : Fin N₁ × Fin N₂ ↦ p₁.1 ij.1 * p₂.1 ij.2), Fintype.sum_prod_type]
     simp_rw [← Finset.mul_sum, p₂.sum_eq_one, mul_one, p₁.sum_eq_one]⟩

/-- Coordinate evaluation of `kronOpenSimplex p₁ p₂` at `finProdFinEquiv (i, j)`. -/
@[simp] theorem kronOpenSimplex_apply {N₁ N₂ : ℕ} (p₁ : OpenSimplex N₁) (p₂ : OpenSimplex N₂)
    (i : Fin N₁) (j : Fin N₂) :
    (kronOpenSimplex p₁ p₂).1 (finProdFinEquiv (i, j)) = p₁.1 i * p₂.1 j := by
  change p₁.1 (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1 *
    p₂.1 (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = p₁.1 i * p₂.1 j
  rw [Equiv.symm_apply_apply]

/-- Kronecker product pure-state ensemble $\{p_i q_j, |\psi_i\rangle \otimes |\phi_j\rangle\}$
on `HolevoManifold (n₁ × n₂) (N₁ * N₂)`. -/
def kronHolevoManifold {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] {N₁ N₂ : ℕ}
    (m₁ : HolevoManifold n₁ N₁) (m₂ : HolevoManifold n₂ N₂) :
    HolevoManifold (n₁ × n₂) (N₁ * N₂) :=
  ⟨kronOpenSimplex m₁.1 m₂.1,
   fun idx ↦
     kronPureState (m₁.2 (finProdFinEquiv.symm idx).1)
       (m₂.2 (finProdFinEquiv.symm idx).2)⟩

/-- Probability coordinate of `kronHolevoManifold m₁ m₂` at `finProdFinEquiv (i, j)`. -/
@[simp] theorem kronHolevoManifold_fst_apply {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    {N₁ N₂ : ℕ} (m₁ : HolevoManifold n₁ N₁) (m₂ : HolevoManifold n₂ N₂)
    (i : Fin N₁) (j : Fin N₂) :
    (kronHolevoManifold m₁ m₂).1.1 (finProdFinEquiv (i, j)) = m₁.1.1 i * m₂.1.1 j :=
  kronOpenSimplex_apply m₁.1 m₂.1 i j

/-- Pure-state coordinate of `kronHolevoManifold m₁ m₂` at `finProdFinEquiv (i, j)`. -/
@[simp] theorem kronHolevoManifold_snd_apply {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    {N₁ N₂ : ℕ} (m₁ : HolevoManifold n₁ N₁) (m₂ : HolevoManifold n₂ N₂)
    (i : Fin N₁) (j : Fin N₂) :
    (kronHolevoManifold m₁ m₂).2 (finProdFinEquiv (i, j)) = kronPureState (m₁.2 i) (m₂.2 j) := by
  change kronPureState (m₁.2 (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1)
    (m₂.2 (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2) = _
  rw [Equiv.symm_apply_apply]

private lemma kron_channel_pureOutput {n₁ k₁ n₂ k₂ : Type*} [Fintype n₁] [Fintype k₁]
    [Fintype n₂] [Fintype k₂] (Φ₁ : QuantumChannel n₁ k₁) (Φ₂ : QuantumChannel n₂ k₂)
    (ψ₁ : PureStateSphere n₁) (ψ₂ : PureStateSphere n₂) :
    (Φ₁.kronecker Φ₂) (kronPureState ψ₁ ψ₂).toDensityMatrix =
      CStarMatrix.ofMatrix
        (CStarMatrix.ofMatrix.symm (Φ₁ ψ₁.toDensityMatrix) ⊗ₖ
          CStarMatrix.ofMatrix.symm (Φ₂ ψ₂.toDensityMatrix)) := by
  rw [kronPureState_toDensityMatrix]
  exact Φ₁.kronecker_ofMatrix_kronecker Φ₂
    (CStarMatrix.ofMatrix.symm ψ₁.toDensityMatrix)
    (CStarMatrix.ofMatrix.symm ψ₂.toDensityMatrix)

private lemma kron_channel_avgOutput {n₁ k₁ n₂ k₂ : Type*} [Fintype n₁] [Fintype k₁]
    [Fintype n₂] [Fintype k₂] {N₁ N₂ : ℕ}
    (Φ₁ : QuantumChannel n₁ k₁) (Φ₂ : QuantumChannel n₂ k₂)
    (m₁ : HolevoManifold n₁ N₁) (m₂ : HolevoManifold n₂ N₂) :
    (∑ idx : Fin (N₁ * N₂),
      (kronHolevoManifold m₁ m₂).1.1 idx •
        (Φ₁.kronecker Φ₂) ((kronHolevoManifold m₁ m₂).2 idx).toDensityMatrix) =
      CStarMatrix.ofMatrix
        (CStarMatrix.ofMatrix.symm (∑ i, m₁.1.1 i • Φ₁ (m₁.2 i).toDensityMatrix) ⊗ₖ
          CStarMatrix.ofMatrix.symm (∑ j, m₂.1.1 j • Φ₂ (m₂.2 j).toDensityMatrix)) := by
  rw [← Equiv.sum_comp finProdFinEquiv
    (fun idx : Fin (N₁ * N₂) ↦
      (kronHolevoManifold m₁ m₂).1.1 idx •
        (Φ₁.kronecker Φ₂) ((kronHolevoManifold m₁ m₂).2 idx).toDensityMatrix)]
  have hterm (ij : Fin N₁ × Fin N₂) :
      (kronHolevoManifold m₁ m₂).1.1 (finProdFinEquiv ij) •
          (Φ₁.kronecker Φ₂) ((kronHolevoManifold m₁ m₂).2 (finProdFinEquiv ij)).toDensityMatrix =
        (m₁.1.1 ij.1 * m₂.1.1 ij.2) •
          CStarMatrix.ofMatrix
            (CStarMatrix.ofMatrix.symm (Φ₁ (m₁.2 ij.1).toDensityMatrix) ⊗ₖ
              CStarMatrix.ofMatrix.symm (Φ₂ (m₂.2 ij.2).toDensityMatrix)) := by
    rw [kronHolevoManifold_fst_apply, kronHolevoManifold_snd_apply, kron_channel_pureOutput]
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [CStarMatrix.sum_apply, CStarMatrix.smul_apply, CStarMatrix.ofMatrix_apply,
    Matrix.kronecker_apply, CStarMatrix.ofMatrix_symm_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Complex.real_smul, Complex.ofReal_mul]
  ring

private lemma trace_dual_stdBasis_mul {n k : Type*} [Fintype n] [Fintype k]
    (Φ : QuantumChannel n k) (E : Matrix n n ℂ) (A : Matrix k k ℂ) :
    (CStarMatrix.ofMatrix.symm (Φ (CStarMatrix.ofMatrix E)) * A).trace =
      (E * CStarMatrix.ofMatrix.symm (Φ.toCP.dual (CStarMatrix.ofMatrix A))).trace := by
  change CStarMatrix.trace (Φ.toCP (CStarMatrix.ofMatrix E) * CStarMatrix.ofMatrix A) =
    CStarMatrix.trace (CStarMatrix.ofMatrix E * Φ.toCP.dual (CStarMatrix.ofMatrix A))
  rw [CompletelyPositiveMap.trace_mul_dual]

private lemma dual_kronecker_ofMatrix_kronecker {n₁ k₁ n₂ k₂ : Type*}
    [Fintype n₁] [Fintype k₁] [Fintype n₂] [Fintype k₂]
    (Φ₁ : QuantumChannel n₁ k₁) (Φ₂ : QuantumChannel n₂ k₂)
    (A : Matrix k₁ k₁ ℂ) (B : Matrix k₂ k₂ ℂ) :
    (Φ₁.kronecker Φ₂).toCP.dual (CStarMatrix.ofMatrix (A ⊗ₖ B)) =
      CStarMatrix.ofMatrix
        (CStarMatrix.ofMatrix.symm (Φ₁.toCP.dual (CStarMatrix.ofMatrix A)) ⊗ₖ
          CStarMatrix.ofMatrix.symm (Φ₂.toCP.dual (CStarMatrix.ofMatrix B))) := by
  classical
  let D₁ : Matrix n₁ n₁ ℂ := CStarMatrix.ofMatrix.symm (Φ₁.toCP.dual (CStarMatrix.ofMatrix A))
  let D₂ : Matrix n₂ n₂ ℂ := CStarMatrix.ofMatrix.symm (Φ₂.toCP.dual (CStarMatrix.ofMatrix B))
  rw [CStarMatrix.ext_iff_trace_mul_left]
  intro ρ
  rw [CStarMatrix.matrix_eq_sum_stdBasis ρ, Finset.sum_mul, Finset.sum_mul,
    CStarMatrix.trace_sum, CStarMatrix.trace_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul, CStarMatrix.trace_sum, CStarMatrix.trace_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [CStarMatrix.smul_mul, CStarMatrix.smul_mul, CStarMatrix.trace_smul, CStarMatrix.trace_smul]
  congr 1
  have hbasis :
      CStarMatrix.stdBasis p q =
        CStarMatrix.ofMatrix (Matrix.single p.1 q.1 (1 : ℂ) ⊗ₖ Matrix.single p.2 q.2 (1 : ℂ)) := by
    rw [CStarMatrix.stdBasis_def, Matrix.single_kronecker_single, mul_one]
  rw [hbasis, CompletelyPositiveMap.trace_mul_dual, QuantumChannel.toCP_kronecker,
    CompletelyPositiveMap.kronecker_ofMatrix_kronecker]
  change CStarMatrix.trace
      (CStarMatrix.ofMatrix
        ((CStarMatrix.ofMatrix.symm (Φ₁ (CStarMatrix.ofMatrix (Matrix.single p.1 q.1 1))) ⊗ₖ
            CStarMatrix.ofMatrix.symm (Φ₂ (CStarMatrix.ofMatrix (Matrix.single p.2 q.2 1)))) *
          (A ⊗ₖ B))) =
    CStarMatrix.trace
      (CStarMatrix.ofMatrix
        ((Matrix.single p.1 q.1 1 ⊗ₖ Matrix.single p.2 q.2 1) * (D₁ ⊗ₖ D₂)))
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [CStarMatrix.trace_def, Equiv.symm_apply_apply, Matrix.trace_kronecker]
  rw [trace_dual_stdBasis_mul Φ₁, trace_dual_stdBasis_mul Φ₂]

private lemma applyMatrix_kronecker_kronVec {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (M₁ : Matrix n₁ n₁ ℂ) (M₂ : Matrix n₂ n₂ ℂ)
    (u : EuclideanSpace ℂ n₁) (v : EuclideanSpace ℂ n₂) :
    applyMatrix (M₁ ⊗ₖ M₂) (kronVec u v) = kronVec (applyMatrix M₁ u) (applyMatrix M₂ v) := by
  ext ⟨a₁, a₂⟩
  simp only [applyMatrix_apply, kronVec_apply, Matrix.kronecker_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
  ring

private lemma applyHeisenbergDual_kronecker {n₁ k₁ n₂ k₂ : Type*}
    [Fintype n₁] [Fintype k₁] [Fintype n₂] [Fintype k₂]
    (Φ₁ : QuantumChannel n₁ k₁) (Φ₂ : QuantumChannel n₂ k₂)
    (A : Matrix k₁ k₁ ℂ) (B : Matrix k₂ k₂ ℂ)
    (u : EuclideanSpace ℂ n₁) (v : EuclideanSpace ℂ n₂) :
    applyHeisenbergDual (Φ₁.kronecker Φ₂) (A ⊗ₖ B) (kronVec u v) =
      kronVec (applyHeisenbergDual Φ₁ A u) (applyHeisenbergDual Φ₂ B v) := by
  simp only [applyHeisenbergDual_def, dual_kronecker_ofMatrix_kronecker, Equiv.symm_apply_apply]
  exact applyMatrix_kronecker_kronVec _ _ u v

private lemma log2Diff_kronecker {k₁ k₂ : Type*} [Fintype k₁] [DecidableEq k₁]
    [Fintype k₂] [DecidableEq k₂]
    {σ₁ σ₁_i : Matrix k₁ k₁ ℂ} {σ₂ σ₂_j : Matrix k₂ k₂ ℂ}
    (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef) (hσ₁_i : σ₁_i.PosDef) (hσ₂_j : σ₂_j.PosDef) :
    log2Diff (σ₁ ⊗ₖ σ₂) (σ₁_i ⊗ₖ σ₂_j) =
      log2Diff σ₁ σ₁_i ⊗ₖ 1 + 1 ⊗ₖ log2Diff σ₂ σ₂_j := by
  simp only [log2Diff_def, hσ₁.cfc_log_kronecker hσ₂, hσ₁_i.cfc_log_kronecker hσ₂_j]
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.kronecker_apply,
    RCLike.real_smul_eq_coe_mul]
  ring

/-- **Proposition 3 (`prop:2copy_qq_de`, repaired)**: for two quantum channels `Φ₁, Φ₂` and
pure-state ensembles `m₁, m₂` with positive definite pure output states, the pure-state sphere
component of `holevoCostRGrad (Φ₁.kronecker Φ₂)` at the product state `(i, j)` of
`kronHolevoManifold m₁ m₂` is
$$[\mathrm{grad}\,f_{\Phi_1 \otimes \Phi_2}(m_1 \otimes m_2)]_{(i, j)} =
q_j \bigl([\mathrm{grad}\,f_{\Phi_1}(m_1)]_i \otimes |\phi_j\rangle\bigr) +
p_i \bigl(|\psi_i\rangle \otimes [\mathrm{grad}\,f_{\Phi_2}(m_2)]_j\bigr).$$ -/
theorem holevoCostRGrad_kronecker_snd_apply {n₁ k₁ n₂ k₂ : Type*}
    [Fintype n₁] [Fintype k₁] [DecidableEq k₁]
    [Fintype n₂] [Fintype k₂] [DecidableEq k₂] {N₁ N₂ : ℕ}
    (Φ₁ : QuantumChannel n₁ k₁) (Φ₂ : QuantumChannel n₂ k₂)
    (m₁ : HolevoManifold n₁ N₁) (m₂ : HolevoManifold n₂ N₂)
    (hpos₁ : ∀ i, (CStarMatrix.ofMatrix.symm (Φ₁ (m₁.2 i).toDensityMatrix)).PosDef)
    (hpos₂ : ∀ j, (CStarMatrix.ofMatrix.symm (Φ₂ (m₂.2 j).toDensityMatrix)).PosDef)
    (i : Fin N₁) (j : Fin N₂) :
    ((holevoCostRGrad (Φ₁.kronecker Φ₂) (kronHolevoManifold m₁ m₂)).2
      (finProdFinEquiv (i, j))).1 =
      m₂.1.1 j • kronVec ((holevoCostRGrad Φ₁ m₁).2 i).1 (m₂.2 j).1 +
        m₁.1.1 i • kronVec (m₁.2 i).1 ((holevoCostRGrad Φ₂ m₂).2 j).1 := by
  classical
  let ρ₁ : CStarMatrix k₁ k₁ ℂ := ∑ r, m₁.1.1 r • Φ₁ (m₁.2 r).toDensityMatrix
  let ρ₂ : CStarMatrix k₂ k₂ ℂ := ∑ s, m₂.1.1 s • Φ₂ (m₂.2 s).toDensityMatrix
  let σ₁ : Matrix k₁ k₁ ℂ := CStarMatrix.ofMatrix.symm ρ₁
  let σ₂ : Matrix k₂ k₂ ℂ := CStarMatrix.ofMatrix.symm ρ₂
  let σ₁_i : Matrix k₁ k₁ ℂ := CStarMatrix.ofMatrix.symm (Φ₁ (m₁.2 i).toDensityMatrix)
  let σ₂_j : Matrix k₂ k₂ ℂ := CStarMatrix.ofMatrix.symm (Φ₂ (m₂.2 j).toDensityMatrix)
  have hσ₁ : σ₁.PosDef := by
    have heq : σ₁ = ∑ r, m₁.1.1 r • CStarMatrix.ofMatrix.symm (Φ₁ (m₁.2 r).toDensityMatrix) :=
      cstar_symm_sum_real_smul Finset.univ m₁.1.1 _
    rw [heq]
    exact posDef_sum_simplex m₁.1 _ hpos₁
  have hσ₂ : σ₂.PosDef := by
    have heq : σ₂ = ∑ s, m₂.1.1 s • CStarMatrix.ofMatrix.symm (Φ₂ (m₂.2 s).toDensityMatrix) :=
      cstar_symm_sum_real_smul Finset.univ m₂.1.1 _
    rw [heq]
    exact posDef_sum_simplex m₂.1 _ hpos₂
  let d₁ : ℝ := relEntropy2Real (Φ₁ (m₁.2 i).toDensityMatrix) ρ₁
  let d₂ : ℝ := relEntropy2Real (Φ₂ (m₂.2 j).toDensityMatrix) ρ₂
  have hrel :
      relEntropy2Real
        ((Φ₁.kronecker Φ₂)
          ((kronHolevoManifold m₁ m₂).2 (finProdFinEquiv (i, j))).toDensityMatrix)
        (∑ idx, (kronHolevoManifold m₁ m₂).1.1 idx •
          (Φ₁.kronecker Φ₂) ((kronHolevoManifold m₁ m₂).2 idx).toDensityMatrix) =
        d₁ + d₂ := by
    rw [kronHolevoManifold_snd_apply, kron_channel_pureOutput, kron_channel_avgOutput]
    exact relEntropy2Real_kronecker
      (Φ₁.map_isDensityMatrix (m₁.2 i).isDensityMatrix_toDensityMatrix)
      (Φ₂.map_isDensityMatrix (m₂.2 j).isDensityMatrix_toDensityMatrix)
      hσ₁ hσ₂
  have hlog :
      log2Diff
        (CStarMatrix.ofMatrix.symm
          (∑ idx, (kronHolevoManifold m₁ m₂).1.1 idx •
            (Φ₁.kronecker Φ₂) ((kronHolevoManifold m₁ m₂).2 idx).toDensityMatrix))
        (CStarMatrix.ofMatrix.symm
          ((Φ₁.kronecker Φ₂)
            ((kronHolevoManifold m₁ m₂).2 (finProdFinEquiv (i, j))).toDensityMatrix)) =
        log2Diff σ₁ σ₁_i ⊗ₖ 1 + 1 ⊗ₖ log2Diff σ₂ σ₂_j := by
    rw [kron_channel_avgOutput, kronHolevoManifold_snd_apply, kron_channel_pureOutput]
    exact log2Diff_kronecker hσ₁ hσ₂ (hpos₁ i) (hpos₂ j)
  have hdual_add :
      applyHeisenbergDual (Φ₁.kronecker Φ₂)
          (log2Diff σ₁ σ₁_i ⊗ₖ 1 + 1 ⊗ₖ log2Diff σ₂ σ₂_j)
          (kronVec (m₁.2 i).1 (m₂.2 j).1) =
        kronVec (applyHeisenbergDual Φ₁ (log2Diff σ₁ σ₁_i) (m₁.2 i).1) (m₂.2 j).1 +
          kronVec (m₁.2 i).1 (applyHeisenbergDual Φ₂ (log2Diff σ₂ σ₂_j) (m₂.2 j).1) := by
    have hlin :
        applyHeisenbergDual (Φ₁.kronecker Φ₂)
            (log2Diff σ₁ σ₁_i ⊗ₖ 1 + 1 ⊗ₖ log2Diff σ₂ σ₂_j)
            (kronVec (m₁.2 i).1 (m₂.2 j).1) =
          applyHeisenbergDual (Φ₁.kronecker Φ₂) (log2Diff σ₁ σ₁_i ⊗ₖ 1)
              (kronVec (m₁.2 i).1 (m₂.2 j).1) +
            applyHeisenbergDual (Φ₁.kronecker Φ₂) (1 ⊗ₖ log2Diff σ₂ σ₂_j)
              (kronVec (m₁.2 i).1 (m₂.2 j).1) := by
      have hof :
          CStarMatrix.ofMatrix (log2Diff σ₁ σ₁_i ⊗ₖ 1 + 1 ⊗ₖ log2Diff σ₂ σ₂_j) =
            CStarMatrix.ofMatrix (log2Diff σ₁ σ₁_i ⊗ₖ 1) +
              CStarMatrix.ofMatrix (1 ⊗ₖ log2Diff σ₂ σ₂_j) := rfl
      ext ab
      simp only [applyHeisenbergDual_def, hof, map_add, applyMatrix_apply,
        CStarMatrix.ofMatrix_symm_apply, CStarMatrix.add_apply, PiLp.add_apply, add_mul,
        Finset.sum_add_distrib]
    rw [hlin, applyHeisenbergDual_kronecker, applyHeisenbergDual_kronecker,
      applyHeisenbergDual_one Φ₂, applyHeisenbergDual_one Φ₁]
  rw [holevoCostRGrad_snd_apply, kronHolevoManifold_fst_apply, hrel, hlog,
    kronHolevoManifold_snd_apply, kronPureState_val, hdual_add,
    holevoCostRGrad_snd_apply Φ₁ m₁ i, holevoCostRGrad_snd_apply Φ₂ m₂ j,
    kronVec_real_smul_left, kronVec_real_smul_right, kronVec_add_left, kronVec_add_right,
    kronVec_smul_left, kronVec_smul_right]
  ext ⟨a₁, a₂⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, RCLike.real_smul_eq_coe_mul, smul_eq_mul,
    RCLike.ofReal_mul, RCLike.ofReal_ofNat, Complex.ofReal_add]
  dsimp only [d₁, d₂, ρ₁, ρ₂, σ₁, σ₁_i, σ₂, σ₂_j]
  ring

/-- **Stationarity bound for product states (`arxiv_v1.tex`, line 275)**: if
`‖((holevoCostRGrad Φ₁ m₁).2 i).1‖ ≤ ε` and `‖((holevoCostRGrad Φ₂ m₂).2 j).1‖ ≤ ε` for
`0 ≤ ε`, then
`‖((holevoCostRGrad (Φ₁.kronecker Φ₂) (kronHolevoManifold m₁ m₂)).2 (finProdFinEquiv (i, j))).1‖ ≤
(m₂.1.1 j + m₁.1.1 i) * ε`. -/
theorem norm_holevoCostRGrad_kronecker_snd_le {n₁ k₁ n₂ k₂ : Type*}
    [Fintype n₁] [Fintype k₁] [DecidableEq k₁]
    [Fintype n₂] [Fintype k₂] [DecidableEq k₂] {N₁ N₂ : ℕ}
    (Φ₁ : QuantumChannel n₁ k₁) (Φ₂ : QuantumChannel n₂ k₂)
    (m₁ : HolevoManifold n₁ N₁) (m₂ : HolevoManifold n₂ N₂)
    (hpos₁ : ∀ i, (CStarMatrix.ofMatrix.symm (Φ₁ (m₁.2 i).toDensityMatrix)).PosDef)
    (hpos₂ : ∀ j, (CStarMatrix.ofMatrix.symm (Φ₂ (m₂.2 j).toDensityMatrix)).PosDef)
    {i : Fin N₁} {j : Fin N₂} {ε : ℝ}
    (hε₁ : ‖((holevoCostRGrad Φ₁ m₁).2 i).1‖ ≤ ε)
    (hε₂ : ‖((holevoCostRGrad Φ₂ m₂).2 j).1‖ ≤ ε) :
    ‖((holevoCostRGrad (Φ₁.kronecker Φ₂) (kronHolevoManifold m₁ m₂)).2
      (finProdFinEquiv (i, j))).1‖ ≤
      (m₂.1.1 j + m₁.1.1 i) * ε := by
  rw [holevoCostRGrad_kronecker_snd_apply Φ₁ Φ₂ m₁ m₂ hpos₁ hpos₂ i j]
  have htri := norm_add_le
    (m₂.1.1 j • kronVec ((holevoCostRGrad Φ₁ m₁).2 i).1 (m₂.2 j).1)
    (m₁.1.1 i • kronVec (m₁.2 i).1 ((holevoCostRGrad Φ₂ m₂).2 j).1)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (m₂.1.nonneg j),
    Real.norm_of_nonneg (m₁.1.nonneg i), norm_kronVec, norm_kronVec,
    (m₂.2 j).norm_eq_one, (m₁.2 i).norm_eq_one, mul_one, one_mul] at htri
  have hb₁ : m₂.1.1 j * ‖((holevoCostRGrad Φ₁ m₁).2 i).1‖ ≤ m₂.1.1 j * ε :=
    mul_le_mul_of_nonneg_left hε₁ (m₂.1.nonneg j)
  have hb₂ : m₁.1.1 i * ‖((holevoCostRGrad Φ₂ m₂).2 j).1‖ ≤ m₁.1.1 i * ε :=
    mul_le_mul_of_nonneg_left hε₂ (m₁.1.nonneg i)
  linarith

/-- Corollary of `norm_holevoCostRGrad_kronecker_snd_le`: under the same hypotheses with `0 ≤ ε`,
`‖((holevoCostRGrad (Φ₁.kronecker Φ₂) (kronHolevoManifold m₁ m₂)).2 (finProdFinEquiv (i, j))).1‖ ≤
2 * ε`. -/
theorem norm_holevoCostRGrad_kronecker_snd_le_two_mul {n₁ k₁ n₂ k₂ : Type*}
    [Fintype n₁] [Fintype k₁] [DecidableEq k₁]
    [Fintype n₂] [Fintype k₂] [DecidableEq k₂] {N₁ N₂ : ℕ}
    (Φ₁ : QuantumChannel n₁ k₁) (Φ₂ : QuantumChannel n₂ k₂)
    (m₁ : HolevoManifold n₁ N₁) (m₂ : HolevoManifold n₂ N₂)
    (hpos₁ : ∀ i, (CStarMatrix.ofMatrix.symm (Φ₁ (m₁.2 i).toDensityMatrix)).PosDef)
    (hpos₂ : ∀ j, (CStarMatrix.ofMatrix.symm (Φ₂ (m₂.2 j).toDensityMatrix)).PosDef)
    {i : Fin N₁} {j : Fin N₂} {ε : ℝ} (hε : 0 ≤ ε)
    (hε₁ : ‖((holevoCostRGrad Φ₁ m₁).2 i).1‖ ≤ ε)
    (hε₂ : ‖((holevoCostRGrad Φ₂ m₂).2 j).1‖ ≤ ε) :
    ‖((holevoCostRGrad (Φ₁.kronecker Φ₂) (kronHolevoManifold m₁ m₂)).2
      (finProdFinEquiv (i, j))).1‖ ≤
      2 * ε := by
  have h1 := norm_holevoCostRGrad_kronecker_snd_le Φ₁ Φ₂ m₁ m₂ hpos₁ hpos₂ hε₁ hε₂
  have hsum : m₂.1.1 j + m₁.1.1 i ≤ 2 := by linarith [m₂.1.le_one j, m₁.1.le_one i]
  nlinarith

end TensorProductGradient

end

end Papers.arxiv_2501_11576
