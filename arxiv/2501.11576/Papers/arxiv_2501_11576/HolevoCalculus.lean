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

public import Papers.arxiv_2501_11576.QuantumChannels
public import Papers.arxiv_2501_11576.ProductManifold
public import PaperLib.Analysis.Matrix.SpectralFunction

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Directional Derivatives, Trace-Entropy Calculus, and Euclidean Gradients

Differential calculus for the Holevo cost function $f_{\mathcal{N}}$ on the ambient product space
$\mathbb{R}^N \times (\mathbb{C}^n)^N$ and along curves on the product manifold
$\mathcal{M}_N = \Delta_+^{N-1} \times (\mathrm{S}^{n-1})^N$:

1. **Quadratic-form directional derivative (`Eq:dir_de`)**: product rule for
   $t \mapsto \mathrm{Re}\,\langle u(t), W(t) v(t)\rangle$ and the Hermitian quadratic-form
   identity `hasDerivAt_inner_self_apply` for
   $t \mapsto \mathrm{Re}\,\langle \psi + t\ell, W(\psi + t\ell)(\psi + t\ell)\rangle$.
2. **Trace-entropy Fréchet derivative**: `hasFDerivAt_re_trace_mul_log` establishing
   $\mathrm{D}\bigl(X \mapsto \mathrm{Re}\,\mathrm{Tr}(X \ln X)\bigr)(A)[H] =
   \mathrm{Re}\,\mathrm{Tr}\bigl((\ln A + I) H\bigr)$ at positive definite Hermitian matrices
   $A \in \mathrm{selfAdjoint}(M_k(\mathbb{C}))$ via
   `Matrix.hasFDerivAt_traceSpectralFun_of_contDiffOn`.
3. **Ambient Holevo cost and Euclidean partial gradients (`Eq:f1_deri`, `Eq:f2_deri`)**:
   decomposition `holevoCostAmbient = holevoCostF1 - holevoCostF2`, Heisenberg-dual vector action
   `applyHeisenbergDual`, Euclidean partial gradients `holevoEucGradP` and `holevoEucGradPsi`,
   separate curve derivatives `hasDerivAt_holevoCostF1_curve` and `hasDerivAt_holevoCostF2_curve`,
   full directional derivative `hasDerivAt_holevoCostAmbient_curve`, and retraction derivative
   `hasDerivAt_holevoCostAmbient_retract`.

## Main declarations

- `applyMatrix`, `hasDerivAt_re_inner_applyMatrix`, `hasDerivAt_inner_self_apply`.
- `hasFDerivAt_re_trace_mul_log`.
- `holevoCostF1`, `holevoCostF2`, `holevoCostAmbient`, `holevoCostAmbient_eq_f1_sub_f2`,
  `holevoCostAmbient_eq_neg_holevoChiEnsemble`.
- `applyHeisenbergDual`, `log2Diff`, `holevoEucGradP`, `holevoEucGradPsi`,
  `hasDerivAt_holevoCostF1_curve`, `hasDerivAt_holevoCostF2_curve`,
  `hasDerivAt_holevoCostAmbient_curve`, `hasDerivAt_holevoCostAmbient_retract`.

## Source correspondence

- `arxiv_v1.tex` (`arXiv:2501.11576v1`), Section III:
  - Directional derivative of $\langle\psi|W(\psi)|\psi\rangle$ (`Eq:dir_de`, line 157):
    `hasDerivAt_inner_self_apply`.
  - Decomposition $f_{\mathcal{N}} = f_{\mathcal{N}}^{(1)} - f_{\mathcal{N}}^{(2)}$ (lines
    160–167): `holevoCostF1`, `holevoCostF2`, `holevoCostAmbient_eq_f1_sub_f2`.
  - Partial derivatives $\partial_{\psi_i} f_{\mathcal{N}}^{(1)}$ (`Eq:f1_deri`, line 193) and
    $\partial_{\psi_i} f_{\mathcal{N}}^{(2)}$ (`Eq:f2_deri`, line 204), together with
    $\partial_{p_i} f_{\mathcal{N}}^{(1)}$ and $\partial_{p_i} f_{\mathcal{N}}^{(2)}$ (proof of
    Proposition 1, `prop:qq_de`, lines 215–221): `holevoEucGradP`, `holevoEucGradPsi`,
    `hasDerivAt_holevoCostF1_curve`, `hasDerivAt_holevoCostF2_curve`,
    `hasDerivAt_holevoCostAmbient_curve`.

-/

public section

noncomputable section

namespace Papers.arxiv_2501_11576

open Filter Matrix QuantumInformation Topology
open scoped CStarAlgebra ComplexOrder InnerProductSpace MatrixOrder

private lemma re_inner_real_smul_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) (c : ℝ) : RCLike.re ⟪x, c • y⟫_ℂ = c * RCLike.re ⟪x, y⟫_ℂ := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right]
  exact RCLike.smul_re c ⟪x, y⟫_ℂ

/-! ### 1. Matrix-vector action and directional derivative of Hermitian quadratic forms -/

section QuadraticDirectionalDeriv

/-- Left multiplication of `v : EuclideanSpace ℂ n` by a matrix `A : Matrix n n ℂ`. -/
def applyMatrix {n : Type*} [Fintype n] (A : Matrix n n ℂ) (v : EuclideanSpace ℂ n) :
    EuclideanSpace ℂ n :=
  WithLp.toLp 2 (A *ᵥ WithLp.ofLp v)

/-- Definitional unfolding of `applyMatrix`. -/
theorem applyMatrix_def {n : Type*} [Fintype n] (A : Matrix n n ℂ) (v : EuclideanSpace ℂ n) :
    applyMatrix A v = WithLp.toLp 2 (A *ᵥ WithLp.ofLp v) := by rfl

/-- Coordinate evaluation of `applyMatrix A v`. -/
@[simp] theorem applyMatrix_apply {n : Type*} [Fintype n] (A : Matrix n n ℂ)
    (v : EuclideanSpace ℂ n) (i : n) :
    (applyMatrix A v).ofLp i = ∑ j, A i j * v.ofLp j := by rfl

/-- Left additivity of `applyMatrix`. -/
theorem applyMatrix_add_left {n : Type*} [Fintype n] (A B : Matrix n n ℂ)
    (v : EuclideanSpace ℂ n) :
    applyMatrix (A + B) v = applyMatrix A v + applyMatrix B v := by
  ext i; simp [add_mul, Finset.sum_add_distrib]

/-- Right additivity of `applyMatrix`. -/
theorem applyMatrix_add_right {n : Type*} [Fintype n] (A : Matrix n n ℂ)
    (u v : EuclideanSpace ℂ n) :
    applyMatrix A (u + v) = applyMatrix A u + applyMatrix A v := by
  ext i; simp [mul_add, Finset.sum_add_distrib]

/-- Right scalar multiplication of `applyMatrix`. -/
theorem applyMatrix_smul_right {n : Type*} [Fintype n] (A : Matrix n n ℂ) (c : ℂ)
    (v : EuclideanSpace ℂ n) :
    applyMatrix A (c • v) = c • applyMatrix A v := by
  ext i
  simp only [applyMatrix_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Inner-product expansion of `⟪u, applyMatrix A v⟫_ℂ` in coordinates. -/
theorem inner_applyMatrix_eq_sum {n : Type*} [Fintype n] (u v : EuclideanSpace ℂ n)
    (A : Matrix n n ℂ) :
    ⟪u, applyMatrix A v⟫_ℂ = ∑ i, ∑ j, (A i j * v.ofLp j) * star (u.ofLp i) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, applyMatrix_apply,
    Pi.star_apply, Finset.sum_mul]

/-- A Hermitian matrix `A` is symmetric with respect to `⟪·, applyMatrix A ·⟫_ℂ`. -/
theorem inner_applyMatrix_hermitian {n : Type*} [Fintype n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (u v : EuclideanSpace ℂ n) :
    ⟪u, applyMatrix A v⟫_ℂ = ⟪applyMatrix A u, v⟫_ℂ := by
  rw [inner_applyMatrix_eq_sum, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, applyMatrix_apply, Pi.star_apply, star_sum, star_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : star (A i j) = A j i := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA j) i
  rw [← hij]; ring

/-- Symmetry of `RCLike.re ⟪u, applyMatrix A v⟫_ℂ` for Hermitian `A`. -/
theorem re_inner_applyMatrix_symm {n : Type*} [Fintype n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (u v : EuclideanSpace ℂ n) :
    RCLike.re ⟪u, applyMatrix A v⟫_ℂ = RCLike.re ⟪v, applyMatrix A u⟫_ℂ := by
  rw [inner_applyMatrix_hermitian hA, ← inner_conj_symm, RCLike.conj_re]

/-- General product rule for `t ↦ RCLike.re ⟪u t, applyMatrix (W t) (v t)⟫_ℂ` along
differentiable curves `u`, `W`, and `v`. -/
theorem hasDerivAt_re_inner_applyMatrix {n : Type*} [Fintype n]
    {u v : ℝ → EuclideanSpace ℂ n} {W : ℝ → Matrix n n ℂ}
    {u' v' : EuclideanSpace ℂ n} {W' : Matrix n n ℂ} {t₀ : ℝ}
    (hu : HasDerivAt u u' t₀) (hW : HasDerivAt W W' t₀) (hv : HasDerivAt v v' t₀) :
    HasDerivAt (fun t : ℝ ↦ RCLike.re ⟪u t, applyMatrix (W t) (v t)⟫_ℂ)
      (RCLike.re ⟪u', applyMatrix (W t₀) (v t₀)⟫_ℂ +
        RCLike.re ⟪u t₀, applyMatrix W' (v t₀)⟫_ℂ +
        RCLike.re ⟪u t₀, applyMatrix (W t₀) v'⟫_ℂ) t₀ := by
  have hcoord (w : ℝ → EuclideanSpace ℂ n) (w' : EuclideanSpace ℂ n)
      (hw : HasDerivAt w w' t₀) (i : n) :
      HasDerivAt (fun t ↦ (w t).ofLp i) (w'.ofLp i) t₀ := by
    let proj : EuclideanSpace ℂ n →L[ℝ] ℂ :=
      { toFun := fun x ↦ x.ofLp i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact (proj.hasFDerivAt (x := w t₀)).comp_hasDerivAt t₀ hw
  have hW_coord (i j : n) : HasDerivAt (fun t ↦ W t i j) (W' i j) t₀ :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hW i) j
  have hterm (i j : n) :
      HasDerivAt (fun t : ℝ ↦ RCLike.re ((W t i j * (v t).ofLp j) * star ((u t).ofLp i)))
        (RCLike.re ((W t₀ i j * (v t₀).ofLp j) * star (u'.ofLp i)) +
          RCLike.re ((W' i j * (v t₀).ofLp j) * star ((u t₀).ofLp i)) +
          RCLike.re ((W t₀ i j * v'.ofLp j) * star ((u t₀).ofLp i))) t₀ := by
    have h1 := ((hW_coord i j).mul (hcoord v v' hv j)).mul
      ((Complex.conjCLE.hasFDerivAt (x := (u t₀).ofLp i)).comp_hasDerivAt t₀ (hcoord u u' hu i))
    have h2 := (Complex.reCLM.hasFDerivAt
      (x := (W t₀ i j * (v t₀).ofLp j) * star ((u t₀).ofLp i))).comp_hasDerivAt t₀ h1
    refine h2.congr_deriv ?_
    simp [Function.comp_apply, Pi.mul_apply, Complex.reCLM_apply, RCLike.star_def,
      add_mul, Complex.add_re, RCLike.re_to_complex]
    ring
  have hsum := HasDerivAt.sum (u := Finset.univ) fun i _ ↦
    HasDerivAt.sum (u := Finset.univ) fun j _ ↦ hterm i j
  have hfn :
      (∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ,
        fun t : ℝ ↦ RCLike.re ((W t i j * (v t).ofLp j) * star ((u t).ofLp i))) =
      fun t : ℝ ↦ RCLike.re ⟪u t, applyMatrix (W t) (v t)⟫_ℂ := by
    funext t; simp only [Finset.sum_apply, inner_applyMatrix_eq_sum, map_sum]
  rw [hfn] at hsum
  refine hsum.congr_deriv ?_
  simp only [inner_applyMatrix_eq_sum, map_sum, Finset.sum_add_distrib]

/-- **Directional derivative of a Hermitian matrix quadratic form (`Eq:dir_de`)**:
if `W : EuclideanSpace ℂ n → Matrix n n ℂ` has real Fréchet derivative `DW` at `ψ` and `W ψ` is
Hermitian, then along any direction `ℓ : EuclideanSpace ℂ n`,
$$\left.\frac{d}{dt}\right|_{t=0}
\mathrm{Re}\,\langle \psi + t\ell, W(\psi + t\ell)(\psi + t\ell)\rangle
= \mathrm{Re}\,\langle \psi, (DW(\ell))\psi\rangle
+ 2\,\mathrm{Re}\,\langle \ell, W(\psi)\psi\rangle.$$ -/
theorem hasDerivAt_inner_self_apply {n : Type*} [Fintype n]
    {W : EuclideanSpace ℂ n → Matrix n n ℂ}
    {DW : EuclideanSpace ℂ n →L[ℝ] Matrix n n ℂ}
    {ψ : EuclideanSpace ℂ n} (hW : HasFDerivAt W DW ψ) (hHerm : (W ψ).IsHermitian)
    (ℓ : EuclideanSpace ℂ n) :
    HasDerivAt
      (fun t : ℝ ↦
        RCLike.re
          ⟪ψ + t • ℓ,
            (EuclideanSpace.equiv n ℂ).symm ((W (ψ + t • ℓ)) *ᵥ WithLp.ofLp (ψ + t • ℓ))⟫_ℂ)
      (RCLike.re ⟪ψ, (EuclideanSpace.equiv n ℂ).symm ((DW ℓ) *ᵥ WithLp.ofLp ψ)⟫_ℂ +
        2 * RCLike.re ⟪ℓ, (EuclideanSpace.equiv n ℂ).symm ((W ψ) *ᵥ WithLp.ofLp ψ)⟫_ℂ) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ ψ + t • ℓ) ℓ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ℓ).const_add ψ
  have hW0 : HasFDerivAt W DW (ψ + (0 : ℝ) • ℓ) := by simpa using hW
  have hWline : HasDerivAt (fun t : ℝ ↦ W (ψ + t • ℓ)) (DW ℓ) 0 := by
    refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
    have hWij : HasDerivAt ((fun x ↦ W x i j) ∘ fun t : ℝ ↦ ψ + t • ℓ)
        (((ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.proj i).comp DW)) ℓ) 0 :=
      (hasFDerivAt_pi'.mp (hasFDerivAt_pi'.mp hW0 i) j).comp_hasDerivAt 0 hline
    exact hWij
  have hquad := hasDerivAt_re_inner_applyMatrix hline hWline hline
  simp only [zero_smul, add_zero] at hquad
  refine hquad.congr_deriv ?_
  change RCLike.re ⟪ℓ, applyMatrix (W ψ) ψ⟫_ℂ + RCLike.re ⟪ψ, applyMatrix (DW ℓ) ψ⟫_ℂ +
      RCLike.re ⟪ψ, applyMatrix (W ψ) ℓ⟫_ℂ =
    RCLike.re ⟪ψ, applyMatrix (DW ℓ) ψ⟫_ℂ + 2 * RCLike.re ⟪ℓ, applyMatrix (W ψ) ψ⟫_ℂ
  rw [re_inner_applyMatrix_symm hHerm ψ ℓ]
  ring

end QuadraticDirectionalDeriv

/-! ### 2. Fréchet derivative of `X ↦ Re Tr(X ln X)` on positive definite matrices -/

section TraceEntropyFDeriv

/-- Package a Hermitian matrix `M : Matrix k k ℂ` as an element of `selfAdjoint (Matrix k k ℂ)`. -/
def toSelfAdjoint {k : Type*} (M : Matrix k k ℂ) (hM : M.IsHermitian) :
    selfAdjoint (Matrix k k ℂ) :=
  ⟨M, isHermitian_iff_isSelfAdjoint.mp hM⟩

/-- Underlying matrix of `toSelfAdjoint M hM`. -/
@[simp] theorem coe_toSelfAdjoint {k : Type*} (M : Matrix k k ℂ)
    (hM : M.IsHermitian) :
    ((toSelfAdjoint M hM : selfAdjoint (Matrix k k ℂ)) : Matrix k k ℂ) = M := by rfl

private lemma hasDerivAt_of_normed_subspace {S : Type*}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [c : ContinuousSMul ℝ S]
    {f : ℝ → S} {f' : S} {t₀ : ℝ}
    (h : Tendsto (fun t : ℝ ↦ ‖t - t₀‖⁻¹ * ‖f t - f t₀ - (t - t₀) • f'‖) (𝓝 t₀) (𝓝 0)) :
    @HasDerivAt ℝ _ S _ _ _ c f f' t₀ := by
  have h' : HasDerivAt f f' t₀ := by
    rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_tendsto]
    simpa [ContinuousLinearMap.smulRight_apply, one_apply_eq_self] using h
  convert h'

private lemma tendsto_of_hasDerivAt_normed_subspace {S : Type*}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [c : ContinuousSMul ℝ S]
    {f : ℝ → S} {f' : S} {t₀ : ℝ} (h : @HasDerivAt ℝ _ S _ _ _ c f f' t₀) :
    Tendsto (fun t : ℝ ↦ ‖t - t₀‖⁻¹ * ‖f t - f t₀ - (t - t₀) • f'‖) (𝓝 t₀) (𝓝 0) := by
  have h' : HasDerivAt f f' t₀ := by convert h
  rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_tendsto] at h'
  simpa [ContinuousLinearMap.smulRight_apply, one_apply_eq_self] using h'

open scoped Matrix.Norms.L2Operator in
/-- Characterization of `HasDerivAt` into `selfAdjoint (Matrix k k ℂ)` in terms of the underlying
`Matrix k k ℂ`-valued curve. -/
theorem hasDerivAt_selfAdjoint_iff {k : Type*} [Finite k]
    [c : ContinuousSMul ℝ (selfAdjoint (Matrix k k ℂ))]
    {A : ℝ → selfAdjoint (Matrix k k ℂ)} {H : selfAdjoint (Matrix k k ℂ)} {t₀ : ℝ} :
    @HasDerivAt ℝ _ (selfAdjoint (Matrix k k ℂ)) _ _ _ c A H t₀ ↔
      HasDerivAt (fun t : ℝ ↦ (A t : Matrix k k ℂ)) (H : Matrix k k ℂ) t₀ := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  let instNACG : NormedAddCommGroup (selfAdjoint (Matrix k k ℂ)) :=
    @AddSubgroup.normedAddCommGroup (Matrix k k ℂ) _
      (selfAdjoint.submodule ℝ (Matrix k k ℂ)).toAddSubgroup
  let instNS : NormedSpace ℝ (selfAdjoint (Matrix k k ℂ)) :=
    (selfAdjoint.submodule ℝ (Matrix k k ℂ)).normedSpace
  exact
    ⟨fun h ↦ hasDerivAt_of_normed_subspace
        (@tendsto_of_hasDerivAt_normed_subspace _ instNACG instNS c A H t₀ h),
     fun h ↦ @hasDerivAt_of_normed_subspace _ instNACG instNS c A H t₀
        (@tendsto_of_hasDerivAt_normed_subspace (Matrix k k ℂ) _ _ _ _ _ _ h)⟩

private lemma contDiffOn_mul_log_Ioi :
    ContDiffOn ℝ 1 (fun x : ℝ ↦ x * Real.log x) (Set.Ioi (0 : ℝ)) :=
  contDiffOn_id.mul (Real.contDiffOn_log.mono fun _ hx ↦ ne_of_gt hx)

private lemma deriv_mul_log_of_pos {x : ℝ} (hx : 0 < x) :
    deriv (fun y : ℝ ↦ y * Real.log y) x = Real.log x + 1 := by
  have hd : HasDerivAt (fun y : ℝ ↦ y * Real.log y) (1 * Real.log x + x * x⁻¹) x :=
    (hasDerivAt_id x).mul (Real.hasDerivAt_log hx.ne')
  rw [hd.deriv, one_mul, mul_inv_cancel₀ hx.ne']

/-- **Fréchet derivative of `X ↦ Re Tr(X ln X)` on positive definite Hermitian matrices**:
at any `A : selfAdjoint (Matrix k k ℂ)` with `(A : Matrix k k ℂ).PosDef`, the map
`X ↦ RCLike.re ((X : Matrix k k ℂ) * cfc Real.log (X : Matrix k k ℂ)).trace` has Fréchet
derivative `H ↦ RCLike.re (((cfc Real.log (A : Matrix k k ℂ) + 1) * (H : Matrix k k ℂ)).trace)`. -/
theorem hasFDerivAt_re_trace_mul_log {k : Type*} [Fintype k] [DecidableEq k]
    {A : selfAdjoint (Matrix k k ℂ)} (hA : (A : Matrix k k ℂ).PosDef) :
    HasFDerivAt
      (fun X : selfAdjoint (Matrix k k ℂ) ↦
        RCLike.re ((X : Matrix k k ℂ) * cfc Real.log (X : Matrix k k ℂ)).trace)
      (Complex.reCLM.comp (traceSpectralGradCLM (fun x : ℝ ↦ x * Real.log x) A)) A := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAddCommGroup (selfAdjoint (Matrix k k ℂ)) := AddSubgroup.normedAddCommGroup
  let _ : NormedSpace ℝ (selfAdjoint (Matrix k k ℂ)) :=
    (selfAdjoint.submodule ℝ (Matrix k k ℂ)).normedSpace
  have hspec : spectrum ℝ (A : Matrix k k ℂ) ⊆ Set.Ioi (0 : ℝ) := by
    intro x hx
    rw [hA.1.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hA.eigenvalues_pos i
  have hf := (Complex.reCLM.hasFDerivAt
      (x := traceSpectralFun (fun x : ℝ ↦ x * Real.log x) A)).comp A
    (hasFDerivAt_traceSpectralFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0)
      contDiffOn_mul_log_Ioi hspec)
  have hfun :
      (Complex.reCLM ∘ traceSpectralFun (fun x : ℝ ↦ x * Real.log x)) =
        fun X : selfAdjoint (Matrix k k ℂ) ↦
          RCLike.re ((X : Matrix k k ℂ) * cfc Real.log (X : Matrix k k ℂ)).trace := by
    funext X
    simp only [Function.comp_apply, Complex.reCLM_apply, traceSpectralFun_def]
    rw [cfc_mul (fun x : ℝ ↦ x) Real.log (X : Matrix k k ℂ)
      ((X : Matrix k k ℂ).finite_real_spectrum.continuousOn _)
      ((X : Matrix k k ℂ).finite_real_spectrum.continuousOn _),
      cfc_id' ℝ (X : Matrix k k ℂ)]
    rfl
  rwa [hfun] at hf

/-- Evaluation of the Fréchet derivative in `hasFDerivAt_re_trace_mul_log` as
`RCLike.re (((cfc Real.log A + 1) * H).trace)`. -/
theorem re_traceSpectralGradCLM_mul_log_apply {k : Type*} [Fintype k] [DecidableEq k]
    {A : selfAdjoint (Matrix k k ℂ)} (hA : (A : Matrix k k ℂ).PosDef)
    (H : selfAdjoint (Matrix k k ℂ)) :
    (Complex.reCLM.comp (traceSpectralGradCLM (fun x : ℝ ↦ x * Real.log x) A)) H =
      RCLike.re (((cfc Real.log (A : Matrix k k ℂ) + 1) * (H : Matrix k k ℂ)).trace) := by
  simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, traceSpectralGradCLM_apply]
  have hcongr :
      cfc (deriv (fun x : ℝ ↦ x * Real.log x)) (A : Matrix k k ℂ) =
        cfc (fun x : ℝ ↦ Real.log x + 1) (A : Matrix k k ℂ) := by
    refine cfc_congr fun x hx ↦ ?_
    rw [hA.1.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact deriv_mul_log_of_pos (hA.eigenvalues_pos i)
  rw [hcongr, cfc_add (A : Matrix k k ℂ) Real.log (fun _ : ℝ ↦ (1 : ℝ))
    ((A : Matrix k k ℂ).finite_real_spectrum.continuousOn _) continuous_const.continuousOn,
    cfc_const_one ℝ (A : Matrix k k ℂ)]
  rfl

end TraceEntropyFDeriv

/-! ### 3. Ambient Holevo cost decomposition and Euclidean partial gradients -/

section HolevoAmbientCalculus

/-- First component
$f_{\mathcal{N}}^{(1)}(p, \psi) = -H(\sum_j p_j \mathcal{N}(|\psi_j\rangle\langle\psi_j|))$
of the Holevo cost function on the ambient product space $\mathbb{R}^N \times (\mathbb{C}^n)^N$. -/
def holevoCostF1 {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] {N : ℕ}
    (Φ : QuantumChannel n k) (p : Fin N → ℝ) (ψ : Fin N → EuclideanSpace ℂ n) : ℝ :=
  -entropy2 (Φ (∑ j, p j • CStarMatrix.pureState (WithLp.ofLp (ψ j))))

/-- Second component
$f_{\mathcal{N}}^{(2)}(p, \psi) = -\sum_i p_i H(\mathcal{N}(|\psi_i\rangle\langle\psi_i|))$
of the Holevo cost function on the ambient product space $\mathbb{R}^N \times (\mathbb{C}^n)^N$. -/
def holevoCostF2 {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] {N : ℕ}
    (Φ : QuantumChannel n k) (p : Fin N → ℝ) (ψ : Fin N → EuclideanSpace ℂ n) : ℝ :=
  -∑ i, p i * entropy2 (Φ (CStarMatrix.pureState (WithLp.ofLp (ψ i))))

/-- Smooth ambient extension
$\bar{f}_{\mathcal{N}}(p, \psi) = \sum_i p_i H(\mathcal{N}(|\psi_i\rangle\langle\psi_i|)) -
H(\mathcal{N}(\sum_j p_j |\psi_j\rangle\langle\psi_j|))$
of the Holevo cost function to $\mathbb{R}^N \times (\mathbb{C}^n)^N$. -/
def holevoCostAmbient {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] {N : ℕ}
    (Φ : QuantumChannel n k) (p : Fin N → ℝ) (ψ : Fin N → EuclideanSpace ℂ n) : ℝ :=
  ∑ i, p i * entropy2 (Φ (CStarMatrix.pureState (WithLp.ofLp (ψ i)))) -
    entropy2 (Φ (∑ j, p j • CStarMatrix.pureState (WithLp.ofLp (ψ j))))

/-- Definitional unfolding of `holevoCostAmbient`. -/
theorem holevoCostAmbient_def {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] {N : ℕ}
    (Φ : QuantumChannel n k) (p : Fin N → ℝ) (ψ : Fin N → EuclideanSpace ℂ n) :
    holevoCostAmbient Φ p ψ =
      ∑ i, p i * entropy2 (Φ (CStarMatrix.pureState (WithLp.ofLp (ψ i)))) -
        entropy2 (Φ (∑ j, p j • CStarMatrix.pureState (WithLp.ofLp (ψ j)))) := by rfl

/-- Decomposition `holevoCostAmbient = holevoCostF1 - holevoCostF2` (`arxiv_v1.tex`, lines 160–167).
-/
theorem holevoCostAmbient_eq_f1_sub_f2 {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {N : ℕ} (Φ : QuantumChannel n k) (p : Fin N → ℝ) (ψ : Fin N → EuclideanSpace ℂ n) :
    holevoCostAmbient Φ p ψ = holevoCostF1 Φ p ψ - holevoCostF2 Φ p ψ := by
  simp only [holevoCostAmbient, holevoCostF1, holevoCostF2]; ring

/-- On any ensemble `m : HolevoManifold n N`, `holevoCostAmbient` equals `-holevoChiEnsemble`. -/
theorem holevoCostAmbient_eq_neg_holevoChiEnsemble {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] {N : ℕ} (Φ : QuantumChannel n k) (m : HolevoManifold n N) :
    holevoCostAmbient Φ m.1.1 (fun i ↦ (m.2 i).1) =
      -holevoChiEnsemble Φ m.1.1 (fun i ↦ (m.2 i).toDensityMatrix) := by
  simp only [holevoCostAmbient, holevoChiEnsemble_def, PureStateSphere.toDensityMatrix_def,
    map_sum]
  have hsmul :
      (∑ x : Fin N, Φ (m.1.1 x • CStarMatrix.pureState (WithLp.ofLp (m.2 x).1))) =
        ∑ x : Fin N, m.1.1 x • Φ (CStarMatrix.pureState (WithLp.ofLp (m.2 x).1)) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]
  rw [hsmul]; ring

/-- Base-2 matrix logarithm difference $(\ln \sigma - \ln \sigma_i) / \ln 2$. -/
def log2Diff {k : Type*} [Fintype k] [DecidableEq k] (σ σ_i : Matrix k k ℂ) : Matrix k k ℂ :=
  ((Real.log 2)⁻¹ : ℝ) • (cfc Real.log σ - cfc Real.log σ_i)

/-- Definitional unfolding of `log2Diff`. -/
theorem log2Diff_def {k : Type*} [Fintype k] [DecidableEq k] (σ σ_i : Matrix k k ℂ) :
    log2Diff σ σ_i = ((Real.log 2)⁻¹ : ℝ) • (cfc Real.log σ - cfc Real.log σ_i) := by rfl

/-- Heisenberg-dual action $\mathcal{N}^\dagger(X)|\psi\rangle$ on `ψ : EuclideanSpace ℂ n`. -/
def applyHeisenbergDual {n k : Type*} [Fintype n] [Fintype k]
    (Φ : QuantumChannel n k) (X : Matrix k k ℂ) (ψ : EuclideanSpace ℂ n) :
    EuclideanSpace ℂ n :=
  applyMatrix (CStarMatrix.ofMatrix.symm (Φ.toCP.dual (CStarMatrix.ofMatrix X))) ψ

/-- Definitional unfolding of `applyHeisenbergDual`. -/
theorem applyHeisenbergDual_def {n k : Type*} [Fintype n] [Fintype k]
    (Φ : QuantumChannel n k) (X : Matrix k k ℂ) (ψ : EuclideanSpace ℂ n) :
    applyHeisenbergDual Φ X ψ =
      applyMatrix (CStarMatrix.ofMatrix.symm (Φ.toCP.dual (CStarMatrix.ofMatrix X))) ψ := by rfl

/-- Euclidean partial gradient $\partial_{p} \bar{f}_{\mathcal{N}}(p, \psi)$ with components
$\partial_{p_i} \bar{f}_{\mathcal{N}}(p, \psi) = \frac{1}{\ln 2} - D(\sigma_i \Vert \sigma)$
(base-2 logarithm convention; `arxiv_v1.tex`, line 221). -/
def holevoEucGradP {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] {N : ℕ}
    (Φ : QuantumChannel n k) (p : Fin N → ℝ) (ψ : Fin N → EuclideanSpace ℂ n) :
    Fin N → ℝ :=
  fun i ↦
    (Real.log 2)⁻¹ -
      relEntropy2Real (Φ (CStarMatrix.pureState (WithLp.ofLp (ψ i))))
        (∑ j, p j • Φ (CStarMatrix.pureState (WithLp.ofLp (ψ j))))

/-- Definitional unfolding of `holevoEucGradP`. -/
theorem holevoEucGradP_def {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] {N : ℕ}
    (Φ : QuantumChannel n k) (p : Fin N → ℝ) (ψ : Fin N → EuclideanSpace ℂ n) (i : Fin N) :
    holevoEucGradP Φ p ψ i =
      (Real.log 2)⁻¹ -
        relEntropy2Real (Φ (CStarMatrix.pureState (WithLp.ofLp (ψ i))))
          (∑ j, p j • Φ (CStarMatrix.pureState (WithLp.ofLp (ψ j)))) := by rfl

/-- Euclidean partial gradient $\partial_{\psi} \bar{f}_{\mathcal{N}}(p, \psi)$ with components
$\partial_{\psi_i} \bar{f}_{\mathcal{N}}(p, \psi) =
2 p_i \mathcal{N}^\dagger(\log_2 \sigma - \log_2 \sigma_i) |\psi_i\rangle$
(`arxiv_v1.tex`, line 208). -/
def holevoEucGradPsi {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] {N : ℕ}
    (Φ : QuantumChannel n k) (p : Fin N → ℝ) (ψ : Fin N → EuclideanSpace ℂ n) :
    Fin N → EuclideanSpace ℂ n :=
  fun i ↦
    (2 * p i) •
      applyHeisenbergDual Φ
        (log2Diff
          (CStarMatrix.ofMatrix.symm
            (∑ j, p j • Φ (CStarMatrix.pureState (WithLp.ofLp (ψ j)))))
          (CStarMatrix.ofMatrix.symm
            (Φ (CStarMatrix.pureState (WithLp.ofLp (ψ i))))))
        (ψ i)

/-- Definitional unfolding of `holevoEucGradPsi`. -/
theorem holevoEucGradPsi_def {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] {N : ℕ}
    (Φ : QuantumChannel n k) (p : Fin N → ℝ) (ψ : Fin N → EuclideanSpace ℂ n) (i : Fin N) :
    holevoEucGradPsi Φ p ψ i =
      (2 * p i) •
        applyHeisenbergDual Φ
          (log2Diff
            (CStarMatrix.ofMatrix.symm
              (∑ j, p j • Φ (CStarMatrix.pureState (WithLp.ofLp (ψ j)))))
            (CStarMatrix.ofMatrix.symm
              (Φ (CStarMatrix.pureState (WithLp.ofLp (ψ i))))))
          (ψ i) := by rfl

private def ketBra {n : Type*} (u v : EuclideanSpace ℂ n) : CStarMatrix n n ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun a b ↦ u.ofLp a * star (v.ofLp b))

private lemma star_ketBra {n : Type*} (u v : EuclideanSpace ℂ n) :
    star (ketBra u v) = ketBra v u := by
  ext a b; simp [ketBra, CStarMatrix.star_apply, mul_comm]

private lemma applyHeisenbergDual_smul_real {n k : Type*} [Fintype n] [Fintype k]
    (Φ : QuantumChannel n k) (r : ℝ) (X : Matrix k k ℂ) (ψ : EuclideanSpace ℂ n) :
    applyHeisenbergDual Φ (r • X) ψ = r • applyHeisenbergDual Φ X ψ := by
  have hdual :
      Φ.toCP.dual (CStarMatrix.ofMatrix (r • X)) =
        (r : ℂ) • Φ.toCP.dual (CStarMatrix.ofMatrix X) := by
    rw [← map_smul]; congr 1
  ext a
  simp only [applyHeisenbergDual, hdual, applyMatrix_apply, PiLp.smul_apply,
    RCLike.real_smul_eq_coe_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  change ((r : ℂ) * (Φ.toCP.dual (CStarMatrix.ofMatrix X)) a b) * ψ.ofLp b =
    (r : ℂ) * ((Φ.toCP.dual (CStarMatrix.ofMatrix X)) a b * ψ.ofLp b)
  ring

private lemma isHermitian_pureOutput {n k : Type*} [Fintype n] [Fintype k]
    (Φ : QuantumChannel n k) (v : EuclideanSpace ℂ n) :
    (CStarMatrix.ofMatrix.symm (Φ (CStarMatrix.pureState (WithLp.ofLp v)))).IsHermitian :=
  (CStarMatrix.nonneg_iff_posSemidef.mp
    (Φ.map_nonneg (CStarMatrix.pureState_nonneg (WithLp.ofLp v)))).isHermitian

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

private lemma cstar_symm_sum_real_smul_map {n k ι : Type*} [Fintype n] [Fintype k]
    (Φ : QuantumChannel n k) (s : Finset ι) (w : ι → ℝ) (X : ι → CStarMatrix n n ℂ) :
    CStarMatrix.ofMatrix.symm (Φ (∑ j ∈ s, w j • X j)) =
      ∑ j ∈ s, w j • CStarMatrix.ofMatrix.symm (Φ (X j)) := by
  rw [map_sum]
  simp_rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]
  ext a b
  simp only [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.sum_apply, CStarMatrix.smul_apply,
    smul_eq_mul, Matrix.sum_apply, Matrix.smul_apply]

private lemma isHermitian_avgOutput {n k : Type*} [Fintype n] [Fintype k] {N : ℕ}
    (Φ : QuantumChannel n k) (p : Fin N → ℝ) (ψ : Fin N → EuclideanSpace ℂ n) :
    (CStarMatrix.ofMatrix.symm
      (Φ (∑ j, p j • CStarMatrix.pureState (WithLp.ofLp (ψ j))))).IsHermitian := by
  rw [cstar_symm_sum_real_smul_map]
  exact isHermitian_sum_real_smul Finset.univ p _ fun j _ ↦ isHermitian_pureOutput Φ (ψ j)

private lemma posDef_avgOutput {n k : Type*} [Fintype n] [Fintype k] {N : ℕ}
    (Φ : QuantumChannel n k) (m : HolevoManifold n N)
    (hpos : ∀ i, (CStarMatrix.ofMatrix.symm (Φ (m.2 i).toDensityMatrix)).PosDef) :
    (CStarMatrix.ofMatrix.symm
      (Φ (∑ j, m.1.1 j • (m.2 j).toDensityMatrix))).PosDef := by
  rw [cstar_symm_sum_real_smul_map]
  refine ⟨isHermitian_sum_real_smul Finset.univ m.1.1 _ fun j _ ↦ (hpos j).1, fun x hx ↦ ?_⟩
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp m.1.pos_dim)
  have hx_fintype (M : Matrix k k ℂ) :
      (x.sum fun i xi ↦ x.sum fun a xa ↦ star xi * M i a * xa) =
        ∑ i : k, ∑ a : k, star (x i) * M i a * x a := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    exact Finset.sum_congr rfl fun i _ ↦ Finsupp.sum_fintype _ _ (fun _ ↦ by simp)
  rw [hx_fintype]
  have hfactor :
      (∑ i : k, ∑ a : k,
        star (x i) * (∑ j, m.1.1 j • CStarMatrix.ofMatrix.symm (Φ (m.2 j).toDensityMatrix)) i a *
          x a) =
      ∑ j, (m.1.1 j : ℂ) *
        (∑ i : k, ∑ a : k,
          star (x i) * CStarMatrix.ofMatrix.symm (Φ (m.2 j).toDensityMatrix) i a * x a) := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, RCLike.real_smul_eq_coe_mul,
      Finset.mul_sum, Finset.sum_mul]
    conv_lhs =>
      enter [2, i]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ac_rfl
  rw [hfactor]
  refine Finset.sum_pos (fun j _ ↦ ?_) hne
  have hj : 0 < ∑ i : k, ∑ a : k,
      star (x i) * CStarMatrix.ofMatrix.symm (Φ (m.2 j).toDensityMatrix) i a * x a := by
    rw [← hx_fintype]; exact (hpos j).2 hx
  exact mul_pos (RCLike.ofReal_pos.mpr (m.1.pos j)) hj

private lemma trace_mul_channel_ketBra {n k : Type*} [Fintype n] [Fintype k]
    (Φ : QuantumChannel n k) (X : Matrix k k ℂ) (ℓ ψ : EuclideanSpace ℂ n) :
    (X * CStarMatrix.ofMatrix.symm (Φ (ketBra ℓ ψ))).trace =
      ⟪ψ, applyHeisenbergDual Φ X ℓ⟫_ℂ := by
  have htr :
      (X * CStarMatrix.ofMatrix.symm (Φ (ketBra ℓ ψ))).trace =
        CStarMatrix.trace (ketBra ℓ ψ * Φ.toCP.dual (CStarMatrix.ofMatrix X)) := by
    change CStarMatrix.trace (CStarMatrix.ofMatrix X * Φ.toCP (ketBra ℓ ψ)) = _
    rw [CStarMatrix.trace_mul_comm, CompletelyPositiveMap.trace_mul_dual]
  rw [htr, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [CStarMatrix.trace_def, CStarMatrix.ofMatrix_symm_mul, ketBra,
    Equiv.symm_apply_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
    dotProduct, applyHeisenbergDual, applyMatrix_apply, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

private lemma re_trace_mul_channel_symmKetBra {n k : Type*} [Fintype n] [Fintype k]
    (Φ : QuantumChannel n k) {X : Matrix k k ℂ} (hX : X.IsHermitian)
    (ℓ ψ : EuclideanSpace ℂ n) :
    RCLike.re ((X * CStarMatrix.ofMatrix.symm (Φ (ketBra ℓ ψ + ketBra ψ ℓ))).trace) =
      2 * RCLike.re ⟪ℓ, applyHeisenbergDual Φ X ψ⟫_ℂ := by
  have hadd :
      (X * CStarMatrix.ofMatrix.symm (Φ (ketBra ℓ ψ + ketBra ψ ℓ))).trace =
        (X * CStarMatrix.ofMatrix.symm (Φ (ketBra ℓ ψ))).trace +
          (X * CStarMatrix.ofMatrix.symm (Φ (ketBra ψ ℓ))).trace := by
    rw [map_add]
    change (X * (CStarMatrix.ofMatrix.symm (Φ (ketBra ℓ ψ)) +
      CStarMatrix.ofMatrix.symm (Φ (ketBra ψ ℓ)))).trace = _
    rw [Matrix.mul_add, Matrix.trace_add]
  have hconj :
      star ((X * CStarMatrix.ofMatrix.symm (Φ (ketBra ℓ ψ))).trace) =
        (X * CStarMatrix.ofMatrix.symm (Φ (ketBra ψ ℓ))).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hX.eq, Matrix.trace_mul_comm]
    congr 2
    have hstar : Φ (star (ketBra ℓ ψ)) = star (Φ (ketBra ℓ ψ)) := map_star Φ (ketBra ℓ ψ)
    rw [star_ketBra] at hstar
    exact (congrArg CStarMatrix.ofMatrix.symm hstar).symm
  have hre_symm : RCLike.re ⟪ψ, applyHeisenbergDual Φ X ℓ⟫_ℂ =
      RCLike.re ⟪ℓ, applyHeisenbergDual Φ X ψ⟫_ℂ := by
    have h1 := congrArg RCLike.re hconj
    rw [trace_mul_channel_ketBra, trace_mul_channel_ketBra, RCLike.star_def, RCLike.conj_re] at h1
    exact h1
  rw [hadd, map_add, trace_mul_channel_ketBra, trace_mul_channel_ketBra, hre_symm]
  ring

private lemma isHermitian_of_entrywise_deriv {k : Type*}
    {A : ℝ → Matrix k k ℂ} {dM : Matrix k k ℂ}
    (hA : ∀ t : ℝ, (A t).IsHermitian)
    (hderiv : ∀ a b : k, HasDerivAt (fun t : ℝ ↦ A t a b) (dM a b) 0) :
    dM.IsHermitian := by
  ext a b
  have hab : Tendsto (fun t : ℝ ↦ t⁻¹ • (A t a b - A 0 a b)) (𝓝[≠] 0) (𝓝 (dM a b)) := by
    simpa [slope_def_field] using hasDerivAt_iff_tendsto_slope_zero.mp (hderiv a b)
  have hba : Tendsto (fun t : ℝ ↦ t⁻¹ • (A t b a - A 0 b a)) (𝓝[≠] 0) (𝓝 (dM b a)) := by
    simpa [slope_def_field] using hasDerivAt_iff_tendsto_slope_zero.mp (hderiv b a)
  have hba_eq :
      Tendsto (fun t : ℝ ↦ t⁻¹ • (A t a b - A 0 a b)) (𝓝[≠] 0) (𝓝 (star (dM b a))) := by
    refine ((Continuous.tendsto continuous_star (dM b a)).comp hba).congr fun t ↦ ?_
    have ht : star (A t b a) = A t a b := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hA t) a) b
    have h0 : star (A 0 b a) = A 0 a b := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hA 0) a) b
    simp only [Function.comp_apply, star_smul, star_trivial, star_sub, ht, h0]
  exact tendsto_nhds_unique hba_eq hab

private lemma hasDerivAt_pureOutput_curve {n k : Type*} [Fintype n] [Fintype k]
    (Φ : QuantumChannel n k) {ψCurve : ℝ → EuclideanSpace ℂ n} {ψ₀ dψ : EuclideanSpace ℂ n}
    (hψ0 : ψCurve 0 = ψ₀) (hψDeriv : HasDerivAt ψCurve dψ 0) :
    HasDerivAt
      (fun t : ℝ ↦
        CStarMatrix.ofMatrix.symm (Φ (CStarMatrix.pureState (WithLp.ofLp (ψCurve t)))))
      (CStarMatrix.ofMatrix.symm (Φ (ketBra dψ ψ₀ + ketBra ψ₀ dψ))) 0 := by
  classical
  refine hasDerivAt_pi.mpr fun p ↦ hasDerivAt_pi.mpr fun q ↦ ?_
  have hcoord (a : n) : HasDerivAt (fun t ↦ (ψCurve t).ofLp a) (dψ.ofLp a) 0 := by
    let proj : EuclideanSpace ℂ n →L[ℝ] ℂ :=
      { toFun := fun x ↦ x.ofLp a, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact (proj.hasFDerivAt (x := ψCurve 0)).comp_hasDerivAt 0 hψDeriv
  have hentry (a b : n) :
      HasDerivAt (fun t : ℝ ↦ (CStarMatrix.pureState (WithLp.ofLp (ψCurve t))) a b)
        ((ketBra dψ ψ₀ + ketBra ψ₀ dψ) a b) 0 := by
    have hmul := (hcoord a).mul
      ((Complex.conjCLE.hasFDerivAt (x := (ψCurve 0).ofLp b)).comp_hasDerivAt 0 (hcoord b))
    refine hmul.congr_deriv ?_
    simp [Function.comp_apply, ketBra, CStarMatrix.add_apply, CStarMatrix.ofMatrix_apply,
      Matrix.of_apply, RCLike.star_def, hψ0]
  have hlin (Z : CStarMatrix n n ℂ) :
      CStarMatrix.ofMatrix.symm (Φ Z) p q =
        ∑ a : n, ∑ b : n,
          Z a b * CStarMatrix.ofMatrix.symm (Φ (CStarMatrix.stdBasis a b)) p q := by
    conv_lhs => rw [CStarMatrix.matrix_eq_sum_stdBasis Z]
    simp [map_sum, map_smul, CStarMatrix.sum_apply, CStarMatrix.smul_apply]
  have hsum := HasDerivAt.sum (u := Finset.univ) fun a _ ↦
    HasDerivAt.sum (u := Finset.univ) fun b _ ↦
      (hentry a b).mul_const (CStarMatrix.ofMatrix.symm (Φ (CStarMatrix.stdBasis a b)) p q)
  have hfn :
      (∑ a ∈ Finset.univ, ∑ b ∈ Finset.univ,
        fun t : ℝ ↦
          (CStarMatrix.pureState (WithLp.ofLp (ψCurve t))) a b *
            CStarMatrix.ofMatrix.symm (Φ (CStarMatrix.stdBasis a b)) p q) =
      fun t : ℝ ↦
        CStarMatrix.ofMatrix.symm (Φ (CStarMatrix.pureState (WithLp.ofLp (ψCurve t)))) p q := by
    funext t; simp only [Finset.sum_apply]; exact (hlin _).symm
  rw [hfn] at hsum
  refine hsum.congr_deriv ?_
  rw [hlin]

open scoped Matrix.Norms.L2Operator in
private lemma hasDerivAt_entropy2_pure_curve {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (Φ : QuantumChannel n k) {ψ₀ : PureStateSphere n}
    (hpos : (CStarMatrix.ofMatrix.symm (Φ ψ₀.toDensityMatrix)).PosDef)
    {ψCurve : ℝ → EuclideanSpace ℂ n} {dψ : EuclideanSpace ℂ n}
    (hψ0 : ψCurve 0 = ψ₀.1) (hψDeriv : HasDerivAt ψCurve dψ 0) :
    HasDerivAt
      (fun t : ℝ ↦ entropy2 (Φ (CStarMatrix.pureState (WithLp.ofLp (ψCurve t)))))
      (-2 *
        RCLike.re
          ⟪dψ,
            applyHeisenbergDual Φ
              (((Real.log 2)⁻¹ : ℝ) •
                (cfc Real.log (CStarMatrix.ofMatrix.symm (Φ ψ₀.toDensityMatrix)) + 1))
              ψ₀.1⟫_ℂ) 0 := by
  let A : ℝ → selfAdjoint (Matrix k k ℂ) := fun t ↦
    toSelfAdjoint (CStarMatrix.ofMatrix.symm (Φ (CStarMatrix.pureState (WithLp.ofLp (ψCurve t)))))
      (isHermitian_pureOutput Φ (ψCurve t))
  let dM : Matrix k k ℂ :=
    CStarMatrix.ofMatrix.symm (Φ (ketBra dψ ψ₀.1 + ketBra ψ₀.1 dψ))
  have hcurve := hasDerivAt_pureOutput_curve Φ hψ0 hψDeriv
  have hdM_herm : dM.IsHermitian :=
    isHermitian_of_entrywise_deriv (fun t ↦ isHermitian_pureOutput Φ (ψCurve t))
      fun p q ↦ hasDerivAt_pi.mp (hasDerivAt_pi.mp hcurve p) q
  let H : selfAdjoint (Matrix k k ℂ) := toSelfAdjoint dM hdM_herm
  have hA0_eq : (A 0 : Matrix k k ℂ) = CStarMatrix.ofMatrix.symm (Φ ψ₀.toDensityMatrix) := by
    simp [A, hψ0, PureStateSphere.toDensityMatrix_def]
  have hA0_pos : (A 0 : Matrix k k ℂ).PosDef := hA0_eq ▸ hpos
  have hf := ((hasFDerivAt_re_trace_mul_log hA0_pos).comp_hasDerivAt 0
    ((hasDerivAt_selfAdjoint_iff (H := H)).mpr hcurve)).neg.div_const (Real.log 2)
  have hfn :
      (fun t : ℝ ↦
        -RCLike.re (((A t : Matrix k k ℂ) * cfc Real.log (A t : Matrix k k ℂ)).trace) /
          Real.log 2) =
      fun t : ℝ ↦ entropy2 (Φ (CStarMatrix.pureState (WithLp.ofLp (ψCurve t)))) := by
    funext t
    rw [entropy2_def,
      (isHermitian_pureOutput Φ (ψCurve t)).vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log]
    rfl
  dsimp only [Function.comp_apply, Pi.neg_apply] at hf
  rw [hfn] at hf
  refine hf.congr_deriv ?_
  rw [re_traceSpectralGradCLM_mul_log_apply hA0_pos H]
  simp only [H, coe_toSelfAdjoint, hA0_eq, dM]
  set X : Matrix k k ℂ := cfc Real.log (CStarMatrix.ofMatrix.symm (Φ ψ₀.toDensityMatrix)) + 1
  have hX_herm : X.IsHermitian :=
    IsHermitian.add (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log _)) isHermitian_one
  rw [re_trace_mul_channel_symmKetBra Φ hX_herm dψ ψ₀.1,
    applyHeisenbergDual_smul_real, re_inner_real_smul_right]
  ring

open scoped Matrix.Norms.L2Operator in
/-- Directional derivative of `holevoCostF1` along any smooth curve `(pCurve, ψCurve)` passing
through `m : HolevoManifold n N` at `t = 0` with tangent velocity `ξ : HolevoTangent m`
(`Eq:f1_deri` and `arxiv_v1.tex`, line 218). -/
theorem hasDerivAt_holevoCostF1_curve {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {N : ℕ} (Φ : QuantumChannel n k) (m : HolevoManifold n N)
    (hpos : ∀ i, (CStarMatrix.ofMatrix.symm (Φ (m.2 i).toDensityMatrix)).PosDef)
    (ξ : HolevoTangent m)
    {pCurve : ℝ → Fin N → ℝ} {ψCurve : ℝ → Fin N → EuclideanSpace ℂ n}
    (hp0 : pCurve 0 = m.1.1) (hpDeriv : ∀ i, HasDerivAt (fun t ↦ pCurve t i) (ξ.1.1 i) 0)
    (hψ0 : ψCurve 0 = fun i ↦ (m.2 i).1)
    (hψDeriv : ∀ i, HasDerivAt (fun t ↦ ψCurve t i) (ξ.2 i).1 0) :
    let σ : Matrix k k ℂ :=
      CStarMatrix.ofMatrix.symm (Φ (∑ j, m.1.1 j • (m.2 j).toDensityMatrix))
    HasDerivAt (fun t : ℝ ↦ holevoCostF1 Φ (pCurve t) (ψCurve t))
      (∑ i, ξ.1.1 i *
          (RCLike.re
            ((CStarMatrix.ofMatrix.symm (Φ (m.2 i).toDensityMatrix) * cfc Real.log σ).trace) /
              Real.log 2 + (Real.log 2)⁻¹) +
        ∑ i, RCLike.re
          ⟪(ξ.2 i).1,
            (2 * m.1.1 i) •
              applyHeisenbergDual Φ (((Real.log 2)⁻¹ : ℝ) • (cfc Real.log σ + 1)) (m.2 i).1⟫_ℂ)
      0 := by
  intro σ
  let A : ℝ → selfAdjoint (Matrix k k ℂ) := fun t ↦
    toSelfAdjoint
      (CStarMatrix.ofMatrix.symm
        (Φ (∑ j, pCurve t j • CStarMatrix.pureState (WithLp.ofLp (ψCurve t j)))))
      (isHermitian_avgOutput Φ (pCurve t) (ψCurve t))
  let dM : Matrix k k ℂ :=
    ∑ i, (ξ.1.1 i • CStarMatrix.ofMatrix.symm (Φ (m.2 i).toDensityMatrix) +
      m.1.1 i • CStarMatrix.ofMatrix.symm
        (Φ (ketBra (ξ.2 i).1 (m.2 i).1 + ketBra (m.2 i).1 (ξ.2 i).1)))
  have hterm (i : Fin N) :
      HasDerivAt
        (fun t : ℝ ↦
          pCurve t i •
            CStarMatrix.ofMatrix.symm (Φ (CStarMatrix.pureState (WithLp.ofLp (ψCurve t i)))))
        (ξ.1.1 i • CStarMatrix.ofMatrix.symm (Φ (m.2 i).toDensityMatrix) +
          m.1.1 i • CStarMatrix.ofMatrix.symm
            (Φ (ketBra (ξ.2 i).1 (m.2 i).1 + ketBra (m.2 i).1 (ξ.2 i).1))) 0 := by
    have hm := (hpDeriv i).smul (hasDerivAt_pureOutput_curve Φ (congrFun hψ0 i) (hψDeriv i))
    rw [congrFun hp0 i, congrFun hψ0 i] at hm
    simp only [PureStateSphere.toDensityMatrix_def]
    exact hm.congr_deriv (add_comm _ _)
  have hcurve_mat : HasDerivAt (fun t : ℝ ↦ (A t : Matrix k k ℂ)) dM 0 := by
    have hsum := HasDerivAt.sum (u := Finset.univ) fun i _ ↦ hterm i
    have hfn :
        (∑ i ∈ Finset.univ, fun t : ℝ ↦
          pCurve t i •
            CStarMatrix.ofMatrix.symm (Φ (CStarMatrix.pureState (WithLp.ofLp (ψCurve t i))))) =
        fun t : ℝ ↦ (A t : Matrix k k ℂ) := by
      funext t; simp only [Finset.sum_apply, A, coe_toSelfAdjoint, cstar_symm_sum_real_smul_map]
    rwa [hfn] at hsum
  have hdM_herm : dM.IsHermitian :=
    isHermitian_of_entrywise_deriv (fun t ↦ isHermitian_avgOutput Φ (pCurve t) (ψCurve t))
      fun p q ↦ hasDerivAt_pi.mp (hasDerivAt_pi.mp hcurve_mat p) q
  let H : selfAdjoint (Matrix k k ℂ) := toSelfAdjoint dM hdM_herm
  have hA0_eq : (A 0 : Matrix k k ℂ) = σ := by
    simp [A, σ, hp0, hψ0, PureStateSphere.toDensityMatrix_def]
  have hA0_pos : (A 0 : Matrix k k ℂ).PosDef := hA0_eq ▸ posDef_avgOutput Φ m hpos
  have hf := ((hasFDerivAt_re_trace_mul_log hA0_pos).comp_hasDerivAt 0
    ((hasDerivAt_selfAdjoint_iff (H := H)).mpr hcurve_mat)).div_const (Real.log 2)
  have hfn :
      (fun t : ℝ ↦
        RCLike.re (((A t : Matrix k k ℂ) * cfc Real.log (A t : Matrix k k ℂ)).trace) /
          Real.log 2) =
      fun t : ℝ ↦ holevoCostF1 Φ (pCurve t) (ψCurve t) := by
    funext t
    rw [holevoCostF1, entropy2_def,
      (isHermitian_avgOutput Φ (pCurve t) (ψCurve t)).vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log,
      neg_div, neg_neg]
    rfl
  dsimp only [Function.comp_apply] at hf
  rw [hfn] at hf
  refine hf.congr_deriv ?_
  rw [re_traceSpectralGradCLM_mul_log_apply hA0_pos H]
  simp only [H, coe_toSelfAdjoint, hA0_eq, dM]
  set X : Matrix k k ℂ := cfc Real.log σ + 1
  have hX_herm : X.IsHermitian :=
    IsHermitian.add (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log _)) isHermitian_one
  rw [Matrix.mul_sum, Matrix.trace_sum, map_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul, map_add, RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul,
    RCLike.re_ofReal_mul, RCLike.re_ofReal_mul, add_div]
  congr 1
  · set σ_i : Matrix k k ℂ := CStarMatrix.ofMatrix.symm (Φ (m.2 i).toDensityMatrix)
    have htr1 :
        RCLike.re ((X * σ_i).trace) = RCLike.re ((σ_i * cfc Real.log σ).trace) + 1 := by
      have h1 : (X * σ_i).trace = (σ_i * cfc Real.log σ).trace + σ_i.trace := by
        simp only [X, add_mul, one_mul, Matrix.trace_add, Matrix.trace_mul_comm (cfc Real.log σ)]
      have hdm : σ_i.trace = 1 :=
        (Φ.map_isDensityMatrix (m.2 i).isDensityMatrix_toDensityMatrix).trace_eq_one
      rw [h1, hdm, map_add, RCLike.one_re]
    rw [htr1, div_eq_mul_inv]
    ring
  · rw [re_trace_mul_channel_symmKetBra Φ hX_herm (ξ.2 i).1 (m.2 i).1,
      applyHeisenbergDual_smul_real, re_inner_real_smul_right, re_inner_real_smul_right]
    ring

/-- Directional derivative of `holevoCostF2` along any smooth curve `(pCurve, ψCurve)` passing
through `m : HolevoManifold n N` at `t = 0` with tangent velocity `ξ : HolevoTangent m`
(`Eq:f2_deri` and `arxiv_v1.tex`, line 221). -/
theorem hasDerivAt_holevoCostF2_curve {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {N : ℕ} (Φ : QuantumChannel n k) (m : HolevoManifold n N)
    (hpos : ∀ i, (CStarMatrix.ofMatrix.symm (Φ (m.2 i).toDensityMatrix)).PosDef)
    (ξ : HolevoTangent m)
    {pCurve : ℝ → Fin N → ℝ} {ψCurve : ℝ → Fin N → EuclideanSpace ℂ n}
    (hp0 : pCurve 0 = m.1.1) (hpDeriv : ∀ i, HasDerivAt (fun t ↦ pCurve t i) (ξ.1.1 i) 0)
    (hψ0 : ψCurve 0 = fun i ↦ (m.2 i).1)
    (hψDeriv : ∀ i, HasDerivAt (fun t ↦ ψCurve t i) (ξ.2 i).1 0) :
    HasDerivAt (fun t : ℝ ↦ holevoCostF2 Φ (pCurve t) (ψCurve t))
      (∑ i, ξ.1.1 i *
          (RCLike.re
            ((CStarMatrix.ofMatrix.symm (Φ (m.2 i).toDensityMatrix) *
              cfc Real.log (CStarMatrix.ofMatrix.symm (Φ (m.2 i).toDensityMatrix))).trace) /
              Real.log 2) +
        ∑ i, RCLike.re
          ⟪(ξ.2 i).1,
            (2 * m.1.1 i) •
              applyHeisenbergDual Φ
                (((Real.log 2)⁻¹ : ℝ) •
                  (cfc Real.log (CStarMatrix.ofMatrix.symm (Φ (m.2 i).toDensityMatrix)) + 1))
                (m.2 i).1⟫_ℂ)
      0 := by
  have hterm (i : Fin N) :
      HasDerivAt
        (fun t : ℝ ↦
          pCurve t i * entropy2 (Φ (CStarMatrix.pureState (WithLp.ofLp (ψCurve t i)))))
        (ξ.1.1 i *
            (-RCLike.re
              ((CStarMatrix.ofMatrix.symm (Φ (m.2 i).toDensityMatrix) *
                cfc Real.log (CStarMatrix.ofMatrix.symm (Φ (m.2 i).toDensityMatrix))).trace) /
                Real.log 2) -
          RCLike.re
            ⟪(ξ.2 i).1,
              (2 * m.1.1 i) •
                applyHeisenbergDual Φ
                  (((Real.log 2)⁻¹ : ℝ) •
                    (cfc Real.log (CStarMatrix.ofMatrix.symm (Φ (m.2 i).toDensityMatrix)) + 1))
                  (m.2 i).1⟫_ℂ)
        0 := by
    have hm := (hpDeriv i).mul
      (hasDerivAt_entropy2_pure_curve Φ (hpos i) (congrFun hψ0 i) (hψDeriv i))
    rw [congrFun hp0 i, congrFun hψ0 i] at hm
    refine hm.congr_deriv ?_
    have hent :
        entropy2 (Φ (CStarMatrix.pureState (WithLp.ofLp (m.2 i).1))) =
          -RCLike.re
            ((CStarMatrix.ofMatrix.symm (Φ (m.2 i).toDensityMatrix) *
              cfc Real.log (CStarMatrix.ofMatrix.symm (Φ (m.2 i).toDensityMatrix))).trace) /
              Real.log 2 := by
      rw [entropy2_def, PureStateSphere.toDensityMatrix_def,
        (isHermitian_pureOutput Φ (m.2 i).1).vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log]
    rw [hent, re_inner_real_smul_right]; ring
  have hsum := (HasDerivAt.sum (u := Finset.univ) fun i _ ↦ hterm i).neg
  have hfn :
      (-∑ i ∈ Finset.univ, fun t : ℝ ↦
        pCurve t i * entropy2 (Φ (CStarMatrix.pureState (WithLp.ofLp (ψCurve t i))))) =
      fun t : ℝ ↦ holevoCostF2 Φ (pCurve t) (ψCurve t) := by
    funext t; simp [holevoCostF2]
  rw [hfn] at hsum
  refine hsum.congr_deriv ?_
  rw [Finset.sum_sub_distrib, neg_sub, sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Full directional derivative of `holevoCostAmbient` along smooth curves on `HolevoManifold`**:
along any smooth curve `(pCurve, ψCurve)` passing through `m : HolevoManifold n N` at `t = 0`
with velocity `ξ : HolevoTangent m`, when each output state `Φ (m.2 i).toDensityMatrix` is
positive definite,
$$\left.\frac{d}{dt}\right|_{t=0} \bar{f}_{\mathcal{N}}(p(t), \psi(t)) =
\sum_i \dot{p}_i \bigl[\partial_{p_i}\bar{f}_{\mathcal{N}}(m)\bigr] +
\sum_i \mathrm{Re}\,\langle \dot{\psi}_i, \partial_{\psi_i}\bar{f}_{\mathcal{N}}(m)\rangle.$$ -/
theorem hasDerivAt_holevoCostAmbient_curve {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {N : ℕ} (Φ : QuantumChannel n k) (m : HolevoManifold n N)
    (hpos : ∀ i, (CStarMatrix.ofMatrix.symm (Φ (m.2 i).toDensityMatrix)).PosDef)
    (ξ : HolevoTangent m)
    {pCurve : ℝ → Fin N → ℝ} {ψCurve : ℝ → Fin N → EuclideanSpace ℂ n}
    (hp0 : pCurve 0 = m.1.1) (hpDeriv : ∀ i, HasDerivAt (fun t ↦ pCurve t i) (ξ.1.1 i) 0)
    (hψ0 : ψCurve 0 = fun i ↦ (m.2 i).1)
    (hψDeriv : ∀ i, HasDerivAt (fun t ↦ ψCurve t i) (ξ.2 i).1 0) :
    HasDerivAt (fun t : ℝ ↦ holevoCostAmbient Φ (pCurve t) (ψCurve t))
      (∑ i, ξ.1.1 i * holevoEucGradP Φ m.1.1 (fun j ↦ (m.2 j).1) i +
        ∑ i, RCLike.re ⟪(ξ.2 i).1, holevoEucGradPsi Φ m.1.1 (fun j ↦ (m.2 j).1) i⟫_ℂ) 0 := by
  have hsub := (hasDerivAt_holevoCostF1_curve Φ m hpos ξ hp0 hpDeriv hψ0 hψDeriv).sub
    (hasDerivAt_holevoCostF2_curve Φ m hpos ξ hp0 hpDeriv hψ0 hψDeriv)
  have hfn :
      ((fun t : ℝ ↦ holevoCostF1 Φ (pCurve t) (ψCurve t)) -
        fun t : ℝ ↦ holevoCostF2 Φ (pCurve t) (ψCurve t)) =
      fun t : ℝ ↦ holevoCostAmbient Φ (pCurve t) (ψCurve t) := by
    funext t; exact (holevoCostAmbient_eq_f1_sub_f2 Φ (pCurve t) (ψCurve t)).symm
  rw [hfn] at hsub
  refine hsub.congr_deriv ?_
  set σ : Matrix k k ℂ :=
    CStarMatrix.ofMatrix.symm (Φ (∑ j, m.1.1 j • (m.2 j).toDensityMatrix))
  have hσ_eq :
      σ =
        CStarMatrix.ofMatrix.symm
          (∑ j, m.1.1 j • Φ (CStarMatrix.pureState (WithLp.ofLp (m.2 j).1))) := by
    simp only [σ, PureStateSphere.toDensityMatrix_def, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    set σ_i : Matrix k k ℂ := CStarMatrix.ofMatrix.symm (Φ (m.2 i).toDensityMatrix)
    have hpi :
        holevoEucGradP Φ m.1.1 (fun j ↦ (m.2 j).1) i =
          (Real.log 2)⁻¹ - RCLike.re ((σ_i * (cfc Real.log σ_i - cfc Real.log σ)).trace) /
            Real.log 2 := by
      simp only [holevoEucGradP, relEntropy2Real_def, ← hσ_eq, σ_i,
        PureStateSphere.toDensityMatrix_def]
    rw [hpi, Matrix.mul_sub, Matrix.trace_sub, map_sub]
    ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    set σ_i : Matrix k k ℂ := CStarMatrix.ofMatrix.symm (Φ (m.2 i).toDensityMatrix)
    have hpsii :
        holevoEucGradPsi Φ m.1.1 (fun j ↦ (m.2 j).1) i =
          (2 * m.1.1 i) •
            applyHeisenbergDual Φ (((Real.log 2)⁻¹ : ℝ) • (cfc Real.log σ - cfc Real.log σ_i))
              (m.2 i).1 := by
      simp only [holevoEucGradPsi, log2Diff, ← hσ_eq, σ_i,
        PureStateSphere.toDensityMatrix_def]
    rw [hpsii, ← map_sub, ← inner_sub_right]
    congr 2
    refine PiLp.ext fun a ↦ ?_
    simp only [applyHeisenbergDual, applyMatrix_apply, PiLp.smul_apply, PiLp.sub_apply,
      RCLike.real_smul_eq_coe_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hdual_diff :
        Φ.toCP.dual
            (CStarMatrix.ofMatrix (((Real.log 2)⁻¹ : ℝ) • (cfc Real.log σ - cfc Real.log σ_i))) =
          Φ.toCP.dual (CStarMatrix.ofMatrix (((Real.log 2)⁻¹ : ℝ) • (cfc Real.log σ + 1))) -
            Φ.toCP.dual
              (CStarMatrix.ofMatrix (((Real.log 2)⁻¹ : ℝ) • (cfc Real.log σ_i + 1))) := by
      rw [← map_sub]
      congr 1
      ext p q
      simp [CStarMatrix.ofMatrix_apply, CStarMatrix.sub_apply, RCLike.real_smul_eq_coe_mul]
      ring
    rw [hdual_diff]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.sub_apply]
    ring

/-- First-order directional derivative along the manifold retraction `t ↦ holevoRetract m (t • ξ)`
equals `holevoInner ξ (holevoRGrad m (holevoEucGradP ...) (holevoEucGradPsi ...))`. -/
theorem hasDerivAt_holevoCostAmbient_retract {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] {N : ℕ} (Φ : QuantumChannel n k) (m : HolevoManifold n N)
    (hpos : ∀ i, (CStarMatrix.ofMatrix.symm (Φ (m.2 i).toDensityMatrix)).PosDef)
    (ξ : HolevoTangent m) :
    HasDerivAt
      (fun t : ℝ ↦
        holevoCostAmbient Φ (holevoRetract m (t • ξ)).1.1
          (fun i ↦ (holevoRetract m (t • ξ)).2 i |>.1))
      (holevoInner ξ
        (holevoRGrad m (holevoEucGradP Φ m.1.1 (fun j ↦ (m.2 j).1))
          (holevoEucGradPsi Φ m.1.1 (fun j ↦ (m.2 j).1))))
      0 := by
  have hcurve := hasDerivAt_holevoCostAmbient_curve Φ m hpos ξ
    (pCurve := fun t ↦ (holevoRetract m (t • ξ)).1.1)
    (ψCurve := fun t i ↦ (holevoRetract m (t • ξ)).2 i |>.1)
    (by simp)
    (fun i ↦ hasDerivAt_holevoRetract_fst m ξ i)
    (by ext i; simp)
    (fun i ↦ hasDerivAt_holevoRetract_snd m ξ i)
  rwa [← holevoInner_holevoRGrad m (holevoEucGradP Φ m.1.1 (fun j ↦ (m.2 j).1))
    (holevoEucGradPsi Φ m.1.1 (fun j ↦ (m.2 j).1)) ξ] at hcurve

end HolevoAmbientCalculus

end Papers.arxiv_2501_11576
