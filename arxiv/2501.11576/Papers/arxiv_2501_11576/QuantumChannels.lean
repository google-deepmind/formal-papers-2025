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

public import PaperLib.InformationTheory.QuantumChannel.Tensor
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Subadditive

import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.Analysis.Matrix.Kronecker

/-!
# Base-2 Quantum Entropies, Holevo Capacity, and Classical Capacity

Base-2 quantum information-theoretic functionals, tensor-product additivity, Holevo capacity,
and regularized classical capacity for finite-dimensional quantum channels on `CStarMatrix`:

1. **Base-2 von Neumann, binary, and relative entropies**: `entropy2`, `binEntropy2`,
   `relEntropy2`, and `relEntropy2Real`, together with nonnegativity, upper bounds, concavity,
   pure-state vanishing, Klein's inequality, and Donald's identity.
2. **Kronecker product additivity**: `entropy2_kronecker` and `relEntropy2Real_kronecker` for
   tensor products of density matrices.
3. **Holevo capacity and classical capacity**: `holevoChiEnsemble`, `holevoChi`, superadditivity
   `holevoChi_add_le_kronecker`, iterated Kronecker powers `channelKronPow`, and the regularized
   classical capacity `classicalCapacity` via Fekete's subadditive lemma
   (`tendsto_classicalCapacity` and `holevoChi_le_classicalCapacity`).

## Main declarations

- `Papers.arxiv_2501_11576.entropy2`, `Papers.arxiv_2501_11576.entropy2_nonneg`,
  `Papers.arxiv_2501_11576.entropy2_le_logb_card`,
  `Papers.arxiv_2501_11576.sum_mul_entropy2_le`,
  `Papers.arxiv_2501_11576.entropy2_pureState`.
- `Papers.arxiv_2501_11576.binEntropy2`, `Papers.arxiv_2501_11576.binEntropy2_nonneg`,
  `Papers.arxiv_2501_11576.binEntropy2_le_one`,
  `Papers.arxiv_2501_11576.concaveOn_binEntropy2`.
- `Papers.arxiv_2501_11576.relEntropy2`, `Papers.arxiv_2501_11576.relEntropy2Real`,
  `Papers.arxiv_2501_11576.relEntropy2Real_nonneg`,
  `Papers.arxiv_2501_11576.donald_identity`.
- `Papers.arxiv_2501_11576.entropy2_kronecker`,
  `Papers.arxiv_2501_11576.relEntropy2Real_kronecker`.
- `Papers.arxiv_2501_11576.holevoChiEnsemble`, `Papers.arxiv_2501_11576.holevoChi`,
  `Papers.arxiv_2501_11576.holevoChi_add_le_kronecker`,
  `Papers.arxiv_2501_11576.channelKronPow`, `Papers.arxiv_2501_11576.classicalCapacity`,
  `Papers.arxiv_2501_11576.tendsto_classicalCapacity`,
  `Papers.arxiv_2501_11576.holevoChi_le_classicalCapacity`.

## Source correspondence

`arxiv_v1.tex` (`arXiv:2501.11576v1`), Sections I–II:
- Eq. (2) (lines 63–65): `holevoChiEnsemble`, `holevoChi`.
- Eq. (1) (lines 59–61): `channelKronPow`, `classicalCapacity`,
  `tendsto_classicalCapacity`, `holevoChi_le_classicalCapacity`.
- Section II definitions: `entropy2`, `binEntropy2`, `relEntropy2`, `relEntropy2Real`.

-/

public section

noncomputable section

namespace Papers.arxiv_2501_11576

open Filter Matrix QuantumInformation Topology
open scoped CStarAlgebra ComplexOrder Kronecker MatrixOrder

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma isDensityMatrix_sum_smul {ι n : Type*} [Fintype ι] [Fintype n]
    {p : ι → ℝ} {ρ : ι → CStarMatrix n n ℂ}
    (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) (hρ : ∀ i, CStarMatrix.IsDensityMatrix (ρ i)) :
    CStarMatrix.IsDensityMatrix (∑ i, p i • ρ i) := by
  rw [CStarMatrix.isDensityMatrix_iff]
  refine ⟨Finset.sum_nonneg fun i _ ↦ CStarMatrix.nonneg_iff_posSemidef.mpr
    ((hρ i).posSemidef.smul (hp i)), ?_⟩
  rw [CStarMatrix.trace_sum]
  simp only [CStarMatrix.trace_smul, fun i ↦ (hρ i).trace_eq_one, Complex.real_smul, mul_one,
    ← Complex.ofReal_sum, hp₁, Complex.ofReal_one]

/-! ### Base-2 von Neumann entropy and binary entropy -/

section Entropy2

/-- Base-2 von Neumann entropy $H(\rho) = -\mathrm{Tr}(\rho \log_2 \rho) = S(\rho) / \ln 2$
of a matrix `ρ : CStarMatrix n n ℂ`. -/
def entropy2 {n : Type*} [Fintype n] [DecidableEq n] (ρ : CStarMatrix n n ℂ) : ℝ :=
  (CStarMatrix.ofMatrix.symm ρ).vonNeumannEntropy / Real.log 2

/-- Definitional unfolding of `entropy2`. -/
theorem entropy2_def {n : Type*} [Fintype n] [DecidableEq n] (ρ : CStarMatrix n n ℂ) :
    entropy2 ρ = (CStarMatrix.ofMatrix.symm ρ).vonNeumannEntropy / Real.log 2 := by rfl

/-- Evaluation of `entropy2` on `CStarMatrix.ofMatrix M`. -/
@[simp, grind =] theorem entropy2_ofMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) :
    entropy2 (CStarMatrix.ofMatrix M) = M.vonNeumannEntropy / Real.log 2 := by rfl

/-- The base-2 von Neumann entropy of `0` is `0`. -/
@[simp] theorem entropy2_zero {n : Type*} [Fintype n] [DecidableEq n] :
    entropy2 (0 : CStarMatrix n n ℂ) = 0 := by
  change (0 : Matrix n n ℂ).vonNeumannEntropy / Real.log 2 = 0
  rw [Matrix.vonNeumannEntropy_zero, zero_div]

/-- The base-2 von Neumann entropy of the identity matrix `1` is `0`. -/
@[simp] theorem entropy2_one {n : Type*} [Fintype n] [DecidableEq n] :
    entropy2 (1 : CStarMatrix n n ℂ) = 0 := by
  change (1 : Matrix n n ℂ).vonNeumannEntropy / Real.log 2 = 0
  rw [Matrix.vonNeumannEntropy_one, zero_div]

/-- The base-2 von Neumann entropy of a density matrix is nonnegative. -/
theorem entropy2_nonneg {n : Type*} [Fintype n] [DecidableEq n] {ρ : CStarMatrix n n ℂ}
    (hρ : CStarMatrix.IsDensityMatrix ρ) : 0 ≤ entropy2 ρ :=
  div_nonneg (Matrix.IsDensityMatrix.vonNeumannEntropy_nonneg hρ) log_two_pos.le

/-- The base-2 von Neumann entropy of a density matrix is bounded above by
$\log_2(\mathrm{card}\, n)$. -/
theorem entropy2_le_logb_card {n : Type*} [Fintype n] [DecidableEq n] {ρ : CStarMatrix n n ℂ}
    (hρ : CStarMatrix.IsDensityMatrix ρ) :
    entropy2 ρ ≤ Real.logb 2 (Fintype.card n) := by
  rw [entropy2_def, Real.logb]
  exact div_le_div_of_nonneg_right
    (Matrix.IsDensityMatrix.vonNeumannEntropy_le_log_card hρ) log_two_pos.le

/-- Concavity of base-2 von Neumann entropy over finite convex combinations of density
matrices. -/
theorem sum_mul_entropy2_le {ι n : Type*} [Fintype n] [DecidableEq n] (s : Finset ι)
    {p : ι → ℝ} {ρ : ι → CStarMatrix n n ℂ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp₁ : ∑ i ∈ s, p i = 1)
    (hρ : ∀ i ∈ s, CStarMatrix.IsDensityMatrix (ρ i)) :
    ∑ i ∈ s, p i * entropy2 (ρ i) ≤ entropy2 (∑ i ∈ s, p i • ρ i) := by
  simp only [entropy2_def, mul_div_assoc', ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ log_two_pos.le
  have hsum : CStarMatrix.ofMatrix.symm (∑ i ∈ s, p i • ρ i) =
      ∑ i ∈ s, p i • CStarMatrix.ofMatrix.symm (ρ i) := by
    ext i j
    simp [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.sum_apply, CStarMatrix.smul_apply,
      Complex.real_smul, Matrix.sum_apply, Matrix.smul_apply]
  rw [hsum]
  exact Matrix.sum_mul_vonNeumannEntropy_le s hp hp₁ fun i hi ↦ (hρ i hi).posSemidef

/-- Every normalized pure state $|v\rangle\langle v|$ has zero base-2 von Neumann entropy. -/
theorem entropy2_pureState {n : Type*} [Fintype n] [DecidableEq n] {v : n → ℂ}
    (hv : ∑ i, v i * star (v i) = 1) :
    entropy2 (CStarMatrix.pureState v) = 0 := by
  let P : Matrix n n ℂ := CStarMatrix.ofMatrix.symm (CStarMatrix.pureState v)
  have hP_herm : P.IsHermitian := (CStarMatrix.isDensityMatrix_pureState hv).isHermitian
  have hP_idem : P * P = P := by
    ext i j
    simp only [P, Matrix.mul_apply, CStarMatrix.ofMatrix_symm_apply, CStarMatrix.pureState_apply]
    calc ∑ k : n, v i * star (v k) * (v k * star (v j))
        = v i * (∑ k : n, v k * star (v k)) * star (v j) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = v i * 1 * star (v j) := by rw [hv]
      _ = v i * star (v j) := by ring
  have heig (i : n) : hP_herm.eigenvalues i = 0 ∨ hP_herm.eigenvalues i = 1 := by
    let u : n → ℂ := ⇑(hP_herm.eigenvectorBasis i)
    have hu_eq : P *ᵥ u = hP_herm.eigenvalues i • u := hP_herm.mulVec_eigenvectorBasis i
    have hu2 : P *ᵥ (P *ᵥ u) = P *ᵥ u := by rw [Matrix.mulVec_mulVec, hP_idem]
    rw [hu_eq, Matrix.mulVec_smul, hu_eq, smul_smul] at hu2
    have hu_ne : u ≠ 0 := by
      intro h0
      apply hP_herm.eigenvectorBasis.orthonormal.ne_zero i
      ext j
      exact congrFun h0 j
    have hlam : hP_herm.eigenvalues i * hP_herm.eigenvalues i = hP_herm.eigenvalues i :=
      smul_left_injective ℝ hu_ne hu2
    have hfac : hP_herm.eigenvalues i * (hP_herm.eigenvalues i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rw [entropy2_def]
  change P.vonNeumannEntropy / Real.log 2 = 0
  rw [hP_herm.vonNeumannEntropy_eq_sum_negMulLog]
  have hzero : ∑ i, Real.negMulLog (hP_herm.eigenvalues i) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases heig i with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [hzero, zero_div]

end Entropy2

section BinaryEntropy2

/-- Base-2 binary Shannon entropy $h_2(p) = -p \log_2 p - (1 - p) \log_2 (1 - p)$. -/
def binEntropy2 (p : ℝ) : ℝ :=
  (Real.negMulLog p + Real.negMulLog (1 - p)) / Real.log 2

/-- Definitional unfolding of `binEntropy2`. -/
theorem binEntropy2_def (p : ℝ) :
    binEntropy2 p = (Real.negMulLog p + Real.negMulLog (1 - p)) / Real.log 2 := by rfl

/-- Symmetry $h_2(1 - p) = h_2(p)$ of the base-2 binary entropy. -/
theorem binEntropy2_symm (p : ℝ) : binEntropy2 (1 - p) = binEntropy2 p := by
  simp [binEntropy2_def, add_comm]

/-- $h_2(0) = 0$. -/
@[simp] theorem binEntropy2_zero : binEntropy2 0 = 0 := by
  simp [binEntropy2_def]

/-- $h_2(1) = 0$. -/
@[simp] theorem binEntropy2_one : binEntropy2 1 = 0 := by
  simp [binEntropy2_def]

/-- $h_2(1/2) = 1$. -/
theorem binEntropy2_half : binEntropy2 (1 / 2) = 1 := by
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hlog : Real.negMulLog (1 / 2) = (1 / 2) * Real.log 2 := by
    rw [Real.negMulLog, one_div, Real.log_inv]
    ring
  rw [binEntropy2_def, h1, hlog]
  have hne : Real.log 2 ≠ 0 := log_two_pos.ne'
  field_simp [hne]
  ring

/-- Nonnegativity $0 \le h_2(p)$ for $p \in [0, 1]$. -/
theorem binEntropy2_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ binEntropy2 p :=
  div_nonneg
    (add_nonneg (Real.negMulLog_nonneg hp0 hp1)
      (Real.negMulLog_nonneg (sub_nonneg.mpr hp1) (sub_le_self 1 hp0)))
    log_two_pos.le

/-- Concavity of the base-2 binary entropy $h_2$ on $[0, 1]$. -/
theorem concaveOn_binEntropy2 : ConcaveOn ℝ (Set.Icc 0 1) binEntropy2 := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 := Real.concaveOn_negMulLog.2 hx.1 hy.1 ha hb hab
  have hx' : 1 - x ∈ Set.Ici (0 : ℝ) := sub_nonneg.mpr hx.2
  have hy' : 1 - y ∈ Set.Ici (0 : ℝ) := sub_nonneg.mpr hy.2
  have h2 := Real.concaveOn_negMulLog.2 hx' hy' ha hb hab
  have hcomb : a • (1 - x) + b • (1 - y) = 1 - (a • x + b • y) := by
    simp only [smul_eq_mul]
    nlinarith
  rw [hcomb] at h2
  simp only [binEntropy2_def, smul_eq_mul, mul_div_assoc'] at h1 h2 ⊢
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ log_two_pos.le
  linarith

/-- Upper bound $h_2(p) \le 1$ for $p \in [0, 1]$. -/
theorem binEntropy2_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : binEntropy2 p ≤ 1 := by
  have hconc := concaveOn_binEntropy2.2 ⟨hp0, hp1⟩
    ⟨sub_nonneg.mpr hp1, sub_le_self 1 hp0⟩
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • (1 - p) = 1 / 2 := by
    simp only [smul_eq_mul]
    ring
  rw [hmid, binEntropy2_half, binEntropy2_symm] at hconc
  simp only [smul_eq_mul] at hconc
  linarith

end BinaryEntropy2

/-! ### Base-2 quantum relative entropy, Klein's inequality, and Donald's identity -/

section RelativeEntropy2

/-- Base-2 quantum relative entropy $D(\rho \Vert \sigma)$ in `EReal`, taking value `⊤` when
$\ker \sigma \not\subseteq \ker \rho$. -/
def relEntropy2 {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : CStarMatrix n n ℂ) : EReal :=
  (((Real.log 2)⁻¹ : ℝ) : EReal) *
    (CStarMatrix.ofMatrix.symm ρ).relativeEntropy (CStarMatrix.ofMatrix.symm σ)

/-- Definitional unfolding of `relEntropy2`. -/
theorem relEntropy2_def {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : CStarMatrix n n ℂ) :
    relEntropy2 ρ σ = (((Real.log 2)⁻¹ : ℝ) : EReal) *
      (CStarMatrix.ofMatrix.symm ρ).relativeEntropy (CStarMatrix.ofMatrix.symm σ) := by rfl

/-- The base-2 quantum relative entropy of a state with respect to itself vanishes. -/
@[simp] theorem relEntropy2_self {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : CStarMatrix n n ℂ) : relEntropy2 ρ ρ = 0 := by
  simp [relEntropy2_def]

/-- Klein's inequality in `EReal`: $0 \le D(\rho \Vert \sigma)$ for density matrices. -/
theorem relEntropy2_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : CStarMatrix n n ℂ}
    (hρ : CStarMatrix.IsDensityMatrix ρ) (hσ : CStarMatrix.IsDensityMatrix σ) :
    0 ≤ relEntropy2 ρ σ := by
  rw [relEntropy2_def]
  exact mul_nonneg (EReal.coe_nonneg.mpr (inv_nonneg.mpr log_two_pos.le))
    (Matrix.IsDensityMatrix.relativeEntropy_nonneg hρ hσ)

/-- Real-valued base-2 quantum relative entropy
$D(\rho \Vert \sigma) = \mathrm{Tr}(\rho(\log_2 \rho - \log_2 \sigma))$
for a full-rank reference state $\sigma$. -/
def relEntropy2Real {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : CStarMatrix n n ℂ) : ℝ :=
  RCLike.re ((CStarMatrix.ofMatrix.symm ρ) *
    (cfc Real.log (CStarMatrix.ofMatrix.symm ρ) -
      cfc Real.log (CStarMatrix.ofMatrix.symm σ))).trace / Real.log 2

/-- Definitional unfolding of `relEntropy2Real`. -/
theorem relEntropy2Real_def {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : CStarMatrix n n ℂ) :
    relEntropy2Real ρ σ =
      RCLike.re ((CStarMatrix.ofMatrix.symm ρ) *
        (cfc Real.log (CStarMatrix.ofMatrix.symm ρ) -
          cfc Real.log (CStarMatrix.ofMatrix.symm σ))).trace / Real.log 2 := by rfl

/-- When $\sigma$ is positive definite, `relEntropy2 ρ σ` agrees with `relEntropy2Real ρ σ`. -/
theorem relEntropy2_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : CStarMatrix n n ℂ} (hσ : (CStarMatrix.ofMatrix.symm σ).PosDef) :
    relEntropy2 ρ σ = (relEntropy2Real ρ σ : EReal) := by
  rw [relEntropy2_def, Matrix.relativeEntropy_of_posDef hσ, ← EReal.coe_mul, relEntropy2Real_def]
  congr 1
  ring

/-- Klein's inequality: $0 \le D(\rho \Vert \sigma)$ for density matrices $\rho, \sigma$ with
$\sigma$ positive definite. -/
theorem relEntropy2Real_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : CStarMatrix n n ℂ}
    (hρ : CStarMatrix.IsDensityMatrix ρ) (hσ : CStarMatrix.IsDensityMatrix σ)
    (hσ_pos : (CStarMatrix.ofMatrix.symm σ).PosDef) :
    0 ≤ relEntropy2Real ρ σ := by
  have h := relEntropy2_nonneg hρ hσ
  rwa [relEntropy2_of_posDef hσ_pos, EReal.coe_nonneg] at h

/-- Decomposition $D(\rho \Vert \sigma) = -H(\rho) - \mathrm{Tr}(\rho \log_2 \sigma)$ for
Hermitian $\rho$. -/
theorem relEntropy2Real_eq_neg_entropy2_sub {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : CStarMatrix n n ℂ} (hρ : (CStarMatrix.ofMatrix.symm ρ).IsHermitian) :
    relEntropy2Real ρ σ =
      -entropy2 ρ -
        RCLike.re ((CStarMatrix.ofMatrix.symm ρ) *
          cfc Real.log (CStarMatrix.ofMatrix.symm σ)).trace / Real.log 2 := by
  rw [relEntropy2Real_def, entropy2_def, hρ.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log,
    mul_sub, Matrix.trace_sub, map_sub]
  ring

/-- **Donald's identity**: for any finite ensemble $\{p_i, \sigma_i\}$ of density matrices whose
average $\bar\sigma = \sum_j p_j \sigma_j$ is positive definite,
$\sum_i p_i D(\sigma_i \Vert \bar\sigma) = H(\bar\sigma) - \sum_i p_i H(\sigma_i)$. -/
theorem donald_identity {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    {p : ι → ℝ} {σ : ι → CStarMatrix n n ℂ}
    (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1)
    (hσ : ∀ i, CStarMatrix.IsDensityMatrix (σ i))
    (_hpos : (CStarMatrix.ofMatrix.symm (∑ j, p j • σ j)).PosDef) :
    ∑ i, p i * relEntropy2Real (σ i) (∑ j, p j • σ j) =
      entropy2 (∑ j, p j • σ j) - ∑ i, p i * entropy2 (σ i) := by
  let σBar := ∑ j, p j • σ j
  have hσBar_herm : (CStarMatrix.ofMatrix.symm σBar).IsHermitian :=
    (isDensityMatrix_sum_smul hp hp₁ hσ).isHermitian
  have hterm (i : ι) :
      p i * relEntropy2Real (σ i) σBar =
        -(p i * entropy2 (σ i)) -
          p i * (RCLike.re ((CStarMatrix.ofMatrix.symm (σ i)) *
            cfc Real.log (CStarMatrix.ofMatrix.symm σBar)).trace / Real.log 2) := by
    rw [relEntropy2Real_eq_neg_entropy2_sub (hσ i).isHermitian]
    ring
  change ∑ i, p i * relEntropy2Real (σ i) σBar = entropy2 σBar - ∑ i, p i * entropy2 (σ i)
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have hlin :
      ∑ i, p i * (RCLike.re ((CStarMatrix.ofMatrix.symm (σ i)) *
        cfc Real.log (CStarMatrix.ofMatrix.symm σBar)).trace / Real.log 2) =
      -entropy2 σBar := by
    have hsum_mat :
        ∑ i, p i • CStarMatrix.ofMatrix.symm (σ i) = CStarMatrix.ofMatrix.symm σBar := by
      ext a b
      simp [σBar, CStarMatrix.ofMatrix_symm_apply, CStarMatrix.sum_apply, CStarMatrix.smul_apply,
        Complex.real_smul, Matrix.sum_apply, Matrix.smul_apply]
    simp_rw [mul_div_assoc', ← Finset.sum_div]
    have hre :
        ∑ i, p i * RCLike.re ((CStarMatrix.ofMatrix.symm (σ i)) *
          cfc Real.log (CStarMatrix.ofMatrix.symm σBar)).trace =
        RCLike.re ((CStarMatrix.ofMatrix.symm σBar) *
          cfc Real.log (CStarMatrix.ofMatrix.symm σBar)).trace := by
      rw [← hsum_mat, Finset.sum_mul, Matrix.trace_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul]
    rw [hre, entropy2_def, hσBar_herm.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log]
    ring
  rw [hlin]
  ring

end RelativeEntropy2

/-! ### Kronecker product additivity of entropy and relative entropy -/

section KroneckerAdditivity

private def regPosDef {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : Matrix n n ℂ :=
  cfc (fun x : ℝ ↦ if x = 0 then (1 : ℝ) else x) A

private lemma posDef_regPosDef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) : (regPosDef A).PosDef := by
  have hg : ∀ x ∈ spectrum ℝ A, (0 : ℝ) < if x = 0 then 1 else x := by
    intro x hx
    rw [hA.1.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    by_cases h0 : hA.1.eigenvalues i = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      exact lt_of_le_of_ne (hA.eigenvalues_nonneg i) (Ne.symm h0)
  exact isStrictlyPositive_iff_posDef.1
    ((cfc_isStrictlyPositive_iff _ A (A.finite_real_spectrum.continuousOn _)
      hA.1.isSelfAdjoint).2 hg)

private lemma posSemidef_regPosDef_sub {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) : (regPosDef A - A).PosSemidef := by
  have hsub : cfc (fun x : ℝ ↦ (if x = 0 then (1 : ℝ) else x) - x) A = regPosDef A - A := by
    rw [cfc_sub (fun x : ℝ ↦ if x = 0 then (1 : ℝ) else x) (fun x : ℝ ↦ x) A
      (A.finite_real_spectrum.continuousOn _) continuous_id.continuousOn,
      regPosDef, cfc_id' ℝ A]
  rw [← hsub]
  exact Matrix.nonneg_iff_posSemidef.mp <| cfc_nonneg fun x _ ↦ by
    by_cases h0 : x = 0 <;> simp [h0]

private lemma mul_cfc_log_regPosDef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    A * cfc Real.log (regPosDef A) = A * cfc Real.log A := by
  rw [regPosDef, ← cfc_comp' Real.log _ A
    ((A.finite_real_spectrum.image _).continuousOn _)
    (A.finite_real_spectrum.continuousOn _) hA.1.isSelfAdjoint,
    hA.1.mul_cfc, hA.1.mul_cfc]
  congr 1
  funext x
  by_cases h0 : x = 0 <;> simp [h0]

/-- Additivity of base-2 von Neumann entropy on Kronecker product states:
$H(\rho_1 \otimes \rho_2) = H(\rho_1) + H(\rho_2)$. -/
theorem entropy2_kronecker {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂]
    {ρ₁ : CStarMatrix n₁ n₁ ℂ} {ρ₂ : CStarMatrix n₂ n₂ ℂ}
    (hρ₁ : CStarMatrix.IsDensityMatrix ρ₁) (hρ₂ : CStarMatrix.IsDensityMatrix ρ₂) :
    entropy2 (CStarMatrix.ofMatrix
      (CStarMatrix.ofMatrix.symm ρ₁ ⊗ₖ CStarMatrix.ofMatrix.symm ρ₂)) =
      entropy2 ρ₁ + entropy2 ρ₂ := by
  let A : Matrix n₁ n₁ ℂ := CStarMatrix.ofMatrix.symm ρ₁
  let B : Matrix n₂ n₂ ℂ := CStarMatrix.ofMatrix.symm ρ₂
  have hA : A.IsDensityMatrix := hρ₁
  have hB : B.IsDensityMatrix := hρ₂
  have hAB_psd : (A ⊗ₖ B).PosSemidef := hA.posSemidef.kronecker hB.posSemidef
  have hAB_tr : (A ⊗ₖ B).trace = 1 := by
    rw [Matrix.trace_kronecker, hA.trace, hB.trace, mul_one]
  have h_upper : (A ⊗ₖ B).vonNeumannEntropy ≤ A.vonNeumannEntropy + B.vonNeumannEntropy := by
    have hsub := hAB_psd.vonNeumannEntropy_le_partialTraceRight_add_partialTraceLeft hAB_tr
    rw [Matrix.partialTraceRight_kronecker, Matrix.partialTraceLeft_kronecker,
      hA.trace, hB.trace, one_smul, one_smul] at hsub
    exact hsub
  have h_lower : A.vonNeumannEntropy + B.vonNeumannEntropy ≤ (A ⊗ₖ B).vonNeumannEntropy := by
    let σ₁ := regPosDef A
    let σ₂ := regPosDef B
    have hσ₁ : σ₁.PosDef := posDef_regPosDef hA.posSemidef
    have hσ₂ : σ₂.PosDef := posDef_regPosDef hB.posSemidef
    have hdom : (σ₁ ⊗ₖ σ₂ - A ⊗ₖ B).PosSemidef := by
      have hdecomp : σ₁ ⊗ₖ σ₂ - A ⊗ₖ B = (σ₁ - A) ⊗ₖ σ₂ + A ⊗ₖ (σ₂ - B) := by
        ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kronecker_apply]
        ring
      rw [hdecomp]
      exact ((posSemidef_regPosDef_sub hA.posSemidef).kronecker hσ₂.posSemidef).add
        (hA.posSemidef.kronecker (posSemidef_regPosDef_sub hB.posSemidef))
    have hmono := hAB_psd.re_trace_mul_cfc_log_le hdom
    rw [hσ₁.cfc_log_kronecker hσ₂, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one,
      mul_cfc_log_regPosDef hA.posSemidef, mul_cfc_log_regPosDef hB.posSemidef,
      Matrix.trace_add, Matrix.trace_kronecker, Matrix.trace_kronecker,
      hA.trace, hB.trace, mul_one, one_mul, map_add] at hmono
    rw [hA.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log,
      hB.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log,
      hAB_psd.1.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log]
    linarith
  rw [entropy2_ofMatrix, entropy2_def, entropy2_def, ← add_div, le_antisymm h_upper h_lower]

/-- Additivity of base-2 quantum relative entropy on Kronecker product states:
$D(\rho_1 \otimes \rho_2 \Vert \sigma_1 \otimes \sigma_2) =
D(\rho_1 \Vert \sigma_1) + D(\rho_2 \Vert \sigma_2)$. -/
theorem relEntropy2Real_kronecker {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂]
    {ρ₁ σ₁ : CStarMatrix n₁ n₁ ℂ} {ρ₂ σ₂ : CStarMatrix n₂ n₂ ℂ}
    (hρ₁ : CStarMatrix.IsDensityMatrix ρ₁) (hρ₂ : CStarMatrix.IsDensityMatrix ρ₂)
    (hσ₁ : (CStarMatrix.ofMatrix.symm σ₁).PosDef)
    (hσ₂ : (CStarMatrix.ofMatrix.symm σ₂).PosDef) :
    relEntropy2Real
      (CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm ρ₁ ⊗ₖ CStarMatrix.ofMatrix.symm ρ₂))
      (CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm σ₁ ⊗ₖ CStarMatrix.ofMatrix.symm σ₂)) =
      relEntropy2Real ρ₁ σ₁ + relEntropy2Real ρ₂ σ₂ := by
  let A₁ := CStarMatrix.ofMatrix.symm ρ₁
  let A₂ := CStarMatrix.ofMatrix.symm ρ₂
  let B₁ := CStarMatrix.ofMatrix.symm σ₁
  let B₂ := CStarMatrix.ofMatrix.symm σ₂
  have hA_herm : (A₁ ⊗ₖ A₂).IsHermitian :=
    (hρ₁.posSemidef.kronecker hρ₂.posSemidef).isHermitian
  rw [relEntropy2Real_eq_neg_entropy2_sub (by simpa using hA_herm),
    relEntropy2Real_eq_neg_entropy2_sub (Matrix.IsDensityMatrix.isHermitian hρ₁),
    relEntropy2Real_eq_neg_entropy2_sub (Matrix.IsDensityMatrix.isHermitian hρ₂)]
  have hlog :
      RCLike.re ((A₁ ⊗ₖ A₂) * cfc Real.log (B₁ ⊗ₖ B₂)).trace =
        RCLike.re (A₁ * cfc Real.log B₁).trace + RCLike.re (A₂ * cfc Real.log B₂).trace := by
    rw [hσ₁.cfc_log_kronecker hσ₂, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one, Matrix.trace_add,
      Matrix.trace_kronecker, Matrix.trace_kronecker, Matrix.IsDensityMatrix.trace hρ₁,
      Matrix.IsDensityMatrix.trace hρ₂, mul_one, one_mul, map_add]
  have htr_lhs :
      RCLike.re ((CStarMatrix.ofMatrix.symm
          (CStarMatrix.ofMatrix (A₁ ⊗ₖ A₂))) *
        cfc Real.log (CStarMatrix.ofMatrix.symm
          (CStarMatrix.ofMatrix (B₁ ⊗ₖ B₂)))).trace =
        RCLike.re ((A₁ ⊗ₖ A₂) * cfc Real.log (B₁ ⊗ₖ B₂)).trace := rfl
  rw [entropy2_kronecker hρ₁ hρ₂, htr_lhs, hlog]
  ring

end KroneckerAdditivity

/-! ### Holevo quantity, Holevo capacity, superadditivity, and classical capacity -/

section HolevoAndClassicalCapacity

/-- The Holevo information
$\chi(\{p_i, \rho_i\}) = H(\sum_i p_i \Phi(\rho_i)) - \sum_i p_i H(\Phi(\rho_i))$
of a finite ensemble $\{p_i, \rho_i\}$ transmitted through $\Phi$. -/
def holevoChiEnsemble {ι n k : Type*} [Fintype ι] [Fintype n] [Fintype k] [DecidableEq k]
    (Φ : QuantumChannel n k) (p : ι → ℝ) (ρ : ι → CStarMatrix n n ℂ) : ℝ :=
  entropy2 (∑ i, p i • Φ (ρ i)) - ∑ i, p i * entropy2 (Φ (ρ i))

/-- Definitional unfolding of `holevoChiEnsemble`. -/
theorem holevoChiEnsemble_def {ι n k : Type*} [Fintype ι] [Fintype n] [Fintype k] [DecidableEq k]
    (Φ : QuantumChannel n k) (p : ι → ℝ) (ρ : ι → CStarMatrix n n ℂ) :
    holevoChiEnsemble Φ p ρ =
      entropy2 (∑ i, p i • Φ (ρ i)) - ∑ i, p i * entropy2 (Φ (ρ i)) := by rfl

/-- Nonnegativity of the Holevo information $\chi(\{p_i, \rho_i\}) \ge 0$ by concavity of
von Neumann entropy. -/
theorem holevoChiEnsemble_nonneg {ι n k : Type*} [Fintype ι] [Fintype n] [Fintype k] [DecidableEq k]
    (Φ : QuantumChannel n k) {p : ι → ℝ} {ρ : ι → CStarMatrix n n ℂ}
    (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) (hρ : ∀ i, CStarMatrix.IsDensityMatrix (ρ i)) :
    0 ≤ holevoChiEnsemble Φ p ρ :=
  sub_nonneg.mpr <|
    sum_mul_entropy2_le Finset.univ (fun i _ ↦ hp i) hp₁
      (fun i _ ↦ Φ.map_isDensityMatrix (hρ i))

/-- Upper bound $\chi(\{p_i, \rho_i\}) \le \log_2(\mathrm{card}\, k)$ on the Holevo information of
any finite ensemble. -/
theorem holevoChiEnsemble_le_logb_card {ι n k : Type*} [Fintype ι] [Fintype n] [Fintype k]
    [DecidableEq k] (Φ : QuantumChannel n k) {p : ι → ℝ} {ρ : ι → CStarMatrix n n ℂ}
    (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) (hρ : ∀ i, CStarMatrix.IsDensityMatrix (ρ i)) :
    holevoChiEnsemble Φ p ρ ≤ Real.logb 2 (Fintype.card k) := by
  have havg := isDensityMatrix_sum_smul hp hp₁ fun i ↦ Φ.map_isDensityMatrix (hρ i)
  have hsum_nonneg : 0 ≤ ∑ i, p i * entropy2 (Φ (ρ i)) :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hp i) (entropy2_nonneg (Φ.map_isDensityMatrix (hρ i)))
  rw [holevoChiEnsemble_def]
  linarith [entropy2_le_logb_card havg]

/-- The Holevo capacity $\chi(\Phi) = \sup_{\{p_i, \rho_i\}} \chi(\{p_i, \rho_i\})$ of a
quantum channel $\Phi$, taken over all finite ensembles of input density matrices. -/
def holevoChi {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (Φ : QuantumChannel n k) : ℝ :=
  sSup { x : ℝ | ∃ (m : ℕ) (p : Fin m → ℝ) (ρ : Fin m → CStarMatrix n n ℂ),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
    (∀ i, CStarMatrix.IsDensityMatrix (ρ i)) ∧ x = holevoChiEnsemble Φ p ρ }

/-- Definitional unfolding of `holevoChi`. -/
theorem holevoChi_def {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (Φ : QuantumChannel n k) :
    holevoChi Φ =
      sSup { x : ℝ | ∃ (m : ℕ) (p : Fin m → ℝ) (ρ : Fin m → CStarMatrix n n ℂ),
        (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
        (∀ i, CStarMatrix.IsDensityMatrix (ρ i)) ∧ x = holevoChiEnsemble Φ p ρ } := by rfl

private lemma holevoChi_bddAbove {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (Φ : QuantumChannel n k) :
    BddAbove { x : ℝ | ∃ (m : ℕ) (p : Fin m → ℝ) (ρ : Fin m → CStarMatrix n n ℂ),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      (∀ i, CStarMatrix.IsDensityMatrix (ρ i)) ∧ x = holevoChiEnsemble Φ p ρ } := by
  refine ⟨Real.logb 2 (Fintype.card k), ?_⟩
  rintro x ⟨m, p, ρ, hp, hp₁, hρ, rfl⟩
  exact holevoChiEnsemble_le_logb_card Φ hp hp₁ hρ

private lemma holevoChi_set_nonempty {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    [Nonempty n] (Φ : QuantumChannel n k) :
    { x : ℝ | ∃ (m : ℕ) (p : Fin m → ℝ) (ρ : Fin m → CStarMatrix n n ℂ),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      (∀ i, CStarMatrix.IsDensityMatrix (ρ i)) ∧ x = holevoChiEnsemble Φ p ρ }.Nonempty := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty n›
  let ρ₀ : CStarMatrix n n ℂ := CStarMatrix.pureState (Pi.single i₀ (1 : ℂ))
  have hρ₀ : CStarMatrix.IsDensityMatrix ρ₀ := CStarMatrix.isDensityMatrix_pureState <| by
    rw [Fintype.sum_eq_single i₀]
    · simp
    · intro j hj; simp [hj]
  exact ⟨_, 1, fun _ ↦ 1, fun _ ↦ ρ₀, fun _ ↦ zero_le_one, by simp, fun _ ↦ hρ₀, rfl⟩

private lemma holevoChi_eq_zero_of_isEmpty {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    [IsEmpty n] (Φ : QuantumChannel n k) : holevoChi Φ = 0 := by
  have hemp : { x : ℝ | ∃ (m : ℕ) (p : Fin m → ℝ) (ρ : Fin m → CStarMatrix n n ℂ),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      (∀ i, CStarMatrix.IsDensityMatrix (ρ i)) ∧ x = holevoChiEnsemble Φ p ρ } = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro m p ρ _ hp₁ hρ _
    rcases m with _ | m
    · simp at hp₁
    · exact isEmptyElim (CStarMatrix.IsDensityMatrix.nonempty (hρ 0)).some
  rw [holevoChi_def, hemp, Real.sSup_empty]

/-- The Holevo information of any finite ensemble is bounded above by the Holevo capacity
`holevoChi Φ`. -/
theorem holevoChiEnsemble_le_holevoChi {ι n k : Type*} [Fintype ι] [Fintype n] [Fintype k]
    [DecidableEq k] (Φ : QuantumChannel n k) {p : ι → ℝ} {ρ : ι → CStarMatrix n n ℂ}
    (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) (hρ : ∀ i, CStarMatrix.IsDensityMatrix (ρ i)) :
    holevoChiEnsemble Φ p ρ ≤ holevoChi Φ := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine le_csSup (holevoChi_bddAbove Φ) ⟨Fintype.card ι, p ∘ e.symm, ρ ∘ e.symm,
    fun i ↦ hp (e.symm i), (Equiv.sum_comp e.symm p).trans hp₁, fun i ↦ hρ (e.symm i), ?_⟩
  simp only [holevoChiEnsemble_def, Function.comp_def]
  rw [Equiv.sum_comp e.symm (fun i ↦ p i • Φ (ρ i)),
    Equiv.sum_comp e.symm (fun i ↦ p i * entropy2 (Φ (ρ i)))]

/-- Nonnegativity of the Holevo capacity $\chi(\Phi) \ge 0$. -/
theorem holevoChi_nonneg {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (Φ : QuantumChannel n k) : 0 ≤ holevoChi Φ := by
  rcases isEmpty_or_nonempty n with hn | _
  · rw [holevoChi_eq_zero_of_isEmpty]
  · obtain ⟨_, m, p, ρ, hp, hp₁, hρ, rfl⟩ := holevoChi_set_nonempty Φ
    exact (holevoChiEnsemble_nonneg Φ hp hp₁ hρ).trans
      (holevoChiEnsemble_le_holevoChi Φ hp hp₁ hρ)

/-- Upper bound $\chi(\Phi) \le \log_2(\mathrm{card}\, k)$ on the Holevo capacity. -/
theorem holevoChi_le_logb_card {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (Φ : QuantumChannel n k) : holevoChi Φ ≤ Real.logb 2 (Fintype.card k) := by
  rcases isEmpty_or_nonempty n with hn | _
  · rw [holevoChi_eq_zero_of_isEmpty]
    rcases Nat.eq_zero_or_pos (Fintype.card k) with hk0 | hkpos
    · simp [hk0]
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hkpos)
  · refine csSup_le (holevoChi_set_nonempty Φ) ?_
    rintro x ⟨m, p, ρ, hp, hp₁, hρ, rfl⟩
    exact holevoChiEnsemble_le_logb_card Φ hp hp₁ hρ

private lemma holevoChiEnsemble_kronecker {n₁ k₁ n₂ k₂ : Type*}
    [Fintype n₁] [Fintype k₁] [DecidableEq k₁]
    [Fintype n₂] [Fintype k₂] [DecidableEq k₂]
    (Φ₁ : QuantumChannel n₁ k₁) (Φ₂ : QuantumChannel n₂ k₂)
    {m₁ m₂ : ℕ} {p₁ : Fin m₁ → ℝ} {ρ₁ : Fin m₁ → CStarMatrix n₁ n₁ ℂ}
    {p₂ : Fin m₂ → ℝ} {ρ₂ : Fin m₂ → CStarMatrix n₂ n₂ ℂ}
    (hp₁ : ∀ i, 0 ≤ p₁ i) (hp₁_sum : ∑ i, p₁ i = 1)
    (hρ₁ : ∀ i, CStarMatrix.IsDensityMatrix (ρ₁ i))
    (hp₂ : ∀ j, 0 ≤ p₂ j) (hp₂_sum : ∑ j, p₂ j = 1)
    (hρ₂ : ∀ j, CStarMatrix.IsDensityMatrix (ρ₂ j)) :
    holevoChiEnsemble Φ₁ p₁ ρ₁ + holevoChiEnsemble Φ₂ p₂ ρ₂ ≤
      holevoChi (Φ₁.kronecker Φ₂) := by
  let p : Fin m₁ × Fin m₂ → ℝ := fun ij ↦ p₁ ij.1 * p₂ ij.2
  let ρ : Fin m₁ × Fin m₂ → CStarMatrix (n₁ × n₂) (n₁ × n₂) ℂ := fun ij ↦
    CStarMatrix.ofMatrix
      (CStarMatrix.ofMatrix.symm (ρ₁ ij.1) ⊗ₖ CStarMatrix.ofMatrix.symm (ρ₂ ij.2))
  have hp : ∀ ij, 0 ≤ p ij := fun ij ↦ mul_nonneg (hp₁ ij.1) (hp₂ ij.2)
  have hpsum : ∑ ij, p ij = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [p, ← Finset.mul_sum, hp₂_sum, mul_one, hp₁_sum]
  have hρ : ∀ ij, CStarMatrix.IsDensityMatrix (ρ ij) := by
    intro ij
    rw [CStarMatrix.isDensityMatrix_iff, CStarMatrix.nonneg_iff_posSemidef]
    refine ⟨(hρ₁ ij.1).posSemidef.kronecker (hρ₂ ij.2).posSemidef, ?_⟩
    change (CStarMatrix.ofMatrix.symm (ρ₁ ij.1) ⊗ₖ CStarMatrix.ofMatrix.symm (ρ₂ ij.2)).trace = 1
    rw [Matrix.trace_kronecker, (hρ₁ ij.1).trace, (hρ₂ ij.2).trace, mul_one]
  have hmap (i : Fin m₁) (j : Fin m₂) :
      (Φ₁.kronecker Φ₂) (ρ (i, j)) =
        CStarMatrix.ofMatrix
          (CStarMatrix.ofMatrix.symm (Φ₁ (ρ₁ i)) ⊗ₖ
            CStarMatrix.ofMatrix.symm (Φ₂ (ρ₂ j))) := by
    simpa [ρ] using Φ₁.kronecker_ofMatrix_kronecker Φ₂
      (CStarMatrix.ofMatrix.symm (ρ₁ i)) (CStarMatrix.ofMatrix.symm (ρ₂ j))
  have havg :
      ∑ ij, p ij • (Φ₁.kronecker Φ₂) (ρ ij) =
        CStarMatrix.ofMatrix
          (CStarMatrix.ofMatrix.symm (∑ i, p₁ i • Φ₁ (ρ₁ i)) ⊗ₖ
            CStarMatrix.ofMatrix.symm (∑ j, p₂ j • Φ₂ (ρ₂ j))) := by
    rw [Fintype.sum_prod_type]
    simp_rw [hmap]
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp only [p, CStarMatrix.sum_apply, CStarMatrix.smul_apply, CStarMatrix.ofMatrix_apply,
      Matrix.kronecker_apply, CStarMatrix.ofMatrix_symm_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Complex.real_smul, Complex.ofReal_mul]
    ring
  have havg₁ := isDensityMatrix_sum_smul hp₁ hp₁_sum fun i ↦ Φ₁.map_isDensityMatrix (hρ₁ i)
  have havg₂ := isDensityMatrix_sum_smul hp₂ hp₂_sum fun j ↦ Φ₂.map_isDensityMatrix (hρ₂ j)
  have h_ent_avg :
      entropy2 (∑ ij, p ij • (Φ₁.kronecker Φ₂) (ρ ij)) =
        entropy2 (∑ i, p₁ i • Φ₁ (ρ₁ i)) + entropy2 (∑ j, p₂ j • Φ₂ (ρ₂ j)) := by
    rw [havg, entropy2_kronecker havg₁ havg₂]
  have h_ent_sum :
      ∑ ij, p ij * entropy2 ((Φ₁.kronecker Φ₂) (ρ ij)) =
        (∑ i, p₁ i * entropy2 (Φ₁ (ρ₁ i))) + (∑ j, p₂ j * entropy2 (Φ₂ (ρ₂ j))) := by
    rw [Fintype.sum_prod_type]
    have hterm (i : Fin m₁) (j : Fin m₂) :
        p (i, j) * entropy2 ((Φ₁.kronecker Φ₂) (ρ (i, j))) =
          (p₁ i * entropy2 (Φ₁ (ρ₁ i))) * p₂ j + p₁ i * (p₂ j * entropy2 (Φ₂ (ρ₂ j))) := by
      rw [hmap i j,
        entropy2_kronecker (Φ₁.map_isDensityMatrix (hρ₁ i)) (Φ₂.map_isDensityMatrix (hρ₂ j))]
      simp only [p]
      ring
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.mul_sum, hp₂_sum, mul_one]
    · simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hp₁_sum, one_mul]
  have heq : holevoChiEnsemble (Φ₁.kronecker Φ₂) p ρ =
      holevoChiEnsemble Φ₁ p₁ ρ₁ + holevoChiEnsemble Φ₂ p₂ ρ₂ := by
    rw [holevoChiEnsemble_def (Φ₁.kronecker Φ₂), h_ent_avg, h_ent_sum,
      holevoChiEnsemble_def Φ₁, holevoChiEnsemble_def Φ₂]
    ring
  rw [← heq]
  exact holevoChiEnsemble_le_holevoChi (Φ₁.kronecker Φ₂) hp hpsum hρ

/-- **Superadditivity of the Holevo capacity**:
$\chi(\Phi_1) + \chi(\Phi_2) \le \chi(\Phi_1 \otimes \Phi_2)$. -/
theorem holevoChi_add_le_kronecker {n₁ k₁ n₂ k₂ : Type*}
    [Fintype n₁] [Fintype k₁] [DecidableEq k₁]
    [Fintype n₂] [Fintype k₂] [DecidableEq k₂]
    [Nonempty n₁] [Nonempty n₂]
    (Φ₁ : QuantumChannel n₁ k₁) (Φ₂ : QuantumChannel n₂ k₂) :
    holevoChi Φ₁ + holevoChi Φ₂ ≤ holevoChi (Φ₁.kronecker Φ₂) := by
  have hstep1 : ∀ (m₂ : ℕ) (p₂ : Fin m₂ → ℝ) (ρ₂ : Fin m₂ → CStarMatrix n₂ n₂ ℂ),
      (∀ j, 0 ≤ p₂ j) → (∑ j, p₂ j = 1) → (∀ j, CStarMatrix.IsDensityMatrix (ρ₂ j)) →
      holevoChi Φ₁ ≤ holevoChi (Φ₁.kronecker Φ₂) - holevoChiEnsemble Φ₂ p₂ ρ₂ := by
    intro m₂ p₂ ρ₂ hp₂ hp₂_sum hρ₂
    rw [holevoChi_def]
    refine csSup_le (holevoChi_set_nonempty Φ₁) ?_
    rintro _ ⟨m₁, p₁, ρ₁, hp₁, hp₁_sum, hρ₁, rfl⟩
    linarith [holevoChiEnsemble_kronecker Φ₁ Φ₂ hp₁ hp₁_sum hρ₁ hp₂ hp₂_sum hρ₂]
  have hstep2 : holevoChi Φ₂ ≤ holevoChi (Φ₁.kronecker Φ₂) - holevoChi Φ₁ := by
    rw [holevoChi_def]
    refine csSup_le (holevoChi_set_nonempty Φ₂) ?_
    rintro _ ⟨m₂, p₂, ρ₂, hp₂, hp₂_sum, hρ₂, rfl⟩
    linarith [hstep1 m₂ p₂ ρ₂ hp₂ hp₂_sum hρ₂]
  linarith

section TensorPower

universe u₁ v₁ u₂ v₂

/-- Recursive `m`-fold Cartesian product index type for iterated Kronecker products. -/
@[expose] def KronPowIdx (n : Type u₁) : ℕ → Type u₁
  | 0 => PUnit.{u₁ + 1}
  | m + 1 => KronPowIdx n m × n

instance instFintypeKronPowIdx (n : Type u₁) [Fintype n] : (m : ℕ) → Fintype (KronPowIdx n m)
  | 0 => inferInstanceAs (Fintype PUnit.{u₁ + 1})
  | m + 1 => @instFintypeProd (KronPowIdx n m) n (instFintypeKronPowIdx n m) _

instance instDecidableEqKronPowIdx (n : Type u₁) [DecidableEq n] :
    (m : ℕ) → DecidableEq (KronPowIdx n m)
  | 0 => inferInstanceAs (DecidableEq PUnit.{u₁ + 1})
  | m + 1 => @instDecidableEqProd (KronPowIdx n m) n (instDecidableEqKronPowIdx n m) _

instance instNonemptyKronPowIdx (n : Type u₁) [Nonempty n] :
    (m : ℕ) → Nonempty (KronPowIdx n m)
  | 0 => ⟨PUnit.unit⟩
  | m + 1 => @instNonemptyProd (KronPowIdx n m) n (instNonemptyKronPowIdx n m) _

/-- Cardinality of the `m`-fold product index type `KronPowIdx n m`. -/
@[simp] theorem card_kronPowIdx (n : Type u₁) [Fintype n] :
    ∀ m : ℕ, Fintype.card (KronPowIdx n m) = Fintype.card n ^ m
  | 0 => Fintype.card_punit
  | m + 1 => by
      change Fintype.card (KronPowIdx n m × n) = Fintype.card n ^ (m + 1)
      rw [Fintype.card_prod, card_kronPowIdx n m, pow_succ]

/-- Iterated `m`-fold Kronecker tensor power $\Phi^{\otimes m}$ of a quantum channel $\Phi$. -/
def channelKronPow {n : Type u₁} {k : Type v₁} [Fintype n] [Fintype k]
    (Φ : QuantumChannel n k) : (m : ℕ) → QuantumChannel (KronPowIdx n m) (KronPowIdx k m)
  | 0 => QuantumChannel.replace (1 : CStarMatrix PUnit.{v₁ + 1} PUnit.{v₁ + 1} ℂ)
      ((CStarMatrix.isDensityMatrix_iff (1 : CStarMatrix PUnit.{v₁ + 1} PUnit.{v₁ + 1} ℂ)).mpr
        ⟨zero_le_one, by simp⟩)
  | m + 1 => (channelKronPow Φ m).kronecker Φ

private def kronPowIdxAddEquiv (n : Type u₁) (m : ℕ) :
    (r : ℕ) → KronPowIdx n (m + r) ≃ KronPowIdx n m × KronPowIdx n r
  | 0 => (Equiv.prodPUnit (KronPowIdx n m)).symm
  | r + 1 =>
      ((kronPowIdxAddEquiv n m r).prodCongr (Equiv.refl n)).trans
        (Equiv.prodAssoc (KronPowIdx n m) (KronPowIdx n r) n)

private def submatrixCStar {n₁ : Type u₁} {n₂ : Type u₂} (e : n₁ ≃ n₂)
    (X : CStarMatrix n₂ n₂ ℂ) : CStarMatrix n₁ n₁ ℂ :=
  CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm X).submatrix e e)

private lemma submatrixCStar_symm_stdBasis {α : Type u₁} {β : Type u₂}
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (p q : α) :
    submatrixCStar e.symm (CStarMatrix.stdBasis p q) = CStarMatrix.stdBasis (e p) (e q) := by
  ext u v
  simp only [submatrixCStar, CStarMatrix.ofMatrix_apply, Matrix.submatrix_apply,
    CStarMatrix.ofMatrix_symm_apply, CStarMatrix.stdBasis_apply]
  by_cases hu : p = e.symm u <;> by_cases hv : q = e.symm v
  · simp [hu, hv]
  · have hv' : e q ≠ v := fun h ↦ hv (by rw [← h, e.symm_apply_apply])
    simp [hu, hv, hv']
  · have hu' : e p ≠ u := fun h ↦ hu (by rw [← h, e.symm_apply_apply])
    simp [hu, hv, hu']
  · have hu' : e p ≠ u := fun h ↦ hu (by rw [← h, e.symm_apply_apply])
    have hv' : e q ≠ v := fun h ↦ hv (by rw [← h, e.symm_apply_apply])
    simp [hu, hv, hu', hv']

private lemma submatrixCStar_sum {ι : Type*} {n₁ : Type u₁} {n₂ : Type u₂} (e : n₁ ≃ n₂)
    (s : Finset ι) (X : ι → CStarMatrix n₂ n₂ ℂ) :
    submatrixCStar e (∑ i ∈ s, X i) = ∑ i ∈ s, submatrixCStar e (X i) := by
  ext a b; simp [submatrixCStar, CStarMatrix.sum_apply]

private lemma submatrixCStar_smul {n₁ : Type u₁} {n₂ : Type u₂} (e : n₁ ≃ n₂)
    (c : ℂ) (X : CStarMatrix n₂ n₂ ℂ) :
    submatrixCStar e (c • X) = c • submatrixCStar e X := by
  ext a b; simp [submatrixCStar, CStarMatrix.smul_apply]

private lemma submatrixCStar_eq_sum_stdBasis {n₁ : Type u₁} {n₂ : Type u₂}
    [Fintype n₂] [DecidableEq n₂] (e : n₁ ≃ n₂) (X : CStarMatrix n₂ n₂ ℂ) :
    submatrixCStar e X = ∑ p, ∑ q, X p q • submatrixCStar e (CStarMatrix.stdBasis p q) := by
  ext a b
  have h := congrArg (fun Z : CStarMatrix n₂ n₂ ℂ ↦ Z (e a) (e b))
    (CStarMatrix.matrix_eq_sum_stdBasis X)
  simpa [submatrixCStar, CStarMatrix.sum_apply, CStarMatrix.smul_apply] using h

private lemma holevoChi_le_of_equiv {n₁ : Type u₁} {k₁ : Type v₁} {n₂ : Type u₂} {k₂ : Type v₂}
    [Fintype n₁] [Fintype k₁] [DecidableEq k₁]
    [Fintype n₂] [Fintype k₂] [DecidableEq k₂]
    (eN : n₁ ≃ n₂) (eK : k₁ ≃ k₂)
    (Φ₁ : QuantumChannel n₁ k₁) (Φ₂ : QuantumChannel n₂ k₂)
    (hconj : ∀ ρ : CStarMatrix n₁ n₁ ℂ,
      submatrixCStar eK.symm (Φ₁ ρ) = Φ₂ (submatrixCStar eN.symm ρ)) :
    holevoChi Φ₁ ≤ holevoChi Φ₂ := by
  rcases isEmpty_or_nonempty n₁ with hn | _
  · rw [holevoChi_eq_zero_of_isEmpty]
    exact holevoChi_nonneg Φ₂
  · refine csSup_le (holevoChi_set_nonempty Φ₁) ?_
    rintro _ ⟨m, p, ρ, hp, hp₁, hρ, rfl⟩
    let ρ' : Fin m → CStarMatrix n₂ n₂ ℂ := fun i ↦ submatrixCStar eN.symm (ρ i)
    have hρ' : ∀ i, CStarMatrix.IsDensityMatrix (ρ' i) := fun i ↦
      (Matrix.isDensityMatrix_submatrix_equiv eN.symm).mpr (hρ i)
    have hent (σ : CStarMatrix k₁ k₁ ℂ) : entropy2 (submatrixCStar eK.symm σ) = entropy2 σ :=
      congrArg (· / Real.log 2)
        (Matrix.vonNeumannEntropy_submatrix_equiv eK.symm (CStarMatrix.ofMatrix.symm σ))
    have hsum_sub (σ : Fin m → CStarMatrix k₁ k₁ ℂ) :
        submatrixCStar eK.symm (∑ i, p i • σ i) = ∑ i, p i • submatrixCStar eK.symm (σ i) := by
      ext a b; simp [submatrixCStar, CStarMatrix.sum_apply, CStarMatrix.smul_apply]
    have heq : holevoChiEnsemble Φ₁ p ρ = holevoChiEnsemble Φ₂ p ρ' := by
      simp only [holevoChiEnsemble_def, ρ', ← hconj, ← hsum_sub, hent]
    rw [heq]
    exact holevoChiEnsemble_le_holevoChi Φ₂ hp hp₁ hρ'

private lemma holevoChi_eq_of_equiv {n₁ : Type u₁} {k₁ : Type v₁} {n₂ : Type u₂} {k₂ : Type v₂}
    [Fintype n₁] [Fintype k₁] [DecidableEq k₁]
    [Fintype n₂] [Fintype k₂] [DecidableEq k₂]
    (eN : n₁ ≃ n₂) (eK : k₁ ≃ k₂)
    (Φ₁ : QuantumChannel n₁ k₁) (Φ₂ : QuantumChannel n₂ k₂)
    (hconj : ∀ ρ : CStarMatrix n₁ n₁ ℂ,
      submatrixCStar eK.symm (Φ₁ ρ) = Φ₂ (submatrixCStar eN.symm ρ)) :
    holevoChi Φ₁ = holevoChi Φ₂ := by
  refine le_antisymm (holevoChi_le_of_equiv eN eK Φ₁ Φ₂ hconj)
    (holevoChi_le_of_equiv eN.symm eK.symm Φ₂ Φ₁ fun X ↦ ?_)
  have hback : submatrixCStar eN.symm (submatrixCStar eN X) = X := by
    ext a b; simp [submatrixCStar]
  have h1 := hconj (submatrixCStar eN X)
  rw [hback] at h1
  ext a b
  have h2 := congrArg (fun Z : CStarMatrix k₂ k₂ ℂ ↦ Z (eK a) (eK b)) h1
  simpa [submatrixCStar] using h2.symm

private lemma channelKronPow_add_conj {n : Type u₁} {k : Type v₁} [Fintype n] [Fintype k]
    (Φ : QuantumChannel n k) (m : ℕ) :
    ∀ (r : ℕ) (ρ : CStarMatrix (KronPowIdx n (m + r)) (KronPowIdx n (m + r)) ℂ),
      submatrixCStar (kronPowIdxAddEquiv k m r).symm (channelKronPow Φ (m + r) ρ) =
        ((channelKronPow Φ m).kronecker (channelKronPow Φ r))
          (submatrixCStar (kronPowIdxAddEquiv n m r).symm ρ)
  | 0, ρ => by
      let _ : DecidableEq (KronPowIdx n 0) := inferInstanceAs (DecidableEq PUnit.{u₁ + 1})
      let _ : DecidableEq (KronPowIdx k 0) := inferInstanceAs (DecidableEq PUnit.{v₁ + 1})
      have hsubN :
          submatrixCStar (kronPowIdxAddEquiv n m 0).symm ρ =
            CStarMatrix.ofMatrix
              (CStarMatrix.ofMatrix.symm ρ ⊗ₖ
                (1 : Matrix (KronPowIdx n 0) (KronPowIdx n 0) ℂ)) := by
        ext ⟨a, u⟩ ⟨b, v⟩
        have hu : u = PUnit.unit := Subsingleton.elim (α := PUnit.{u₁ + 1}) u PUnit.unit
        have hv : v = PUnit.unit := Subsingleton.elim (α := PUnit.{u₁ + 1}) v PUnit.unit
        subst hu hv
        change ρ a b =
          CStarMatrix.ofMatrix.symm ρ a b *
            (1 : Matrix PUnit.{u₁ + 1} PUnit.{u₁ + 1} ℂ) PUnit.unit PUnit.unit
        simp
      have hsubK :
          submatrixCStar (kronPowIdxAddEquiv k m 0).symm (channelKronPow Φ (m + 0) ρ) =
            CStarMatrix.ofMatrix
              (CStarMatrix.ofMatrix.symm (channelKronPow Φ m ρ) ⊗ₖ
                (1 : Matrix (KronPowIdx k 0) (KronPowIdx k 0) ℂ)) := by
        ext ⟨a, u⟩ ⟨b, v⟩
        have hu : u = PUnit.unit := Subsingleton.elim (α := PUnit.{v₁ + 1}) u PUnit.unit
        have hv : v = PUnit.unit := Subsingleton.elim (α := PUnit.{v₁ + 1}) v PUnit.unit
        subst hu hv
        change (channelKronPow Φ m) ρ a b =
          CStarMatrix.ofMatrix.symm ((channelKronPow Φ m) ρ) a b *
            (1 : Matrix PUnit.{v₁ + 1} PUnit.{v₁ + 1} ℂ) PUnit.unit PUnit.unit
        simp
      rw [hsubN, hsubK]
      change CStarMatrix.ofMatrix
          (CStarMatrix.ofMatrix.symm (channelKronPow Φ m ρ) ⊗ₖ
            (1 : Matrix (KronPowIdx k 0) (KronPowIdx k 0) ℂ)) =
        ((channelKronPow Φ m).kronecker (channelKronPow Φ 0))
          (CStarMatrix.ofMatrix
            (CStarMatrix.ofMatrix.symm ρ ⊗ₖ
              (1 : Matrix (KronPowIdx n 0) (KronPowIdx n 0) ℂ)))
      rw [(channelKronPow Φ m).kronecker_ofMatrix_kronecker (channelKronPow Φ 0)]
      ext ⟨a, u⟩ ⟨b, v⟩
      have hu : u = PUnit.unit := Subsingleton.elim (α := PUnit.{v₁ + 1}) u PUnit.unit
      have hv : v = PUnit.unit := Subsingleton.elim (α := PUnit.{v₁ + 1}) v PUnit.unit
      subst hu hv
      change (channelKronPow Φ m) ρ a b *
          (1 : Matrix PUnit.{v₁ + 1} PUnit.{v₁ + 1} ℂ) PUnit.unit PUnit.unit =
        (channelKronPow Φ m) ρ a b *
          (((1 : CStarMatrix PUnit.{u₁ + 1} PUnit.{u₁ + 1} ℂ).trace •
            (1 : CStarMatrix PUnit.{v₁ + 1} PUnit.{v₁ + 1} ℂ)) PUnit.unit PUnit.unit)
      simp
  | r + 1, ρ => by
      classical
      let Ψₘ : QuantumChannel (KronPowIdx n m) (KronPowIdx k m) := channelKronPow Φ m
      let Ψᵣ : QuantumChannel (KronPowIdx n r) (KronPowIdx k r) := channelKronPow Φ r
      let Ψₘᵣ : QuantumChannel (KronPowIdx n (m + r)) (KronPowIdx k (m + r)) :=
        channelKronPow Φ (m + r)
      have ih := channelKronPow_add_conj Φ m r
      have hstd (pa qa : KronPowIdx n (m + (r + 1))) :
          submatrixCStar (kronPowIdxAddEquiv k m (r + 1)).symm
            (channelKronPow Φ (m + (r + 1)) (CStarMatrix.stdBasis pa qa)) =
          ((channelKronPow Φ m).kronecker (channelKronPow Φ (r + 1)))
            (submatrixCStar (kronPowIdxAddEquiv n m (r + 1)).symm
              (CStarMatrix.stdBasis pa qa)) := by
        rcases pa with ⟨p, a⟩
        rcases qa with ⟨q, b⟩
        let eN := kronPowIdxAddEquiv n m r
        let eK := kronPowIdxAddEquiv k m r
        rw [submatrixCStar_symm_stdBasis (kronPowIdxAddEquiv n m (r + 1)) (p, a) (q, b)]
        have hsub_pq :
            submatrixCStar eK.symm (Ψₘᵣ (CStarMatrix.stdBasis p q)) =
              CStarMatrix.ofMatrix
                (CStarMatrix.ofMatrix.symm (Ψₘ (CStarMatrix.stdBasis (eN p).1 (eN q).1)) ⊗ₖ
                  CStarMatrix.ofMatrix.symm (Ψᵣ (CStarMatrix.stdBasis (eN p).2 (eN q).2))) := by
          rw [ih (CStarMatrix.stdBasis p q), submatrixCStar_symm_stdBasis eN p q]
          exact CompletelyPositiveMap.kronecker_stdBasis Ψₘ.1 Ψᵣ.1
            (eN p).1 (eN q).1 (eN p).2 (eN q).2
        ext ⟨u₁, u₂, u₃⟩ ⟨v₁, v₂, v₃⟩
        have hent_pq := congrArg (fun Z : CStarMatrix (KronPowIdx k m × KronPowIdx k r)
            (KronPowIdx k m × KronPowIdx k r) ℂ ↦ Z (u₁, u₂) (v₁, v₂)) hsub_pq
        simp only [submatrixCStar, CStarMatrix.ofMatrix_apply, Matrix.submatrix_apply,
          CStarMatrix.ofMatrix_symm_apply, Matrix.kronecker_apply, eK] at hent_pq
        change (Ψₘᵣ.1.kronecker Φ.1) (CStarMatrix.stdBasis (p, a) (q, b))
            ((kronPowIdxAddEquiv k m r).symm (u₁, u₂), u₃)
            ((kronPowIdxAddEquiv k m r).symm (v₁, v₂), v₃) =
          (Ψₘ.1.kronecker (Ψᵣ.1.kronecker Φ.1))
            (CStarMatrix.stdBasis ((eN p).1, ((eN p).2, a)) ((eN q).1, ((eN q).2, b)))
            (u₁, (u₂, u₃)) (v₁, (v₂, v₃))
        rw [CompletelyPositiveMap.kronecker_stdBasis Ψₘᵣ.1 Φ.1 p q a b,
          CompletelyPositiveMap.kronecker_stdBasis Ψₘ.1 (Ψᵣ.1.kronecker Φ.1)
            (eN p).1 (eN q).1 ((eN p).2, a) ((eN q).2, b),
          CompletelyPositiveMap.kronecker_stdBasis Ψᵣ.1 Φ.1 (eN p).2 (eN q).2 a b]
        simp only [CStarMatrix.ofMatrix_apply, Matrix.kronecker_apply,
          CStarMatrix.ofMatrix_symm_apply]
        change Ψₘᵣ (CStarMatrix.stdBasis p q) ((kronPowIdxAddEquiv k m r).symm (u₁, u₂))
            ((kronPowIdxAddEquiv k m r).symm (v₁, v₂)) *
          Φ (CStarMatrix.stdBasis a b) u₃ v₃ =
          Ψₘ (CStarMatrix.stdBasis (eN p).1 (eN q).1) u₁ v₁ *
            (Ψᵣ (CStarMatrix.stdBasis (eN p).2 (eN q).2) u₂ v₂ *
              Φ (CStarMatrix.stdBasis a b) u₃ v₃)
        rw [hent_pq]
        ring
      have hmap : channelKronPow Φ (m + (r + 1)) ρ =
          ∑ p, ∑ q, ρ p q • channelKronPow Φ (m + (r + 1)) (CStarMatrix.stdBasis p q) := by
        conv_lhs => rw [CStarMatrix.matrix_eq_sum_stdBasis ρ]
        rw [map_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [map_smul]
      rw [hmap, submatrixCStar_sum,
        submatrixCStar_eq_sum_stdBasis (kronPowIdxAddEquiv n m (r + 1)).symm ρ, map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [submatrixCStar_sum, map_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [submatrixCStar_smul, map_smul]
      exact congrArg (ρ p q • ·) (hstd p q)

/-- Negated Holevo capacities of iterated Kronecker powers form a subadditive sequence
$a(m + r) \le a(m) + a(r)$. -/
theorem holevoChi_neg_subadditive {n : Type u₁} {k : Type v₁} [Fintype n] [Fintype k]
    [DecidableEq k] [Nonempty n] (Φ : QuantumChannel n k) :
    Subadditive (fun m : ℕ ↦ -holevoChi (channelKronPow Φ m)) := by
  intro m r
  dsimp only
  have heq : holevoChi (channelKronPow Φ (m + r)) =
      holevoChi ((channelKronPow Φ m).kronecker (channelKronPow Φ r)) :=
    holevoChi_eq_of_equiv (kronPowIdxAddEquiv n m r) (kronPowIdxAddEquiv k m r)
      (channelKronPow Φ (m + r)) ((channelKronPow Φ m).kronecker (channelKronPow Φ r))
      (channelKronPow_add_conj Φ m r)
  rw [heq]
  linarith [holevoChi_add_le_kronecker (channelKronPow Φ m) (channelKronPow Φ r)]

private lemma holevoChi_neg_div_bddBelow {n : Type u₁} {k : Type v₁} [Fintype n] [Fintype k]
    [DecidableEq k] (Φ : QuantumChannel n k) :
    BddBelow (Set.range fun m : ℕ ↦ (-holevoChi (channelKronPow Φ m)) / (m : ℝ)) := by
  refine ⟨-Real.logb 2 (Fintype.card k), ?_⟩
  rintro _ ⟨m, rfl⟩
  dsimp only
  rcases m with _ | m
  · simp only [Nat.cast_zero, div_zero, neg_nonpos]
    rcases Nat.eq_zero_or_pos (Fintype.card k) with hk0 | hkpos
    · simp [hk0]
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hkpos)
  · have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hle := holevoChi_le_logb_card (channelKronPow Φ (m + 1))
    rw [card_kronPowIdx, Nat.cast_pow, Real.logb_pow] at hle
    rw [neg_div, neg_le_neg_iff, div_le_iff₀ hm_pos]
    linarith

/-- Regularized Holevo capacity (classical capacity)
$C(\Phi) = \lim_{m \to \infty} \frac{1}{m} \chi(\Phi^{\otimes m})$ of a quantum channel $\Phi$,
defined via Fekete's subadditive limit. -/
def classicalCapacity {n : Type u₁} {k : Type v₁} [Fintype n] [Fintype k] [DecidableEq k]
    [Nonempty n] (Φ : QuantumChannel n k) : ℝ :=
  -(holevoChi_neg_subadditive Φ).lim

/-- Convergence of the regularized Holevo capacity
$\frac{1}{m} \chi(\Phi^{\otimes m}) \to C(\Phi)$ as $m \to \infty$ by Fekete's lemma. -/
theorem tendsto_classicalCapacity {n : Type u₁} {k : Type v₁} [Fintype n] [Fintype k]
    [DecidableEq k] [Nonempty n] (Φ : QuantumChannel n k) :
    Tendsto (fun m : ℕ ↦ (1 / (m : ℝ)) * holevoChi (channelKronPow Φ m))
      atTop (𝓝 (classicalCapacity Φ)) := by
  have hlim := ((holevoChi_neg_subadditive Φ).tendsto_lim (holevoChi_neg_div_bddBelow Φ)).neg
  have hfun : (fun m : ℕ ↦ -((-holevoChi (channelKronPow Φ m)) / (m : ℝ))) =
      fun m : ℕ ↦ (1 / (m : ℝ)) * holevoChi (channelKronPow Φ m) := by
    funext m
    ring
  rwa [hfun, ← classicalCapacity] at hlim

private lemma holevoChi_channelKronPow_one {n : Type u₁} {k : Type v₁} [Fintype n] [Fintype k]
    [DecidableEq k] (Φ : QuantumChannel n k) :
    holevoChi (channelKronPow Φ 1) = holevoChi Φ := by
  let _ : DecidableEq (KronPowIdx n 0) := inferInstanceAs (DecidableEq PUnit.{u₁ + 1})
  let eN : KronPowIdx n 1 ≃ n := Equiv.punitProd n
  let eK : KronPowIdx k 1 ≃ k := Equiv.punitProd k
  refine holevoChi_eq_of_equiv eN eK (channelKronPow Φ 1) Φ fun ρ ↦ ?_
  have hsub :
      ρ = CStarMatrix.ofMatrix
        ((1 : Matrix (KronPowIdx n 0) (KronPowIdx n 0) ℂ) ⊗ₖ
          CStarMatrix.ofMatrix.symm (submatrixCStar eN.symm ρ)) := by
    ext ⟨u, a⟩ ⟨v, b⟩
    have hu : u = PUnit.unit := Subsingleton.elim (α := PUnit.{u₁ + 1}) u PUnit.unit
    have hv : v = PUnit.unit := Subsingleton.elim (α := PUnit.{u₁ + 1}) v PUnit.unit
    subst hu hv
    change ρ (PUnit.unit, a) (PUnit.unit, b) =
      (1 : Matrix PUnit.{u₁ + 1} PUnit.{u₁ + 1} ℂ) PUnit.unit PUnit.unit *
        ρ (PUnit.unit, a) (PUnit.unit, b)
    simp
  have harg :
      submatrixCStar eN.symm
        (CStarMatrix.ofMatrix
          ((1 : Matrix (KronPowIdx n 0) (KronPowIdx n 0) ℂ) ⊗ₖ
            CStarMatrix.ofMatrix.symm (submatrixCStar eN.symm ρ))) =
        submatrixCStar eN.symm ρ := by
    ext x y
    change (1 : Matrix PUnit.{u₁ + 1} PUnit.{u₁ + 1} ℂ) PUnit.unit PUnit.unit *
        (submatrixCStar eN.symm ρ) x y =
      (submatrixCStar eN.symm ρ) x y
    simp
  rw [hsub]
  ext a b
  change CStarMatrix.ofMatrix.symm
      (((channelKronPow Φ 0).kronecker Φ)
        (CStarMatrix.ofMatrix ((1 : Matrix (KronPowIdx n 0) (KronPowIdx n 0) ℂ) ⊗ₖ
          CStarMatrix.ofMatrix.symm (submatrixCStar eN.symm ρ))))
      (PUnit.unit, a) (PUnit.unit, b) =
    Φ (submatrixCStar eN.symm
      (CStarMatrix.ofMatrix
        ((1 : Matrix (KronPowIdx n 0) (KronPowIdx n 0) ℂ) ⊗ₖ
          CStarMatrix.ofMatrix.symm (submatrixCStar eN.symm ρ)))) a b
  rw [(channelKronPow Φ 0).kronecker_ofMatrix_kronecker Φ, harg]
  change CStarMatrix.ofMatrix.symm
      (CStarMatrix.ofMatrix
        (kroneckerMap (· * ·)
          (CStarMatrix.ofMatrix.symm
            ((1 : CStarMatrix PUnit.{u₁ + 1} PUnit.{u₁ + 1} ℂ).trace •
              (1 : CStarMatrix PUnit.{v₁ + 1} PUnit.{v₁ + 1} ℂ)))
          (CStarMatrix.ofMatrix.symm (Φ (submatrixCStar eN.symm ρ)))))
      (PUnit.unit, a) (PUnit.unit, b) =
    Φ (submatrixCStar eN.symm ρ) a b
  simp [kroneckerMap_apply]

/-- Lower bound $\chi(\Phi) \le C(\Phi)$: the Holevo capacity is bounded above by the
regularized classical capacity. -/
theorem holevoChi_le_classicalCapacity {n : Type u₁} {k : Type v₁} [Fintype n] [Fintype k]
    [DecidableEq k] [Nonempty n] (Φ : QuantumChannel n k) :
    holevoChi Φ ≤ classicalCapacity Φ := by
  have h := (holevoChi_neg_subadditive Φ).lim_le_div (holevoChi_neg_div_bddBelow Φ)
    (n := 1) one_ne_zero
  simp only [Nat.cast_one, div_one, holevoChi_channelKronPow_one] at h
  rw [classicalCapacity]
  linarith

/-- Nonnegativity $0 \le C(\Phi)$ of the classical capacity. -/
theorem classicalCapacity_nonneg {n : Type u₁} {k : Type v₁} [Fintype n] [Fintype k]
    [DecidableEq k] [Nonempty n] (Φ : QuantumChannel n k) :
    0 ≤ classicalCapacity Φ :=
  (holevoChi_nonneg Φ).trans (holevoChi_le_classicalCapacity Φ)

/-- Upper bound $C(\Phi) \le \log_2(\mathrm{card}\, k)$ on the classical capacity. -/
theorem classicalCapacity_le_logb_card {n : Type u₁} {k : Type v₁} [Fintype n] [Fintype k]
    [DecidableEq k] [Nonempty n] (Φ : QuantumChannel n k) :
    classicalCapacity Φ ≤ Real.logb 2 (Fintype.card k) := by
  refine le_of_tendsto' (tendsto_classicalCapacity Φ) fun m ↦ ?_
  rcases m with _ | m
  · simp only [Nat.cast_zero, div_zero, zero_mul]
    rcases Nat.eq_zero_or_pos (Fintype.card k) with hk0 | hkpos
    · simp [hk0]
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hkpos)
  · have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hle := holevoChi_le_logb_card (channelKronPow Φ (m + 1))
    rw [card_kronPowIdx, Nat.cast_pow, Real.logb_pow] at hle
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hm_pos]
    linarith

end TensorPower

end HolevoAndClassicalCapacity

end Papers.arxiv_2501_11576
